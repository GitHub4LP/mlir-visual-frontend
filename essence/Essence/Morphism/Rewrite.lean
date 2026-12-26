import Essence.Morphism.Core

/-!
# MLIR Essence — Pattern Matcher & Greedy Rewriter + DCE (`Morphism/Rewrite.lean`)

Hygienic SSA remapping, single-site `applyGraphRewrite`, recursive nested-region &
non-contiguous pure-skipping DAG pattern matching (`matchSingleNode`, `matchRegions`,
`matchNodeSubseq`, `matchPatternAt`), and executable fixed-point `runGreedyRewrites`
with recursive-purity DCE.
-/

namespace Essence

-- ============================================================================
-- 5. Kernel-Certified In-Context Graph Rewrite Execution (`applyGraphRewrite`)
-- ============================================================================

/-- Hygienic value lookup: map boundary values via `vmap`, and prefix all internal values. -/
private def mapHygienicVal (vmap : List (ValueId × ValueId)) (pfx : String) (v : ValueId) : ValueId :=
  match vmap.find? (fun kv => kv.1 == v) with
  | some (_, mapped) => mapped
  | none             => "%" ++ pfx ++ "_" ++ (if v.startsWith "%" then v.drop 1 else v)

mutual
/-- Recursively alpha-rename an `IRRegion` hygienically using `vmap` and prefix `pfx`. -/
def remapRegionHygienic (vmap : List (ValueId × ValueId)) (pfx : String) (r : IRRegion) : IRRegion :=
  { r with
    id     := pfx ++ "_" ++ r.id
    blocks := remapBlocksHygienic vmap pfx r.blocks }
termination_by sizeOf r

def remapBlocksHygienic (vmap : List (ValueId × ValueId)) (pfx : String) : List IRBlock → List IRBlock
  | [] => []
  | ⟨bid, args, nodes⟩ :: bs =>
      let b' : IRBlock :=
        { id    := pfx ++ "_" ++ bid
          args  := args.map (mapHygienicVal vmap pfx)
          nodes := remapNodesHygienic vmap pfx nodes }
      b' :: remapBlocksHygienic vmap pfx bs
termination_by bs => sizeOf bs

def remapNodesHygienic (vmap : List (ValueId × ValueId)) (pfx : String) : List IRNode → List IRNode
  | [] => []
  | n :: ns =>
      have := n.sizeOf_regions_lt
      let n' : IRNode :=
        { n with
          id          := pfx ++ "_" ++ n.id
          operandVals := n.operandVals.map (·.map (mapHygienicVal vmap pfx))
          resultVals  := n.resultVals.map (·.map (mapHygienicVal vmap pfx))
          successors  := n.successors.map (fun (b, vs) => (pfx ++ "_" ++ b, vs.map (mapHygienicVal vmap pfx)))
          regions     := remapRegionsHygienic vmap pfx n.regions }
      n' :: remapNodesHygienic vmap pfx ns
termination_by ns => sizeOf ns

def remapRegionsHygienic (vmap : List (ValueId × ValueId)) (pfx : String) : List IRRegion → List IRRegion
  | [] => []
  | r :: rs => remapRegionHygienic vmap pfx r :: remapRegionsHygienic vmap pfx rs
termination_by rs => sizeOf rs
end

/-- Replace block `idx` in a list of blocks using function `f`. -/
private def updateBlockAt (idx : Nat) (f : IRBlock → IRBlock) : List IRBlock → List IRBlock
  | [] => []
  | b :: bs =>
      match idx with
      | 0     => f b :: bs
      | k + 1 => b :: updateBlockAt k f bs

/-- Evidence for a selected rule travels with its name, which need not be unique. -/
structure CheckedStep where
  name : String
  verdict : Verdict

/-- Only committed candidates contribute to the path judgment. -/
structure ExecutionTrace where
  names : List String := []
  verdict : Verdict

def ExecutionTrace.record (t : ExecutionTrace) (step : CheckedStep) (wf : WFReport) : ExecutionTrace :=
  { names := t.names ++ [step.name]
    verdict := Verdict.and t.verdict (Verdict.and step.verdict wf.verdict) }

theorem ExecutionTrace.record_accept_iff (t : ExecutionTrace) (step : CheckedStep) (wf : WFReport) :
    (t.record step wf).verdict = .accept ↔
      t.verdict = .accept ∧ step.verdict = .accept ∧ wf.verdict = .accept := by
  simp only [ExecutionTrace.record, Verdict.and_accept_iff]

structure ApplyRewriteReport where
  pathVerdict   : Verdict := .reject
  applied       : Bool
  rewrittenHost : Option CompositeDef
  rewriteReport : GraphRewriteReport
  wfReport      : Option WFReport
  error?        : Option String := none
  deriving Repr

/-- **Pure Lean 4 Certified In-Context Subgraph Replacement (`applyGraphRewrite`)**:
    1. Certifies `lhs ⟹ rhs` via `checkGraphRewrite`;
    2. Hygienically alpha-renames `rhs`'s non-return body nodes in pure Lean 4;
    3. Splices them into `host.body.blocks[blockIdx].nodes[startIdx..endIdx]`;
    4. Re-verifies global deep structural WF (`diagnoseCompositeWF`) of the rewritten host. -/
def applyGraphRewrite (host : CompositeDef) (rw : GraphRewrite)
    (blockIdx startIdx endIdx : Nat)
    (operandVals resultVals : List ValueId) : ApplyRewriteReport :=
  let rwRep := checkGraphRewrite rw
  if !rwRep.valid then
    { applied := false, rewrittenHost := none, rewriteReport := rwRep, wfReport := none,
      error? := some s!"rewrite '{rw.name}' rejected by checkGraphRewrite" }
  else
    match rw.rhs.body.blocks with
    | [rhsBlk] =>
        if blockIdx ≥ host.body.blocks.length then
          { applied := false, rewrittenHost := none, rewriteReport := rwRep, wfReport := none,
            error? := some s!"blockIdx {blockIdx} out of bounds" }
        else
          let rhsOpFlat  := rw.rhs.boundary.operands.foldl (fun acc (_, vs) => acc ++ vs) []
          let rhsResFlat := rw.rhs.boundary.results.foldl (fun acc (_, vs) => acc ++ vs) []
          if rhsOpFlat.length != operandVals.length || rhsResFlat.length != resultVals.length then
            { applied := false, rewrittenHost := none, rewriteReport := rwRep, wfReport := none,
              error? := some "boundary operand/result binding length mismatch" }
          else
            let vmap := rhsOpFlat.zip operandVals ++ rhsResFlat.zip resultVals
            let pfx  := "rw_" ++ rw.name
            let bodyNodes := rhsBlk.nodes.filter (fun nd => !nd.schema.mechanisms.placement.returnLike)
            let spliced := remapNodesHygienic vmap pfx bodyNodes
            let newBlocks := updateBlockAt blockIdx (fun b =>
              { b with nodes := b.nodes.take startIdx ++ spliced ++ b.nodes.drop endIdx }) host.body.blocks
            let newHost : CompositeDef :=
              { host with body := { host.body with blocks := newBlocks } }
            let wfRep := diagnoseCompositeWF newHost
            if wfRep.wellFormed then
              { pathVerdict := Verdict.and (diagnoseCompositeWF host).verdict
                  (Verdict.and rwRep.verdict wfRep.verdict)
                applied := true, rewrittenHost := some newHost, rewriteReport := rwRep,
                wfReport := some wfRep, error? := none }
            else
              { applied := false, rewrittenHost := none, rewriteReport := rwRep,
                wfReport := some wfRep, error? := some "rewritten host failed global deep WF check" }
    | _ =>
        { applied := false, rewrittenHost := none, rewriteReport := rwRep, wfReport := none,
          error? := some "only single-block RHS patterns can be spliced into a block window" }

/-- **Theorem 9c (`applyGraphRewrite` Global Soundness)**:
    Whenever `applyGraphRewrite` succeeds and returns `some newHost`, BOTH:
    1. The rewrite rule `rw` is certified valid (`checkGraphRewrite rw`).valid = true
       (hence preserves/strengthens `Pure`, `IsolatedFromAbove`, and cross-port equalities);
    2. The resulting rewritten host `newHost` satisfies ALL deep recursive structural laws
       (`checkCompositeWF newHost = true`, i.e., L1, Placement, L3, L4, L5). -/
theorem applyGraphRewrite_sound (host : CompositeDef) (rw : GraphRewrite)
    (blockIdx startIdx endIdx : Nat) (operandVals resultVals : List ValueId)
    (newHost : CompositeDef)
    (hok : (applyGraphRewrite host rw blockIdx startIdx endIdx operandVals resultVals).applied = true)
    (hres : (applyGraphRewrite host rw blockIdx startIdx endIdx operandVals resultVals).rewrittenHost = some newHost) :
    (checkGraphRewrite rw).valid = true ∧ checkCompositeWF newHost = true := by
  unfold applyGraphRewrite at hok hres
  cases hrw : (checkGraphRewrite rw).valid with
  | false => simp [hrw] at hok
  | true =>
      simp only [hrw, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok hres
      cases hblks : rw.rhs.body.blocks with
      | nil => simp [hblks] at hok
      | cons rhsBlk rest =>
          cases rest with
          | cons _ _ => simp [hblks] at hok
          | nil =>
              simp only [hblks] at hok hres
              split at hok
              · simp at hok
              · split at hok
                · simp at hok
                · split at hok
                  · rename_i hlt hlen hwf
                    simp only [hlt, ↓reduceIte, hlen, hwf] at hres
                    cases hres
                    exact ⟨rfl, (diagnoseCompositeWF_sound _ hwf).1⟩
                  · simp at hok

-- ============================================================================
-- 6. Automatic Subgraph Pattern Matcher & Certified Greedy Rewrite Driver
-- ============================================================================

mutual
/-- Collect all SSA `ValueId`s referenced as operands or successor args in a region. -/
def collectUsedValsRegion (r : IRRegion) : List ValueId :=
  collectUsedValsBlocks r.blocks
termination_by sizeOf r

def collectUsedValsBlocks : List IRBlock → List ValueId
  | [] => []
  | ⟨_, _, nodes⟩ :: bs => collectUsedValsNodes nodes ++ collectUsedValsBlocks bs
termination_by bs => sizeOf bs

def collectUsedValsNodes : List IRNode → List ValueId
  | [] => []
  | n :: ns =>
      have := n.sizeOf_regions_lt
      let opVs := n.operandVals.foldl (fun acc g => acc ++ g) []
      let succVs := n.successors.foldl (fun acc (_, vs) => acc ++ vs) []
      opVs ++ succVs ++ collectUsedValsRegions n.regions ++ collectUsedValsNodes ns
termination_by ns => sizeOf ns

def collectUsedValsRegions : List IRRegion → List ValueId
  | [] => []
  | r :: rs => collectUsedValsRegion r ++ collectUsedValsRegions rs
termination_by rs => sizeOf rs
end

mutual
/-- Collect all SSA `ValueId`s defined anywhere in a region (block args + node results, recursively). -/
def collectAllDefsRegion (r : IRRegion) : List ValueId :=
  collectAllDefsBlocks r.blocks
termination_by sizeOf r

def collectAllDefsBlocks : List IRBlock → List ValueId
  | [] => []
  | ⟨_, args, nodes⟩ :: bs => args ++ collectAllDefsNodes nodes ++ collectAllDefsBlocks bs
termination_by bs => sizeOf bs

def collectAllDefsNodes : List IRNode → List ValueId
  | [] => []
  | n :: ns =>
      have := n.sizeOf_regions_lt
      nodeAllResults n ++ collectAllDefsRegions n.regions ++ collectAllDefsNodes ns
termination_by ns => sizeOf ns

def collectAllDefsRegions : List IRRegion → List ValueId
  | [] => []
  | r :: rs => collectAllDefsRegion r ++ collectAllDefsRegions rs
termination_by rs => sizeOf rs
end

/-- Effective recursive purity of an `IRNode` (including `RecursiveMemoryEffects` and
    `RecursivelySpeculatable` ops such as `scf.if` / `scf.for`). -/
def isNodeEffectivelyPure (n : IRNode) : Bool :=
  (effectiveEffectsNode n).isEmpty && effectiveSpecNode n == .always

theorem isNodeEffectivelyPure_iff (n : IRNode) :
    isNodeEffectivelyPure n = true ↔
      effectiveEffectsNode n = .known [] ∧ effectiveSpecNode n = .always := by
  unfold isNodeEffectivelyPure
  simp only [Bool.and_eq_true, _root_.beq_iff_eq]
  cases he : effectiveEffectsNode n with
  | unknown => simp [EffectSet.isEmpty]
  | known es =>
      cases es with
      | nil => simp [EffectSet.isEmpty]
      | cons _ _ => simp [EffectSet.isEmpty]

/-- Monotone extension relation on SSA pattern-binding environments. -/
def envExtends (env env' : List (ValueId × ValueId)) : Prop :=
  ∀ k v, env.find? (fun kv => kv.1 == k) = some (k, v) →
         env'.find? (fun kv => kv.1 == k) = some (k, v)

theorem envExtends_refl (env : List (ValueId × ValueId)) : envExtends env env :=
  fun _ _ h => h

theorem envExtends_trans {e₁ e₂ e₃ : List (ValueId × ValueId)}
    (h₁ : envExtends e₁ e₂) (h₂ : envExtends e₂ e₃) : envExtends e₁ e₃ :=
  fun k v h => h₂ k v (h₁ k v h)

/-- Bind a single pattern SSA value to a host SSA value, enforcing DAG sharing consistency. -/
def bindValPair (env : List (ValueId × ValueId)) (pv hv : ValueId) :
    Option (List (ValueId × ValueId)) :=
  match env.find? (fun kv => kv.1 == pv) with
  | some (_, existing) => if existing == hv then some env else none
  | none               => some ((pv, hv) :: env)

theorem bindValPair_extends (env env' : List (ValueId × ValueId)) (pv hv : ValueId)
    (h : bindValPair env pv hv = some env') : envExtends env env' := by
  unfold bindValPair at h
  cases hf : env.find? (fun kv => kv.1 == pv) with
  | some p =>
      rcases p with ⟨fst, existing⟩
      simp only [hf] at h
      split at h
      · injection h with heq; subst heq; exact envExtends_refl _
      · cases h
  | none =>
      simp only [hf] at h
      injection h with heq; subst heq
      intro k v hk
      simp only [List.find?]
      by_cases hpk : (pv == k) = true
      · have hpk' : pv = k := _root_.beq_iff_eq.mp hpk
        subst hpk'
        rw [hf] at hk; cases hk
      · simp [hpk, hk]

def bindValList (env : List (ValueId × ValueId)) :
    List ValueId → List ValueId → Option (List (ValueId × ValueId))
  | [], [] => some env
  | p :: ps, h :: hs =>
      match bindValPair env p h with
      | none => none
      | some env' => bindValList env' ps hs
  | _, _ => none

theorem bindValList_extends (env env' : List (ValueId × ValueId)) :
    ∀ (ps hs : List ValueId), bindValList env ps hs = some env' → envExtends env env'
  | [], [], h => by simp [bindValList] at h; subst h; exact envExtends_refl _
  | p :: ps, h :: hs, hres => by
      simp only [bindValList] at hres
      cases hp : bindValPair env p h with
      | none => rw [hp] at hres; cases hres
      | some env₁ =>
          rw [hp] at hres
          exact envExtends_trans (bindValPair_extends _ _ _ _ hp) (bindValList_extends _ _ ps hs hres)
  | [], _ :: _, h | _ :: _, [], h => by simp [bindValList] at h

def bindValGroups (env : List (ValueId × ValueId)) :
    List (List ValueId) → List (List ValueId) → Option (List (ValueId × ValueId))
  | [], [] => some env
  | pg :: pgs, hg :: hgs =>
      match bindValList env pg hg with
      | none => none
      | some env' => bindValGroups env' pgs hgs
  | _, _ => none

theorem bindValGroups_extends (env env' : List (ValueId × ValueId)) :
    ∀ (pgs hgs : List (List ValueId)), bindValGroups env pgs hgs = some env' → envExtends env env'
  | [], [], h => by simp [bindValGroups] at h; subst h; exact envExtends_refl _
  | pg :: pgs, hg :: hgs, hres => by
      simp only [bindValGroups] at hres
      cases hp : bindValList env pg hg with
      | none => rw [hp] at hres; cases hres
      | some env₁ =>
          rw [hp] at hres
          exact envExtends_trans (bindValList_extends _ _ pg hg hp) (bindValGroups_extends _ _ pgs hgs hres)
  | [], _ :: _, h | _ :: _, [], h => by simp [bindValGroups] at h

def bindSuccessors (env : List (ValueId × ValueId)) :
    List (BlockId × List ValueId) → List (BlockId × List ValueId) → Option (List (ValueId × ValueId))
  | [], [] => some env
  | (_, pa) :: ps, (_, ha) :: hs =>
      match bindValList env pa ha with
      | none => none
      | some env' => bindSuccessors env' ps hs
  | _, _ => none

theorem bindSuccessors_extends (env env' : List (ValueId × ValueId)) :
    ∀ (ps hs : List (BlockId × List ValueId)),
      bindSuccessors env ps hs = some env' → envExtends env env'
  | [], [], h => by simp [bindSuccessors] at h; subst h; exact envExtends_refl _
  | (_, pa) :: ps, (_, ha) :: hs, hres => by
      simp only [bindSuccessors] at hres
      cases hp : bindValList env pa ha with
      | none => rw [hp] at hres; cases hres
      | some env₁ =>
          rw [hp] at hres
          exact envExtends_trans (bindValList_extends _ _ pa ha hp) (bindSuccessors_extends _ _ ps hs hres)
  | [], _ :: _, h | _ :: _, [], h => by simp [bindSuccessors] at h

private def matchPropTerms (pProps hProps : List (String × Option Term)) : Bool :=
  pProps.all fun (k, v?) =>
    match v? with
    | none => true
    | some pv =>
        match hProps.find? (fun kv => kv.1 == k) with
        | some (_, some hv) => pv == hv
        | _ => false

mutual
/-- Recursively match a single pattern node (including arbitrary nested regions,
    block arguments, successors, and region-body nodes!) against a host node,
    extending the SSA binding environment `env`. -/
def matchSingleNode (env : List (ValueId × ValueId)) (pn hn : IRNode) :
    Option (List (ValueId × ValueId)) :=
  if pn.schema.fullName != hn.schema.fullName then none
  else if !matchPropTerms pn.propTerms hn.propTerms then none
  else if pn.regions.length != hn.regions.length then none
  else if pn.successors.length != hn.successors.length then none
  else
    have := pn.sizeOf_regions_lt
    match bindValGroups env pn.operandVals hn.operandVals with
    | none => none
    | some env₁ =>
        match bindValGroups env₁ pn.resultVals hn.resultVals with
        | none => none
        | some env₂ =>
            match bindSuccessors env₂ pn.successors hn.successors with
            | none => none
            | some env₃ => matchRegions env₃ pn.regions hn.regions
termination_by sizeOf pn

def matchRegions (env : List (ValueId × ValueId)) :
    List IRRegion → List IRRegion → Option (List (ValueId × ValueId))
  | [], [] => some env
  | pr :: prs, hr :: hrs =>
      match matchRegion env pr hr with
      | none => none
      | some env' => matchRegions env' prs hrs
  | _, _ => none
termination_by prs _ => sizeOf prs

def matchRegion (env : List (ValueId × ValueId)) (pr hr : IRRegion) :
    Option (List (ValueId × ValueId)) :=
  if pr.kind != hr.kind then none
  else
    have := pr.sizeOf_blocks_lt
    matchBlocks env pr.blocks hr.blocks
termination_by sizeOf pr

def matchBlocks (env : List (ValueId × ValueId)) :
    List IRBlock → List IRBlock → Option (List (ValueId × ValueId))
  | [], [] => some env
  | pb :: pbs, hb :: hbs =>
      match matchBlock env pb hb with
      | none => none
      | some env' => matchBlocks env' pbs hbs
  | _, _ => none
termination_by pbs _ => sizeOf pbs

def matchBlock (env : List (ValueId × ValueId)) (pb hb : IRBlock) :
    Option (List (ValueId × ValueId)) :=
  have := pb.sizeOf_nodes_lt
  match bindValList env pb.args hb.args with
  | none => none
  | some env₁ => matchBlockNodes env₁ pb.nodes hb.nodes
termination_by sizeOf pb

def matchBlockNodes (env : List (ValueId × ValueId)) :
    List IRNode → List IRNode → Option (List (ValueId × ValueId))
  | [], [] => some env
  | pn :: pns, hn :: hns =>
      match matchSingleNode env pn hn with
      | none => none
      | some env' => matchBlockNodes env' pns hns
  | _, _ => none
termination_by pns _ => sizeOf pns
end

mutual
theorem matchSingleNode_extends (env env' : List (ValueId × ValueId)) (pn hn : IRNode)
    (h : matchSingleNode env pn hn = some env') :
    pn.schema.fullName = hn.schema.fullName ∧
    pn.regions.length = hn.regions.length ∧
    envExtends env env' := by
  unfold matchSingleNode at h
  have := pn.sizeOf_regions_lt
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · rename_i hfn _ hreg _
          simp only [bne_iff_ne, Classical.not_not] at hfn hreg
          cases h1 : bindValGroups env pn.operandVals hn.operandVals with
          | none => simp [h1] at h
          | some e1 =>
              simp only [h1] at h
              cases h2 : bindValGroups e1 pn.resultVals hn.resultVals with
              | none => simp [h2] at h
              | some e2 =>
                  simp only [h2] at h
                  cases h3 : bindSuccessors e2 pn.successors hn.successors with
                  | none => simp [h3] at h
                  | some e3 =>
                      simp only [h3] at h
                      refine ⟨hfn, hreg, ?_⟩
                      exact envExtends_trans (bindValGroups_extends _ _ _ _ h1)
                        (envExtends_trans (bindValGroups_extends _ _ _ _ h2)
                          (envExtends_trans (bindSuccessors_extends _ _ _ _ h3)
                            (matchRegions_extends e3 env' pn.regions hn.regions h)))
termination_by sizeOf pn

theorem matchRegions_extends (env env' : List (ValueId × ValueId)) :
    ∀ (prs hrs : List IRRegion), matchRegions env prs hrs = some env' → envExtends env env'
  | [], [], h => by simp [matchRegions] at h; subst h; exact envExtends_refl _
  | pr :: prs, hr :: hrs, h => by
      simp only [matchRegions] at h
      cases h1 : matchRegion env pr hr with
      | none => rw [h1] at h; cases h
      | some e1 =>
          rw [h1] at h
          exact envExtends_trans (matchRegion_extends env e1 pr hr h1)
            (matchRegions_extends e1 env' prs hrs h)
  | [], _ :: _, h | _ :: _, [], h => by simp [matchRegions] at h
termination_by prs _ => sizeOf prs

theorem matchRegion_extends (env env' : List (ValueId × ValueId)) (pr hr : IRRegion)
    (h : matchRegion env pr hr = some env') : envExtends env env' := by
  unfold matchRegion at h
  have := pr.sizeOf_blocks_lt
  split at h
  · cases h
  · exact matchBlocks_extends env env' pr.blocks hr.blocks h
termination_by sizeOf pr

theorem matchBlocks_extends (env env' : List (ValueId × ValueId)) :
    ∀ (pbs hbs : List IRBlock), matchBlocks env pbs hbs = some env' → envExtends env env'
  | [], [], h => by simp [matchBlocks] at h; subst h; exact envExtends_refl _
  | pb :: pbs, hb :: hbs, h => by
      simp only [matchBlocks] at h
      cases h1 : matchBlock env pb hb with
      | none => rw [h1] at h; cases h
      | some e1 =>
          rw [h1] at h
          exact envExtends_trans (matchBlock_extends env e1 pb hb h1)
            (matchBlocks_extends e1 env' pbs hbs h)
  | [], _ :: _, h | _ :: _, [], h => by simp [matchBlocks] at h
termination_by pbs _ => sizeOf pbs

theorem matchBlock_extends (env env' : List (ValueId × ValueId)) (pb hb : IRBlock)
    (h : matchBlock env pb hb = some env') : envExtends env env' := by
  unfold matchBlock at h
  have := pb.sizeOf_nodes_lt
  cases h1 : bindValList env pb.args hb.args with
  | none => rw [h1] at h; cases h
  | some e1 =>
      rw [h1] at h
      exact envExtends_trans (bindValList_extends _ _ _ _ h1)
        (matchBlockNodes_extends e1 env' pb.nodes hb.nodes h)
termination_by sizeOf pb

theorem matchBlockNodes_extends (env env' : List (ValueId × ValueId)) :
    ∀ (pns hns : List IRNode), matchBlockNodes env pns hns = some env' → envExtends env env'
  | [], [], h => by simp [matchBlockNodes] at h; subst h; exact envExtends_refl _
  | pn :: pns, hn :: hns, h => by
      simp only [matchBlockNodes] at h
      cases h1 : matchSingleNode env pn hn with
      | none => rw [h1] at h; cases h
      | some e1 =>
          rw [h1] at h
          exact envExtends_trans (matchSingleNode_extends env e1 pn hn h1).2.2
            (matchBlockNodes_extends e1 env' pns hns h)
  | [], _ :: _, h | _ :: _, [], h => by simp [matchBlockNodes] at h
termination_by pns _ => sizeOf pns
end

/-- Match pattern body nodes as a (possibly non-contiguous) DAG subsequence starting
    at exact `startIdx`, only skipping intervening effectively-`Pure` ops to preserve
    effect ordering across both flat and nested-region operations. -/
def matchNodeSubseq (env : List (ValueId × ValueId)) :
    List IRNode → List (IRNode × Nat) → Bool → Option (List (ValueId × ValueId) × List Nat)
  | [], _, _ => some (env, [])
  | _ :: _, [], _ => none
  | pn :: pns, (hn, hidx) :: rest, mustStartHere =>
      match matchSingleNode env pn hn with
      | some env' =>
          match matchNodeSubseq env' pns rest false with
          | some (finalEnv, idxs) => some (finalEnv, hidx :: idxs)
          | none =>
              if mustStartHere || !isNodeEffectivelyPure hn then none
              else matchNodeSubseq env (pn :: pns) rest false
      | none =>
          if mustStartHere || !isNodeEffectivelyPure hn then none
          else matchNodeSubseq env (pn :: pns) rest false

/-- **Theorem 12 (Non-Contiguous DAG Effect-Ordering Safety)**:
    Whenever `matchNodeSubseq` succeeds on a host node sequence with unique indices,
    EVERY intervening node skipped before a later matched node is guaranteed
    effectively `Pure` (`NoMemoryEffect ∧ AlwaysSpeculatable`, recursively across regions). -/
theorem matchNodeSubseq_only_skips_pure
    (indexed : List (IRNode × Nat))
    (hnodup : (indexed.map Prod.snd).Nodup) :
    ∀ (env : List (ValueId × ValueId)) (pns : List IRNode) (mustStart : Bool)
      (env' : List (ValueId × ValueId)) (idxs : List Nat),
      matchNodeSubseq env pns indexed mustStart = some (env', idxs) →
      ∀ (pre suf : List (IRNode × Nat)) (hn : IRNode) (hidx : Nat),
        indexed = pre ++ (hn, hidx) :: suf →
        hidx ∉ idxs →
        (∃ x ∈ suf, x.2 ∈ idxs) →
        isNodeEffectivelyPure hn = true := by
  induction indexed with
  | nil =>
      intro _ _ _ _ _ _ pre _ _ _ heq
      cases pre <;> simp at heq
  | cons hd tl ih =>
      rcases hd with ⟨h0, i0⟩
      simp only [List.map_cons, List.nodup_cons] at hnodup
      rcases hnodup with ⟨hi0_not_mem, htl_nodup⟩
      intro env pns mustStart env' idxs hm pre suf hn hidx heq hnot hex
      cases pns with
      | nil =>
          simp only [matchNodeSubseq, Option.some.injEq, Prod.mk.injEq] at hm
          rcases hm with ⟨_, rfl⟩
          rcases hex with ⟨x, _, hxin⟩
          cases hxin
      | cons pn pns' =>
          simp only [matchNodeSubseq] at hm
          cases h1 : matchSingleNode env pn h0 with
          | none =>
              simp only [h1] at hm
              split at hm
              · cases hm
              · rename_i hok
                simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hok
                cases pre with
                | nil =>
                    simp only [List.nil_append, List.cons.injEq, Prod.mk.injEq] at heq
                    rcases heq with ⟨⟨rfl, rfl⟩, _⟩
                    exact hok.2
                | cons p0 pre' =>
                    simp only [List.cons_append, List.cons.injEq] at heq
                    exact ih htl_nodup env (pn :: pns') false env' idxs hm pre' suf hn hidx heq.2 hnot hex
          | some e1 =>
              simp only [h1] at hm
              cases h2 : matchNodeSubseq e1 pns' tl false with
              | some pair =>
                  rcases pair with ⟨fenv, ridxs⟩
                  simp only [h2, Option.some.injEq, Prod.mk.injEq] at hm
                  rcases hm with ⟨rfl, rfl⟩
                  cases pre with
                  | nil =>
                      simp only [List.nil_append, List.cons.injEq, Prod.mk.injEq] at heq
                      rcases heq with ⟨⟨rfl, rfl⟩, _⟩
                      exact absurd (List.mem_cons_self ..) hnot
                  | cons p0 pre' =>
                      simp only [List.cons_append, List.cons.injEq] at heq
                      have hnot' : hidx ∉ ridxs := fun hmem => hnot (List.mem_cons_of_mem i0 hmem)
                      rcases hex with ⟨x, hxsuf, hxin⟩
                      have hxsuf_tl : x ∈ tl := by
                        rw [heq.2]; exact List.mem_append_right pre' (List.mem_cons_of_mem _ hxsuf)
                      have hne : x.2 ≠ i0 := by
                        intro heqi
                        exact hi0_not_mem (heqi ▸ List.mem_map_of_mem (f := Prod.snd) hxsuf_tl)
                      have hxin' : x.2 ∈ ridxs := by
                        cases List.mem_cons.mp hxin with
                        | inl h => exact absurd h hne
                        | inr h => exact h
                      exact ih htl_nodup e1 pns' false fenv ridxs h2 pre' suf hn hidx heq.2 hnot' ⟨x, hxsuf, hxin'⟩
              | none =>
                  simp only [h2] at hm
                  split at hm
                  · cases hm
                  · rename_i hok
                    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hok
                    cases pre with
                    | nil =>
                        simp only [List.nil_append, List.cons.injEq, Prod.mk.injEq] at heq
                        rcases heq with ⟨⟨rfl, rfl⟩, _⟩
                        exact hok.2
                    | cons p0 pre' =>
                        simp only [List.cons_append, List.cons.injEq] at heq
                        exact ih htl_nodup env (pn :: pns') false env' idxs hm pre' suf hn hidx heq.2 hnot hex

/-- Remove all nodes at `matchedIdxs` and splice `replacement` at `matchedIdxs.getLast!`. -/
def replaceMatchedIndices (blkNodes : List IRNode) (matchedIdxs : List Nat)
    (replacement : List IRNode) : List IRNode :=
  match matchedIdxs.getLast? with
  | none => blkNodes
  | some lastIdx =>
      (blkNodes.zipIdx).foldl (fun acc (n, i) =>
        if i == lastIdx then acc ++ replacement
        else if matchedIdxs.contains i then acc
        else acc ++ [n]) []

/-- Match single-block `lhs` pattern as a (contiguous or non-contiguous) DAG subgraph
    starting at `startIdx` of `blkNodes`, verifying that:
    1. Only `Pure` intervening ops are skipped (effect-order safety);
    2. Internal pattern results do not escape the matched subgraph;
    3. No intervening node before the insertion point `lastIdx` uses any boundary result `hRes`. -/
def matchPatternAt (lhs : CompositeDef) (blkNodes : List IRNode) (startIdx : Nat)
    (outerUsedVals : List ValueId) (propTransforms : List PropTransform := []) :
    Option (List ValueId × List ValueId × List Nat) :=
  match lhs.body.blocks with
  | [lhsBlk] =>
      let rawPNodes := lhsBlk.nodes.filter (fun n => !n.schema.mechanisms.placement.returnLike)
      let pNodes := wildcardTransformedProps rawPNodes propTransforms
      if pNodes.isEmpty || startIdx ≥ blkNodes.length then none
      else
        let indexedTail := (blkNodes.zipIdx).drop startIdx
        match matchNodeSubseq [] pNodes indexedTail true with
        | none => none
        | some (env, matchedIdxs) =>
            let lhsOpFlat  := lhs.boundary.operands.foldl (fun acc (_, vs) => acc ++ vs) []
            let lhsResFlat := lhs.boundary.results.foldl (fun acc (_, vs) => acc ++ vs) []
            let lookup (pv : ValueId) : Option ValueId :=
              (env.find? (fun kv => kv.1 == pv)).map Prod.snd
            match lhsOpFlat.mapM lookup, lhsResFlat.mapM lookup, matchedIdxs.getLast? with
            | some hOps, some hRes, some lastIdx =>
                let indexed := blkNodes.zipIdx
                let matchedNodes := (indexed.filter (fun (_, i) => matchedIdxs.contains i)).map Prod.fst
                let outsideNodes := (indexed.filter (fun (_, i) => !matchedIdxs.contains i)).map Prod.fst
                let beforeInsert := (indexed.filter (fun (_, i) => i < lastIdx && !matchedIdxs.contains i)).map Prod.fst
                let matchedDefs  := collectAllDefsNodes matchedNodes
                let internalDefs := matchedDefs.filter (fun v => !hRes.contains v)
                let outsideUses  := collectUsedValsNodes outsideNodes ++ outerUsedVals
                let beforeUses   := collectUsedValsNodes beforeInsert
                if internalDefs.any (fun v => outsideUses.contains v) then none
                else if hRes.any (fun v => beforeUses.contains v) then none
                else some (hOps, hRes, matchedIdxs)
            | _, _, _ => none
  | _ => none

/-- Try to splice `rhs` body nodes for a matched DAG subgraph (`matchedIdxs`) inside `blkNodes`,
    applying any declarative `propTransforms` from the matched host nodes onto the spliced RHS. -/
private def spliceMatchedRHS (rhs : CompositeDef) (pfx : String)
    (blkNodes : List IRNode) (matchedIdxs : List Nat)
    (hOps hRes : List ValueId) (propTransforms : List PropTransform := []) : Option (List IRNode) :=
  match rhs.body.blocks with
  | [rhsBlk] =>
      let rhsOpFlat  := rhs.boundary.operands.foldl (fun acc (_, vs) => acc ++ vs) []
      let rhsResFlat := rhs.boundary.results.foldl (fun acc (_, vs) => acc ++ vs) []
      if rhsOpFlat.length != hOps.length || rhsResFlat.length != hRes.length then none
      else
        let vmap := rhsOpFlat.zip hOps ++ rhsResFlat.zip hRes
        let bodyNodes := rhsBlk.nodes.filter (fun nd => !nd.schema.mechanisms.placement.returnLike)
        let spliced := remapNodesHygienic vmap pfx bodyNodes
        let matchedNodes := matchedIdxs.filterMap (fun i => blkNodes[i]?)
        match applyPropTransforms matchedNodes propTransforms spliced with
        | some finalSpliced => some (replaceMatchedIndices blkNodes matchedIdxs finalSpliced)
        | none => none
  | _ => none

private def checkedRewrites (rules : List GraphRewrite) : List (GraphRewrite × Verdict) :=
  rules.filterMap fun rw =>
    let report := checkGraphRewrite rw
    if report.valid then some (rw, report.verdict) else none

/-- Enumerate all candidate single-step rule matches in a block (preserving rule-then-position order). -/
private def findRuleMatchesInBlock (rules : List (GraphRewrite × Verdict)) (stepTag : String)
    (blkNodes : List IRNode) (outerUsedVals : List ValueId) :
    List (CheckedStep × List IRNode) :=
  rules.foldl (fun acc (rw, verdict) =>
    let rec collectPos (idx : Nat) : Nat → List (CheckedStep × List IRNode) → List (CheckedStep × List IRNode)
      | 0, out => out
      | fuel + 1, out =>
          let out' :=
            match matchPatternAt rw.lhs blkNodes idx outerUsedVals rw.propTransforms with
            | some (hOps, hRes, matchedIdxs) =>
                match spliceMatchedRHS rw.rhs (stepTag ++ "_" ++ rw.name) blkNodes matchedIdxs hOps hRes rw.propTransforms with
                | some newNodes => out ++ [(⟨rw.name, verdict⟩, newNodes)]
                | none => out
            | none => out
          collectPos (idx + 1) fuel out'
    acc ++ collectPos 0 blkNodes.length []) []

/-- Six-state honest engine classification:
    - `converged`: certified fixed point / full target legality with zero cast residue;
    - `blocked`: initial WF failed, or remaining candidates all failed WF / legality;
    - `castResidue`: conversion finished with remaining `builtin.unrealized_conversion_cast`;
    - `partialProgress`: step budget exhausted after applying at least one certified step;
    - `fuelExhausted`: step budget exhausted before any step while candidates remained;
    - `skipped`: no applicable rules / DCE enabled (vacuous run is not convergence). -/
inductive EngineStatus where
  | converged
  | blocked
  | castResidue
  | partialProgress
  | fuelExhausted
  | skipped
  deriving DecidableEq, Repr

def EngineStatus.toString : EngineStatus → String
  | .converged       => "converged"
  | .blocked         => "blocked"
  | .castResidue     => "castResidue"
  | .partialProgress => "partialProgress"
  | .fuelExhausted   => "fuelExhausted"
  | .skipped         => "skipped"

/-- Official MLIR Token discipline: token values carry synchronization identity as semantics,
    so token-producing operations MUST NOT be constant-folded or eliminated by pure DCE. -/
def isTokenTypeTerm : Term → Bool
  | .ctor _ name _ => name == "token" || name.endsWith ".token"
  | _              => false

/-- Conservative check whether a `TermConstraint` may denote an MLIR token type. -/
def isTokenTermConstraint : TermConstraint → Bool
  | .eqConst t      => isTokenTypeTerm t
  | .base _ name    => name == "token" || name.endsWith ".token"
  | .allOf cs       => cs.any isTokenTermConstraint
  | .anyOf cs       => cs.any isTokenTermConstraint
  | _               => false

/-- Whether any result slot of `n` is constrained to a token type. -/
def nodeProducesToken (n : IRNode) : Bool :=
  n.schema.results.any fun slot =>
    match slot.elemVar? with
    | none => false
    | some ev =>
        n.schema.formula.core.any fun c =>
          match c with
          | .termSat v tc => v == ev && isTokenTermConstraint tc
          | _             => false

/-- Predicate deciding whether node `n` is eligible for pure DCE in a block:
    must be recursively pure, non-terminator, NOT a token producer, and have all results unused. -/
def isDeadPureEligible (n : IRNode) (otherUses : List ValueId) : Bool :=
  isNodeEffectivelyPure n &&
  !n.schema.mechanisms.placement.isTerminator &&
  !nodeProducesToken n &&
  (nodeAllResults n).all (fun v => !otherUses.contains v)

theorem isDeadPureEligible_false_of_token (n : IRNode) (otherUses : List ValueId)
    (htok : nodeProducesToken n = true) :
    isDeadPureEligible n otherUses = false := by
  simp [isDeadPureEligible, htok]

/-- Enumerate all dead `Pure` non-terminator eliminations in a block. -/
private def collectDeadPureElimsInBlock (blkNodes : List IRNode) (outerUsedVals : List ValueId) :
    List (CheckedStep × List IRNode) :=
  let rec go (prefixNodes : List IRNode) : List IRNode → List (CheckedStep × List IRNode)
    | [] => []
    | n :: rest =>
        let otherUses := collectUsedValsNodes prefixNodes ++ collectUsedValsNodes rest ++ outerUsedVals
        let here := if isDeadPureEligible n otherUses then [(⟨"dce", .accept⟩, prefixNodes ++ rest)] else []
        here ++ go (prefixNodes ++ [n]) rest
  go [] blkNodes

mutual
/-- Recursively enumerate all candidate single-step rewrites (and optional dead-pure-op
    eliminations) across a region and all nested regions, so `greedyRewriteLoop` can
    backtrack past any candidate that fails global `diagnoseCompositeWF` instead of
    halting prematurely. -/
private def collectRewritesInRegion (rules : List (GraphRewrite × Verdict)) (enableDCE : Bool)
    (stepTag : String) (outerUsed : List ValueId) (r : IRRegion) :
    List (CheckedStep × IRRegion) :=
  (collectRewritesInBlocks rules enableDCE stepTag outerUsed r.blocks []).map
    fun (rname, newBlocks) => (rname, { r with blocks := newBlocks })
termination_by sizeOf r

private def collectRewritesInBlocks (rules : List (GraphRewrite × Verdict)) (enableDCE : Bool)
    (stepTag : String) (outerUsed : List ValueId) :
    List IRBlock → List IRBlock → List (CheckedStep × List IRBlock)
  | [], _ => []
  | b :: bs, prev =>
      have := b.sizeOf_nodes_lt
      let otherBlkUses := collectUsedValsBlocks prev ++ collectUsedValsBlocks bs ++ outerUsed
      let ruleHits :=
        (findRuleMatchesInBlock rules stepTag b.nodes otherBlkUses).map
          fun (rname, newNodes) => (rname, prev ++ ({ b with nodes := newNodes } :: bs))
      let nestedHits :=
        (collectRewritesInNodes rules enableDCE stepTag otherBlkUses b.nodes []).map
          fun (rname, newNodes) => (rname, prev ++ ({ b with nodes := newNodes } :: bs))
      let dceHits :=
        if enableDCE then
          (collectDeadPureElimsInBlock b.nodes otherBlkUses).map
            fun (rname, newNodes) => (rname, prev ++ ({ b with nodes := newNodes } :: bs))
        else []
      ruleHits ++ nestedHits ++ dceHits ++
        collectRewritesInBlocks rules enableDCE stepTag outerUsed bs (prev ++ [b])
termination_by bs => sizeOf bs

private def collectRewritesInNodes (rules : List (GraphRewrite × Verdict)) (enableDCE : Bool)
    (stepTag : String) (outerUsed : List ValueId) :
    List IRNode → List IRNode → List (CheckedStep × List IRNode)
  | [], _ => []
  | n :: ns, prev =>
      have := n.sizeOf_regions_lt
      let sibUses := collectUsedValsNodes prev ++ collectUsedValsNodes ns ++ outerUsed
      let nestedHits :=
        (collectRewritesInRegions rules enableDCE stepTag sibUses n.regions []).map
          fun (rname, newRegs) => (rname, prev ++ ({ n with regions := newRegs } :: ns))
      nestedHits ++ collectRewritesInNodes rules enableDCE stepTag outerUsed ns (prev ++ [n])
termination_by ns => sizeOf ns

private def collectRewritesInRegions (rules : List (GraphRewrite × Verdict)) (enableDCE : Bool)
    (stepTag : String) (outerUsed : List ValueId) :
    List IRRegion → List IRRegion → List (CheckedStep × List IRRegion)
  | [], _ => []
  | r :: rs, prev =>
      let hereHits :=
        (collectRewritesInRegion rules enableDCE stepTag outerUsed r).map
          fun (rname, newR) => (rname, prev ++ (newR :: rs))
      hereHits ++ collectRewritesInRegions rules enableDCE stepTag outerUsed rs (prev ++ [r])
termination_by rs => sizeOf rs
end

/-- Pick the first candidate rewrite in `cands` whose resulting `CompositeDef` passes
    global `diagnoseCompositeWF`, backtracking past any WF-failing candidate. -/
private def pickFirstWFCandidate (cur : CompositeDef) :
    List (CheckedStep × IRRegion) → Option (CheckedStep × CompositeDef × WFReport)
  | [] => none
  | (rname, newBody) :: rest =>
      let cand : CompositeDef := { cur with body := newBody }
      let candWF := diagnoseCompositeWF cand
      if candWF.wellFormed then some (rname, cand, candWF)
      else pickFirstWFCandidate cur rest

private theorem pickFirstWFCandidate_wf (cur : CompositeDef) :
    ∀ (cands : List (CheckedStep × IRRegion)) (rname : CheckedStep) (cand : CompositeDef) (candWF : WFReport),
      pickFirstWFCandidate cur cands = some (rname, cand, candWF) →
      candWF = diagnoseCompositeWF cand ∧ candWF.wellFormed = true
  | [], _, _, _, h => by simp [pickFirstWFCandidate] at h
  | (rn, nb) :: rest, rname, cand, candWF, h => by
      simp only [pickFirstWFCandidate] at h
      split at h
      · rename_i hwf
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨_, rfl, rfl⟩
        exact ⟨rfl, hwf⟩
      · exact pickFirstWFCandidate_wf cur rest rname cand candWF h

/-- Structured report returned by the Lean 4 Greedy Pattern Rewrite Driver. -/
structure GreedyRewriteReport where
  pathVerdict   : Verdict
  status        : EngineStatus := .blocked
  converged     : Bool
  stepsApplied  : Nat
  appliedRules  : List String
  rejectedRules : List String
  host          : CompositeDef
  wfReport      : WFReport
  deriving Repr

private def greedyRewriteLoop (certified : List (GraphRewrite × Verdict)) (enableDCE : Bool)
    (boundaryRes : List ValueId) (rejected : List String) :
    Nat → Nat → CompositeDef → WFReport → ExecutionTrace → GreedyRewriteReport
  | 0, step, cur, curWF, applied =>
      { status := if step > 0 then .partialProgress else .fuelExhausted
        converged := false, stepsApplied := step, appliedRules := applied.names, pathVerdict := applied.verdict,
        rejectedRules := rejected, host := cur, wfReport := curWF }
  | fuel' + 1, step, cur, curWF, applied =>
      let cands := collectRewritesInRegion certified enableDCE s!"g{step}" boundaryRes cur.body
      match cands with
      | [] =>
          -- True fixed point: zero matching rule or DCE candidates remain.
          { status := .converged
            converged := true, stepsApplied := step, appliedRules := applied.names, pathVerdict := applied.verdict,
            rejectedRules := rejected, host := cur, wfReport := curWF }
      | _ :: _ =>
          match pickFirstWFCandidate cur cands with
          | some (rname, cand, candWF) =>
              greedyRewriteLoop certified enableDCE boundaryRes rejected fuel' (step + 1) cand candWF (applied.record rname candWF)
          | none =>
              -- All remaining candidates failed global WF: do NOT falsely report converged!
              { status := .blocked
                converged := false, stepsApplied := step, appliedRules := applied.names, pathVerdict := applied.verdict,
                rejectedRules := rejected, host := cur, wfReport := curWF }

/-- **Pure Lean 4 Certified Greedy Fixed-Point Rewrite Driver (`runGreedyRewrites`)**:
    1. Checks each rule, excluding rejects and retaining uncertainty on applied steps;
    2. Iteratively matches & rewrites subgraphs across arbitrary nested regions (plus optional
       certified `Pure` non-token DCE) up to `maxSteps` until fixed-point convergence;
    3. Backtracks past any candidate that fails global `diagnoseCompositeWF`, and reports
       `status = .converged` (`converged = true`) ONLY when zero matching candidates remain. -/
def runGreedyRewrites (host : CompositeDef) (rules : List GraphRewrite)
    (enableDCE : Bool := true) (maxSteps : Nat := 16) : GreedyRewriteReport :=
  let certified := checkedRewrites rules
  let rejected  := (rules.filter (fun rw => !(checkGraphRewrite rw).valid)).map (·.name)
  let initWF := diagnoseCompositeWF host
  if !initWF.wellFormed then
    { status := .blocked, converged := false, stepsApplied := 0, appliedRules := [],
      rejectedRules := rejected, host := host, wfReport := initWF, pathVerdict := initWF.verdict }
  else if certified.isEmpty && !enableDCE then
    { status := .skipped, converged := false, stepsApplied := 0, appliedRules := [],
      rejectedRules := rejected, host := host, wfReport := initWF, pathVerdict := initWF.verdict }
  else
    let boundaryRes := host.boundary.results.foldl (fun acc (_, vs) => acc ++ vs) []
    greedyRewriteLoop certified enableDCE boundaryRes rejected maxSteps 0 host initWF { verdict := initWF.verdict }

private theorem greedyRewriteLoop_sound
    (certified : List (GraphRewrite × Verdict)) (enableDCE : Bool) (boundaryRes : List ValueId)
    (rejected : List String) (fuel step : Nat) (cur : CompositeDef) (curWF : WFReport)
    (applied : ExecutionTrace) (hwf : checkCompositeWF cur = true) :
    checkCompositeWF (greedyRewriteLoop certified enableDCE boundaryRes rejected fuel step cur curWF applied).host = true ∧
    (greedyRewriteLoop certified enableDCE boundaryRes rejected fuel step cur curWF applied).rejectedRules = rejected := by
  induction fuel generalizing step cur curWF applied with
  | zero => exact ⟨hwf, rfl⟩
  | succ f' ih =>
      unfold greedyRewriteLoop
      dsimp only
      cases hcands : collectRewritesInRegion certified enableDCE s!"g{step}" boundaryRes cur.body with
      | nil => exact ⟨hwf, rfl⟩
      | cons c cs =>
          cases hpick : pickFirstWFCandidate cur (c :: cs) with
          | none => exact ⟨hwf, rfl⟩
          | some hit =>
              rcases hit with ⟨rname, cand, candWF⟩
              have ⟨heqWF, hwfB⟩ := pickFirstWFCandidate_wf cur (c :: cs) rname cand candWF hpick
              rw [heqWF] at hwfB
              exact ih (step + 1) cand candWF (applied.record rname candWF)
                (diagnoseCompositeWF_sound cand hwfB).1

/-- **Theorem 10 (`runGreedyRewrites` Global Soundness)**:
    For ANY well-formed host composite, arbitrary list of candidate rewrite rules
    (even containing unsound rules!), and any step budget `maxSteps`, the output
    of `runGreedyRewrites` ALWAYS preserves global deep recursive well-formedness
    (`checkCompositeWF rep.host = true`), and every rejected rule fails `checkGraphRewrite`. -/
theorem runGreedyRewrites_sound (host : CompositeDef) (rules : List GraphRewrite)
    (enableDCE : Bool) (maxSteps : Nat)
    (hwf : checkCompositeWF host = true) :
    checkCompositeWF (runGreedyRewrites host rules enableDCE maxSteps).host = true ∧
    ∀ rname ∈ (runGreedyRewrites host rules enableDCE maxSteps).rejectedRules,
      ∃ rw ∈ rules, rw.name = rname ∧ (checkGraphRewrite rw).valid = false := by
  unfold runGreedyRewrites
  dsimp only
  split
  · constructor
    · exact hwf
    · intro rname hr
      simp only [List.mem_map, List.mem_filter, Bool.not_eq_true'] at hr
      rcases hr with ⟨rw, ⟨hmem, hbad⟩, rfl⟩
      exact ⟨rw, hmem, rfl, hbad⟩
  · split
    · constructor
      · exact hwf
      · intro rname hr
        simp only [List.mem_map, List.mem_filter, Bool.not_eq_true'] at hr
        rcases hr with ⟨rw, ⟨hmem, hbad⟩, rfl⟩
        exact ⟨rw, hmem, rfl, hbad⟩
    · have hloop := greedyRewriteLoop_sound
        (checkedRewrites rules) enableDCE
        (host.boundary.results.foldl (fun acc (_, vs) => acc ++ vs) [])
        ((rules.filter (fun rw => !(checkGraphRewrite rw).valid)).map (·.name))
        maxSteps 0 host (diagnoseCompositeWF host) { verdict := (diagnoseCompositeWF host).verdict } hwf
      refine ⟨hloop.1, ?_⟩
      intro rname hr
      rw [hloop.2] at hr
      simp only [List.mem_map, List.mem_filter, Bool.not_eq_true'] at hr
      rcases hr with ⟨rw, ⟨hmem, hbad⟩, rfl⟩
      exact ⟨rw, hmem, rfl, hbad⟩

private theorem greedyRewriteLoop_converged_no_matches
    (certified : List (GraphRewrite × Verdict)) (enableDCE : Bool) (boundaryRes : List ValueId)
    (rejected : List String) (fuel step : Nat) (cur : CompositeDef) (curWF : WFReport)
    (applied : ExecutionTrace)
    (hconv : (greedyRewriteLoop certified enableDCE boundaryRes rejected fuel step cur curWF applied).converged = true) :
    let rep := greedyRewriteLoop certified enableDCE boundaryRes rejected fuel step cur curWF applied
    collectRewritesInRegion certified enableDCE s!"g{rep.stepsApplied}" boundaryRes rep.host.body = [] := by
  induction fuel generalizing step cur curWF applied with
  | zero =>
      simp [greedyRewriteLoop] at hconv
  | succ f' ih =>
      unfold greedyRewriteLoop at hconv ⊢
      dsimp only at hconv ⊢
      cases hcands : collectRewritesInRegion certified enableDCE s!"g{step}" boundaryRes cur.body with
      | nil =>
          simp only [hcands]
      | cons c cs =>
          simp only [hcands] at hconv ⊢
          cases hpick : pickFirstWFCandidate cur (c :: cs) with
          | none =>
              simp [hpick] at hconv
          | some hit =>
              rcases hit with ⟨rname, cand, candWF⟩
              simp only [hpick] at hconv ⊢
              exact ih (step + 1) cand candWF (applied.record rname candWF) hconv

/-- **Theorem 10b (`runGreedyRewrites` Honest Fixed-Point Convergence)**:
    Whenever `runGreedyRewrites` reports `converged = true`, ZERO matching certified rewrite
    or DCE candidates remain in `rep.host` (no false positive when a match failed global WF
    or when the step budget `maxSteps` was exhausted). -/
theorem runGreedyRewrites_converged_no_matches (host : CompositeDef) (rules : List GraphRewrite)
    (enableDCE : Bool) (maxSteps : Nat)
    (hconv : (runGreedyRewrites host rules enableDCE maxSteps).converged = true) :
    let rep := runGreedyRewrites host rules enableDCE maxSteps
    let certified := checkedRewrites rules
    let boundaryRes := host.boundary.results.foldl (fun acc (_, vs) => acc ++ vs) []
    collectRewritesInRegion certified enableDCE s!"g{rep.stepsApplied}" boundaryRes rep.host.body = [] := by
  dsimp only
  unfold runGreedyRewrites at hconv ⊢
  dsimp only at hconv ⊢
  split at hconv
  · simp at hconv
  · rename_i hwf
    split at hconv
    · simp at hconv
    · rename_i hskip
      simp only [hwf, hskip]
      exact greedyRewriteLoop_converged_no_matches _ _ _ _ _ _ _ _ _ hconv

private theorem greedyRewriteLoop_status_converged_iff
    (certified : List (GraphRewrite × Verdict)) (enableDCE : Bool) (boundaryRes : List ValueId)
    (rejected : List String) (fuel step : Nat) (cur : CompositeDef) (curWF : WFReport)
    (applied : ExecutionTrace) :
    (greedyRewriteLoop certified enableDCE boundaryRes rejected fuel step cur curWF applied).status = .converged ↔
    (greedyRewriteLoop certified enableDCE boundaryRes rejected fuel step cur curWF applied).converged = true := by
  induction fuel generalizing step cur curWF applied with
  | zero =>
      unfold greedyRewriteLoop
      split <;> simp
  | succ f' ih =>
      unfold greedyRewriteLoop
      dsimp only
      cases collectRewritesInRegion certified enableDCE s!"g{step}" boundaryRes cur.body with
      | nil => simp
      | cons c cs =>
          cases pickFirstWFCandidate cur (c :: cs) with
          | none => simp
          | some hit => exact ih _ _ _ _

/-- **Honest 6-State Status Characterization for `runGreedyRewrites`**:
    `rep.status = .converged` if and only if `rep.converged = true` (so `.blocked`,
    `.skipped`, `.partialProgress`, and `.fuelExhausted` can never masquerade as converged). -/
theorem runGreedyRewrites_status_converged_iff (host : CompositeDef) (rules : List GraphRewrite)
    (enableDCE : Bool) (maxSteps : Nat) :
    (runGreedyRewrites host rules enableDCE maxSteps).status = .converged ↔
    (runGreedyRewrites host rules enableDCE maxSteps).converged = true := by
  unfold runGreedyRewrites
  dsimp only
  split
  · simp
  · split
    · simp
    · exact greedyRewriteLoop_status_converged_iff _ _ _ _ _ _ _ _ _

theorem runGreedyRewrites_blocked_not_converged (host : CompositeDef) (rules : List GraphRewrite)
    (enableDCE : Bool) (maxSteps : Nat)
    (hblk : (runGreedyRewrites host rules enableDCE maxSteps).status = .blocked) :
    (runGreedyRewrites host rules enableDCE maxSteps).converged = false := by
  cases hc : (runGreedyRewrites host rules enableDCE maxSteps).converged with
  | false => rfl
  | true =>
      have hconv := (runGreedyRewrites_status_converged_iff host rules enableDCE maxSteps).mpr hc
      rw [hblk] at hconv
      cases hconv

end Essence
