import Essence.Morphism.Context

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

/-- Disjoint tags keep an unsigiled ID distinct from its sigiled spelling. -/
private def localId : List Char → List Char
  | '%' :: '_' :: cs => '_' :: '_' :: cs
  | '%' :: cs => cs
  | cs => '_' :: 'n' :: cs

def mapHygienicVal (vmap : SSAMap) (pfx : String) (v : ValueId) : ValueId :=
  (vmap.lookup v).getD ("%" ++ pfx ++ "_" ++ String.ofList (localId v.toList))

theorem mapHygienicVal_private {m : SSAMap} {x y : ValueId} (pfx : String)
    (hx : m.lookup x = none) (hy : m.lookup y = none) :
    mapHygienicVal m pfx x = mapHygienicVal m pfx y ↔ x = y := by
  have inj (a b) (h : localId a = localId b) : a = b := by
    unfold localId at h
    split at h <;> split at h <;> grind
  simp only [mapHygienicVal, hx, hy, Option.getD_none, String.append_right_inj]
  constructor
  · intro h
    exact String.toList_inj.mp (inj _ _ (by simpa using congrArg String.toList h))
  · rintro rfl; rfl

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
  generatedTypes : List (ValueId × Term) := []

/-- Only committed candidates contribute to the path judgment. -/
structure ExecutionTrace where
  names : List String := []
  verdict : Verdict
  generatedTypes : List (ValueId × Term) := []

def ExecutionTrace.record (t : ExecutionTrace) (step : CheckedStep) (wf : WFReport) : ExecutionTrace :=
  { names := t.names ++ [step.name]
    generatedTypes := step.generatedTypes ++ t.generatedTypes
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

-- ============================================================================
-- 6. Automatic Subgraph Pattern Matcher & Certified Greedy Rewrite Driver
-- ============================================================================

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
def envExtends (env env' : SSAMap) : Prop :=
  ∀ k v, env.lookup k = some v → env'.lookup k = some v

theorem envExtends_refl (env : SSAMap) : envExtends env env := fun _ _ h => h

theorem envExtends_trans {e₁ e₂ e₃ : SSAMap}
    (h₁ : envExtends e₁ e₂) (h₂ : envExtends e₂ e₃) : envExtends e₁ e₃ :=
  fun k v h => h₂ k v (h₁ k v h)

/-- Bind a single pattern SSA value to a host SSA value, enforcing DAG sharing consistency. -/
def bindValPair (env : SSAMap) (pv hv : ValueId) : Option SSAMap :=
  match env.lookup pv with
  | some existing => if existing == hv then some env else none
  | none => some ((pv, hv) :: env)

theorem envExtends_cons {m : SSAMap} {x : ValueId} (y : ValueId) (h : m.lookup x = none) :
    envExtends m ((x, y) :: m) := by
  intro k v hk
  have ne : k ≠ x := by rintro rfl; simp_all
  simp [List.lookup_cons, beq_eq_false_iff_ne.mpr ne, hk]

theorem bindValPair_extends (env env' : SSAMap) (pv hv : ValueId)
    (h : bindValPair env pv hv = some env') : envExtends env env' := by
  unfold bindValPair at h
  split at h
  · split at h <;> cases h; exact envExtends_refl _
  · cases h; exact envExtends_cons _ ‹_›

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
    List (BlockId × SuccessorArgs) → List (BlockId × SuccessorArgs) → Option (List (ValueId × ValueId))
  | [], [] => some env
  | (_, pa) :: ps, (_, ha) :: hs =>
      if pa.mode == .unresolved || pa.mode != ha.mode || pa.produced != ha.produced ||
          pa.operandStart? != ha.operandStart? then none else
      match bindValList env pa.values ha.values with
      | none => none
      | some env' => bindSuccessors env' ps hs
  | _, _ => none

theorem bindSuccessors_extends (env env' : List (ValueId × ValueId)) :
    ∀ (ps hs : List (BlockId × SuccessorArgs)),
      bindSuccessors env ps hs = some env' → envExtends env env'
  | [], [], h => by simp [bindSuccessors] at h; subst h; exact envExtends_refl _
  | (_, pa) :: ps, (_, ha) :: hs, hres => by
      simp only [bindSuccessors] at hres
      split at hres <;> try contradiction
      cases hp : bindValList env pa.values ha.values with
      | none => rw [hp] at hres; cases hres
      | some env₁ =>
          rw [hp] at hres
          exact envExtends_trans (bindValList_extends _ _ pa.values ha.values hp) (bindSuccessors_extends _ _ ps hs hres)
  | [], _ :: _, h | _ :: _, [], h => by simp [bindSuccessors] at h

private def matchPropTerms (pProps hProps : List (String × Option Term)) : Bool :=
  pProps.all fun (k, v?) =>
    match v? with
    | none => true
    | some pv =>
        match hProps.find? (fun kv => kv.1 == k) with
        | some (_, some hv) => pv == hv
        | _ => false

/-- A declaration may overapproximate possible aliases. All other fields,
    including the formula, interfaces and symbol hooks, must agree. -/
def OpSchema.matchesDeclaration (pattern host : OpSchema) : Bool :=
  let m := pattern.mechanisms
  let actual := host.mechanisms.effect
  let aligned := { pattern with mechanisms :=
    { m with effect := { m.effect with aliasing := actual.aliasing } } }
  aligned == host && aliasesWithin actual m.effect

theorem OpSchema.matchesDeclaration_sound (p h : OpSchema) (ok : p.matchesDeclaration h) :
    p.fullName = h.fullName ∧ p.contract = h.contract ∧
      h.mechanisms.effect.aliasing ⊆ p.mechanisms.effect.aliasing := by
  simp only [matchesDeclaration, Bool.and_eq_true, _root_.beq_iff_eq, aliasesWithin,
    List.all_eq_true, List.contains_iff_mem] at ok
  refine ⟨?_, ?_, fun _ hm => ok.2.1 _ hm⟩ <;> rw [← ok.1] <;> rfl

mutual
/-- Recursively match a single pattern node (including arbitrary nested regions,
    block arguments, successors, and region-body nodes!) against a host node,
    extending the SSA binding environment `env`. -/
def matchSingleNode (env : List (ValueId × ValueId)) (pn hn : IRNode) :
    Option (List (ValueId × ValueId)) :=
  if !pn.schema.matchesDeclaration hn.schema then none
  else if !(matchPropTerms pn.propTerms hn.propTerms && pn.signatureDomains? == hn.signatureDomains? &&
      pn.layoutScope? == hn.layoutScope? &&
      pn.propTypes.all hn.propTypes.contains) then none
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
theorem matchSingleNode_checked (env env' : List (ValueId × ValueId)) (pn hn : IRNode)
    (h : matchSingleNode env pn hn = some env') :
    pn.schema.matchesDeclaration hn.schema = true ∧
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
          simp only [Bool.not_eq_true', Bool.not_eq_false] at hfn
          simp only [bne_iff_ne, Classical.not_not] at hreg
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
          exact envExtends_trans (matchSingleNode_checked env e1 pn hn h1).2.2
            (matchBlockNodes_extends e1 env' pns hns h)
  | [], _ :: _, h | _ :: _, [], h => by simp [matchBlockNodes] at h
termination_by pns _ => sizeOf pns
end

theorem matchSingleNode_extends (env env' : List (ValueId × ValueId)) (pn hn : IRNode)
    (h : matchSingleNode env pn hn = some env') :
    pn.schema.fullName = hn.schema.fullName ∧ pn.regions.length = hn.regions.length ∧
    envExtends env env' := by
  obtain ⟨decl, rest⟩ := matchSingleNode_checked env env' pn hn h
  exact ⟨(OpSchema.matchesDeclaration_sound _ _ decl).1, rest⟩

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
            let lookup (pv : ValueId) := env.lookup pv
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

/-- Only newly built internal nodes need new types. The last result keeps the
    replaced value's type. Each earlier node can supply evidence to later ones. -/
def inferIntermediateTypes (types : List (ValueId × Term)) :
    List IRNode → Option (List (ValueId × Term))
  | [] => some []
  | n :: ns => do
    let [v] := nodeAllResults n | none
    guard (!(types.map Prod.fst).contains v)
    let t ← n.singleResultSource?.bind (Sum.elim some (fun operand => types.lookup operand))
    return (v, t) :: (← inferIntermediateTypes ((v, t) :: types) ns)

/-- A successful traversal supplies exactly one type per generated definition,
    in definition order, without shadowing any previous type binding. -/
theorem inferIntermediateTypes_fresh (types : List (ValueId × Term)) (nodes : List IRNode)
    (fresh : List (ValueId × Term)) (h : inferIntermediateTypes types nodes = some fresh) :
    fresh.map Prod.fst = nodes.flatMap nodeAllResults ∧ (fresh.map Prod.fst).Nodup ∧
    ∀ v ∈ fresh.map Prod.fst, v ∉ types.map Prod.fst := by
  induction nodes generalizing types fresh with
  | nil => simp [inferIntermediateTypes] at h; subst fresh; simp
  | cons n ns ih =>
    simp only [inferIntermediateTypes] at h
    split at h <;> try contradiction
    rename_i v hv
    by_cases mem : v ∈ types.map Prod.fst
    · simp [guard, mem] at h
      contradiction
    simp [guard, mem, Option.bind_eq_some_iff] at h
    obtain ⟨t, _, rest, hrest, rfl⟩ := h
    obtain ⟨heq, hnodup, hd⟩ := ih _ _ hrest
    simp only [List.map_cons, List.mem_cons, not_or] at hd
    have hne : v ∉ rest.map Prod.fst := fun hmem => (hd _ hmem).1 rfl
    refine ⟨by simp [hv, heq], List.nodup_cons.mpr ⟨hne, hnodup⟩, ?_⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hmem
    · exact mem
    · exact (hd _ hmem).2

structure RootReplacement where
  nodes : List IRNode
  redirects : List (ValueId × ValueId) := []
  generatedTypes : List (ValueId × Term) := []
  instanceOK : Bool

private structure RewriteStep extends CheckedStep where
  redirects : List (ValueId × ValueId) := []
  instanceOK : Bool := true
  boundaryVerdict : Verdict := .unknown

/-- Only committed replacements extend the type evidence used by later matches. -/
private structure GreedyTrace extends ExecutionTrace where
  initialTypes : List (ValueId × Term) := []

private def RewriteStep.effectiveVerdict (s : RewriteStep) : Verdict :=
  Verdict.and s.verdict s.boundaryVerdict

private def GreedyTrace.commit (t : GreedyTrace) (step : RewriteStep) (wf : WFReport) : GreedyTrace :=
  { toExecutionTrace := t.toExecutionTrace.record { step.toCheckedStep with verdict := step.effectiveVerdict } wf
    initialTypes := t.initialTypes }

/-- A root rewrite observes producers but never moves or erases them. Follow the
    already bound SSA edges backwards, independent of sibling order and intervening effects. -/
private def rootReplacement (rw : GraphRewrite) (nodes : List IRNode) (idx : Nat) (pfx : String)
    (types : List (ValueId × Term)) (requireModel : Bool) :
    Option RootReplacement := do
  let [lhs] := rw.lhs.body.blocks | none
  let [rhs] := rw.rhs.body.blocks | none
  let some root := lhs.nodes.getLast? | none
  let host ← nodes[idx]?
  let env ← matchSingleNode [] root host
  let [out] := nodeAllResults host | none
  let context := lhs.nodes.dropLast
  let (env, matched) ← context.reverse.foldlM (fun (bindings, hits) pat => do
    let [v] := nodeAllResults pat | none
    let target ← bindings.lookup v
    let producer ← (nodes.take idx).find? (fun n => nodeAllResults n == [target])
    let bindings ← matchSingleNode bindings pat producer
    return (bindings, producer :: hits)) (env, [host])
  let typeOf := fun v => (env.lookup v).bind fun hv => types.lookup hv
  let guards := RewriteGuard.verdict typeOf matched rw.guards
  -- A false condition excludes the match. A missing fact blocks the candidate.
  guard (guards != .reject)
  let checked (redirects : List (ValueId × ValueId)) (result : List IRNode) : RootReplacement :=
    let inferred := inferIntermediateTypes types result.dropLast
    let generatedTypes := inferred.getD []
    let instanceOK := guards == .accept && inferred.isSome &&
      ((!requireModel && generatedTypes.isEmpty) ||
        Concrete.checkMatch (generatedTypes ++ types) matched (matched.dropLast ++ result) redirects)
    { nodes := result, redirects, generatedTypes, instanceOK }
  let replacements := rhs.nodes.drop context.length
  if replacements.isEmpty then
    let [v] := rw.rhs.boundary.results.flatMap Prod.snd | none
    let dest ← env.lookup v
    guard (out != dest)
    return checked [(out, dest)] []

  -- Internal definitions get fresh names, while the final op keeps the host
  -- node identity and its result. The producer context is never spliced.
  let remapped := remapNodesHygienic env pfx replacements
  let last ← remapped.getLast?
  let newNodes := context ++ remapped.dropLast ++ [{ last with id := host.id, resultVals := host.resultVals }]
  let transforms := rw.propTransforms.filter fun pt => match pt with
    | .copy src field i dst =>
        !(newNodes[i]?.any fun n => n.propTerms.contains (dst, none)) ||
          (matched[src]?.bind (getNodeProp · field)).isSome
    | _ => true
  let rewritten ← applyPropTransforms matched transforms newNodes
  return checked [] (rewritten.drop context.length)

def rewriteRootAt (rw : GraphRewrite) (nodes : List IRNode) (idx : Nat) (pfx : String)
    (types : List (ValueId × Term)) (requireModel : Bool) : Option RootReplacement :=
  (rootReplacement rw nodes idx pfx types requireModel).map fun r =>
    { r with nodes := nodes.take idx ++ r.nodes ++ nodes.drop (idx + 1) }

/-- Splicing can replace the root with an entire DAG, leaving all surrounding
    nodes unchanged until explicit use redirection. -/
theorem rewriteRootAt_preserves_context (rw : GraphRewrite) (nodes : List IRNode) (idx : Nat)
    (pfx : String) (types : List (ValueId × Term)) (requireModel : Bool) (out : RootReplacement)
    (h : rewriteRootAt rw nodes idx pfx types requireModel = some out) :
    ∃ inserted, out.nodes = nodes.take idx ++ inserted ++ nodes.drop (idx + 1) := by
  unfold rewriteRootAt at h
  obtain ⟨r, _, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨r.nodes, rfl⟩

private structure ScheduledRewrite where
  rule : GraphRewrite
  verdict : Verdict
  types : List (ValueId × Term)
  requireModel : Bool := false
  pfx : String := ""

/-- A failed generic check is never an unconditional rewrite. Only root replacements
    with complete concrete evidence can discharge the remaining type obligations. -/
def GraphRewrite.needsInstance (rw : GraphRewrite) (report : GraphRewriteReport)
    (types : List (ValueId × Term)) : Bool :=
  let redirect := match rw.lhs.body.blocks, rw.rhs.body.blocks, rw.rhs.boundary.results.flatMap Prod.snd with
    | [l], [r], [v] => r.nodes.length + 1 == l.nodes.length && (rw.rhs.boundary.operands.flatMap Prod.snd).contains v
    | _, _, _ => false
  rw.rootOnly && report.canSpecialize redirect && !types.isEmpty

private def checkedRewrites (rules : List GraphRewrite) (types : List (ValueId × Term)) :
    List ScheduledRewrite :=
  (rules.filterMap fun rw =>
    let report := checkGraphRewrite rw
    if report.valid then some { rule := rw, verdict := report.verdict, types : ScheduledRewrite }
    else if rw.needsInstance report types then some { rule := rw, verdict := .unknown, types, requireModel := true }
    else none).mergeSort (fun a b => a.rule.benefit >= b.rule.benefit)

private def rejectedRewrites (rules : List GraphRewrite) (types : List (ValueId × Term)) : List String :=
  (rules.filter fun rw =>
    let report := checkGraphRewrite rw
    !report.valid && !rw.needsInstance report types).map (·.name)

/-- Specialization is local to the concrete types on the matched operands. -/
private def pinsMatch (rw : GraphRewrite) (ins : List ValueId)
    (types : List (ValueId × Term)) : Bool :=
  [rw.lhs.boundary, rw.rhs.boundary].all fun b =>
    let bindings := (b.operands.flatMap Prod.snd).zip ins
    b.pinsMatch bindings (fun v => types.lookup v)

/-- Stable benefit order, followed by position order within a block. -/
private def findRuleMatchesInBlock (rules : List ScheduledRewrite) (stepTag : String)
    (blkNodes : List IRNode) (outerUsedVals : List ValueId) :
    List (RewriteStep × List IRNode) :=
  rules.flatMap fun ⟨rw, verdict, types, requireModel, pfx⟩ =>
    (List.range blkNodes.length).filterMap fun idx => do
      if rw.rootOnly then
        let r ← rewriteRootAt rw blkNodes idx pfx types requireModel
        return ({ name := rw.name, verdict, redirects := r.redirects, instanceOK := r.instanceOK,
                  generatedTypes := r.generatedTypes }, r.nodes)
      guard rw.guards.isEmpty
      let (ops, res, indices) ← matchPatternAt rw.lhs blkNodes idx outerUsedVals rw.propTransforms
      let nodes ← spliceMatchedRHS rw.rhs (stepTag ++ "_" ++ rw.name) blkNodes indices ops res rw.propTransforms
      return ({ name := rw.name, verdict, instanceOK := pinsMatch rw ops types }, nodes)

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

/-- Independent of whether the caller drops or redirects the results. -/
def isPureRemovable (n : IRNode) : Bool :=
  isNodeEffectivelyPure n && !n.schema.mechanisms.placement.isTerminator &&
    n.schema.mechanisms.symbol.symbolDef?.isNone && !nodeProducesToken n

def isDeadPureEligible (n : IRNode) (otherUses : List ValueId) : Bool :=
  isPureRemovable n && (nodeAllResults n).all (fun v => !otherUses.contains v)

theorem isDeadPureEligible_false_of_token (n : IRNode) (otherUses : List ValueId)
    (htok : nodeProducesToken n = true) :
    isDeadPureEligible n otherUses = false := by
  simp [isDeadPureEligible, isPureRemovable, htok]

/-- Enumerate all dead `Pure` non-terminator eliminations in a block. -/
private def collectDeadPureElimsInBlock (blkNodes : List IRNode) (outerUsedVals : List ValueId) :
    List (RewriteStep × List IRNode) :=
  let rec go (prefixNodes : List IRNode) : List IRNode → List (RewriteStep × List IRNode)
    | [] => []
    | n :: rest =>
        let otherUses := BlockContext.siblingReads prefixNodes rest outerUsedVals
        let here := if isDeadPureEligible n otherUses then [({ name := "dce", verdict := .accept }, prefixNodes ++ rest)] else []
        here ++ go (prefixNodes ++ [n]) rest
  go [] blkNodes

mutual
/-- Recursively enumerate all candidate single-step rewrites (and optional dead-pure-op
    eliminations) across a region and all nested regions, so `greedyRewriteLoop` can
    backtrack past any candidate that fails global `diagnoseCompositeWF` instead of
    halting prematurely. -/
private def collectRewritesInRegion (rules : List ScheduledRewrite) (enableDCE : Bool)
    (stepTag : String) (outerUsed : List ValueId) (r : IRRegion) :
    List (RewriteStep × IRRegion) :=
  (collectRewritesInBlocks rules enableDCE stepTag outerUsed r.blocks []).map
    fun (rname, newBlocks) => (rname, { r with blocks := newBlocks })
termination_by sizeOf r

private def collectRewritesInBlocks (rules : List ScheduledRewrite) (enableDCE : Bool)
    (stepTag : String) (outerUsed : List ValueId) :
    List IRBlock → List IRBlock → List (RewriteStep × List IRBlock)
  | [], _ => []
  | b :: bs, prev =>
      have := b.sizeOf_nodes_lt
      let otherBlkUses := BlockContext.otherBlockReads prev bs outerUsed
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

private def collectRewritesInNodes (rules : List ScheduledRewrite) (enableDCE : Bool)
    (stepTag : String) (outerUsed : List ValueId) :
    List IRNode → List IRNode → List (RewriteStep × List IRNode)
  | [], _ => []
  | n :: ns, prev =>
      have := n.sizeOf_regions_lt
      let sibUses := BlockContext.siblingReads prev ns outerUsed
      let nestedHits :=
        (collectRewritesInRegions rules enableDCE stepTag sibUses n.regions []).map
          fun (rname, newRegs) => (rname, prev ++ ({ n with regions := newRegs } :: ns))
      nestedHits ++ collectRewritesInNodes rules enableDCE stepTag outerUsed ns (prev ++ [n])
termination_by ns => sizeOf ns

private def collectRewritesInRegions (rules : List ScheduledRewrite) (enableDCE : Bool)
    (stepTag : String) (outerUsed : List ValueId) :
    List IRRegion → List IRRegion → List (RewriteStep × List IRRegion)
  | [], _ => []
  | r :: rs, prev =>
      let hereHits :=
        (collectRewritesInRegion rules enableDCE stepTag outerUsed r).map
          fun (rname, newR) => (rname, prev ++ (newR :: rs))
      hereHits ++ collectRewritesInRegions rules enableDCE stepTag outerUsed rs (prev ++ [r])
termination_by rs => sizeOf rs
end

/-- A global use substitution requires unambiguous SSA names, including across nested scopes. -/
private def uniqueRedirects (c : CompositeDef) (subst : List (ValueId × ValueId)) : Bool :=
  if subst.isEmpty then true else
    let defs := collectAllDefsRegion c.body
    let inputs := c.boundary.operands.flatMap Prod.snd
    subst.all fun (src, dst) =>
      defs.count src == 1 && !inputs.contains src && defs.count dst ≤ 1

/-- Compare the actual host summaries, including allocations outside the match.
    A concrete redirect can change value identity, but cannot expose a formerly
    local allocation or weaken the effect/speculation guarantee. -/
def EffectMech.coversEffects (before after : EffectMech) : Bool :=
  effectSetSubsumes after.effects before.effects &&
    specLe before.speculatability after.speculatability && preservesForwarding after before

private theorem EffectMech.coversEffects_refl (m : EffectMech) : m.coversEffects m = true := by
  unfold coversEffects
  cases m.effects <;> cases m.speculatability <;>
    simp [effectSetSubsumes, specLe, preservesForwarding, List.all_eq_true]

private theorem EffectMech.coversEffects_trans (a b c : EffectMech)
    (ab : a.coversEffects b = true) (bc : b.coversEffects c = true) : a.coversEffects c = true := by
  simp only [coversEffects, Bool.and_eq_true] at ab bc ⊢
  obtain ⟨⟨e₁, s₁⟩, f₁⟩ := ab
  obtain ⟨⟨e₂, s₂⟩, f₂⟩ := bc
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · generalize a.effects = ea, b.effects = eb, c.effects = ec at *
    cases ea <;> cases eb <;> cases ec <;>
      simp [effectSetSubsumes, List.all_eq_true] at e₁ e₂ ⊢
    exact fun x hx => e₁ _ (e₂ _ hx)
  · generalize a.speculatability = sa, b.speculatability = sb, c.speculatability = sc at *
    cases sa <;> cases sb <;> cases sc <;> simp [specLe] at s₁ s₂ ⊢
  · simp only [preservesForwarding, Bool.and_eq_true, _root_.beq_iff_eq,
      List.all_eq_true, List.contains_iff_mem] at f₁ f₂ ⊢
    refine ⟨fun x hx => f₂.1 _ (f₁.1 _ hx), fun x hx => ?_⟩
    obtain ⟨eq, mem⟩ := f₁.2 x hx
    obtain ⟨eq', mem'⟩ := f₂.2 x mem
    exact ⟨eq'.trans eq, mem'⟩

def hostEffectsOK (before after : CompositeDef) (redirect : Bool) : Bool :=
  let a := before.effectSummary
  let b := after.effectSummary
  a.effect.coversEffects b.effect &&
    ((a.localAllocs ++ a.possibleAllocs).all fun v =>
      !b.escapingVals.contains v || a.escapingVals.contains v) &&
    (redirect || aliasesWithin b.effect a.effect)

/-- Only a concrete match with an unresolved proof status may redirect a
    result to an input without a generic alias guarantee. -/
private def RewriteStep.contextualRedirect (s : RewriteStep) : Bool :=
  !s.redirects.isEmpty && s.verdict == .unknown

/-- Backtrack past candidates that fail the host checks. -/
private def pickFirstWFCandidate (cur : CompositeDef) (types : List (ValueId × Term)) :
    List (RewriteStep × IRRegion) → Option (RewriteStep × CompositeDef × WFReport)
  | [] => none
  | (rname, newBody) :: rest =>
      let cand := redirectResults { cur with body := newBody } rname.redirects
      let candWF := diagnoseCompositeWF cand
      let evidence := (rname.generatedTypes ++ types).map fun (v, t) =>
        ((rname.redirects.lookup v).getD v, t)
      let boundary := cur.contextVerdict cand types evidence
      if rname.instanceOK && (candWF.wellFormed && uniqueRedirects cur rname.redirects) &&
          cand.passesConstraints evidence && hostEffectsOK cur cand rname.contextualRedirect &&
          boundary != .reject then
        some ({ rname with boundaryVerdict := boundary }, cand, candWF)
      else pickFirstWFCandidate cur types rest

private theorem pickFirstWFCandidate_wf (cur : CompositeDef) (types : List (ValueId × Term)) :
    ∀ (cands : List (RewriteStep × IRRegion)) (rname : RewriteStep) (cand : CompositeDef) (candWF : WFReport),
      pickFirstWFCandidate cur types cands = some (rname, cand, candWF) →
      candWF = diagnoseCompositeWF cand ∧ candWF.wellFormed = true ∧ rname.instanceOK = true ∧
        (deriveComposite cand).unsat = false ∧ hostEffectsOK cur cand rname.contextualRedirect = true ∧
        (rname.boundaryVerdict = .accept → cur.ContextRefines cand)
  | [], _, _, _, h => by simp [pickFirstWFCandidate] at h
  | (rn, nb) :: rest, rname, cand, candWF, h => by
      simp only [pickFirstWFCandidate] at h
      split at h
      · rename_i hwf
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        simp only [Bool.and_eq_true] at hwf
        obtain ⟨⟨⟨⟨hi, hw, _⟩, hc⟩, he⟩, _⟩ := hwf
        exact ⟨rfl, hw, hi, (CompositeDef.passesConstraints_spec _ _ hc).1, he,
          CompositeDef.contextVerdict_sound _ _ _ _⟩
      · exact pickFirstWFCandidate_wf cur types rest rname cand candWF h

/-- Structured report returned by the Lean 4 Greedy Pattern Rewrite Driver. -/
structure GreedyRewriteReport where
  pathVerdict   : Verdict
  status        : EngineStatus := .blocked
  converged     : Bool
  stepsApplied  : Nat
  appliedRules  : List String
  rejectedRules : List String
  generatedTypes : List (ValueId × Term) := []
  host          : CompositeDef
  wfReport      : WFReport
  deriving Repr

/-- A public or opaque variable can use the same spelling as an internal
    node field or an SSA type. Reserve all three namespaces before cloning. -/
private def occupiedNames (r : IRRegion) : List String :=
  r.id :: r.blocks.attach.flatMap fun b =>
    b.val.id :: b.val.args ++ b.val.nodes.attach.flatMap fun n =>
      n.val.id :: nodeAllResults n.val ++ n.val.regions.attach.flatMap fun child =>
        occupiedNames child.val
termination_by sizeOf r
decreasing_by
  have h₁ := List.sizeOf_lt_of_mem b.property
  have h₂ := List.sizeOf_lt_of_mem n.property
  have h₃ := List.sizeOf_lt_of_mem child.property
  have := r.sizeOf_blocks_lt
  have := b.val.sizeOf_nodes_lt
  have := n.val.sizeOf_regions_lt
  omega

def freshPrefix (cur : CompositeDef) (base : String) (preferBase : Bool := false) : String :=
  let names := (compositeInlinedFormula cur).support.append cur.extVars
  let used := occupiedNames cur.body ++ cur.boundary.operands.flatMap Prod.snd ++
    names.tVars ++ names.iVars ++ names.rVars
  let taken (tag : String) :=
    let localName := tag ++ "_"
    let value := "%" ++ localName
    used.any fun n => n.startsWith localName || n.startsWith value || n.startsWith (valTVar value)
  let rec go : Nat → String
    | 0 => base
    | i + 1 =>
      let tag := s!"{base}{i}"
      if taken tag then go i else tag
  if preferBase && !taken base then base else go (used.length + 1)

/-- Match the requested window and boundary just as in the greedy driver.
    A correct rule alone cannot certify an arbitrary caller-supplied slice. -/
private def rewriteWindow? (host : CompositeDef) (rw : GraphRewrite)
    (blockIdx startIdx endIdx : Nat) (operands results : List ValueId)
    (types : List (ValueId × Term)) : Option CompositeDef := do
  guard (!rw.rootOnly && rw.guards.isEmpty)
  let blk ← host.body.blocks[blockIdx]?
  guard (startIdx < endIdx && endIdx ≤ blk.nodes.length)
  let outside := collectUsedValsBlocks (host.body.blocks.eraseIdx blockIdx) ++
    host.boundary.results.flatMap Prod.snd
  let (ins, outs, indices) ← matchPatternAt rw.lhs blk.nodes startIdx outside rw.propTransforms
  guard (ins == operands && outs == results && indices == List.range' startIdx (endIdx - startIdx))
  guard (pinsMatch rw operands (types ++ host.boundary.inputTypes))
  let nodes ← spliceMatchedRHS rw.rhs (freshPrefix host "rw") blk.nodes indices ins outs rw.propTransforms
  let blocks := updateBlockAt blockIdx (fun b => { b with nodes }) host.body.blocks
  return { host with body := { host.body with blocks } }

def applyGraphRewrite (host : CompositeDef) (rw : GraphRewrite)
    (blockIdx startIdx endIdx : Nat)
    (operandVals resultVals : List ValueId) (types : List (ValueId × Term) := []) : ApplyRewriteReport :=
  let check := checkGraphRewrite rw
  let failure : ApplyRewriteReport :=
    { applied := false, rewriteReport := check, rewrittenHost := none, wfReport := none }
  if !check.valid then
    { failure with pathVerdict := check.verdict, error? := some s!"uncertified rule '{rw.name}'" }
  else
    match rewriteWindow? host rw blockIdx startIdx endIdx operandVals resultVals types with
    | none => { failure with error? := some "window or boundary does not match the rule" }
    | some cand =>
      let wf := diagnoseCompositeWF cand
      let before := diagnoseCompositeWF host
      let boundary := host.contextVerdict cand types types
      if before.wellFormed && host.passesConstraints types && wf.wellFormed &&
          cand.passesConstraints types && hostEffectsOK host cand false && boundary != .reject then
        { pathVerdict := Verdict.and before.verdict
            (Verdict.and check.verdict (Verdict.and wf.verdict boundary))
          applied := true, rewrittenHost := some cand, rewriteReport := check, wfReport := some wf }
      else
        let msg := if !hostEffectsOK host cand false then "rewrite violates host escape or effect contract"
                   else if boundary == .reject then "rewrite violates the host boundary contract"
                   else "ill-formed or inconsistent host"
        { failure with wfReport := some wf, error? := some msg }

/-- The actual submitted window matches. Both graphs pass structural checking
    and neither has a detected contradiction under the supplied type evidence. -/
theorem applyGraphRewrite_sound (host : CompositeDef) (rw : GraphRewrite)
    (blockIdx startIdx endIdx : Nat) (operandVals resultVals : List ValueId)
    (newHost : CompositeDef) (types : List (ValueId × Term) := [])
    (hok : (applyGraphRewrite host rw blockIdx startIdx endIdx operandVals resultVals types).applied = true)
    (hres : (applyGraphRewrite host rw blockIdx startIdx endIdx operandVals resultVals types).rewrittenHost = some newHost) :
    (checkGraphRewrite rw).valid = true ∧ checkCompositeWF newHost = true ∧
    host.instanceUnsat types = false ∧ newHost.instanceUnsat types = false ∧
    checkCompositeWF host = true ∧ (deriveComposite newHost).unsat = false ∧
    host.effectSummary.effect.coversEffects newHost.effectSummary.effect = true ∧
    aliasesWithin newHost.effectSummary.effect host.effectSummary.effect = true := by
  unfold applyGraphRewrite at hok hres
  dsimp only at hok hres
  split at hok
  · contradiction
  rename_i ok
  rw [ite_eq_right ok] at hres
  split at hres
  · contradiction
  split at hres
  · rename_i h
    cases hres
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨hbefore, hb⟩, hwf⟩, ha⟩, he⟩, _⟩ := h
    simp only [hostEffectsOK, Bool.and_eq_true, Bool.false_or] at he
    have after := CompositeDef.passesConstraints_spec _ _ ha
    exact ⟨by simpa using ok, (diagnoseCompositeWF_sound _ hwf).1,
      (CompositeDef.passesConstraints_spec _ _ hb).2, after.2, (diagnoseCompositeWF_sound _ hbefore).1,
      after.1, he.1.1, he.2⟩
  · contradiction

/-- A certified single-site commit transfers acceptance forward and rejection
    backward on the actual inlined host, under the same oracle and environment. -/
theorem applyGraphRewrite_context (host : CompositeDef) (rw : GraphRewrite)
    (blockIdx startIdx endIdx : Nat) (operands results : List ValueId)
    (types : List (ValueId × Term)) (out : CompositeDef)
    (h : (applyGraphRewrite host rw blockIdx startIdx endIdx operands results types).rewrittenHost = some out)
    (ha : (applyGraphRewrite host rw blockIdx startIdx endIdx operands results types).pathVerdict = .accept) :
    host.ContextRefines out := by
  unfold applyGraphRewrite at h ha
  dsimp only at h ha
  split at h <;> try contradiction
  rename_i ok
  rw [ite_eq_right ok] at ha
  split at h <;> try contradiction
  rename_i cand matched
  rw [matched] at ha
  dsimp only at ha
  split at h <;> try contradiction
  rename_i commit
  cases h
  rw [ite_eq_left commit] at ha
  simp only [Verdict.and_accept_iff] at ha
  exact CompositeDef.contextVerdict_sound _ _ _ _ ha.2.2.2

private def candidatesFor (rules : List ScheduledRewrite) (enableDCE : Bool)
    (step : Nat) (cur : CompositeDef) (generated : List (ValueId × Term)) :=
  let pfx := if rules.isEmpty then "" else freshPrefix cur s!"g{step}"
  let ready := rules.map fun r => { r with types := generated ++ r.types ++ cur.boundary.inputTypes, pfx }
  collectRewritesInRegion ready enableDCE pfx (cur.boundary.results.flatMap Prod.snd) cur.body

private def greedyRewriteLoop (certified : List ScheduledRewrite) (enableDCE : Bool)
    (rejected : List String) :
    Nat → Nat → CompositeDef → WFReport → GreedyTrace → GreedyRewriteReport
  | 0, step, cur, curWF, applied =>
      { status := if step > 0 then .partialProgress else .fuelExhausted
        converged := false, stepsApplied := step, appliedRules := applied.names,
        generatedTypes := applied.generatedTypes, pathVerdict := applied.verdict,
        rejectedRules := rejected, host := cur, wfReport := curWF }
  | fuel' + 1, step, cur, curWF, applied =>
      let cands := candidatesFor certified enableDCE step cur applied.generatedTypes
      match cands with
      | [] =>
          -- True fixed point: zero matching rule or DCE candidates remain.
          { status := .converged
            converged := true, stepsApplied := step, appliedRules := applied.names,
            generatedTypes := applied.generatedTypes, pathVerdict := applied.verdict,
            rejectedRules := rejected, host := cur, wfReport := curWF }
      | _ :: _ =>
          match pickFirstWFCandidate cur (applied.generatedTypes ++ applied.initialTypes) cands with
          | some (rname, cand, candWF) =>
              greedyRewriteLoop certified enableDCE rejected fuel' (step + 1) cand candWF (applied.commit rname candWF)
          | none =>
              -- All remaining candidates failed host checks: do NOT falsely report converged!
              { status := .blocked
                converged := false, stepsApplied := step, appliedRules := applied.names,
                generatedTypes := applied.generatedTypes, pathVerdict := applied.verdict,
                rejectedRules := rejected, host := cur, wfReport := curWF }

/-- **Pure Lean 4 Certified Greedy Fixed-Point Rewrite Driver (`runGreedyRewrites`)**:
    1. Checks each rule, requiring a concrete model for conditional root replacements;
    2. Iteratively matches & rewrites subgraphs across arbitrary nested regions (plus optional
       certified `Pure` non-token DCE) up to `maxSteps` until fixed-point convergence;
    3. Backtracks on failed WF, inconsistent constraints or missing instance evidence, and reports
       `status = .converged` (`converged = true`) ONLY when zero matching candidates remain. -/
def runGreedyRewrites (host : CompositeDef) (rules : List GraphRewrite)
    (enableDCE : Bool := true) (maxSteps : Nat := 16)
    (types : List (ValueId × Term) := []) : GreedyRewriteReport :=
  let certified := checkedRewrites rules types
  let rejected := rejectedRewrites rules types
  let initWF := diagnoseCompositeWF host
  if !initWF.wellFormed || !host.passesConstraints types then
    { status := .blocked, converged := false, stepsApplied := 0, appliedRules := [],
      rejectedRules := rejected, host := host, wfReport := initWF, pathVerdict := .reject }
  else if certified.isEmpty && !enableDCE then
    { status := .skipped, converged := false, stepsApplied := 0, appliedRules := [],
      rejectedRules := rejected, host := host, wfReport := initWF, pathVerdict := initWF.verdict }
  else
    greedyRewriteLoop certified enableDCE rejected maxSteps 0 host initWF { verdict := initWF.verdict, initialTypes := types }

private theorem aliasesWithin_refl (m : EffectMech) : aliasesWithin m m = true := by
  simp [aliasesWithin, List.all_eq_true]

private theorem aliasesWithin_trans (a b c : EffectMech)
    (ab : aliasesWithin b a = true) (bc : aliasesWithin c b = true) : aliasesWithin c a = true := by
  simp only [aliasesWithin, Bool.and_eq_true, Bool.or_eq_true, _root_.beq_iff_eq,
    List.all_eq_true, List.contains_iff_mem, List.isEmpty_iff] at ab bc ⊢
  refine ⟨fun x hx => ab.1 _ (bc.1 _ hx), ?_⟩
  rcases bc.2 with (⟨eq, sub⟩ | ⟨empty, sub⟩) | none
  · rcases ab.2 with (⟨same, incl⟩ | ⟨empty, incl⟩) | ⟨hs, he⟩
    · exact .inl (.inl ⟨eq.trans same, fun x hx => incl _ (sub _ hx)⟩)
    · rw [eq]
      exact .inl (.inr ⟨empty, fun x hx => incl _ (sub _ hx)⟩)
    · exact .inr ⟨List.eq_nil_iff_forall_not_mem.mpr (fun x hx => by simpa [hs] using bc.1 x hx),
        List.eq_nil_iff_forall_not_mem.mpr (fun x hx => by simpa [he] using sub x hx)⟩
  · rcases ab.2 with h | ⟨hs, _⟩
    · have ha : a.partition = none := h.elim (fun h => h.1.symm.trans empty) And.left
      exact .inl (.inr ⟨ha, fun x hx => ab.1 _ (sub _ hx)⟩)
    · exact .inr ⟨List.eq_nil_iff_forall_not_mem.mpr (fun x hx => by simpa [hs] using bc.1 x hx),
        List.eq_nil_iff_forall_not_mem.mpr (fun x hx => by simpa [hs] using sub x hx)⟩
  · exact .inr none

private theorem greedyRewriteLoop_sound
    (certified : List ScheduledRewrite) (enableDCE : Bool)
    (rejected : List String) (fuel step : Nat) (cur : CompositeDef) (curWF : WFReport)
    (applied : GreedyTrace) (hwf : checkCompositeWF cur = true) :
    checkCompositeWF (greedyRewriteLoop certified enableDCE rejected fuel step cur curWF applied).host = true ∧
    (greedyRewriteLoop certified enableDCE rejected fuel step cur curWF applied).rejectedRules = rejected ∧
    ((deriveComposite cur).unsat = false →
      (deriveComposite (greedyRewriteLoop certified enableDCE rejected fuel step cur curWF applied).host).unsat = false) ∧
    let rep := greedyRewriteLoop certified enableDCE rejected fuel step cur curWF applied
    cur.effectSummary.effect.coversEffects rep.host.effectSummary.effect = true ∧
    (rep.pathVerdict = .accept → applied.verdict = .accept ∧
      aliasesWithin rep.host.effectSummary.effect cur.effectSummary.effect = true ∧
      cur.ContextRefines rep.host) := by
  induction fuel generalizing step cur curWF applied with
  | zero => exact ⟨hwf, rfl, id, EffectMech.coversEffects_refl _, fun h => ⟨h, aliasesWithin_refl _, .refl cur⟩⟩
  | succ f' ih =>
      unfold greedyRewriteLoop
      dsimp only
      cases hcands : candidatesFor certified enableDCE step cur applied.generatedTypes with
      | nil => exact ⟨hwf, rfl, id, EffectMech.coversEffects_refl _, fun h => ⟨h, aliasesWithin_refl _, .refl cur⟩⟩
      | cons c cs =>
          cases hpick : pickFirstWFCandidate cur (applied.generatedTypes ++ applied.initialTypes) (c :: cs) with
          | none => exact ⟨hwf, rfl, id, EffectMech.coversEffects_refl _, fun h => ⟨h, aliasesWithin_refl _, .refl cur⟩⟩
          | some hit =>
              rcases hit with ⟨rname, cand, candWF⟩
              have ⟨heqWF, hwfB, _, hu, he, ctx⟩ := pickFirstWFCandidate_wf cur _ (c :: cs) rname cand candWF hpick
              rw [heqWF] at hwfB
              obtain ⟨wf, names, safe, effects, aliases⟩ :=
                ih (step + 1) cand candWF (applied.commit rname candWF)
                  (diagnoseCompositeWF_sound cand hwfB).1
              simp only [hostEffectsOK, Bool.and_eq_true] at he
              refine ⟨wf, names, fun _ => safe hu,
                EffectMech.coversEffects_trans _ _ _ he.1.1 effects, fun h => ?_⟩
              obtain ⟨prefixOK, tailOK, tailCtx⟩ := aliases h
              obtain ⟨prev, cert, _⟩ := (ExecutionTrace.record_accept_iff _ _ _).mp prefixOK
              obtain ⟨stepOK, ctxOK⟩ := Verdict.and_accept_iff.mp
                (show Verdict.and rname.verdict rname.boundaryVerdict = .accept from cert)
              have stepAliases : aliasesWithin cand.effectSummary.effect cur.effectSummary.effect = true := by
                simpa [RewriteStep.contextualRedirect, stepOK] using he.2
              exact ⟨prev, aliasesWithin_trans _ _ _ stepAliases tailOK, (ctx ctxOK).trans tailCtx⟩

/-- **Theorem 10 (`runGreedyRewrites` Global Soundness)**:
    For ANY well-formed host composite, arbitrary list of candidate rewrite rules
    (even containing unsound rules!), and any step budget `maxSteps`, the output
    of `runGreedyRewrites` ALWAYS preserves global deep recursive well-formedness
    (`checkCompositeWF rep.host = true`), and every rejected rule fails `checkGraphRewrite`. -/
theorem runGreedyRewrites_sound (host : CompositeDef) (rules : List GraphRewrite)
    (enableDCE : Bool) (maxSteps : Nat) (types : List (ValueId × Term) := [])
    (hwf : checkCompositeWF host = true) :
    checkCompositeWF (runGreedyRewrites host rules enableDCE maxSteps types).host = true ∧
    ∀ rname ∈ (runGreedyRewrites host rules enableDCE maxSteps types).rejectedRules,
      ∃ rw ∈ rules, rw.name = rname ∧ (checkGraphRewrite rw).valid = false := by
  have rejected : ∀ name ∈ rejectedRewrites rules types,
      ∃ rw ∈ rules, rw.name = name ∧ (checkGraphRewrite rw).valid = false := by
    intro name h
    simp only [rejectedRewrites, List.mem_map, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨rw, ⟨hmem, hbad, _⟩, rfl⟩ := h
    exact ⟨rw, hmem, rfl, hbad⟩
  unfold runGreedyRewrites
  dsimp only
  split
  · exact ⟨hwf, rejected⟩
  · split
    · exact ⟨hwf, rejected⟩
    · have hloop := greedyRewriteLoop_sound (checkedRewrites rules types) enableDCE
        (rejectedRewrites rules types) maxSteps 0 host (diagnoseCompositeWF host)
        { verdict := (diagnoseCompositeWF host).verdict, initialTypes := types } hwf
      exact ⟨hloop.1, hloop.2.1.symm ▸ rejected⟩

/-- A run starting without a detected contradiction cannot return a graph
    whose ordinary derivation reports one, including after backtracking. -/
theorem runGreedyRewrites_no_new_contradiction (host : CompositeDef) (rules : List GraphRewrite)
    (enableDCE : Bool) (maxSteps : Nat) (types : List (ValueId × Term) := [])
    (hwf : checkCompositeWF host = true) (hu : (deriveComposite host).unsat = false) :
    (deriveComposite (runGreedyRewrites host rules enableDCE maxSteps types).host).unsat = false := by
  unfold runGreedyRewrites
  dsimp only
  split
  · exact hu
  split
  · exact hu
  exact (greedyRewriteLoop_sound _ _ _ _ _ _ _ _ hwf).2.2.1 hu

/-- Every execution preserves the host effect bound. A certified path also
    preserves aliases and the same external assignment across all commits. -/
theorem runGreedyRewrites_context (host : CompositeDef) (rules : List GraphRewrite)
    (enableDCE : Bool) (maxSteps : Nat) (types : List (ValueId × Term) := []) :
    let rep := runGreedyRewrites host rules enableDCE maxSteps types
    let before := (deriveComposite host).schema.mechanisms.effect
    let after := (deriveComposite rep.host).schema.mechanisms.effect
    before.coversEffects after = true ∧
      (rep.pathVerdict = .accept → aliasesWithin after before = true ∧ host.ContextRefines rep.host) := by
  unfold runGreedyRewrites
  dsimp only
  split
  · exact ⟨EffectMech.coversEffects_refl _, fun _ => ⟨aliasesWithin_refl _, .refl host⟩⟩
  · rename_i h
    split
    · exact ⟨EffectMech.coversEffects_refl _, fun _ => ⟨aliasesWithin_refl _, .refl host⟩⟩
    · have hw : (diagnoseCompositeWF host).wellFormed = true := by
        cases h' : (diagnoseCompositeWF host).wellFormed <;> simp_all
      have result := (greedyRewriteLoop_sound (checkedRewrites rules types) enableDCE
        (rejectedRewrites rules types) maxSteps 0 host (diagnoseCompositeWF host)
        { verdict := (diagnoseCompositeWF host).verdict, initialTypes := types }
        (diagnoseCompositeWF_sound host hw).1).2.2.2
      exact ⟨result.1, fun ha => (result.2 ha).2⟩

theorem runGreedyRewrites_effects (host : CompositeDef) (rules : List GraphRewrite)
    (enableDCE : Bool) (maxSteps : Nat) (types : List (ValueId × Term) := []) :
    let rep := runGreedyRewrites host rules enableDCE maxSteps types
    let before := (deriveComposite host).schema.mechanisms.effect
    let after := (deriveComposite rep.host).schema.mechanisms.effect
    before.coversEffects after = true ∧
      (rep.pathVerdict = .accept → aliasesWithin after before = true) := by
  have h := runGreedyRewrites_context host rules enableDCE maxSteps types
  exact ⟨h.1, fun ok => (h.2 ok).1⟩

private theorem greedyRewriteLoop_converged_no_matches
    (certified : List ScheduledRewrite) (enableDCE : Bool)
    (rejected : List String) (fuel step : Nat) (cur : CompositeDef) (curWF : WFReport)
    (applied : GreedyTrace)
    (hconv : (greedyRewriteLoop certified enableDCE rejected fuel step cur curWF applied).converged = true) :
    let rep := greedyRewriteLoop certified enableDCE rejected fuel step cur curWF applied
    candidatesFor certified enableDCE rep.stepsApplied rep.host rep.generatedTypes = [] := by
  induction fuel generalizing step cur curWF applied with
  | zero =>
      simp [greedyRewriteLoop] at hconv
  | succ f' ih =>
      unfold greedyRewriteLoop at hconv ⊢
      dsimp only at hconv ⊢
      cases hcands : candidatesFor certified enableDCE step cur applied.generatedTypes with
      | nil =>
          simp only [hcands]
      | cons c cs =>
          simp only [hcands] at hconv ⊢
          cases hpick : pickFirstWFCandidate cur (applied.generatedTypes ++ applied.initialTypes) (c :: cs) with
          | none =>
              simp [hpick] at hconv
          | some hit =>
              rcases hit with ⟨rname, cand, candWF⟩
              simp only [hpick] at hconv ⊢
              exact ih (step + 1) cand candWF (applied.commit rname candWF) hconv

/-- **Theorem 10b (`runGreedyRewrites` Honest Fixed-Point Convergence)**:
    Whenever `runGreedyRewrites` reports `converged = true`, ZERO matching certified rewrite
    or DCE candidates remain in `rep.host` (no false positive when a match failed global WF
    or when the step budget `maxSteps` was exhausted). -/
theorem runGreedyRewrites_converged_no_matches (host : CompositeDef) (rules : List GraphRewrite)
    (enableDCE : Bool) (maxSteps : Nat) (types : List (ValueId × Term) := [])
    (hconv : (runGreedyRewrites host rules enableDCE maxSteps types).converged = true) :
    let rep := runGreedyRewrites host rules enableDCE maxSteps types
    let certified := checkedRewrites rules types
    candidatesFor certified enableDCE rep.stepsApplied rep.host rep.generatedTypes = [] := by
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
      exact greedyRewriteLoop_converged_no_matches _ _ _ _ _ _ _ _ hconv

private theorem greedyRewriteLoop_status_converged_iff
    (certified : List ScheduledRewrite) (enableDCE : Bool)
    (rejected : List String) (fuel step : Nat) (cur : CompositeDef) (curWF : WFReport)
    (applied : GreedyTrace) :
    (greedyRewriteLoop certified enableDCE rejected fuel step cur curWF applied).status = .converged ↔
    (greedyRewriteLoop certified enableDCE rejected fuel step cur curWF applied).converged = true := by
  induction fuel generalizing step cur curWF applied with
  | zero =>
      unfold greedyRewriteLoop
      split <;> simp
  | succ f' ih =>
      unfold greedyRewriteLoop
      dsimp only
      cases candidatesFor certified enableDCE step cur applied.generatedTypes with
      | nil => simp
      | cons c cs =>
          cases pickFirstWFCandidate cur (applied.generatedTypes ++ applied.initialTypes) (c :: cs) with
          | none => simp
          | some hit => exact ih _ _ _ _

/-- **Honest 6-State Status Characterization for `runGreedyRewrites`**:
    `rep.status = .converged` if and only if `rep.converged = true` (so `.blocked`,
    `.skipped`, `.partialProgress`, and `.fuelExhausted` can never masquerade as converged). -/
theorem runGreedyRewrites_status_converged_iff (host : CompositeDef) (rules : List GraphRewrite)
    (enableDCE : Bool) (maxSteps : Nat) (types : List (ValueId × Term) := []) :
    (runGreedyRewrites host rules enableDCE maxSteps types).status = .converged ↔
    (runGreedyRewrites host rules enableDCE maxSteps types).converged = true := by
  unfold runGreedyRewrites
  dsimp only
  split
  · simp
  · split
    · simp
    · exact greedyRewriteLoop_status_converged_iff _ _ _ _ _ _ _ _

theorem runGreedyRewrites_blocked_not_converged (host : CompositeDef) (rules : List GraphRewrite)
    (enableDCE : Bool) (maxSteps : Nat) (types : List (ValueId × Term) := [])
    (hblk : (runGreedyRewrites host rules enableDCE maxSteps types).status = .blocked) :
    (runGreedyRewrites host rules enableDCE maxSteps types).converged = false := by
  cases hc : (runGreedyRewrites host rules enableDCE maxSteps types).converged with
  | false => rfl
  | true =>
      have hconv := (runGreedyRewrites_status_converged_iff host rules enableDCE maxSteps types).mpr hc
      rw [hblk] at hconv
      cases hconv

end Essence
