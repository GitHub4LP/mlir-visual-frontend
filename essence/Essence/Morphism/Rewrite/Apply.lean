module

public import Essence.Morphism.Context
public import Essence.Morphism.Producer
public import Essence.Morphism.Hygiene
public import Essence.Morphism.Match
public import Essence.Morphism.Rewrite.Effects
import Essence.MetaTheory.Scope

/-! Match and replace a specified window. Check the whole resulting host before committing. -/

public section

namespace Essence

/-- Replace block `idx` in a list of blocks using function `f`. -/
private def updateBlockAt (idx : Nat) (f : IRBlock → IRBlock) : List IRBlock → List IRBlock
  | [] => []
  | b :: bs =>
      match idx with
      | 0     => f b :: bs
      | k + 1 => b :: updateBlockAt k f bs

structure ApplyRewriteReport where
  pendingOrigins : List Producer.Change := []
  pathVerdict   : Verdict := .reject
  applied       : Bool
  rewrittenHost : Option CompositeDef
  rewriteReport : GraphRewriteReport
  wfReport      : Option WFReport
  error?        : Option String := none
  deriving Repr

/-- Try to splice `rhs` body nodes for a matched DAG subgraph (`matchedIdxs`) inside `blkNodes`,
    applying any declarative `propTransforms` from the matched host nodes onto the spliced RHS. -/
def GraphRewrite.spliceMatchedRHS (rhs : CompositeDef) (pfx : String)
    (blkNodes : List IRNode) (matchedIdxs : List Nat)
    (hOps hRes : List ValueId) (propTransforms : List PropTransform := []) : Option (List IRNode) :=
  match rhs.body.blocks with
  | [rhsBlk] =>
      let rhsOpFlat  := rhs.boundary.operands.foldl (fun acc (_, vs) => acc ++ vs) []
      let rhsResFlat := rhs.boundary.results.foldl (fun acc (_, vs) => acc ++ vs) []
      if rhsOpFlat.length != hOps.length || rhsResFlat.length != hRes.length then none
      else
        let vmap := rhsOpFlat.zip hOps ++ rhsResFlat.zip hRes
        let bodyNodes := rhsBlk.patternNodes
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
    let t ← n.inferSingleResult? types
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

/-- Both sides of an ordinary rewrite use the same actual positions. -/
def GraphRewrite.pinsMatch (rw : GraphRewrite) (ins outs : List ValueId)
    (typeOf : ValueId → Option Term) : Bool :=
  [rw.lhs.boundary, rw.rhs.boundary].all fun b => b.pinsMatch ins outs typeOf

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
  guard (rw.pinsMatch operands results ((types ++ host.boundary.typeEvidence).lookup ·))
  let nodes ← GraphRewrite.spliceMatchedRHS rw.rhs (freshPrefix host "rw") blk.nodes indices ins outs rw.propTransforms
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
          Producer.admissible host cand types types && hostEffectsOK host cand false && boundary != .reject then
        { pathVerdict := Verdict.and before.verdict
            (Verdict.and check.verdict (Verdict.and wf.verdict boundary))
          applied := true, rewrittenHost := some cand, rewriteReport := check, wfReport := some wf }
      else
        let pending := Producer.pending host cand types
        let msg := if !pending.isEmpty then "a retained use needs the original producer"
                   else if !hostEffectsOK host cand false then "rewrite violates host escape or effect contract"
                   else if boundary == .reject then "rewrite violates the host boundary contract"
                   else "ill-formed or inconsistent host"
        { failure with
          wfReport := some wf, error? := some msg, pendingOrigins := pending
          pathVerdict := if pending.isEmpty then .reject else .unknown }

theorem applyGraphRewrite_producers {host rw i j k ins outs types result}
    (h : (applyGraphRewrite host rw i j k ins outs types).rewrittenHost = some result) :
    ∀ ρ, satCore ρ (host.instanceFormula types).core →
      Producer.Stable host.originTypes (Producer.view host) (Producer.view result) ρ := by
  unfold applyGraphRewrite at h
  dsimp only at h
  iterate 3 split at h <;> try contradiction
  rename_i commit
  cases h
  simp only [Bool.and_eq_true] at commit
  exact (Producer.admissible_sound commit.1.1.2).2

#print axioms applyGraphRewrite_producers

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
    have after := CompositeDef.passesConstraints_spec _ _ (Producer.admissible_sound ha).1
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

end Essence
