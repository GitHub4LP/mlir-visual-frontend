module

public import Essence.Morphism.Execution
public import Essence.Morphism.Rewrite.Apply
import Essence.MetaTheory.Scope

/-! Schedule checked rewrites and erasures. Track the committed path separately from the stopping reason. -/

public section

namespace Essence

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
  guard (rw.pinsMatch rw.lhs.boundary.entryValues rw.lhs.boundary.resultValues typeOf)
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
    -- The concrete host must bind the new demands or already require them.
    -- The candidate still passes both formation and contextFrame.
    else if !report.sitePremises.isEmpty then some { rule := rw, verdict := .unknown, types }
    else if rw.needsInstance report types then some { rule := rw, verdict := .unknown, types, requireModel := true }
    else none).mergeSort (fun a b => a.rule.benefit >= b.rule.benefit)

private def rejectedRewrites (rules : List GraphRewrite) (types : List (ValueId × Term)) : List String :=
  (rules.filter fun rw =>
    let report := checkGraphRewrite rw
    !report.valid && (report.sitePremises.isEmpty && !rw.needsInstance report types)).map (·.name)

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
      let nodes ← GraphRewrite.spliceMatchedRHS rw.rhs (stepTag ++ "_" ++ rw.name) blkNodes indices ops res rw.propTransforms
      return ({ name := rw.name, verdict, instanceOK := rw.pinsMatch ops res (types.lookup ·) }, nodes)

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
          Producer.admissible cur cand types evidence && hostEffectsOK cur cand rname.contextualRedirect &&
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
        exact ⟨rfl, hw, hi, (CompositeDef.passesConstraints_spec _ _ (Producer.admissible_sound hc).1).1, he,
          CompositeDef.contextVerdict_sound _ _ _ _⟩
      · exact pickFirstWFCandidate_wf cur types rest rname cand candWF h

/-- Structured report returned by the Lean 4 Greedy Pattern Rewrite Driver. -/
structure GreedyRewriteReport where
  pendingOrigins : List (String × Producer.Change) := []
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

private def candidatesFor (rules : List ScheduledRewrite) (enableDCE : Bool)
    (step : Nat) (cur : CompositeDef) (generated : List (ValueId × Term)) :=
  let pfx := if rules.isEmpty then "" else freshPrefix cur s!"g{step}"
  let ready := rules.map fun r => { r with types := generated ++ r.types ++ cur.boundary.typeEvidence, pfx }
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
                pendingOrigins := cands.flatMap fun (s, body) =>
                  let out := redirectResults { cur with body } s.redirects
                  (Producer.pending cur out (applied.generatedTypes ++ applied.initialTypes)).map (s.name, ·)
                converged := false, stepsApplied := step, appliedRules := applied.names,
                generatedTypes := applied.generatedTypes, pathVerdict := applied.verdict,
                rejectedRules := rejected, host := cur, wfReport := curWF }

/-- **Pure Lean 4 Certified Greedy Fixed-Point Rewrite Driver (`runGreedyRewrites`)**:
    1. Checks each rule, requiring a concrete model for conditional root replacements;
    2. Iteratively matches & rewrites subgraphs across arbitrary nested regions (plus optional
       certified dead pure operation elimination) up to `maxSteps` until fixed-point convergence;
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

/-- No certified rewrite or enabled DCE candidate remains at the reported host. -/
def GreedyRewriteReport.Quiescent (rep : GreedyRewriteReport) (rules : List GraphRewrite)
    (enableDCE : Bool) (types : List (ValueId × Term)) : Prop :=
  candidatesFor (checkedRewrites rules types) enableDCE rep.stepsApplied rep.host rep.generatedTypes = []

theorem runGreedyRewrites_converged_no_matches (host : CompositeDef) (rules : List GraphRewrite)
    (enableDCE : Bool) (maxSteps : Nat) (types : List (ValueId × Term) := [])
    (hconv : (runGreedyRewrites host rules enableDCE maxSteps types).converged = true) :
    (runGreedyRewrites host rules enableDCE maxSteps types).Quiescent rules enableDCE types := by
  unfold GreedyRewriteReport.Quiescent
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
