module

public import Essence.Morphism.RewriteContract
public import Essence.Morphism.Types
import all Essence.Morphism.Types
import Essence.MetaTheory.Scope

/-! Certify graph replacement under a boundary correspondence. -/

public section

namespace Essence

/-- A unified `Graph₁ ⟹_τ Graph₂` morphism unifying:
    - `Op ↔ Graph` (mutual refinement with identity boundary),
    - `Graph ⟹ Graph` (local rewrite/canonicalization with identity boundary),
    - `Graph ⟹_τ Graph` (multi-level Dialect/Type Conversion with `1:1`, `1:N`, or `0:1` expansion).
    When `typeConverter? = some τ` is attached, `τ` directly drives boundary derivation
    (if `boundary.operandArities`/`resultArities` are omitted) and consistency checking! -/
structure GraphMorphism where
  name           : String
  lhs            : CompositeDef
  rhs            : CompositeDef
  boundary       : BoundaryMorphism
  /-- Instance evidence for newly generated values only. -/
  rhsTypes       : List (ValueId × Term) := []
  typeConverter? : Option TypeConverterSpec := none
  rounds         : Nat := 8
  propTransforms : List PropTransform := []
  deriving Repr

/-- Resolve the effective `BoundaryMorphism` for `gm`: if `gm.typeConverter? = some τ`
    and explicit arities were not manually provided, derive the boundary directly from `τ`
    applied to `dL`'s derived operand/result port domains. -/
@[expose] def GraphMorphism.effectiveBoundary (gm : GraphMorphism) (dL : DerivedComposite) :
    BoundaryMorphism :=
  match gm.typeConverter? with
  | some τ =>
      if gm.boundary.operandArities.isEmpty && gm.boundary.resultArities.isEmpty && !τ.rules.isEmpty then
        let lhsOpDoms  := dL.schema.operands.map fun s => (s.elemVar?.map (lookupPortDomain dL.schema.formula.core)).getD .any
        let lhsResDoms := dL.schema.results.map  fun s => (s.elemVar?.map (lookupPortDomain dL.schema.formula.core)).getD .any
        let b := gm.boundary
        let inferred := τ.induceBoundary lhsOpDoms lhsResDoms b.allowedAddedEffects b.allowWeakerSpec
        if b.createdOperands.isEmpty && b.createdResults.isEmpty then inferred else
          -- Converter domains describe linked positions only. Check them
          -- separately from any constraints on the entire RHS.
          { inferred with
            createdOperands := b.createdOperands, createdResults := b.createdResults
            targetOpDomains := b.targetOpDomains, targetResDomains := b.targetResDomains }
      else gm.boundary
  | none => gm.boundary

/-- Structured verification report for a `GraphMorphism`. -/
structure GraphMorphismReport where
  valid       : Bool
  verdict     : Verdict := .accept
  constraintVerdict : Verdict
  unmatchedCalls : List OpaquePred
  isIdentity  : Bool
  lhsWF       : Bool
  rhsWF       : Bool
  lhsUnsat    : Bool
  rhsUnsat    : Bool
  violations  : List RefinementViolation
  sitePremises : List EnvironmentUse := []
  deriving Repr

/-- An inconclusive core implication can be checked on a concrete match.
    Structural failures and refuted implications cannot be bypassed. -/
def GraphMorphismReport.canSpecialize (r : GraphMorphismReport) : Bool :=
  !r.isIdentity && !r.valid && r.lhsWF && r.rhsWF && !r.lhsUnsat && !r.rhsUnsat &&
    r.violations.isEmpty && r.constraintVerdict == .unknown

/-- Scheduling never changes the generic certificate. -/
def GraphMorphismReport.schedulable (r : GraphMorphismReport) : Bool :=
  r.valid || r.canSpecialize || !r.sitePremises.isEmpty

/-- Effect subsumption allowing explicitly licensed `EffectKind`s (e.g., `[.alloc]` or `[.read]`
    for bufferization morphisms). When `allowed = []`, reduces identically to `effectSetSubsumes`. -/
def effectSetSubsumesWithAllowed (actual claimed : EffectSet) (allowed : List EffectKind) : Bool :=
  if allowed.isEmpty then effectSetSubsumes actual claimed
  else
    match actual, claimed with
    | _, .unknown => true
    | .unknown, .known _ => false
    | .known a, .known c => a.all fun e => c.contains e || allowed.contains e.kind

/-- Certify that every declared target port domain in `doms` contains the corresponding
    RHS port domain derived in `core`, using `portDomainRefines` (0 `sorryAx`). -/
def checkTargetDomains (core : List Constraint) (slots : List PortSlot)
    (doms : List TermConstraint) (kind : String) : List RefinementViolation :=
  if doms.isEmpty then []
  else if doms.length != slots.length then
    [{ dimension := "target_domains",
       message := s!"{kind} target domain count ({doms.length}) mismatches RHS {kind} slots ({slots.length})" }]
  else
    (slots.zip doms).filterMap fun (slot, tgtDom) =>
      match slot.elemVar? with
      | some dv =>
          let rDom := lookupPortDomain core dv
          if portDomainRefines core [] rDom tgtDom then none
          else some { dimension := "target_domains",
                      message := s!"RHS {kind} '{slot.name}' domain is not contained in declared target domain" }
      | none =>
          if tgtDom == .any then none
          else some { dimension := "target_domains",
                      message := s!"RHS variadic {kind} '{slot.name}' cannot certify non-any single target domain" }

@[expose] def Tau.targetIndices {src tgt} (τ : Tau src tgt) (side : PortSide) (i : Nat) : List Nat :=
  τ.links.filterMap fun (p, q) => if p == ⟨side, i⟩ then some q.index else none

/-- Read the same ordered links in the checker and the materializer. The
    second component says whether the host value itself is reused. -/
@[expose] def Tau.route {src tgt} (τ : Tau src tgt) (side : PortSide) (i : Nat)
    (mask : List Bool) (changesTypes : Bool) : List Nat × Bool :=
  let js := τ.targetIndices side i
  (js, js.length == 1 && !(mask[i]?.getD (changesTypes || τ.created.isEmpty)))

/-- Keep all constraints on both sides. A non-identity correspondence
    compares the jointly retained ports, including their ordered ranges.
    Retyped and private ports still need a witness in the target formula. -/
@[expose] def BoundaryMorphism.contracts {src tgt} (b : BoundaryMorphism) (τ : Tau src tgt)
    (lhs rhs : OpSchema) : BoundaryContract × BoundaryContract :=
  let uses := rhs.mechanisms.symbol.symbolUses
  if b.isIdentity lhs.operands.length lhs.results.length then
    (lhs.contractOn uses, rhs.contract)
  else
    let direct (side : PortSide) (mask : List Bool) (xs ys : List PortSlot) :=
      xs.zipIdx.filterMap fun (x, i) => do
        let ([j], true) := τ.route side i mask b.changesTypes | none
        let y ← ys[j]?
        -- Compare scalar aliases only when both sides provide them.
        if x.elemVar?.isSome && y.elemVar?.isSome then return (x, y)
        return ({ x with elemVar? := none }, { y with elemVar? := none })
    let pairs := direct .input b.operandCastMask lhs.operands rhs.operands ++
      direct .output b.resultCastMask lhs.results rhs.results
    (lhs.contractOn uses (pairs.map Prod.fst), rhs.contractOn uses (pairs.map Prod.snd))

@[expose] def GraphMorphism.contracts (gm : GraphMorphism) : BoundaryContract × BoundaryContract :=
  let lhs := deriveComposite gm.lhs gm.rounds
  let rhs := deriveComposite gm.rhs gm.rounds
  let b := gm.effectiveBoundary lhs
  b.contracts (b.toTau gm.lhs.boundary gm.rhs.boundary) lhs.schema rhs.schema

@[expose] def GraphMorphism.agrees (gm : GraphMorphism) (ρ σ : Env) : Prop :=
  gm.contracts.1.observe ρ = gm.contracts.2.observe σ

/-- The converter constrains only linked targets, in group order. A manual
    arity cannot bypass a converter's domain requirements. -/
def TypeConverterSpec.boundaryChecks {src tgt} (tc : TypeConverterSpec)
    (lhs rhs : OpSchema) (τ : Tau src tgt) : List (Verdict × RefinementViolation) :=
  let dom := fun (schema : OpSchema) (slot : PortSlot) =>
    (slot.elemVar?.map (lookupPortDomain schema.formula.core)).getD .any
  let checkSide (kind : String) (side : PortSide) (fromSlots toSlots : List PortSlot) :
      List (Verdict × RefinementViolation) :=
    fromSlots.zipIdx.flatMap fun (slot, i) =>
      match matchTypeConversionMany tc.rules (dom lhs slot) with
      | none => []
      | some expected =>
        let indices := τ.targetIndices side i
        if indices.length != expected.length then
          [(Verdict.reject, { dimension := "type_converter", message := s!"{kind} port {i} disagrees with converter arity" })]
        else (indices.zip expected).map fun (j, d) =>
          let actual := (toSlots[j]?.map (dom rhs)).getD .any
          let msg := s!"RHS {kind} {j} conflicts with converter target for source {i}"
          (domainAgreementVerdict actual d, { dimension := "target_domains", message := msg })
  checkSide "operand" .input lhs.operands rhs.operands ++
  checkSide "result" .output lhs.results rhs.results

/-- Certified checker for a general `GraphMorphism`:
    - When `boundary` is `1:1` same-type identity (`τ = id`), reduces identically to `checkGraphRewrite`
      (full 7-family + port-domain + cross-port relational refinement).
    - For general `1:1` cross-type, `1:N`, or `0:1` boundaries, enforces deep WF, satisfiability,
      exact accounting of linked, dropped and created ports, `IsolatedFromAbove`, effect accounting
      (only explicitly licensed `allowedAddedEffects`), speculatability, and certified
      `targetOpDomains`/`targetResDomains` via `portDomainRefines`. -/
@[expose] def checkGraphMorphism (gm : GraphMorphism) : GraphMorphismReport :=
  let dL := deriveComposite gm.lhs gm.rounds
  let dR := deriveComposite gm.rhs gm.rounds
  let effB := gm.effectiveBoundary dL
  if effB.isIdentity dL.schema.operands.length dL.schema.results.length then
    let rep := checkGraphRewrite { name := gm.name, lhs := gm.lhs, rhs := gm.rhs, rounds := gm.rounds }
    { valid      := rep.valid
      verdict    := rep.verdict
      constraintVerdict := rep.refinement.constraintVerdict
      unmatchedCalls := rep.refinement.unmatchedCalls
      isIdentity := true
      lhsWF      := rep.lhsWF
      rhsWF      := rep.rhsWF
      lhsUnsat   := rep.lhsUnsat
      rhsUnsat   := rep.rhsUnsat
      violations := rep.refinement.violations
      sitePremises := rep.sitePremises }
  else
    let opLenOk  := effB.operandArities.length == dL.schema.operands.length
    let opSumOk  := effB.operandArities.sum + effB.createdOperands.length == dR.schema.operands.length
    let resLenOk := effB.resultArities.length == dL.schema.results.length
    let resSumOk := effB.resultArities.sum + effB.createdResults.length == dR.schema.results.length
    let τ := effB.toTau gm.lhs.boundary gm.rhs.boundary
    let tauOk := τ.verdict == .accept && effB.createdOperands.Nodup && effB.createdResults.Nodup
    let isoOk    := !(dL.schema.mechanisms.placement.isolatedFromAbove && !dR.schema.mechanisms.placement.isolatedFromAbove)
    let effOk    := effectSetSubsumesWithAllowed dR.schema.mechanisms.effect.effects
                      dL.schema.mechanisms.effect.effects effB.allowedAddedEffects
    let specOk   := effB.allowWeakerSpec ||
                      specLe dL.schema.mechanisms.effect.speculatability dR.schema.mechanisms.effect.speculatability
    let opDomViols  := checkTargetDomains dR.schema.formula.core dR.schema.operands effB.targetOpDomains "operand"
    let resDomViols := checkTargetDomains dR.schema.formula.core dR.schema.results effB.targetResDomains "result"
    let tcChecks := gm.typeConverter?.toList.flatMap (·.boundaryChecks dL.schema dR.schema τ)
    let tcViols := tcChecks.filterMap fun (v, issue) => if v == .reject then some issue else none
    let (src, tgt) := effB.contracts τ dL.schema dR.schema
    let comparison := src.compare tgt
    let constraintVerdict := comparison.verdict
    let failures := if constraintVerdict == .reject then
        { dimension := "constraints", message := "no target model for a retained boundary assignment" } :: tcViols
      else tcViols
    let viols : List RefinementViolation :=
      checkSlotGroups dL.schema.fixedGroups dR.schema.fixedGroups "property/region/successor" ++
      (if opLenOk then [] else [{ dimension := "boundary", message := "operandArities length mismatch with LHS" }]) ++
      (if opSumOk then [] else [{ dimension := "boundary", message := "linked and created operand counts mismatch RHS" }]) ++
      (if resLenOk then [] else [{ dimension := "boundary", message := "resultArities length mismatch with LHS" }]) ++
      (if resSumOk then [] else [{ dimension := "boundary", message := "linked and created result counts mismatch RHS" }]) ++
      (if tauOk then [] else [{ dimension := "tau", message := "BoundaryMorphism does not induce an accepted relational Tau correspondence" }]) ++
      (if isoOk then [] else [{ dimension := "placement", message := "RHS loses IsolatedFromAbove" }]) ++
      (if effOk then [] else [{ dimension := "effect", message := "RHS introduces unlicensed memory effects beyond LHS" }]) ++
      (if specOk then [] else [{ dimension := "speculatability", message := "RHS weakens speculatability" }]) ++
      opDomViols ++ resDomViols ++ failures
    let coreOK := constraintVerdict == .accept || src.coversCore tgt
    let ok := dL.wellFormed && dR.wellFormed && !dL.unsat && !dR.unsat && coreOK && viols.isEmpty
    let covered := dR.schema.requirements.all dL.schema.requirements.contains &&
      dR.schema.mechanisms.symbol.symbolUses.all dL.schema.mechanisms.symbol.symbolUses.contains
    -- A source-free input still needs a materialization at the match site.
    let checks := refinementVerdict viols.isEmpty (covered && effB.createdOperands.isEmpty &&
      tcChecks.all (·.1 == .accept) && constraintVerdict == .accept)
    { valid      := ok
      verdict    := Verdict.and (graphPairVerdict dL dR) checks
      constraintVerdict
      unmatchedCalls := comparison.unmatchedCalls
      isIdentity := false
      lhsWF      := dL.wellFormed
      rhsWF      := dR.wellFormed
      lhsUnsat   := dL.unsat
      rhsUnsat   := dR.unsat
      violations := viols }

private theorem refinementVerdict_accept_right {x y : Bool} :
    refinementVerdict x y = .accept → y = true := by
  cases x <;> cases y <;> decide

/-- Generic execution requires a witness for the modeled constraints
    even when an external verifier remains open. -/
theorem checkGraphMorphism_core_sound (gm : GraphMorphism)
    (ok : (checkGraphMorphism gm).valid = true) :
    gm.contracts.1.CoreEntails gm.contracts.2 := by
  unfold checkGraphMorphism at ok
  unfold GraphMorphism.contracts
  dsimp only at ok ⊢
  split at ok
  · rename_i same
    simp only [BoundaryMorphism.contracts, same, ↓reduceIte]
    exact checkGraphRewrite_core_sound
      { name := gm.name, lhs := gm.lhs, rhs := gm.rhs, rounds := gm.rounds } ok
  · have core := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
    rw [Bool.or_eq_true, beq_iff_eq] at core
    exact core.elim (fun h => (BoundaryContract.check_accept _ _ h).core)
      (BoundaryContract.coversCore_sound _ _)

/-- A single witness transfers the complete formula on the observed
    boundary for both rewrites and conversions. -/
theorem checkGraphMorphism_transfers (gm : GraphMorphism)
    (ok : (checkGraphMorphism gm).verdict = .accept) :
    (deriveComposite gm.lhs gm.rounds).schema.formula.Transfers
      (deriveComposite gm.rhs gm.rounds).schema.formula gm.agrees id := by
  unfold checkGraphMorphism at ok
  unfold GraphMorphism.agrees GraphMorphism.contracts
  dsimp only at ok ⊢
  split at ok
  · rename_i same
    simp only [BoundaryMorphism.contracts, same, ↓reduceIte]
    exact (checkGraphRewrite_verdict_accept_sound _ ok).2
  · rename_i general
    have checks := refinementVerdict_accept_right (Verdict.and_accept_iff.mp ok).2
    simp only [Bool.and_eq_true, beq_iff_eq] at checks
    have law := BoundaryContract.check_accept _ _ checks.2
    simp only [BoundaryMorphism.contracts, general] at law ⊢
    exact law

theorem checkGraphMorphism_verdict_reject_iff (gm : GraphMorphism) :
    let r := checkGraphMorphism gm
    r.verdict = .reject ↔
      (r.lhsWF && r.rhsWF && !r.lhsUnsat && !r.rhsUnsat) = false ∨
      (if r.isIdentity then
        (checkSchemaRefinement (deriveComposite gm.lhs gm.rounds).schema
          (deriveComposite gm.rhs gm.rounds).schema).verdict = .reject
      else r.violations.isEmpty = false) := by
  unfold checkGraphMorphism
  dsimp only
  split
  · exact checkGraphRewrite_verdict_reject_iff _
  · simp only [Verdict.and_reject_iff, graphPairVerdict_reject_iff, refinementVerdict_reject_iff,
      Bool.false_eq_true, ↓reduceIte]

theorem checkGraphMorphism_verdict_accept_valid (gm : GraphMorphism)
    (hacc : (checkGraphMorphism gm).verdict = .accept) :
    (checkGraphMorphism gm).valid = true := by
  have hn : ¬ (checkGraphMorphism gm).verdict = .reject := by rw [hacc]; decide
  have hr := checkGraphMorphism_verdict_reject_iff gm
  dsimp only at hr
  rw [hr] at hn
  unfold checkGraphMorphism at hacc hn ⊢
  dsimp only at hacc hn ⊢
  split at hacc
  · rename_i hid
    simp only [hid, ↓reduceIte]
    exact (checkGraphRewrite_verdict_accept_sound _ hacc).1
  · rename_i hid
    simp only [hid, ↓reduceIte, Bool.false_eq_true, not_or] at hn ⊢
    have ok (x : Bool) (h : ¬ x = false) : x = true := by simpa using h
    have checks := refinementVerdict_accept_right (Verdict.and_accept_iff.mp hacc).2
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true]
    exact ⟨⟨ok _ hn.1, Or.inl (Bool.and_eq_true_iff.mp checks).2⟩, ok _ hn.2⟩

/-- The non-identity driver can only schedule complete, disjoint correspondences. -/
theorem checkGraphMorphism_tau (gm : GraphMorphism) (ok : (checkGraphMorphism gm).valid = true)
    (general : (checkGraphMorphism gm).isIdentity = false) :
    let b := gm.effectiveBoundary (deriveComposite gm.lhs gm.rounds)
    (b.toTau gm.lhs.boundary gm.rhs.boundary).Accepted ∧
      b.createdOperands.Nodup ∧ b.createdResults.Nodup := by
  unfold checkGraphMorphism at ok general
  dsimp only at ok general ⊢
  split at ok
  · rename_i h
    simp [h] at general
  · simp only [Bool.and_eq_true, List.isEmpty_iff, List.append_eq_nil_iff] at ok
    have tau := ok.2.1.1.1.1.1.1.2
    split at tau
    · rename_i h
      simp only [beq_iff_eq, decide_eq_true_eq] at h
      exact ⟨(Tau.verdict_accept_iff _).mp h.1.1, h.1.2, h.2⟩
    · contradiction

/-- **Theorem 9a (Identity Boundary Reduction)**:
    When a `GraphMorphism` uses the `1:1` identity boundary (`τ = id`), `checkGraphMorphism`
    reduces identically to `checkGraphRewrite`. -/
theorem graphMorphism_id_reduces_to_rewrite (rw : GraphRewrite) :
    let dL := deriveComposite rw.lhs rw.rounds
    let gm : GraphMorphism :=
      { name     := rw.name
        lhs      := rw.lhs
        rhs      := rw.rhs
        boundary := BoundaryMorphism.identity dL.schema.operands.length dL.schema.results.length
        rounds   := rw.rounds }
    (checkGraphMorphism gm).valid = (checkGraphRewrite rw).valid := by
  dsimp only
  simp [checkGraphMorphism, GraphMorphism.effectiveBoundary, BoundaryMorphism.isIdentity, BoundaryMorphism.identity, checkGraphRewrite, checkDerivedRewrite]

/-- **Theorem 9b (Unified `GraphMorphism` Soundness across `1:1`, `1:N`, and `0:1`)**:
    Whenever `checkGraphMorphism gm` succeeds, both `lhs` and `rhs` are deeply well-formed,
    `IsolatedFromAbove` is preserved or strengthened, and whenever no extra effects or
    speculatability weakening are licensed, `Pure` is preserved or strengthened. -/
theorem checkGraphMorphism_sound (gm : GraphMorphism)
    (hok : (checkGraphMorphism gm).valid = true) :
    let dL := deriveComposite gm.lhs gm.rounds
    let dR := deriveComposite gm.rhs gm.rounds
    let effB := gm.effectiveBoundary dL
    (checkCompositeWF gm.lhs = true ∧ checkCompositeWF gm.rhs = true) ∧
    (effB.allowedAddedEffects = [] → effB.allowWeakerSpec = false →
      dL.schema.mechanisms.isPure = true → dR.schema.mechanisms.isPure = true) ∧
    (dL.schema.mechanisms.placement.isolatedFromAbove = true →
      dR.schema.mechanisms.placement.isolatedFromAbove = true) := by
  dsimp only
  unfold checkGraphMorphism at hok
  cases hid : (gm.effectiveBoundary (deriveComposite gm.lhs gm.rounds)).isIdentity
      (deriveComposite gm.lhs gm.rounds).schema.operands.length
      (deriveComposite gm.lhs gm.rounds).schema.results.length with
  | true =>
      simp only [hid, ↓reduceIte] at hok
      have hs := checkGraphRewrite_sound
        { name := gm.name, lhs := gm.lhs, rhs := gm.rhs, rounds := gm.rounds } hok
      exact ⟨hs.1, fun _ _ hp => hs.2.1 hp, hs.2.2.1⟩
  | false =>
      simp only [hid, Bool.false_eq_true, ↓reduceIte] at hok
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff, List.append_eq_nil_iff] at hok
      rcases hok with ⟨⟨⟨⟨⟨hlhsWF, hrhsWF⟩, _⟩, _⟩, _⟩, hviols⟩
      have hiso := hviols.1.1.1.1.1.2
      have heff := hviols.1.1.1.1.2
      have hspec := hviols.1.1.1.2
      refine ⟨⟨(diagnoseCompositeWF_sound _ hlhsWF).1, (diagnoseCompositeWF_sound _ hrhsWF).1⟩, ?_, ?_⟩
      · intro hnoEff hnoSpec hup
        have heffT : effectSetSubsumes (deriveComposite gm.rhs gm.rounds).schema.mechanisms.effect.effects
            (deriveComposite gm.lhs gm.rounds).schema.mechanisms.effect.effects = true := by
          rw [hnoEff] at heff
          simp only [effectSetSubsumesWithAllowed, List.isEmpty_nil, ↓reduceIte] at heff
          cases hc : effectSetSubsumes _ _ <;> simp [hc] at heff ⊢
        have hspecT : specLe (deriveComposite gm.lhs gm.rounds).schema.mechanisms.effect.speculatability
            (deriveComposite gm.rhs gm.rounds).schema.mechanisms.effect.speculatability = true := by
          rw [hnoSpec, Bool.false_or] at hspec
          cases hc : specLe _ _ <;> simp [hc] at hspec ⊢
        simp only [Mechanisms.isPure, EffectMech.isPure, Bool.and_eq_true, _root_.beq_iff_eq] at hup ⊢
        rcases hup with ⟨hemp, hsp⟩
        constructor
        · cases hue : (deriveComposite gm.lhs gm.rounds).schema.mechanisms.effect.effects with
          | unknown => simp [hue, EffectSet.isEmpty] at hemp
          | known ues =>
              cases ues with
              | cons _ _ => simp [hue, EffectSet.isEmpty] at hemp
              | nil =>
                  cases hde : (deriveComposite gm.rhs gm.rounds).schema.mechanisms.effect.effects with
                  | unknown => simp [hue, hde, effectSetSubsumes] at heffT
                  | known des =>
                      cases des with
                      | nil => rfl
                      | cons _ _ => simp [hue, hde, effectSetSubsumes] at heffT
        · rw [hsp] at hspecT
          cases hds : (deriveComposite gm.rhs gm.rounds).schema.mechanisms.effect.speculatability <;>
            simp [hds, specLe] at hspecT ⊢
      · intro hli
        cases hri : (deriveComposite gm.rhs gm.rounds).schema.mechanisms.placement.isolatedFromAbove
        · simp [hli, hri] at hiso
        · rfl

/-- **Theorem 9c (Effect-Accounting Soundness for Dialect Conversions)**:
    Whenever `checkGraphMorphism gm` succeeds and both sides have known `EffectSet`s,
    EVERY effect `e` present in `derive(rhs)` is EITHER already present in `derive(lhs)`
    OR explicitly licensed in `(gm.effectiveBoundary dL).allowedAddedEffects`. No unlicensed side effect
    (e.g., an undeclared `MemWrite` or `MemFree`) can sneak past certification! -/
theorem checkGraphMorphism_effects_sound (gm : GraphMorphism)
    (hok : (checkGraphMorphism gm).valid = true)
    (lEffs rEffs : List EffectInstance)
    (hL : (deriveComposite gm.lhs gm.rounds).schema.mechanisms.effect.effects = .known lEffs)
    (hR : (deriveComposite gm.rhs gm.rounds).schema.mechanisms.effect.effects = .known rEffs) :
    ∀ e ∈ rEffs, e ∈ lEffs ∨ e.kind ∈ (gm.effectiveBoundary (deriveComposite gm.lhs gm.rounds)).allowedAddedEffects := by
  unfold checkGraphMorphism at hok
  cases hid : (gm.effectiveBoundary (deriveComposite gm.lhs gm.rounds)).isIdentity
      (deriveComposite gm.lhs gm.rounds).schema.operands.length
      (deriveComposite gm.lhs gm.rounds).schema.results.length with
  | true =>
      simp only [hid, ↓reduceIte] at hok
      unfold checkGraphRewrite checkDerivedRewrite at hok
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hok
      have href := hok.2
      have heffT := checkSchemaRefinement_effects_sound _ _ href
      rw [hR, hL] at heffT
      simp only [effectSetSubsumes, List.all_eq_true, List.contains_iff_mem] at heffT
      intro e he
      exact Or.inl (heffT e he)
  | false =>
      simp only [hid, Bool.false_eq_true, ↓reduceIte] at hok
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff, List.append_eq_nil_iff] at hok
      have heff := hok.2.1.1.1.1.2
      have heffT : effectSetSubsumesWithAllowed (deriveComposite gm.rhs gm.rounds).schema.mechanisms.effect.effects
          (deriveComposite gm.lhs gm.rounds).schema.mechanisms.effect.effects
          (gm.effectiveBoundary (deriveComposite gm.lhs gm.rounds)).allowedAddedEffects = true := by
        cases hc : effectSetSubsumesWithAllowed _ _ _ <;> simp [hc] at heff ⊢
      rw [hR, hL] at heffT
      unfold effectSetSubsumesWithAllowed at heffT
      split at heffT
      · simp only [effectSetSubsumes, List.all_eq_true, List.contains_iff_mem] at heffT
        intro e he
        exact Or.inl (heffT e he)
      · simp only [List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at heffT
        exact heffT

private theorem checkTargetDomains_nil_sound (core : List Constraint) (slots : List PortSlot)
    (doms : List TermConstraint) (kind : String)
    (hnil : checkTargetDomains core slots doms kind = []) :
    ∀ slot tgtDom dv,
      (slot, tgtDom) ∈ slots.zip doms →
      slot.elemVar? = some dv →
      ∀ ρ, satCore ρ core →
        ∃ ρ', ρ'.tVal = ρ.tVal ∧ ρ'.rVal = ρ.rVal ∧ satTermC ρ' (ρ.tVal dv) tgtDom := by
  intro slot tgtDom dv hmem hdv ρ hsat
  unfold checkTargetDomains at hnil
  by_cases hemp : doms.isEmpty
  · have hdnil : doms = [] := List.isEmpty_iff.mp hemp
    subst hdnil
    simp at hmem
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hnil
    by_cases hlen : (doms.length != slots.length) = true
    · simp only [hlen, ↓reduceIte] at hnil
      cases hnil
    · simp only [hlen, Bool.false_eq_true, ↓reduceIte] at hnil
      have href : portDomainRefines core [] (lookupPortDomain core dv) tgtDom = true := by
        cases hr : portDomainRefines core [] (lookupPortDomain core dv) tgtDom with
        | true => rfl
        | false =>
            exfalso
            have hv : { dimension := "target_domains",
                        message := s!"RHS {kind} '{slot.name}' domain is not contained in declared target domain" : RefinementViolation } ∈
                (slots.zip doms).filterMap (fun (slot, tgtDom) =>
                  match slot.elemVar? with
                  | some dv =>
                      let rDom := lookupPortDomain core dv
                      if portDomainRefines core [] rDom tgtDom then none
                      else some { dimension := "target_domains",
                                  message := s!"RHS {kind} '{slot.name}' domain is not contained in declared target domain" }
                  | none =>
                      if tgtDom == .any then none
                      else some { dimension := "target_domains",
                                  message := s!"RHS variadic {kind} '{slot.name}' cannot certify non-any single target domain" }) := by
              rw [List.mem_filterMap]
              refine ⟨(slot, tgtDom), hmem, ?_⟩
              simp [hdv, hr]
            rw [hnil] at hv
            cases hv
      unfold portDomainRefines at href
      obtain ⟨σ, hw⟩ := Option.isSome_iff_exists.mp href
      have hdom := lookupPortDomain_sound ρ core dv hsat
      obtain ⟨ρ', ht, hr', hsat', _⟩ := portDomainRefines_sound core [] (lookupPortDomain core dv) tgtDom σ hw ρ hsat (ρ.tVal dv) hdom
      exact ⟨ρ', ht, hr', hsat'⟩

/-- **Theorem 9d (Certified Target-Domain Soundness for `TypeConverter` Morphisms)**:
    Whenever `checkGraphMorphism gm` succeeds, EVERY RHS operand port constrained by
    `gm.boundary.targetOpDomains` and EVERY RHS result port constrained by
    `gm.boundary.targetResDomains` is semantically contained in its declared target
    domain under EVERY model `ρ` of `derive(rhs)`! -/
theorem checkGraphMorphism_targetDomains_sound (gm : GraphMorphism)
    (hok : (checkGraphMorphism gm).valid = true) :
    let dL := deriveComposite gm.lhs gm.rounds
    let dR := deriveComposite gm.rhs gm.rounds
    let effB := gm.effectiveBoundary dL
    (∀ slot tgtDom dv,
      (slot, tgtDom) ∈ dR.schema.operands.zip effB.targetOpDomains →
      slot.elemVar? = some dv →
      ∀ ρ, satCore ρ dR.schema.formula.core →
        ∃ ρ', ρ'.tVal = ρ.tVal ∧ ρ'.rVal = ρ.rVal ∧ satTermC ρ' (ρ.tVal dv) tgtDom) ∧
    (∀ slot tgtDom dv,
      (slot, tgtDom) ∈ dR.schema.results.zip effB.targetResDomains →
      slot.elemVar? = some dv →
      ∀ ρ, satCore ρ dR.schema.formula.core →
        ∃ ρ', ρ'.tVal = ρ.tVal ∧ ρ'.rVal = ρ.rVal ∧ satTermC ρ' (ρ.tVal dv) tgtDom) := by
  dsimp only
  unfold checkGraphMorphism at hok
  cases hid : (gm.effectiveBoundary (deriveComposite gm.lhs gm.rounds)).isIdentity
      (deriveComposite gm.lhs gm.rounds).schema.operands.length
      (deriveComposite gm.lhs gm.rounds).schema.results.length with
  | true =>
      unfold BoundaryMorphism.isIdentity at hid
      simp only [Bool.and_eq_true, List.isEmpty_iff] at hid
      have h1 : (gm.effectiveBoundary (deriveComposite gm.lhs gm.rounds)).targetOpDomains = [] := hid.1.1.1.1.1.2
      have h2 : (gm.effectiveBoundary (deriveComposite gm.lhs gm.rounds)).targetResDomains = [] := hid.1.1.1.1.2
      rw [h1, h2]
      constructor <;> (intro _ _ _ hm; simp at hm)
  | false =>
      simp only [hid, Bool.false_eq_true, ↓reduceIte] at hok
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff, List.append_eq_nil_iff] at hok
      exact ⟨checkTargetDomains_nil_sound _ _ _ _ hok.2.1.1.2,
             checkTargetDomains_nil_sound _ _ _ _ hok.2.1.2⟩

end Essence
