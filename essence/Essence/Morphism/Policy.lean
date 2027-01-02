module

public import Essence.Morphism.Conversion
public import Essence.Morphism.Nodes
public import Essence.Morphism.Types
import Essence.Unify.MeetSpec

/-! Evaluate conversion target policies and check the chosen conversion mode. -/

public section

namespace Essence

/-- All boundary SSA values attached to `n`: operands, results, and entry block args
    of immediately owned regions (e.g. `scf.if` results, `scf.for`/`linalg.generic` block args). -/
def nodeBoundaryVals (n : IRNode) : List ValueId :=
  let regEntryArgs := n.regions.foldl (fun acc r =>
    match r.blocks.head? with
    | some b => acc ++ b.args
    | none   => acc) []
  nodeAllOperands n ++ nodeAllResults n ++ regEntryArgs

/-- Declarative, JSON-serializable MLIR `DynamicallyLegal` predicate evaluated in pure Lean 4
    against an `IRNode` and the kernel-inferred SSA value domain map `valDom`. -/
inductive DynamicLegalityPred where
  /-- Legal iff NO boundary SSA port value of the node has inferred domain subsumed by `forbidden`
      (e.g., `forbidPortDomain (.base "builtin" "tensor")` makes `scf.if` legal on `i32`
       and dynamically illegal on `tensor<...>`). -/
  | forbidPortDomain (forbidden : TermConstraint)
  /-- Legal iff EVERY boundary SSA port value of the node has inferred domain subsumed by `allowed`. -/
  | requirePortDomain (allowed : TermConstraint)
  /-- Legal iff the node is recursively `Pure` (`NoMemoryEffect ∧ AlwaysSpeculatable`). -/
  | requirePure
  /-- Conjunction of dynamic legality predicates. -/
  | allOf (preds : List DynamicLegalityPred)
  deriving Repr

/-- Target an explicit `opName` (e.g., `"scf.if"`) or an entire `dialect` (e.g., `"scf"`)
    with a declarative `DynamicLegalityPred`. -/
structure DynamicLegalityRule where
  opName?  : Option OpName      := none
  dialect? : Option DialectName := none
  pred     : DynamicLegalityPred
  deriving Repr

/-- MLIR Dialect Conversion mode:
    - `partialConv`: unlisted ops default to `.legal` (MLIR `applyPartialConversion`).
    - `fullConv`: closed-world target — unlisted ops default to `.illegal`
      (MLIR `applyFullConversion`), so any un-authorized op or residual cast fails legality. -/
inductive ConversionMode where
  | partialConv
  | fullConv
  deriving DecidableEq, Repr

mutual
/-- Evaluate a declarative `DynamicLegalityPred` against `(valDom, n)` in pure Lean 4. -/
def evalDynamicPred (valDom : ValueId → TermConstraint) (n : IRNode) : DynamicLegalityPred → Bool
  | .forbidPortDomain forbidden =>
      (nodeBoundaryVals n).all fun v => !termCSubsumes (valDom v) forbidden
  | .requirePortDomain allowed =>
      (nodeBoundaryVals n).all fun v => termCSubsumes (valDom v) allowed
  | .requirePure =>
      isNodeEffectivelyPure n
  | .allOf preds =>
      evalDynamicPredList valDom n preds
termination_by p => sizeOf p

def evalDynamicPredList (valDom : ValueId → TermConstraint) (n : IRNode) : List DynamicLegalityPred → Bool
  | [] => true
  | p :: ps => evalDynamicPred valDom n p && evalDynamicPredList valDom n ps
termination_by ps => sizeOf ps
end

/-- **Theorem 14 (`evalDynamicPred` Soundness)**:
    1. `forbidPortDomain` legal → NO boundary SSA port of `n` has inferred domain subsumed by `forbidden`.
    2. `requirePortDomain` legal → EVERY boundary SSA port of `n` semantically satisfies `allowed`
       under every model `(ρ, t)` of its inferred domain `valDom v`.
    3. `requirePure` legal → `n` is recursively `Pure` (`NoMemoryEffect ∧ AlwaysSpeculatable`)
       across all nested regions. -/
theorem evalDynamicPred_sound (valDom : ValueId → TermConstraint) (n : IRNode) :
    (∀ forbidden, evalDynamicPred valDom n (.forbidPortDomain forbidden) = true →
      ∀ v ∈ nodeBoundaryVals n, termCSubsumes (valDom v) forbidden = false) ∧
    (∀ allowed, evalDynamicPred valDom n (.requirePortDomain allowed) = true →
      ∀ v ∈ nodeBoundaryVals n, ∀ ρ t, satTermC ρ t (valDom v) → satTermC ρ t allowed) ∧
    (evalDynamicPred valDom n .requirePure = true →
      effectiveEffectsNode n = .known [] ∧
      effectiveSpecNode n = .always) := by
  refine ⟨?_, ?_, ?_⟩
  · intro forbidden h v hv
    simp only [evalDynamicPred, List.all_eq_true, Bool.not_eq_true'] at h
    exact h v hv
  · intro allowed h v hv ρ t hsat
    simp only [evalDynamicPred, List.all_eq_true] at h
    exact termCSubsumes_sound ρ t (valDom v) allowed (h v hv) hsat
  · intro h
    simp only [evalDynamicPred] at h
    exact (isNodeEffectivelyPure_iff n).mp h

mutual
/-- Three-valued Kleene evaluation of a `DynamicLegalityPred` against `(valDom, n)`:
    - `forbidPortDomain forbidden`:
      - `.reject` if some boundary port domain is subsumed by `forbidden` (definitely forbidden);
      - `.accept` if EVERY boundary port domain is provably disjoint from `forbidden`
        (`(meetTermC (valDom v) forbidden).isNone`, backed by `meetTermC_spec`);
      - `.unknown` otherwise (e.g. unconstrained `.any` or overlapping union `anyOf [tensor, i32]`).
    - `requirePortDomain allowed`:
      - `.accept` if EVERY boundary port domain is subsumed by `allowed`;
      - `.reject` if some boundary port domain is provably disjoint from `allowed`;
      - `.unknown` otherwise.
    - `requirePure`:
      - `.accept` if `isNodeEffectivelyPure n`;
      - `.unknown` if `effectiveEffectsNode n == .unknown` (unmodeled effects);
      - `.reject` otherwise (known non-empty effects or weaker speculatability).
    - `allOf preds`: Kleene conjunction (`Verdict.and`). -/
def evalDynamicPredVerdict (valDom : ValueId → TermConstraint) (n : IRNode) :
    DynamicLegalityPred → Verdict
  | .forbidPortDomain forbidden =>
      Verdict.all ((nodeBoundaryVals n).map fun v =>
        let vd := valDom v
        if termCSubsumes vd forbidden then .reject
        else if (meetTermC vd forbidden).isNone then .accept
        else .unknown)
  | .requirePortDomain allowed =>
      Verdict.all ((nodeBoundaryVals n).map fun v =>
        let vd := valDom v
        if termCSubsumes vd allowed then .accept
        else if (meetTermC vd allowed).isNone then .reject
        else .unknown)
  | .requirePure =>
      if isNodeEffectivelyPure n then .accept
      else if effectiveEffectsNode n == .unknown then .unknown
      else .reject
  | .allOf preds =>
      evalDynamicPredVerdictList valDom n preds
termination_by p => sizeOf p

def evalDynamicPredVerdictList (valDom : ValueId → TermConstraint) (n : IRNode) :
    List DynamicLegalityPred → Verdict
  | [] => .accept
  | p :: ps => Verdict.and (evalDynamicPredVerdict valDom n p) (evalDynamicPredVerdictList valDom n ps)
termination_by ps => sizeOf ps
end

/-- **Theorem 14b (`evalDynamicPredVerdict` Three-Valued Semantic Soundness)**:
    1. `forbidPortDomain forbidden = .accept` → EVERY boundary port `v` of `n` is semantically
       DISJOINT from `forbidden` (`∀ ρ t, satTermC ρ t (valDom v) → ¬ satTermC ρ t forbidden`);
    2. `forbidPortDomain forbidden = .reject` → SOME boundary port `v` of `n` semantically
       satisfies `forbidden` on every model of `valDom v`;
    3. `requirePortDomain allowed = .accept` → EVERY boundary port `v` of `n` semantically
       satisfies `allowed`;
    4. `requirePortDomain allowed = .reject` → SOME boundary port `v` of `n` is semantically
       DISJOINT from `allowed`;
    5. `requirePure = .accept` → `n` is recursively `Pure` (`NoMemoryEffect ∧ AlwaysSpeculatable`). -/
theorem evalDynamicPredVerdict_sound (valDom : ValueId → TermConstraint) (n : IRNode) :
    (∀ forbidden, evalDynamicPredVerdict valDom n (.forbidPortDomain forbidden) = .accept →
      ∀ v ∈ nodeBoundaryVals n, ∀ ρ t, satTermC ρ t (valDom v) → ¬ satTermC ρ t forbidden) ∧
    (∀ forbidden, evalDynamicPredVerdict valDom n (.forbidPortDomain forbidden) = .reject →
      ∃ v ∈ nodeBoundaryVals n, ∀ ρ t, satTermC ρ t (valDom v) → satTermC ρ t forbidden) ∧
    (∀ allowed, evalDynamicPredVerdict valDom n (.requirePortDomain allowed) = .accept →
      ∀ v ∈ nodeBoundaryVals n, ∀ ρ t, satTermC ρ t (valDom v) → satTermC ρ t allowed) ∧
    (∀ allowed, evalDynamicPredVerdict valDom n (.requirePortDomain allowed) = .reject →
      ∃ v ∈ nodeBoundaryVals n, ∀ ρ t, satTermC ρ t (valDom v) → ¬ satTermC ρ t allowed) ∧
    (evalDynamicPredVerdict valDom n .requirePure = .accept →
      effectiveEffectsNode n = .known [] ∧ effectiveSpecNode n = .always) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro forbidden hacc v hv ρ t hsat hforb
    simp only [evalDynamicPredVerdict, Verdict.all_accept_iff, List.mem_map] at hacc
    have h1 := hacc _ ⟨v, hv, rfl⟩
    split at h1
    · cases h1
    · split at h1
      · rename_i hnone
        have hm := (meetTermC_spec ρ t (valDom v) forbidden).mp ⟨hsat, hforb⟩
        cases hmeet : meetTermC (valDom v) forbidden with
        | none => rw [hmeet] at hm; exact hm
        | some m => rw [hmeet] at hnone; cases hnone
      · cases h1
  · intro forbidden hrej
    simp only [evalDynamicPredVerdict, Verdict.all_reject_iff, List.mem_map] at hrej
    rcases hrej with ⟨_, ⟨v, hv, rfl⟩, h1⟩
    split at h1
    · rename_i hsub
      exact ⟨v, hv, fun ρ t hsat => termCSubsumes_sound ρ t (valDom v) forbidden hsub hsat⟩
    · split at h1 <;> cases h1
  · intro allowed hacc v hv ρ t hsat
    simp only [evalDynamicPredVerdict, Verdict.all_accept_iff, List.mem_map] at hacc
    have h1 := hacc _ ⟨v, hv, rfl⟩
    split at h1
    · rename_i hsub
      exact termCSubsumes_sound ρ t (valDom v) allowed hsub hsat
    · split at h1 <;> cases h1
  · intro allowed hrej
    simp only [evalDynamicPredVerdict, Verdict.all_reject_iff, List.mem_map] at hrej
    rcases hrej with ⟨_, ⟨v, hv, rfl⟩, h1⟩
    split at h1
    · cases h1
    · split at h1
      · rename_i hnone
        refine ⟨v, hv, fun ρ t hsat hall => ?_⟩
        have hm := (meetTermC_spec ρ t (valDom v) allowed).mp ⟨hsat, hall⟩
        cases hmeet : meetTermC (valDom v) allowed with
        | none => rw [hmeet] at hm; exact hm
        | some m => rw [hmeet] at hnone; cases hnone
      · cases h1
  · intro hacc
    simp only [evalDynamicPredVerdict] at hacc
    split at hacc
    · rename_i hp; exact (isNodeEffectivelyPure_iff n).mp hp
    · split at hacc <;> cases hacc

/-- Declarative JSON-serializable `ConversionTarget` specification supporting
    static Legal/Illegal ops & dialects, `DynamicallyLegal` rules, Full/Partial mode,
    universal structural type conversions (via the first-class `TypeConverterSpec` `τ`),
    function signature conversion, and atomic rollback. -/
structure ConversionTargetSpec where
  legalDialects    : List DialectName         := []
  illegalDialects  : List DialectName         := []
  legalOps         : List OpName              := []
  illegalOps       : List OpName              := []
  dynamicRules     : List DynamicLegalityRule := []
  mode             : ConversionMode           := .partialConv
  typeConversions  : List TypeConversionRule  := []
  convertSignature : Bool                     := false
  atomic           : Bool                     := false
  deriving Repr

/-- View the target's `typeConversions` as the single first-class `TypeConverterSpec` (`τ`). -/
def ConversionTargetSpec.typeConverter (spec : ConversionTargetSpec) : TypeConverterSpec :=
  { rules := spec.typeConversions }

/-- Compile a declarative `ConversionTargetSpec` into a `ConversionTarget` backed by
    kernel-inferred value domains `valDom`.
    Precedence:
      1. `illegalOps` / `legalOps` / op-level `dynamicRules`
      2. `illegalDialects` / `legalDialects` / dialect-level `dynamicRules`
      3. `mode`: `.partialConv => .legal`, `.fullConv => .illegal`. -/
def ConversionTargetSpec.toConversionTargetWithDoms (spec : ConversionTargetSpec)
    (valDom : ValueId → TermConstraint) : ConversionTarget :=
  { legality := fun fullName =>
      if spec.illegalOps.contains fullName then .illegal
      else if spec.legalOps.contains fullName then .legal
      else
        match spec.dynamicRules.find? (fun r => r.opName? == some fullName) with
        | some rule => .dynamicallyLegal (fun n => evalDynamicPred valDom n rule.pred)
        | none =>
            let dialect := (fullName.splitOn ".").headD ""
            if spec.illegalDialects.contains dialect then .illegal
            else if spec.legalDialects.contains dialect then .legal
            else
              match spec.dynamicRules.find? (fun r => r.opName?.isNone && r.dialect? == some dialect) with
              | some rule => .dynamicallyLegal (fun n => evalDynamicPred valDom n rule.pred)
              | none =>
                  match spec.mode with
                  | .partialConv => .legal
                  | .fullConv    => .illegal }

/-- Three-valued legality verdict for a single `IRNode` under `spec` and `valDom`:
    - Explicitly `illegalOps` / `illegalDialects` → `.reject`;
    - Explicitly `legalOps` / `legalDialects` → `.accept`;
    - Matching `dynamicRules` → `evalDynamicPredVerdict valDom n rule.pred` (`.accept | .reject | .unknown`);
    - Unlisted op:
      - under `.partialConv` → `.unknown` (not illegal; partial conversion allows unconverted unknown ops);
      - under `.fullConv` → `.reject` (closed-world full conversion forbids unlisted ops). -/
def ConversionTargetSpec.nodeLegalityVerdict (spec : ConversionTargetSpec)
    (valDom : ValueId → TermConstraint) (n : IRNode) : Verdict :=
  let fullName := n.schema.fullName
  if spec.illegalOps.contains fullName then .reject
  else if spec.legalOps.contains fullName then .accept
  else
    match spec.dynamicRules.find? (fun r => r.opName? == some fullName) with
    | some rule => evalDynamicPredVerdict valDom n rule.pred
    | none =>
        let dialect := (fullName.splitOn ".").headD ""
        if spec.illegalDialects.contains dialect then .reject
        else if spec.legalDialects.contains dialect then .accept
        else
          match spec.dynamicRules.find? (fun r => r.opName?.isNone && r.dialect? == some dialect) with
          | some rule => evalDynamicPredVerdict valDom n rule.pred
          | none =>
              match spec.mode with
              | .partialConv => .unknown
              | .fullConv    => .reject

mutual
/-- Three-valued region legality verdict (Kleene conjunction over all nodes in `r` and its
    nested regions):
    - `.accept`: EVERY op is definitely legal (required by `fullConv`);
    - `.reject`: SOME op is definitely illegal (blocks BOTH `partialConv` and `fullConv`);
    - `.unknown`: NO op is definitely illegal, but at least one op is `unknown`
      (allowed in `partialConv`, blocks `fullConv`). -/
def ConversionTargetSpec.regionLegalityVerdict (spec : ConversionTargetSpec)
    (valDom : ValueId → TermConstraint) (r : IRRegion) : Verdict :=
  spec.blocksLegalityVerdict valDom r.blocks
termination_by sizeOf r

def ConversionTargetSpec.blocksLegalityVerdict (spec : ConversionTargetSpec)
    (valDom : ValueId → TermConstraint) : List IRBlock → Verdict
  | [] => .accept
  | ⟨_, _, nodes⟩ :: bs =>
      Verdict.and (spec.nodesLegalityVerdict valDom nodes) (spec.blocksLegalityVerdict valDom bs)
termination_by bs => sizeOf bs

def ConversionTargetSpec.nodesLegalityVerdict (spec : ConversionTargetSpec)
    (valDom : ValueId → TermConstraint) : List IRNode → Verdict
  | [] => .accept
  | n :: ns =>
      have := n.sizeOf_regions_lt
      Verdict.and (spec.nodeLegalityVerdict valDom n)
        (Verdict.and (spec.regionsLegalityVerdict valDom n.regions)
                     (spec.nodesLegalityVerdict valDom ns))
termination_by ns => sizeOf ns

def ConversionTargetSpec.regionsLegalityVerdict (spec : ConversionTargetSpec)
    (valDom : ValueId → TermConstraint) : List IRRegion → Verdict
  | [] => .accept
  | r :: rs =>
      Verdict.and (spec.regionLegalityVerdict valDom r) (spec.regionsLegalityVerdict valDom rs)
termination_by rs => sizeOf rs
end

/-- Backwards-compatible static compilation (with unconstrained `valDom := fun _ => .any`). -/
def ConversionTargetSpec.toConversionTarget (spec : ConversionTargetSpec) : ConversionTarget :=
  spec.toConversionTargetWithDoms (fun _ => .any)

/-- **Theorem 15 (`fullConv` Closed-World Legality Soundness)**:
    Under `mode = .fullConv` (MLIR `applyFullConversion`), if a node `n` is accepted as legal,
    it MUST be explicitly authorized by `legalOps`, `legalDialects`, or a matching
    `DynamicLegalityRule` whose predicate holds on `(valDom, n)`. Unlisted ops (including
    residual `builtin.unrealized_conversion_cast`) can NEVER silently pass! -/
theorem fullConv_closed_world_sound (spec : ConversionTargetSpec)
    (valDom : ValueId → TermConstraint) (n : IRNode)
    (hfull : spec.mode = .fullConv)
    (hleg : (spec.toConversionTargetWithDoms valDom).isNodeLegal n = true) :
    let fullName := n.schema.fullName
    let dialect  := (fullName.splitOn ".").headD ""
    fullName ∈ spec.legalOps ∨
    dialect ∈ spec.legalDialects ∨
    ∃ rule ∈ spec.dynamicRules,
      (rule.opName? = some fullName ∨ (rule.opName? = none ∧ rule.dialect? = some dialect)) ∧
      evalDynamicPred valDom n rule.pred = true := by
  dsimp only
  unfold ConversionTarget.isNodeLegal ConversionTargetSpec.toConversionTargetWithDoms at hleg
  dsimp only at hleg
  by_cases hio : spec.illegalOps.contains n.schema.fullName = true
  · rw [hio] at hleg; simp at hleg
  · simp only [hio] at hleg
    by_cases hlo : spec.legalOps.contains n.schema.fullName = true
    · exact Or.inl (List.contains_iff_mem.mp hlo)
    · simp only [hlo] at hleg
      cases hop : spec.dynamicRules.find? (fun r => r.opName? == some n.schema.fullName) with
      | some rule =>
          rw [hop] at hleg
          dsimp only at hleg
          have hmem := List.mem_of_find?_eq_some hop
          have hpred := _root_.beq_iff_eq.mp (List.find?_some (p := fun (r : DynamicLegalityRule) => r.opName? == some n.schema.fullName) hop)
          exact Or.inr (Or.inr ⟨rule, hmem, Or.inl hpred, hleg⟩)
      | none =>
          rw [hop] at hleg
          dsimp only at hleg
          by_cases hid : spec.illegalDialects.contains ((n.schema.fullName.splitOn ".").headD "") = true
          · rw [hid] at hleg; simp at hleg
          · simp only [hid] at hleg
            by_cases hld : spec.legalDialects.contains ((n.schema.fullName.splitOn ".").headD "") = true
            · exact Or.inr (Or.inl (List.contains_iff_mem.mp hld))
            · simp only [hld] at hleg
              cases hdp : spec.dynamicRules.find? (fun r => r.opName?.isNone && r.dialect? == some ((n.schema.fullName.splitOn ".").headD "")) with
              | some rule =>
                  rw [hdp] at hleg
                  dsimp only at hleg
                  have hmem := List.mem_of_find?_eq_some hdp
                  have hpred := List.find?_some (p := fun (r : DynamicLegalityRule) => r.opName?.isNone && r.dialect? == some ((n.schema.fullName.splitOn ".").headD "")) hdp
                  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, _root_.beq_iff_eq] at hpred
                  exact Or.inr (Or.inr ⟨rule, hmem, Or.inr hpred, hleg⟩)
              | none =>
                  rw [hdp, hfull] at hleg
                  simp at hleg

mutual
/-- Collect all illegal op names in a region (recursively across nested regions). -/
def collectIllegalOpsRegion (tgt : ConversionTarget) (r : IRRegion) : List OpName :=
  collectIllegalOpsBlocks tgt r.blocks
termination_by sizeOf r

def collectIllegalOpsBlocks (tgt : ConversionTarget) : List IRBlock → List OpName
  | [] => []
  | ⟨_, _, nodes⟩ :: bs => collectIllegalOpsNodes tgt nodes ++ collectIllegalOpsBlocks tgt bs
termination_by bs => sizeOf bs

def collectIllegalOpsNodes (tgt : ConversionTarget) : List IRNode → List OpName
  | [] => []
  | n :: ns =>
      have := n.sizeOf_regions_lt
      let selfIllegal := if tgt.isNodeLegal n then [] else [n.schema.fullName]
      selfIllegal ++ collectIllegalOpsRegions tgt n.regions ++ collectIllegalOpsNodes tgt ns
termination_by ns => sizeOf ns

def collectIllegalOpsRegions (tgt : ConversionTarget) : List IRRegion → List OpName
  | [] => []
  | r :: rs => collectIllegalOpsRegion tgt r ++ collectIllegalOpsRegions tgt rs
termination_by rs => sizeOf rs
end

mutual
/-- Count remaining `builtin.unrealized_conversion_cast` nodes across nested regions. -/
def countUnrealizedCastsRegion (r : IRRegion) : Nat :=
  countUnrealizedCastsBlocks r.blocks
termination_by sizeOf r

def countUnrealizedCastsBlocks : List IRBlock → Nat
  | [] => 0
  | ⟨_, _, nodes⟩ :: bs => countUnrealizedCastsNodes nodes + countUnrealizedCastsBlocks bs
termination_by bs => sizeOf bs

def countUnrealizedCastsNodes : List IRNode → Nat
  | [] => 0
  | n :: ns =>
      have := n.sizeOf_regions_lt
      (if isUnrealizedCastNode n then 1 else 0) +
      countUnrealizedCastsRegions n.regions + countUnrealizedCastsNodes ns
termination_by ns => sizeOf ns

def countUnrealizedCastsRegions : List IRRegion → Nat
  | [] => 0
  | r :: rs => countUnrealizedCastsRegion r + countUnrealizedCastsRegions rs
termination_by rs => sizeOf rs
end

/-- Honest Partial vs Full Dialect Conversion failure contract over 3-valued legality:
    - `.fullConv`: succeeds iff `regionLegalityVerdict = .accept` (zero illegal AND zero unknown ops)
      AND zero residual casts;
    - `.partialConv`: succeeds iff `regionLegalityVerdict ≠ .reject` (zero definitely illegal ops;
      unknown ops and boundary casts may remain). -/
def ConversionTargetSpec.satisfiesModeContract (spec : ConversionTargetSpec)
    (valDom : ValueId → TermConstraint) (r : IRRegion) : Bool :=
  match spec.mode with
  | .fullConv    => spec.regionLegalityVerdict valDom r == .accept && countUnrealizedCastsRegion r == 0
  | .partialConv => spec.regionLegalityVerdict valDom r != .reject

/-- **Theorem 15b (Full vs Partial Conversion Contract Soundness)**:
    1. Under `mode = .fullConv`, `satisfiesModeContract = true` guarantees BOTH
       `regionLegalityVerdict = .accept` (no illegal AND no unknown op) AND zero residual casts.
    2. Under `mode = .partialConv`, `satisfiesModeContract = true` guarantees
       `regionLegalityVerdict ≠ .reject` (zero definitely illegal ops). -/
theorem satisfiesModeContract_sound (spec : ConversionTargetSpec)
    (valDom : ValueId → TermConstraint) (r : IRRegion) :
    (spec.mode = .fullConv → spec.satisfiesModeContract valDom r = true →
      spec.regionLegalityVerdict valDom r = .accept ∧ countUnrealizedCastsRegion r = 0) ∧
    (spec.mode = .partialConv → spec.satisfiesModeContract valDom r = true →
      spec.regionLegalityVerdict valDom r ≠ .reject) := by
  constructor
  · intro hfull hok
    simp only [ConversionTargetSpec.satisfiesModeContract, hfull, Bool.and_eq_true, beq_iff_eq] at hok
    exact hok
  · intro hpart hok
    simp only [ConversionTargetSpec.satisfiesModeContract, hpart, bne_iff_ne] at hok
    exact hok

end Essence
