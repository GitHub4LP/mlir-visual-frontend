import Essence.Morphism.Rewrite

/-!
# MLIR Essence — Value-Domain Inference, Legality & Cast Cancellation (`Morphism/Legality.lean`)

Pure Lean 4 SSA value-domain inference (`inferHostValueDomains`), declarative
`DynamicallyLegal` predicates, `TypeConversionRule` matching, closed-world Full/Partial
`ConversionTargetSpec`, recursive inverse `UnrealizedConversionCast` cancellation, and
single-step morphism splicing.
-/

namespace Essence

-- ============================================================================
-- 7. Executable Dialect & Type Conversion Driver (`runDialectConversion`)
--    with Pure Lean 4 Value-Domain Inference, `DynamicallyLegal`, & Full/Partial Modes
-- ============================================================================

mutual
/-- Collect every SSA `ValueId` occurring anywhere in a region (block args, operands,
    results, successor args, and nested regions). -/
def collectAllValsInRegion (r : IRRegion) : List ValueId :=
  collectAllValsInBlocks r.blocks
termination_by sizeOf r

def collectAllValsInBlocks : List IRBlock → List ValueId
  | [] => []
  | ⟨_, args, nodes⟩ :: bs => args ++ collectAllValsInNodes nodes ++ collectAllValsInBlocks bs
termination_by bs => sizeOf bs

def collectAllValsInNodes : List IRNode → List ValueId
  | [] => []
  | n :: ns =>
      have := n.sizeOf_regions_lt
      nodeAllOperands n ++ nodeAllResults n ++
      (n.successors.foldl (fun acc (_, vs) => acc ++ vs) []) ++
      collectAllValsInRegions n.regions ++ collectAllValsInNodes ns
termination_by ns => sizeOf ns

def collectAllValsInRegions : List IRRegion → List ValueId
  | [] => []
  | r :: rs => collectAllValsInRegion r ++ collectAllValsInRegions rs
termination_by rs => sizeOf rs
end

/-- Collect every SSA `ValueId` occurring in a host `CompositeDef` (boundary + body). -/
def collectAllValsInHost (c : CompositeDef) : List ValueId :=
  let bOps := c.boundary.operands.foldl (fun acc (_, vs) => acc ++ vs) []
  let bRes := c.boundary.results.foldl (fun acc (_, vs) => acc ++ vs) []
  bOps ++ bRes ++ collectAllValsInRegion c.body

/-- External variables preserving EVERY SSA value's `valTVar` in `c`, so `canonicalize`
    computes principal inferred type domains for every internal & boundary SSA value
    across arbitrary nested `RegionBranch` (`scf.if`/`scf.for`) and CFG edges. -/
def hostAllValExtVars (c : CompositeDef) : ExtVars :=
  let base := c.extVars
  { base with tVars := (collectAllValsInHost c).map valTVar ++ base.tVars }

/-- Run `canonicalize` once on `c` preserving all SSA value variables. -/
def inferHostValueDomainCore (c : CompositeDef) (rounds : Nat := 8) : List Constraint :=
  (canonicalize (hostAllValExtVars c) (compositeInlinedFormula c) rounds).formula.core

/-- Pure Lean 4 principal SSA value-domain inference over an entire nested-region host IR. -/
def inferHostValueDomains (c : CompositeDef) (rounds : Nat := 8) : ValueId → TermConstraint :=
  let core := inferHostValueDomainCore c rounds
  fun v => lookupPortDomain core (valTVar v)

/-- **Theorem 13 (`inferHostValueDomains` Soundness)**:
    For EVERY model `ρ` of `(compositeInlinedFormula c).core` and EVERY SSA value `v`
    occurring in `c`, there exists an environment `ρ'` agreeing with `ρ` on `valTVar v`
    such that `ρ.tVal (valTVar v)` satisfies `inferHostValueDomains c rounds v`! -/
theorem inferHostValueDomains_sound (c : CompositeDef) (rounds : Nat)
    (ρ : Env) (hsat : satCore ρ (compositeInlinedFormula c).core)
    (v : ValueId) (hv : v ∈ collectAllValsInHost c) :
    ∃ ρ', ρ'.tVal (valTVar v) = ρ.tVal (valTVar v) ∧
      satTermC ρ' (ρ.tVal (valTVar v)) (inferHostValueDomains c rounds v) := by
  let ext := hostAllValExtVars c
  let Φ := compositeInlinedFormula c
  let 𝒪 : ExtOracle := fun _ _ _ _ => some true
  have hop : evalOpaques 𝒪 ρ Φ.opaques = some true := by
    induction Φ.opaques with
    | nil => rfl
    | cons _ _ ih => simp [evalOpaques, OpaquePred.eval, 𝒪, ih]
  have hacc : Φ.ExistsAccepts ext 𝒪 ρ :=
    ⟨ρ, Env.agreeOnExt_refl ext ρ, hsat, hop⟩
  have heq := (canonicalize_extEquiv ext Φ rounds).1 𝒪 ρ
  obtain ⟨ρ', hagree, hsat', _⟩ := heq.mp hacc
  have hmem : valTVar v ∈ ext.tVars :=
    List.mem_append_left _ (List.mem_map_of_mem (f := valTVar) hv)
  have htv : ρ'.tVal (valTVar v) = ρ.tVal (valTVar v) := (hagree.1 (valTVar v) hmem).symm
  refine ⟨ρ', htv, ?_⟩
  simp only [inferHostValueDomains, inferHostValueDomainCore]
  rw [← htv]
  exact lookupPortDomain_sound ρ' (canonicalize ext Φ rounds).formula.core (valTVar v) hsat'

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

mutual
/-- Substitute SSA value uses across a region (`v → repl` for `(v, repl) ∈ subst`). -/
def substValsRegion (subst : List (ValueId × ValueId)) (r : IRRegion) : IRRegion :=
  { r with blocks := substValsBlocks subst r.blocks }
termination_by sizeOf r

def substValsBlocks (subst : List (ValueId × ValueId)) : List IRBlock → List IRBlock
  | [] => []
  | ⟨bid, args, nodes⟩ :: bs =>
      { id := bid, args := args, nodes := substValsNodes subst nodes } :: substValsBlocks subst bs
termination_by bs => sizeOf bs

def substValsNodes (subst : List (ValueId × ValueId)) : List IRNode → List IRNode
  | [] => []
  | n :: ns =>
      have := n.sizeOf_regions_lt
      let rep (v : ValueId) : ValueId :=
        match subst.find? (fun kv => kv.1 == v) with
        | some (_, v') => v'
        | none => v
      let n' : IRNode :=
        { n with
          operandVals := n.operandVals.map (·.map rep)
          successors  := n.successors.map (fun (b, vs) => (b, vs.map rep))
          regions     := substValsRegions subst n.regions }
      n' :: substValsNodes subst ns
termination_by ns => sizeOf ns

def substValsRegions (subst : List (ValueId × ValueId)) : List IRRegion → List IRRegion
  | [] => []
  | r :: rs => substValsRegion subst r :: substValsRegions subst rs
termination_by rs => sizeOf rs
end

/-- Extract the declared domain of input port `i` on a materialized `builtin.unrealized_conversion_cast`
    node (`mkCastNode` binds `"cast_in_i"` in `schema.formula.core`; untyped casts return `.any`). -/
def castInputDomain (c : IRNode) (i : Nat) : TermConstraint :=
  lookupPortDomain c.schema.formula.core s!"cast_in_{i}"

/-- Extract the declared domain of output port `i` on a materialized `builtin.unrealized_conversion_cast`
    node (`mkCastNode` binds `"cast_out_i"` in `schema.formula.core`; untyped casts return `.any`). -/
def castOutputDomain (c : IRNode) (i : Nat) : TermConstraint :=
  lookupPortDomain c.schema.formula.core s!"cast_out_{i}"

/-- Two cast-port domains are round-trip compatible iff either side is unconstrained (`.any`)
    or one refines the other (`d1 ⊑ d2 ∨ d2 ⊑ d1`, e.g., `builtin.memref` and
    `memref<4xf32>` are compatible, whereas `builtin.int` and `builtin.float` are disjoint). -/
def castDomainsCompat (d1 d2 : TermConstraint) : Bool :=
  d1 == .any || d2 == .any || termCSubsumes d1 d2 || termCSubsumes d2 d1

/-- Explicit round-trip legality predicate for canceling `c1 : X → Y` followed by `c2 : Y → Z`
    (inspired by VeIR's `reconcilePairingCast legal`):
    1. Outer round-trip ports `X` (`c1` inputs) and `Z` (`c2` outputs) have equal arity and
       compatible domains (prevents silently canceling disjoint type-changing pairs like
       `int → index → float`);
    2. Intermediate ports `Y` (`c1` outputs and `c2` inputs) have compatible domains. -/
def castRoundTripLegal (c1 c2 : IRNode) : Bool :=
  let nOuter := (nodeAllOperands c1).length
  let nMid   := (nodeAllResults c1).length
  nOuter == (nodeAllResults c2).length &&
  nMid   == (nodeAllOperands c2).length &&
  (List.range nOuter).all (fun i => castDomainsCompat (castInputDomain c1 i) (castOutputDomain c2 i)) &&
  (List.range nMid).all   (fun j => castDomainsCompat (castOutputDomain c1 j) (castInputDomain c2 j))

/-- **Core Metatheorem (`castRoundTripLegal_sound`)**:
    Whenever `castRoundTripLegal c1 c2 = true`, for EVERY outer port `i < (nodeAllOperands c1).length`
    whose source and target cast domains are both constrained (`≠ .any`), one domain semantically
    refines the other across ALL models `(ρ, t)` (preventing disjoint round-trip cancellation). -/
theorem castRoundTripLegal_sound (c1 c2 : IRNode)
    (hleg : castRoundTripLegal c1 c2 = true)
    (i : Nat) (hi : i < (nodeAllOperands c1).length)
    (h1 : castInputDomain c1 i ≠ .any) (h2 : castOutputDomain c2 i ≠ .any) :
    (∀ ρ t, satTermC ρ t (castInputDomain c1 i) → satTermC ρ t (castOutputDomain c2 i)) ∨
    (∀ ρ t, satTermC ρ t (castOutputDomain c2 i) → satTermC ρ t (castInputDomain c1 i)) := by
  unfold castRoundTripLegal at hleg
  simp only [Bool.and_eq_true, List.all_eq_true] at hleg
  have hcompat := hleg.1.2 i (List.mem_range.mpr hi)
  unfold castDomainsCompat at hcompat
  have hb1 : (castInputDomain c1 i == .any) = false := beq_false_of_ne h1
  have hb2 : (castOutputDomain c2 i == .any) = false := beq_false_of_ne h2
  simp only [hb1, hb2, Bool.false_or, Bool.or_eq_true] at hcompat
  rcases hcompat with hsub12 | hsub21
  · exact Or.inl (fun ρ t hs => termCSubsumes_sound ρ t _ _ hsub12 hs)
  · exact Or.inr (fun ρ t hs => termCSubsumes_sound ρ t _ _ hsub21 hs)

mutual
/-- Cancel one nested consumer `builtin.unrealized_conversion_cast` inside `r` that consumes
    `midVals` and satisfies `castRoundTripLegal c1 c2`, substituting `c2Res ↦ srcVals`
    in the remainder of that nested block and returning `(newRegion, subst)`. -/
private def cancelNestedCastInRegion (c1 : IRNode) (srcVals midVals : List ValueId) (r : IRRegion) :
    Option (IRRegion × List (ValueId × ValueId)) :=
  match cancelNestedCastInBlocks c1 srcVals midVals r.blocks [] with
  | some (newBlks, subst) => some ({ r with blocks := newBlks }, subst)
  | none => none
termination_by sizeOf r

private def cancelNestedCastInBlocks (c1 : IRNode) (srcVals midVals : List ValueId) :
    List IRBlock → List IRBlock → Option (List IRBlock × List (ValueId × ValueId))
  | [], _ => none
  | b :: bs, prev =>
      have := b.sizeOf_nodes_lt
      match cancelNestedCastInBlockNodes c1 srcVals midVals b.nodes [] with
      | some (newNodes, subst) => some (prev ++ ({ b with nodes := newNodes } :: bs), subst)
      | none => cancelNestedCastInBlocks c1 srcVals midVals bs (prev ++ [b])
termination_by bs => sizeOf bs

private def cancelNestedCastInBlockNodes (c1 : IRNode) (srcVals midVals : List ValueId) :
    List IRNode → List IRNode → Option (List IRNode × List (ValueId × ValueId))
  | [], _ => none
  | n :: ns, prev =>
      have := n.sizeOf_regions_lt
      let nOps := nodeAllOperands n
      let nRes := nodeAllResults n
      if isUnrealizedCastNode n && nOps == midVals && srcVals.length == nRes.length &&
         castRoundTripLegal c1 n then
        let subst := nRes.zip srcVals
        some (prev ++ substValsNodes subst ns, subst)
      else
        match cancelNestedCastInRegions c1 srcVals midVals n.regions [] with
        | some (newRegs, subst) => some (prev ++ ({ n with regions := newRegs } :: ns), subst)
        | none => cancelNestedCastInBlockNodes c1 srcVals midVals ns (prev ++ [n])
termination_by ns => sizeOf ns

private def cancelNestedCastInRegions (c1 : IRNode) (srcVals midVals : List ValueId) :
    List IRRegion → List IRRegion → Option (List IRRegion × List (ValueId × ValueId))
  | [], _ => none
  | r :: rs, prev =>
      match cancelNestedCastInRegion c1 srcVals midVals r with
      | some (newR, subst) => some (prev ++ (newR :: rs), subst)
      | none => cancelNestedCastInRegions c1 srcVals midVals rs (prev ++ [r])
termination_by rs => sizeOf rs
end

/-- Collect all candidate inverse pair (or fan-out / cross-region consumer) cancellations of
    `builtin.unrealized_conversion_cast` nodes in a block, gated by `castRoundTripLegal c1 c2`,
    returning `(newNodes, subst)` for each:
    - Same-block sole consumer: drops BOTH `c1` and `c2`, substitutes `c2Res ↦ srcVals` in `after2`.
    - Same-block fan-out / partial consumer: drops `c2` (keeping `c1`), substitutes `c2Res ↦ srcVals`.
    - Nested-region consumer inside `after1`: drops inner `c2`, substitutes `c2Res ↦ srcVals`,
      and also drops `c1` if `midVals` now has zero remaining uses. -/
private def collectCastCancelsInBlock (blkNodes : List IRNode) (outerUsed : List ValueId) :
    List (List IRNode × List (ValueId × ValueId)) :=
  let rec findC1 (before1 : List IRNode) : List IRNode → List (List IRNode × List (ValueId × ValueId))
    | [] => []
    | c1 :: after1 =>
        let rest := findC1 (before1 ++ [c1]) after1
        if !isUnrealizedCastNode c1 then
          rest
        else
          let srcVals := nodeAllOperands c1
          let midVals := nodeAllResults c1
          if midVals.isEmpty then
            rest
          else
            let rec findC2 (between : List IRNode) : List IRNode → List (List IRNode × List (ValueId × ValueId))
              | [] => []
              | c2 :: after2 =>
                  let c2Ops := nodeAllOperands c2
                  let c2Res := nodeAllResults c2
                  let here :=
                    if isUnrealizedCastNode c2 && c2Ops == midVals && srcVals.length == c2Res.length &&
                       castRoundTripLegal c1 c2 then
                      let otherUses :=
                        collectUsedValsNodes before1 ++ collectUsedValsNodes between ++
                        collectUsedValsNodes after2 ++ outerUsed
                      let subst := c2Res.zip srcVals
                      let newAfter2 := substValsNodes subst after2
                      if midVals.all (fun v => !otherUses.contains v) then
                        [(before1 ++ between ++ newAfter2, subst)]
                      else
                        [(before1 ++ [c1] ++ between ++ newAfter2, subst)]
                    else []
                  here ++ findC2 (between ++ [c2]) after2
            let sameBlk := findC2 [] after1
            let nested :=
              match cancelNestedCastInBlockNodes c1 srcVals midVals after1 [] with
              | some (newAfter1, subst) =>
                  let remUses := collectUsedValsNodes before1 ++ collectUsedValsNodes newAfter1 ++ outerUsed
                  if midVals.all (fun v => !remUses.contains v) then
                    [(before1 ++ newAfter1, subst)]
                  else
                    [(before1 ++ [c1] ++ newAfter1, subst)]
              | none => []
            sameBlk ++ nested ++ rest
  findC1 [] blkNodes

mutual
/-- Recursively collect all candidate inverse `builtin.unrealized_conversion_cast` pair
    cancellations in a region, returning `(newRegion, subst)` so WF-failing candidates
    can be skipped via backtracking. -/
def collectCastCancelsInRegion (outerUsed : List ValueId) (r : IRRegion) :
    List (IRRegion × List (ValueId × ValueId)) :=
  (collectCastCancelsInBlocks outerUsed r.blocks []).map fun (newBlocks, subst) =>
    ({ r with blocks := newBlocks }, subst)
termination_by sizeOf r

def collectCastCancelsInBlocks (outerUsed : List ValueId) :
    List IRBlock → List IRBlock → List (List IRBlock × List (ValueId × ValueId))
  | [], _ => []
  | b :: bs, prev =>
      have := b.sizeOf_nodes_lt
      let otherUses := collectUsedValsBlocks prev ++ collectUsedValsBlocks bs ++ outerUsed
      let here :=
        (collectCastCancelsInBlock b.nodes otherUses).map fun (newNodes, subst) =>
          (prev ++ ({ b with nodes := newNodes } :: bs), subst)
      let nested :=
        (collectCastCancelsInNodes otherUses b.nodes []).map fun (newNodes, subst) =>
          (prev ++ ({ b with nodes := newNodes } :: bs), subst)
      here ++ nested ++ collectCastCancelsInBlocks outerUsed bs (prev ++ [b])
termination_by bs => sizeOf bs

def collectCastCancelsInNodes (outerUsed : List ValueId) :
    List IRNode → List IRNode → List (List IRNode × List (ValueId × ValueId))
  | [], _ => []
  | n :: ns, prev =>
      have := n.sizeOf_regions_lt
      let sibUses := collectUsedValsNodes prev ++ collectUsedValsNodes ns ++ outerUsed
      let nested :=
        (collectCastCancelsInRegions sibUses n.regions []).map fun (newRegs, subst) =>
          (prev ++ ({ n with regions := newRegs } :: ns), subst)
      nested ++ collectCastCancelsInNodes outerUsed ns (prev ++ [n])
termination_by ns => sizeOf ns

def collectCastCancelsInRegions (outerUsed : List ValueId) :
    List IRRegion → List IRRegion → List (List IRRegion × List (ValueId × ValueId))
  | [], _ => []
  | r :: rs, prev =>
      let here :=
        (collectCastCancelsInRegion outerUsed r).map fun (newR, subst) =>
          (prev ++ (newR :: rs), subst)
      here ++ collectCastCancelsInRegions outerUsed rs (prev ++ [r])
termination_by rs => sizeOf rs
end

/-- Backwards-compatible single-step cast cancellation (first candidate). -/
def cancelOneCastPairInRegion (outerUsed : List ValueId) (r : IRRegion) :
    Option (IRRegion × List (ValueId × ValueId)) :=
  (collectCastCancelsInRegion outerUsed r).head?

mutual
/-- Strip dangling internal `TermVar`/`IntVar` references from a `TermConstraint` before
    attaching it to a materialized `builtin.unrealized_conversion_cast` bridge, preserving
    all ground/head/constructor type structure (`tensor`, `memref`, `int`, `float`, `index`, ...). -/
private def sanitizeCastDomain : TermConstraint → TermConstraint
  | .any => .any
  | .eqConst t => .eqConst t
  | .base d n => .base d n
  | .param d n ps => .param d n (sanitizeCastDomainList ps)
  | .listOf e _ => .listOf (sanitizeCastDomain e) none
  | .intVal (.const k) => .intVal (.const k)
  | .intVal _ => .any
  | .var _ inner => sanitizeCastDomain inner
  | .allOf cs => .allOf (sanitizeCastDomainList cs)
  | .anyOf cs => .anyOf (sanitizeCastDomainList cs)
termination_by tc => sizeOf tc

private def sanitizeCastDomainList : List TermConstraint → List TermConstraint
  | [] => []
  | c :: cs => sanitizeCastDomain c :: sanitizeCastDomainList cs
termination_by cs => sizeOf cs
end

/-- Build a `builtin.unrealized_conversion_cast` node converting `inVals` to `outVals`,
    optionally specializing its input/output port domains so `inferHostValueDomains`
    preserves exact source/target types regardless of op conversion order. -/
def mkCastNode (castSchema : OpSchema) (nid : NodeId)
    (inVals outVals : List ValueId)
    (inDoms outDoms : List TermConstraint := []) : IRNode :=
  let inRVar := (castSchema.operands.head?.map (·.rangeVar)).getD "inputs"
  let outRVar := (castSchema.results.head?.map (·.rangeVar)).getD "outputs"
  let mkDomCs (rVar pfx : String) (doms : List TermConstraint) : List Constraint :=
    (doms.zipIdx).foldl (fun acc (d, i) =>
      let sd := sanitizeCastDomain d
      if sd == .any then acc
      else
        let tv := s!"{pfx}_{i}"
        acc ++ [.rangeAt rVar (.const (Int.ofNat i)) tv, .termSat tv sd]) []
  let extraCore := mkDomCs inRVar "cast_in" inDoms ++ mkDomCs outRVar "cast_out" outDoms
  let specializedSchema : OpSchema :=
    if extraCore.isEmpty then castSchema
    else
      { castSchema with
        formula := { castSchema.formula with core := castSchema.formula.core ++ extraCore } }
  { id          := nid
    schema      := specializedSchema
    operandVals := [inVals]
    resultVals  := [outVals] }

/-- Unified `TypeConverterSpec`-driven boundary cast materializer shared by morphism splicing,
    function signature conversion, structured region-op conversion, and CFG block-arg conversion.
    When `isSourceToTarget = true`, emits a `1:N` cast `srcVal -> tgtVals`; otherwise emits an
    `N:1` cast `tgtVals -> srcVal`. -/
def materializeBoundaryCast (castSchema : OpSchema) (nid : NodeId)
    (isSourceToTarget : Bool) (srcVal : ValueId) (tgtVals : List ValueId)
    (srcDom : TermConstraint) (tgtDoms : List TermConstraint) : IRNode :=
  if isSourceToTarget then
    mkCastNode castSchema nid [srcVal] tgtVals [srcDom] tgtDoms
  else
    mkCastNode castSchema nid tgtVals [srcVal] tgtDoms [srcDom]

/-- Partition a flat list of values according to a list of consecutive arities. -/
private def splitByArities : List Nat → List α → List (List α)
  | [], _ => []
  | k :: ks, vs => vs.take k :: splitByArities ks (vs.drop k)

/-- Extract flat per-port domains from a derived `OpSchema`'s slots. -/
def flatSlotDomains (core : List Constraint) (slots : List PortSlot) : List TermConstraint :=
  slots.map fun s =>
    match s.elemVar? with
    | some ev => lookupPortDomain core ev
    | none    => .any

/-- A pre-certified `GraphMorphism` paired with its resolved `effBoundary` (induced by `τ` when
    `typeConverter?` is attached) and its derived LHS/RHS port domains. -/
structure CertifiedMorphism where
  verdict     : Verdict
  gm          : GraphMorphism
  effBoundary : BoundaryMorphism
  lhsOpDom    : List TermConstraint
  lhsResDom   : List TermConstraint
  rhsOpDom    : List TermConstraint
  rhsResDom   : List TermConstraint

def pickDom (primary fallback : TermConstraint) : TermConstraint :=
  if primary != .any then primary else fallback

/-- Splice a certified `GraphMorphism` (`1:1` same-type, `1:1` cross-type, `1:N`, or `0:1`)
    at a matched DAG subgraph, materializing domain-specialized `builtin.unrealized_conversion_cast`
    bridges only on boundary ports whose type or arity changes under `gm.boundary`. -/
private def spliceMatchedMorphism (cm : CertifiedMorphism) (valDom : ValueId → TermConstraint)
    (castSchema : OpSchema) (pfx : String) (blkNodes : List IRNode) (matchedIdxs : List Nat)
    (hOps hRes : List ValueId) : Option (List IRNode) :=
  let gm := cm.gm
  let b  := cm.effBoundary
  match gm.rhs.body.blocks with
  | [rhsBlk] =>
      let rhsOpFlat  := gm.rhs.boundary.operands.foldl (fun acc (_, vs) => acc ++ vs) []
      let rhsResFlat := gm.rhs.boundary.results.foldl (fun acc (_, vs) => acc ++ vs) []
      if b.isIdentity hOps.length hRes.length &&
         rhsOpFlat.length == hOps.length && rhsResFlat.length == hRes.length then
        -- 1:1 same-type direct boundary conversion (no casts needed)
        let vmap := rhsOpFlat.zip hOps ++ rhsResFlat.zip hRes
        let bodyNodes := rhsBlk.nodes.filter (fun nd =>
          !nd.schema.mechanisms.placement.returnLike && nd.schema.fullName != "essence.type_pin")
        let spliced := remapNodesHygienic vmap pfx bodyNodes
        let matchedNodes := matchedIdxs.filterMap (fun i => blkNodes[i]?)
        match applyPropTransforms matchedNodes gm.propTransforms spliced with
        | some finalSpliced => some (replaceMatchedIndices blkNodes matchedIdxs finalSpliced)
        | none => none
      else
        -- General 1:1 cross-type / 1:N / 0:1 boundary conversion: materialize casts per mask/arity
        let srcCastRes := (List.range rhsOpFlat.length).map (fun i => s!"%{pfx}_sc_{i}")
        let tgtCastIn  := (List.range rhsResFlat.length).map (fun i => s!"%{pfx}_tc_{i}")
        let rhsOpGroups  := splitByArities b.operandArities rhsOpFlat
        let castOpGroups := splitByArities b.operandArities srcCastRes
        let rhsOpDomFlat := (List.range rhsOpFlat.length).map fun k =>
          pickDom (cm.rhsOpDom[k]?.getD .any) (b.targetOpDomains[k]?.getD .any)
        let rhsOpDomGroups := splitByArities b.operandArities rhsOpDomFlat
        let opBuilt := (hOps.zipIdx).foldl (fun (casts, vm) (hv, i) =>
          let rGrp := rhsOpGroups[i]?.getD []
          let cGrp := castOpGroups[i]?.getD []
          let shouldCast := (rGrp.length != 1) || (b.operandCastMask[i]?.getD true)
          if !shouldCast then
            match rGrp with
            | [rOp] => (casts, vm ++ [(rOp, hv)])
            | _     => (casts, vm)
          else if cGrp.isEmpty then
            (casts, vm)
          else
            let inDom := pickDom (cm.lhsOpDom[i]?.getD .any) (valDom hv)
            let outDoms := rhsOpDomGroups[i]?.getD []
            (casts ++ [materializeBoundaryCast castSchema s!"{pfx}_src_cast_{i}" true hv cGrp inDom outDoms],
             vm ++ rGrp.zip cGrp)) ([], [])

        let rhsResGroups  := splitByArities b.resultArities rhsResFlat
        let castResGroups := splitByArities b.resultArities tgtCastIn
        let rhsResDomFlat := (List.range rhsResFlat.length).map fun k =>
          pickDom (cm.rhsResDom[k]?.getD .any) (b.targetResDomains[k]?.getD .any)
        let rhsResDomGroups := splitByArities b.resultArities rhsResDomFlat
        let resBuilt := (hRes.zipIdx).foldl (fun (casts, vm) (hv, j) =>
          let rGrp := rhsResGroups[j]?.getD []
          let cGrp := castResGroups[j]?.getD []
          let shouldCast := (rGrp.length != 1) || (b.resultCastMask[j]?.getD true)
          if !shouldCast then
            match rGrp with
            | [rRes] => (casts, vm ++ [(rRes, hv)])
            | _      => (casts, vm)
          else if cGrp.isEmpty then
            (casts, vm)
          else
            let outDom := pickDom (cm.lhsResDom[j]?.getD .any) (valDom hv)
            let inDoms := rhsResDomGroups[j]?.getD []
            (casts ++ [materializeBoundaryCast castSchema s!"{pfx}_tgt_cast_{j}" false hv cGrp outDom inDoms],
             vm ++ rGrp.zip cGrp)) ([], [])

        let vmap := opBuilt.2 ++ resBuilt.2
        let bodyNodes := rhsBlk.nodes.filter (fun nd =>
          !nd.schema.mechanisms.placement.returnLike && nd.schema.fullName != "essence.type_pin")
        let spliced := remapNodesHygienic vmap pfx bodyNodes
        let matchedNodes := matchedIdxs.filterMap (fun i => blkNodes[i]?)
        match applyPropTransforms matchedNodes gm.propTransforms spliced with
        | some finalSpliced => some (replaceMatchedIndices blkNodes matchedIdxs (opBuilt.1 ++ finalSpliced ++ resBuilt.1))
        | none => none
  | _ => none

/-- Collect all illegal DAG subgraph matches in a block across all certified `GraphMorphism`s. -/
private def collectMorphismMatchesInBlock (tgt : ConversionTarget) (valDom : ValueId → TermConstraint)
    (morphisms : List CertifiedMorphism) (castSchema : OpSchema) (stepTag : String)
    (blkNodes : List IRNode) (outerUsed : List ValueId) :
    List (CheckedStep × List IRNode) :=
  let rec tryMorphs : List CertifiedMorphism → List (CheckedStep × List IRNode)
    | [] => []
    | cm :: rest =>
        let gm := cm.gm
        let rec tryPos (idx : Nat) : Nat → List (CheckedStep × List IRNode)
          | 0 => []
          | fuel + 1 =>
              let here :=
                match matchPatternAt gm.lhs blkNodes idx outerUsed gm.propTransforms with
                | some (hOps, hRes, matchedIdxs) =>
                    let matchedNodes := (blkNodes.zipIdx.filter (fun (_, i) => matchedIdxs.contains i)).map Prod.fst
                    if matchedNodes.any (fun n => !tgt.isNodeLegal n) then
                      match spliceMatchedMorphism cm valDom castSchema (stepTag ++ "_" ++ gm.name) blkNodes matchedIdxs hOps hRes with
                      | some newNodes => [(⟨gm.name, cm.verdict⟩, newNodes)]
                      | none => []
                    else []
                | none => []
              here ++ tryPos (idx + 1) fuel
        tryPos 0 blkNodes.length ++ tryMorphs rest
  tryMorphs morphisms

mutual
/-- Recursively collect all candidate applications of certified `GraphMorphism`s to illegal
    subgraphs in a region so the driver can backtrack past WF-failing candidates. -/
def collectConversionsInRegion (tgt : ConversionTarget) (valDom : ValueId → TermConstraint)
    (morphisms : List CertifiedMorphism) (castSchema : OpSchema) (stepTag : String)
    (outerUsed : List ValueId) (r : IRRegion) : List (CheckedStep × IRRegion) :=
  (collectConversionsInBlocks tgt valDom morphisms castSchema stepTag outerUsed r.blocks []).map
    fun (mname, newBlocks) => (mname, { r with blocks := newBlocks })
termination_by sizeOf r

def collectConversionsInBlocks (tgt : ConversionTarget) (valDom : ValueId → TermConstraint)
    (morphisms : List CertifiedMorphism) (castSchema : OpSchema) (stepTag : String)
    (outerUsed : List ValueId) :
    List IRBlock → List IRBlock → List (CheckedStep × List IRBlock)
  | [], _ => []
  | b :: bs, prev =>
      have := b.sizeOf_nodes_lt
      let otherUses := collectUsedValsBlocks prev ++ collectUsedValsBlocks bs ++ outerUsed
      let here :=
        (collectMorphismMatchesInBlock tgt valDom morphisms castSchema stepTag b.nodes otherUses).map
          fun (mname, newNodes) => (mname, prev ++ ({ b with nodes := newNodes } :: bs))
      let nested :=
        (collectConversionsInNodes tgt valDom morphisms castSchema stepTag otherUses b.nodes []).map
          fun (mname, newNodes) => (mname, prev ++ ({ b with nodes := newNodes } :: bs))
      here ++ nested ++ collectConversionsInBlocks tgt valDom morphisms castSchema stepTag outerUsed bs (prev ++ [b])
termination_by bs => sizeOf bs

def collectConversionsInNodes (tgt : ConversionTarget) (valDom : ValueId → TermConstraint)
    (morphisms : List CertifiedMorphism) (castSchema : OpSchema) (stepTag : String)
    (outerUsed : List ValueId) :
    List IRNode → List IRNode → List (CheckedStep × List IRNode)
  | [], _ => []
  | n :: ns, prev =>
      have := n.sizeOf_regions_lt
      let sibUses := collectUsedValsNodes prev ++ collectUsedValsNodes ns ++ outerUsed
      let nested :=
        (collectConversionsInRegions tgt valDom morphisms castSchema stepTag sibUses n.regions []).map
          fun (mname, newRegs) => (mname, prev ++ ({ n with regions := newRegs } :: ns))
      nested ++ collectConversionsInNodes tgt valDom morphisms castSchema stepTag outerUsed ns (prev ++ [n])
termination_by ns => sizeOf ns

def collectConversionsInRegions (tgt : ConversionTarget) (valDom : ValueId → TermConstraint)
    (morphisms : List CertifiedMorphism) (castSchema : OpSchema) (stepTag : String)
    (outerUsed : List ValueId) :
    List IRRegion → List IRRegion → List (CheckedStep × List IRRegion)
  | [], _ => []
  | r :: rs, prev =>
      let here :=
        (collectConversionsInRegion tgt valDom morphisms castSchema stepTag outerUsed r).map
          fun (mname, newR) => (mname, prev ++ (newR :: rs))
      here ++ collectConversionsInRegions tgt valDom morphisms castSchema stepTag outerUsed rs (prev ++ [r])
termination_by rs => sizeOf rs
end

/-- Backwards-compatible single-step conversion (first candidate). -/
def convertOnceInRegion (tgt : ConversionTarget) (valDom : ValueId → TermConstraint)
    (morphisms : List CertifiedMorphism) (castSchema : OpSchema) (stepTag : String)
    (outerUsed : List ValueId) (r : IRRegion) : Option (String × IRRegion) :=
  (collectConversionsInRegion tgt valDom morphisms castSchema stepTag outerUsed r).head?.map
    fun (step, region) => (step.name, region)

/-- Substitute SSA value IDs in `CompositeBoundary.results` after inverse cast cancellation. -/
def substBoundaryResults (subst : List (ValueId × ValueId)) (b : CompositeBoundary) :
    CompositeBoundary :=
  let rep (v : ValueId) : ValueId :=
    match subst.find? (fun kv => kv.1 == v) with
    | some (_, v') => v'
    | none => v
  { b with results := b.results.map (fun (s, vs) => (s, vs.map rep)) }

-- ============================================================================
-- Unified Three-Valued Co-Conversion Obligations (Call-Site / Region / Successor)
-- ============================================================================

/-- Three-valued domain agreement between a supplied value domain `dSup` and an expected
    target domain `dExp`:
    - `.reject`  when `meetTermC dSup dExp = none` (provably disjoint across all models);
    - `.accept`  when `dSup ≠ .any` and `termCSubsumes dSup dExp` (every model of `dSup`
      semantically satisfies `dExp`);
    - `.unknown` otherwise (unconstrained `.any` or overlapping non-subsuming domains). -/
def domainAgreementVerdict (dSup dExp : TermConstraint) : Verdict :=
  if (meetTermC dSup dExp).isNone then .reject
  else if dSup != .any && termCSubsumes dSup dExp then .accept
  else .unknown

/-- **Core Metatheorem (`domainAgreementVerdict_sound`)**:
    Two-sided semantic soundness of `domainAgreementVerdict`:
    1. `.accept` → every model of `dSup` satisfies `dExp`;
    2. `.reject` → `dSup` and `dExp` are semantically disjoint across all models `(ρ, t)`. -/
theorem domainAgreementVerdict_sound (dSup dExp : TermConstraint) :
    (domainAgreementVerdict dSup dExp = .accept →
      ∀ ρ t, satTermC ρ t dSup → satTermC ρ t dExp) ∧
    (domainAgreementVerdict dSup dExp = .reject →
      ∀ ρ t, satTermC ρ t dSup → ¬ satTermC ρ t dExp) := by
  constructor
  · intro hacc ρ t hsat
    unfold domainAgreementVerdict at hacc
    split at hacc
    · cases hacc
    · split at hacc
      · rename_i hcond
        simp only [Bool.and_eq_true] at hcond
        exact termCSubsumes_sound ρ t dSup dExp hcond.2 hsat
      · cases hacc
  · intro hrej ρ t hsat hexp
    unfold domainAgreementVerdict at hrej
    split at hrej
    · rename_i hnone
      have hm := (meetTermC_spec ρ t dSup dExp).mp ⟨hsat, hexp⟩
      cases hmeet : meetTermC dSup dExp with
      | none => rw [hmeet] at hm; exact hm
      | some m => rw [hmeet] at hnone; cases hnone
    · split at hrej <;> cases hrej

/-- Extract `(paramTypes, resultTypes)` from a callee's `fnSig?` term, if present. -/
def extractFnSigTypes? : Option Term → Option (List Term × List Term)
  | some (.ctor "builtin" "fn" [.list ins, .list outs]) => some (ins, outs)
  | some (.ctor "builtin" "function" [.ctor "builtin" "tuple" ins, .ctor "builtin" "tuple" outs]) =>
      some (ins, outs)
  | _ => none

/-- Check one call-site node's co-conversion obligation against its enclosing symbol table:
    - No symbol uses → `.accept`;
    - Symbol use cannot be resolved (no symbol table or external callee) → `.unknown`;
    - Resolved callee with function signature `(ins, outs)`:
      - Operand/result arity mismatch → `.reject`;
      - Pairwise `domainAgreementVerdict (valDom v) (.eqConst expectedT)` across all operands
        and results. -/
def callSiteCoConvVerdictNode (symTab? : Option IRRegion)
    (valDom : ValueId → TermConstraint) (n : IRNode) : Verdict :=
  Verdict.all (n.schema.mechanisms.symbol.symbolUses.map fun u =>
    match symTab? with
    | none => .unknown
    | some symReg =>
        match resolveNodeSymUsePath? n u with
        | none => .unknown
        | some path =>
            match lookupSymbolPath symReg path true with
            | none => .unknown
            | some entry =>
                match extractFnSigTypes? entry.fnSig? with
                | none => .unknown
                | some (ins, outs) =>
                    let actualIns  := nodeAllOperands n
                    let actualOuts := nodeAllResults n
                    if actualIns.length != ins.length || actualOuts.length != outs.length then
                      .reject
                    else
                      let inV := Verdict.all ((actualIns.zip ins).map fun (v, t) =>
                        domainAgreementVerdict (valDom v) (.eqConst t))
                      let outV := Verdict.all ((actualOuts.zip outs).map fun (v, t) =>
                        domainAgreementVerdict (valDom v) (.eqConst t))
                      Verdict.and inV outV)

/-- **Core Metatheorem (`callSiteCoConvVerdictNode_accept_sound`)**:
    Whenever `callSiteCoConvVerdictNode (some symReg) valDom n = .accept`, EVERY symbol use
    `u` of `n` resolves in `symReg` to a callable signature `(ins, outs)` with exact operand
    and result arity match, and EVERY operand/result value domain semantically refines the
    callee's declared signature type! -/
theorem callSiteCoConvVerdictNode_accept_sound (symReg : IRRegion)
    (valDom : ValueId → TermConstraint) (n : IRNode)
    (hacc : callSiteCoConvVerdictNode (some symReg) valDom n = .accept) :
    ∀ u ∈ n.schema.mechanisms.symbol.symbolUses,
      ∃ path entry ins outs,
        resolveNodeSymUsePath? n u = some path ∧
        lookupSymbolPath symReg path true = some entry ∧
        extractFnSigTypes? entry.fnSig? = some (ins, outs) ∧
        (nodeAllOperands n).length = ins.length ∧
        (nodeAllResults n).length = outs.length ∧
        (∀ p ∈ (nodeAllOperands n).zip ins,
          ∀ ρ t, satTermC ρ t (valDom p.1) → t = p.2) ∧
        (∀ p ∈ (nodeAllResults n).zip outs,
          ∀ ρ t, satTermC ρ t (valDom p.1) → t = p.2) := by
  intro u hu
  unfold callSiteCoConvVerdictNode at hacc
  rw [Verdict.all_accept_iff] at hacc
  have h1 := hacc _ (List.mem_map.mpr ⟨u, hu, rfl⟩)
  dsimp only at h1
  cases hpath : resolveNodeSymUsePath? n u with
  | none => simp [hpath] at h1
  | some path =>
      simp only [hpath] at h1
      cases hentry : lookupSymbolPath symReg path true with
      | none => simp [hentry] at h1
      | some entry =>
          simp only [hentry] at h1
          cases hsig : extractFnSigTypes? entry.fnSig? with
          | none => simp [hsig] at h1
          | some sig =>
              rcases sig with ⟨ins, outs⟩
              simp only [hsig] at h1
              split at h1
              · cases h1
              · rename_i hlen
                simp only [Bool.or_eq_true, bne_iff_ne, not_or, Decidable.not_not] at hlen
                simp only [Verdict.and_accept_iff, Verdict.all_accept_iff] at h1
                rcases h1 with ⟨hinV, houtV⟩
                refine ⟨path, entry, ins, outs, rfl, hentry, hsig, hlen.1, hlen.2, ?_, ?_⟩
                · rintro ⟨v, expT⟩ hp ρ t hsat
                  have hpV := hinV _ (List.mem_map.mpr ⟨(v, expT), hp, rfl⟩)
                  simpa [satTermC] using (domainAgreementVerdict_sound (valDom v) (.eqConst expT)).1 hpV ρ t hsat
                · rintro ⟨v, expT⟩ hp ρ t hsat
                  have hpV := houtV _ (List.mem_map.mpr ⟨(v, expT), hp, rfl⟩)
                  simpa [satTermC] using (domainAgreementVerdict_sound (valDom v) (.eqConst expT)).1 hpV ρ t hsat

/-- Check one region-bearing op's co-conversion obligation: every child region whose exit
    flows to parent results (`isLoopLike` or `RegionBranch` edge `regionTerm idx _ → parentExit`)
    must have matching `RegionBranchTerminator` yield arity and agreeing yield/result domains. -/
def regionOpCoConvVerdictNode (valDom : ValueId → TermConstraint) (n : IRNode) : Verdict :=
  if n.regions.isEmpty then .accept
  else
    let parentRes := nodeAllResults n
    let checksRegion (idx : Nat) : Bool :=
      n.schema.mechanisms.interfaces.isLoopLike ||
      n.schema.mechanisms.flow.regionBranches.any (fun e =>
        match e.src, e.dst with
        | .regionTerm rIdx _, .parentExit => rIdx == idx
        | _, _ => false)
    Verdict.all (n.regions.zipIdx.map fun (r, idx) =>
      if !checksRegion idx then .accept
      else
        Verdict.all (r.blocks.map fun b =>
          match blockTerminator? b with
          | none => .accept
          | some term =>
              if !term.schema.mechanisms.flow.isRegionBranchTerminator then .accept
              else
                let yVals := nodeAllOperands term
                if yVals.length != parentRes.length then .reject
                else
                  Verdict.all ((yVals.zip parentRes).map fun (yv, rv) =>
                    domainAgreementVerdict (valDom yv) (valDom rv))))

/-- Check one CFG block's successor co-conversion obligation in `r`:
    every outgoing successor edge `(targetBid, fwdVals)` of the block's terminator must
    resolve to a target block `tb ∈ r.blocks` with `fwdVals.length = tb.args.length` and
    agreeing `(valDom fv, valDom ba)` across all forwarded values. -/
def successorCoConvVerdictBlock (r : IRRegion) (valDom : ValueId → TermConstraint)
    (b : IRBlock) : Verdict :=
  match r.kind with
  | .graphRegion => .accept
  | .ssaCFG =>
      match blockTerminator? b with
      | none => .accept
      | some term =>
          Verdict.all (term.successors.map fun (targetBid, fwdVals) =>
            match r.blocks.find? (fun tb => tb.id == targetBid) with
            | none => .reject
            | some tb =>
                if fwdVals.length != tb.args.length then .reject
                else
                  Verdict.all ((fwdVals.zip tb.args).map fun (fv, ba) =>
                    domainAgreementVerdict (valDom fv) (valDom ba)))

/-- **Core Metatheorem (`successorCoConvVerdictBlock_accept_sound`)**:
    In an `ssaCFG` region, whenever `successorCoConvVerdictBlock r valDom b = .accept` and
    `blockTerminator? b = some term`, EVERY successor edge `(targetBid, fwdVals)` resolves to
    a block `tb ∈ r.blocks` with `fwdVals.length = tb.args.length` AND for every paired
    `(fv, ba)`, every model of `valDom fv` semantically satisfies `valDom ba`! -/
theorem successorCoConvVerdictBlock_accept_sound (r : IRRegion)
    (valDom : ValueId → TermConstraint) (b : IRBlock) (term : IRNode)
    (hcfg : r.kind = .ssaCFG)
    (hterm : blockTerminator? b = some term)
    (hacc : successorCoConvVerdictBlock r valDom b = .accept) :
    ∀ edge ∈ term.successors,
      ∃ tb, r.blocks.find? (fun x => x.id == edge.1) = some tb ∧
        edge.2.length = tb.args.length ∧
        ∀ p ∈ edge.2.zip tb.args,
          ∀ ρ t, satTermC ρ t (valDom p.1) → satTermC ρ t (valDom p.2) := by
  intro edge hedge
  unfold successorCoConvVerdictBlock at hacc
  rw [hcfg, hterm] at hacc
  rw [Verdict.all_accept_iff] at hacc
  have h1 := hacc _ (List.mem_map.mpr ⟨edge, hedge, rfl⟩)
  dsimp only at h1
  cases hfind : r.blocks.find? (fun tb => tb.id == edge.1) with
  | none => rw [hfind] at h1; cases h1
  | some tb =>
      rw [hfind] at h1
      dsimp only at h1
      split at h1
      · cases h1
      · rename_i hlen
        simp only [bne_iff_ne, Decidable.not_not] at hlen
        rw [Verdict.all_accept_iff] at h1
        refine ⟨tb, rfl, hlen, ?_⟩
        intro p hp ρ t hsat
        have hpV := h1 _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
        exact (domainAgreementVerdict_sound (valDom p.1) (valDom p.2)).1 hpV ρ t hsat

mutual
def callSiteCoConvVerdictRegion (isSymTab : Bool) (symTab? : Option IRRegion)
    (valDom : ValueId → TermConstraint) (r : IRRegion) : Verdict :=
  let activeSymTab := if isSymTab then some r else symTab?
  callSiteCoConvVerdictBlocks activeSymTab valDom r.blocks
termination_by sizeOf r

def callSiteCoConvVerdictBlocks (symTab? : Option IRRegion)
    (valDom : ValueId → TermConstraint) : List IRBlock → Verdict
  | [] => .accept
  | ⟨_, _, nodes⟩ :: bs =>
      Verdict.and (callSiteCoConvVerdictNodes symTab? valDom nodes)
                  (callSiteCoConvVerdictBlocks symTab? valDom bs)
termination_by bs => sizeOf bs

def callSiteCoConvVerdictNodes (symTab? : Option IRRegion)
    (valDom : ValueId → TermConstraint) : List IRNode → Verdict
  | [] => .accept
  | n :: ns =>
      have := n.sizeOf_regions_lt
      let childSymTab := n.schema.mechanisms.symbol.isSymbolTable
      Verdict.and (callSiteCoConvVerdictNode symTab? valDom n)
        (Verdict.and (callSiteCoConvVerdictRegions childSymTab symTab? valDom n.regions)
                     (callSiteCoConvVerdictNodes symTab? valDom ns))
termination_by ns => sizeOf ns

def callSiteCoConvVerdictRegions (isSymTab : Bool) (symTab? : Option IRRegion)
    (valDom : ValueId → TermConstraint) : List IRRegion → Verdict
  | [] => .accept
  | r :: rs =>
      Verdict.and (callSiteCoConvVerdictRegion isSymTab symTab? valDom r)
                  (callSiteCoConvVerdictRegions isSymTab symTab? valDom rs)
termination_by rs => sizeOf rs
end

mutual
def regionOpCoConvVerdictRegion (valDom : ValueId → TermConstraint) (r : IRRegion) : Verdict :=
  regionOpCoConvVerdictBlocks valDom r.blocks
termination_by sizeOf r

def regionOpCoConvVerdictBlocks (valDom : ValueId → TermConstraint) : List IRBlock → Verdict
  | [] => .accept
  | ⟨_, _, nodes⟩ :: bs =>
      Verdict.and (regionOpCoConvVerdictNodes valDom nodes)
                  (regionOpCoConvVerdictBlocks valDom bs)
termination_by bs => sizeOf bs

def regionOpCoConvVerdictNodes (valDom : ValueId → TermConstraint) : List IRNode → Verdict
  | [] => .accept
  | n :: ns =>
      have := n.sizeOf_regions_lt
      Verdict.and (regionOpCoConvVerdictNode valDom n)
        (Verdict.and (regionOpCoConvVerdictRegions valDom n.regions)
                     (regionOpCoConvVerdictNodes valDom ns))
termination_by ns => sizeOf ns

def regionOpCoConvVerdictRegions (valDom : ValueId → TermConstraint) : List IRRegion → Verdict
  | [] => .accept
  | r :: rs =>
      Verdict.and (regionOpCoConvVerdictRegion valDom r)
                  (regionOpCoConvVerdictRegions valDom rs)
termination_by rs => sizeOf rs
end

mutual
def successorCoConvVerdictRegion (valDom : ValueId → TermConstraint) (r : IRRegion) : Verdict :=
  let here := Verdict.all (r.blocks.map (successorCoConvVerdictBlock r valDom))
  Verdict.and here (successorCoConvVerdictBlocks valDom r.blocks)
termination_by sizeOf r

def successorCoConvVerdictBlocks (valDom : ValueId → TermConstraint) : List IRBlock → Verdict
  | [] => .accept
  | ⟨_, _, nodes⟩ :: bs =>
      Verdict.and (successorCoConvVerdictNodes valDom nodes)
                  (successorCoConvVerdictBlocks valDom bs)
termination_by bs => sizeOf bs

def successorCoConvVerdictNodes (valDom : ValueId → TermConstraint) : List IRNode → Verdict
  | [] => .accept
  | n :: ns =>
      have := n.sizeOf_regions_lt
      Verdict.and (successorCoConvVerdictRegions valDom n.regions)
                  (successorCoConvVerdictNodes valDom ns)
termination_by ns => sizeOf ns

def successorCoConvVerdictRegions (valDom : ValueId → TermConstraint) : List IRRegion → Verdict
  | [] => .accept
  | r :: rs =>
      Verdict.and (successorCoConvVerdictRegion valDom r)
                  (successorCoConvVerdictRegions valDom rs)
termination_by rs => sizeOf rs
end

/-- Unified three-valued Co-Conversion Obligation report across all three cross-boundary
    synchronization dimensions (call-site ↔ callee, region parent ↔ yield, CFG branch ↔ successor). -/
structure CoConversionReport where
  verdict          : Verdict := .accept
  callSiteVerdict  : Verdict := .accept
  regionVerdict    : Verdict := .accept
  successorVerdict : Verdict := .accept
  deriving DecidableEq, Repr

/-- Evaluate all three unified co-conversion obligations on composite `c` under `valDom`. -/
def checkCoConversionObligations (c : CompositeDef) (valDom : ValueId → TermConstraint) :
    CoConversionReport :=
  let csV := callSiteCoConvVerdictRegion c.boundary.isSymbolTable none valDom c.body
  let rgV := regionOpCoConvVerdictRegion valDom c.body
  let scV := successorCoConvVerdictRegion valDom c.body
  { verdict          := Verdict.and csV (Verdict.and rgV scV)
    callSiteVerdict  := csV
    regionVerdict    := rgV
    successorVerdict := scV }

theorem checkCoConversionObligations_accept_iff (c : CompositeDef)
    (valDom : ValueId → TermConstraint) :
    (checkCoConversionObligations c valDom).verdict = .accept ↔
    (checkCoConversionObligations c valDom).callSiteVerdict = .accept ∧
    (checkCoConversionObligations c valDom).regionVerdict = .accept ∧
    (checkCoConversionObligations c valDom).successorVerdict = .accept := by
  unfold checkCoConversionObligations
  dsimp only
  rw [Verdict.and_accept_iff, Verdict.and_accept_iff]

theorem checkCoConversionObligations_reject_iff (c : CompositeDef)
    (valDom : ValueId → TermConstraint) :
    (checkCoConversionObligations c valDom).verdict = .reject ↔
    (checkCoConversionObligations c valDom).callSiteVerdict = .reject ∨
    (checkCoConversionObligations c valDom).regionVerdict = .reject ∨
    (checkCoConversionObligations c valDom).successorVerdict = .reject := by
  unfold checkCoConversionObligations
  dsimp only
  rw [Verdict.and_reject_iff, Verdict.and_reject_iff]

end Essence
