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

/-- Declarative type-domain conversion rule (`sourceDomain ↦ targetDomain` for `1:1`, or
    `sourceDomain ↦ targetDomains` for `1:N` type unpacking such as `complex<f32> ↦ [f32, f32]`),
    used by universal structural signature conversion (function boundary, module-level
    `Callable`/`Call` co-conversion, `RegionBranchOpInterface` region/block-arg ops like
    `scf.for`/`scf.if`, and multi-block CFG `BranchOpInterface` block args). -/
structure TypeConversionRule where
  sourceDomain  : TermConstraint
  targetDomain  : TermConstraint
  targetDomains : List TermConstraint := []
  deriving Repr

/-- Effective target domain list (`1:1` `[r.targetDomain]` when `targetDomains` is empty,
    or `1:N` `r.targetDomains` when non-empty). -/
def TypeConversionRule.effectiveTargets (r : TypeConversionRule) : List TermConstraint :=
  if r.targetDomains.isEmpty then [r.targetDomain] else r.targetDomains

theorem TypeConversionRule.effectiveTargets_ne_nil (r : TypeConversionRule) :
    r.effectiveTargets ≠ [] := by
  unfold TypeConversionRule.effectiveTargets
  cases h : r.targetDomains with
  | nil => simp
  | cons hd tl => simp

/-- Match the first `TypeConversionRule` whose `sourceDomain` subsumes a non-trivial inferred
    value domain `dom`, returning its `1:N` `effectiveTargets`. Returns `none` on `.any`. -/
def matchTypeConversionMany (rules : List TypeConversionRule) (dom : TermConstraint) :
    Option (List TermConstraint) :=
  if dom == .any then none
  else
    match rules.find? (fun r => termCSubsumes dom r.sourceDomain) with
    | some r => some r.effectiveTargets
    | none   => none

theorem matchTypeConversionMany_sound (rules : List TypeConversionRule) (dom : TermConstraint)
    (tgtDoms : List TermConstraint) (h : matchTypeConversionMany rules dom = some tgtDoms) :
    tgtDoms ≠ [] ∧
    ∃ r ∈ rules, r.effectiveTargets = tgtDoms ∧
      ∀ ρ t, satTermC ρ t dom → satTermC ρ t r.sourceDomain := by
  unfold matchTypeConversionMany at h
  split at h
  · cases h
  · cases hfind : rules.find? (fun r => termCSubsumes dom r.sourceDomain) with
    | none => rw [hfind] at h; cases h
    | some r =>
        rw [hfind] at h
        simp only [Option.some.injEq] at h
        have hmem := List.mem_of_find?_eq_some hfind
        have hsub := List.find?_some (p := fun (r : TypeConversionRule) => termCSubsumes dom r.sourceDomain) hfind
        exact ⟨h ▸ r.effectiveTargets_ne_nil, r, hmem, h,
          fun ρ t hsat => termCSubsumes_sound ρ t dom r.sourceDomain hsub hsat⟩

/-- Match the first `TypeConversionRule` whose `sourceDomain` subsumes a non-trivial inferred
    value domain `dom`. Returns `none` on unconstrained `.any` to preserve polymorphism. -/
def matchTypeConversion (rules : List TypeConversionRule) (dom : TermConstraint) :
    Option TermConstraint :=
  if dom == .any then none
  else
    match rules.find? (fun r => termCSubsumes dom r.sourceDomain) with
    | some r => some r.targetDomain
    | none   => none

/-- **Theorem 16 (`matchTypeConversion` Soundness)**:
    Whenever `matchTypeConversion rules dom = some tgtDom`, there exists a declared rule
    `r ∈ rules` with `r.targetDomain = tgtDom` such that EVERY model `(ρ, t)` satisfying
    the inferred domain `dom` semantically satisfies `r.sourceDomain`. -/
theorem matchTypeConversion_sound (rules : List TypeConversionRule) (dom tgtDom : TermConstraint)
    (h : matchTypeConversion rules dom = some tgtDom) :
    ∃ r ∈ rules, r.targetDomain = tgtDom ∧
      ∀ ρ t, satTermC ρ t dom → satTermC ρ t r.sourceDomain := by
  unfold matchTypeConversion at h
  split at h
  · cases h
  · cases hfind : rules.find? (fun r => termCSubsumes dom r.sourceDomain) with
    | none => rw [hfind] at h; cases h
    | some r =>
        rw [hfind] at h
        simp only [Option.some.injEq] at h
        have hmem := List.mem_of_find?_eq_some hfind
        have hsub := List.find?_some (p := fun (r : TypeConversionRule) => termCSubsumes dom r.sourceDomain) hfind
        exact ⟨r, hmem, h, fun ρ t hsat => termCSubsumes_sound ρ t dom r.sourceDomain hsub hsat⟩

/-- Declarative JSON-serializable `ConversionTarget` specification supporting
    static Legal/Illegal ops & dialects, `DynamicallyLegal` rules, Full/Partial mode,
    universal structural type conversions, function signature conversion, and atomic rollback. -/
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

mutual
/-- Cancel one nested consumer `builtin.unrealized_conversion_cast` inside `r` that consumes
    `midVals` and produces `c2Res` of length `srcVals.length`, substituting `c2Res ↦ srcVals`
    in the remainder of that nested block and returning `(newRegion, subst)`. -/
private def cancelNestedCastInRegion (srcVals midVals : List ValueId) (r : IRRegion) :
    Option (IRRegion × List (ValueId × ValueId)) :=
  match cancelNestedCastInBlocks srcVals midVals r.blocks [] with
  | some (newBlks, subst) => some ({ r with blocks := newBlks }, subst)
  | none => none
termination_by sizeOf r

private def cancelNestedCastInBlocks (srcVals midVals : List ValueId) :
    List IRBlock → List IRBlock → Option (List IRBlock × List (ValueId × ValueId))
  | [], _ => none
  | b :: bs, prev =>
      have := b.sizeOf_nodes_lt
      match cancelNestedCastInBlockNodes srcVals midVals b.nodes [] with
      | some (newNodes, subst) => some (prev ++ ({ b with nodes := newNodes } :: bs), subst)
      | none => cancelNestedCastInBlocks srcVals midVals bs (prev ++ [b])
termination_by bs => sizeOf bs

private def cancelNestedCastInBlockNodes (srcVals midVals : List ValueId) :
    List IRNode → List IRNode → Option (List IRNode × List (ValueId × ValueId))
  | [], _ => none
  | n :: ns, prev =>
      have := n.sizeOf_regions_lt
      let nOps := nodeAllOperands n
      let nRes := nodeAllResults n
      if isUnrealizedCastNode n && nOps == midVals && srcVals.length == nRes.length then
        let subst := nRes.zip srcVals
        some (prev ++ substValsNodes subst ns, subst)
      else
        match cancelNestedCastInRegions srcVals midVals n.regions [] with
        | some (newRegs, subst) => some (prev ++ ({ n with regions := newRegs } :: ns), subst)
        | none => cancelNestedCastInBlockNodes srcVals midVals ns (prev ++ [n])
termination_by ns => sizeOf ns

private def cancelNestedCastInRegions (srcVals midVals : List ValueId) :
    List IRRegion → List IRRegion → Option (List IRRegion × List (ValueId × ValueId))
  | [], _ => none
  | r :: rs, prev =>
      match cancelNestedCastInRegion srcVals midVals r with
      | some (newR, subst) => some (prev ++ (newR :: rs), subst)
      | none => cancelNestedCastInRegions srcVals midVals rs (prev ++ [r])
termination_by rs => sizeOf rs
end

/-- Cancel one inverse pair (or fan-out / cross-region consumer) of
    `builtin.unrealized_conversion_cast` nodes in a block, returning `(newNodes, subst)`:
    - Same-block sole consumer: drops BOTH `c1` and `c2`, substitutes `c2Res ↦ srcVals` in `after2`.
    - Same-block fan-out / partial consumer: drops `c2` (keeping `c1`), substitutes `c2Res ↦ srcVals`.
    - Nested-region consumer inside `after1`: drops inner `c2`, substitutes `c2Res ↦ srcVals`,
      and also drops `c1` if `midVals` now has zero remaining uses. -/
private def cancelOneCastPairInBlock (blkNodes : List IRNode) (outerUsed : List ValueId) :
    Option (List IRNode × List (ValueId × ValueId)) :=
  let rec findC1 (before1 : List IRNode) : List IRNode → Option (List IRNode × List (ValueId × ValueId))
    | [] => none
    | c1 :: after1 =>
        if !isUnrealizedCastNode c1 then
          findC1 (before1 ++ [c1]) after1
        else
          let srcVals := nodeAllOperands c1
          let midVals := nodeAllResults c1
          if midVals.isEmpty then
            findC1 (before1 ++ [c1]) after1
          else
            let rec findC2 (between : List IRNode) : List IRNode → Option (List IRNode × List (ValueId × ValueId))
              | [] => none
              | c2 :: after2 =>
                  let c2Ops := nodeAllOperands c2
                  let c2Res := nodeAllResults c2
                  if isUnrealizedCastNode c2 && c2Ops == midVals && srcVals.length == c2Res.length then
                    let otherUses :=
                      collectUsedValsNodes before1 ++ collectUsedValsNodes between ++
                      collectUsedValsNodes after2 ++ outerUsed
                    let subst := c2Res.zip srcVals
                    let newAfter2 := substValsNodes subst after2
                    if midVals.all (fun v => !otherUses.contains v) then
                      some (before1 ++ between ++ newAfter2, subst)
                    else
                      some (before1 ++ [c1] ++ between ++ newAfter2, subst)
                  else
                    findC2 (between ++ [c2]) after2
            match findC2 [] after1 with
            | some updated => some updated
            | none =>
                match cancelNestedCastInBlockNodes srcVals midVals after1 [] with
                | some (newAfter1, subst) =>
                    let remUses := collectUsedValsNodes before1 ++ collectUsedValsNodes newAfter1 ++ outerUsed
                    if midVals.all (fun v => !remUses.contains v) then
                      some (before1 ++ newAfter1, subst)
                    else
                      some (before1 ++ [c1] ++ newAfter1, subst)
                | none => findC1 (before1 ++ [c1]) after1
  findC1 [] blkNodes

mutual
/-- Recursively cancel one inverse `builtin.unrealized_conversion_cast` pair in a region,
    returning `(newRegion, subst)` so boundary results stay synchronized. -/
def cancelOneCastPairInRegion (outerUsed : List ValueId) (r : IRRegion) :
    Option (IRRegion × List (ValueId × ValueId)) :=
  match cancelOneCastPairInBlocks outerUsed r.blocks [] with
  | some (newBlocks, subst) => some ({ r with blocks := newBlocks }, subst)
  | none => none
termination_by sizeOf r

def cancelOneCastPairInBlocks (outerUsed : List ValueId) :
    List IRBlock → List IRBlock → Option (List IRBlock × List (ValueId × ValueId))
  | [], _ => none
  | b :: bs, prev =>
      have := b.sizeOf_nodes_lt
      let otherUses := collectUsedValsBlocks prev ++ collectUsedValsBlocks bs ++ outerUsed
      match cancelOneCastPairInBlock b.nodes otherUses with
      | some (newNodes, subst) => some (prev ++ ({ b with nodes := newNodes } :: bs), subst)
      | none =>
          match cancelOneCastPairInNodes otherUses b.nodes [] with
          | some (newNodes, subst) => some (prev ++ ({ b with nodes := newNodes } :: bs), subst)
          | none => cancelOneCastPairInBlocks outerUsed bs (prev ++ [b])
termination_by bs => sizeOf bs

def cancelOneCastPairInNodes (outerUsed : List ValueId) :
    List IRNode → List IRNode → Option (List IRNode × List (ValueId × ValueId))
  | [], _ => none
  | n :: ns, prev =>
      have := n.sizeOf_regions_lt
      let sibUses := collectUsedValsNodes prev ++ collectUsedValsNodes ns ++ outerUsed
      match cancelOneCastPairInRegions sibUses n.regions [] with
      | some (newRegs, subst) => some (prev ++ ({ n with regions := newRegs } :: ns), subst)
      | none => cancelOneCastPairInNodes outerUsed ns (prev ++ [n])
termination_by ns => sizeOf ns

def cancelOneCastPairInRegions (outerUsed : List ValueId) :
    List IRRegion → List IRRegion → Option (List IRRegion × List (ValueId × ValueId))
  | [], _ => none
  | r :: rs, prev =>
      match cancelOneCastPairInRegion outerUsed r with
      | some (newR, subst) => some (prev ++ (newR :: rs), subst)
      | none => cancelOneCastPairInRegions outerUsed rs (prev ++ [r])
termination_by rs => sizeOf rs
end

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

/-- A pre-certified `GraphMorphism` paired with its derived LHS/RHS port domains. -/
structure CertifiedMorphism where
  gm       : GraphMorphism
  lhsOpDom : List TermConstraint
  lhsResDom : List TermConstraint
  rhsOpDom : List TermConstraint
  rhsResDom : List TermConstraint

def pickDom (primary fallback : TermConstraint) : TermConstraint :=
  if primary != .any then primary else fallback

/-- Splice a certified `GraphMorphism` (`1:1` same-type, `1:1` cross-type, `1:N`, or `0:1`)
    at a matched DAG subgraph, materializing domain-specialized `builtin.unrealized_conversion_cast`
    bridges only on boundary ports whose type or arity changes under `gm.boundary`. -/
private def spliceMatchedMorphism (cm : CertifiedMorphism) (valDom : ValueId → TermConstraint)
    (castSchema : OpSchema) (pfx : String) (blkNodes : List IRNode) (matchedIdxs : List Nat)
    (hOps hRes : List ValueId) : Option (List IRNode) :=
  let gm := cm.gm
  match gm.rhs.body.blocks with
  | [rhsBlk] =>
      let rhsOpFlat  := gm.rhs.boundary.operands.foldl (fun acc (_, vs) => acc ++ vs) []
      let rhsResFlat := gm.rhs.boundary.results.foldl (fun acc (_, vs) => acc ++ vs) []
      if gm.boundary.isIdentity hOps.length hRes.length &&
         rhsOpFlat.length == hOps.length && rhsResFlat.length == hRes.length then
        -- 1:1 same-type direct boundary conversion (no casts needed)
        let vmap := rhsOpFlat.zip hOps ++ rhsResFlat.zip hRes
        let bodyNodes := rhsBlk.nodes.filter (fun nd => !nd.schema.mechanisms.placement.returnLike)
        let spliced := remapNodesHygienic vmap pfx bodyNodes
        let matchedNodes := matchedIdxs.filterMap (fun i => blkNodes[i]?)
        match applyPropTransforms matchedNodes gm.propTransforms spliced with
        | some finalSpliced => some (replaceMatchedIndices blkNodes matchedIdxs finalSpliced)
        | none => none
      else
        -- General 1:1 cross-type / 1:N / 0:1 boundary conversion: materialize casts per mask/arity
        let srcCastRes := (List.range rhsOpFlat.length).map (fun i => s!"%{pfx}_sc_{i}")
        let tgtCastIn  := (List.range rhsResFlat.length).map (fun i => s!"%{pfx}_tc_{i}")
        let rhsOpGroups  := splitByArities gm.boundary.operandArities rhsOpFlat
        let castOpGroups := splitByArities gm.boundary.operandArities srcCastRes
        let rhsOpDomFlat := (List.range rhsOpFlat.length).map fun k =>
          pickDom (cm.rhsOpDom[k]?.getD .any) (gm.boundary.targetOpDomains[k]?.getD .any)
        let rhsOpDomGroups := splitByArities gm.boundary.operandArities rhsOpDomFlat
        let opBuilt := (hOps.zipIdx).foldl (fun (casts, vm) (hv, i) =>
          let rGrp := rhsOpGroups[i]?.getD []
          let cGrp := castOpGroups[i]?.getD []
          let shouldCast := (rGrp.length != 1) || (gm.boundary.operandCastMask[i]?.getD true)
          if !shouldCast then
            match rGrp with
            | [rOp] => (casts, vm ++ [(rOp, hv)])
            | _     => (casts, vm)
          else if cGrp.isEmpty then
            (casts, vm)
          else
            let inDom := pickDom (cm.lhsOpDom[i]?.getD .any) (valDom hv)
            let outDoms := rhsOpDomGroups[i]?.getD []
            (casts ++ [mkCastNode castSchema s!"{pfx}_src_cast_{i}" [hv] cGrp [inDom] outDoms],
             vm ++ rGrp.zip cGrp)) ([], [])

        let rhsResGroups  := splitByArities gm.boundary.resultArities rhsResFlat
        let castResGroups := splitByArities gm.boundary.resultArities tgtCastIn
        let rhsResDomFlat := (List.range rhsResFlat.length).map fun k =>
          pickDom (cm.rhsResDom[k]?.getD .any) (gm.boundary.targetResDomains[k]?.getD .any)
        let rhsResDomGroups := splitByArities gm.boundary.resultArities rhsResDomFlat
        let resBuilt := (hRes.zipIdx).foldl (fun (casts, vm) (hv, j) =>
          let rGrp := rhsResGroups[j]?.getD []
          let cGrp := castResGroups[j]?.getD []
          let shouldCast := (rGrp.length != 1) || (gm.boundary.resultCastMask[j]?.getD true)
          if !shouldCast then
            match rGrp with
            | [rRes] => (casts, vm ++ [(rRes, hv)])
            | _      => (casts, vm)
          else if cGrp.isEmpty then
            (casts, vm)
          else
            let outDom := pickDom (cm.lhsResDom[j]?.getD .any) (valDom hv)
            let inDoms := rhsResDomGroups[j]?.getD []
            (casts ++ [mkCastNode castSchema s!"{pfx}_tgt_cast_{j}" cGrp [hv] inDoms [outDom]],
             vm ++ rGrp.zip cGrp)) ([], [])

        let vmap := opBuilt.2 ++ resBuilt.2
        let bodyNodes := rhsBlk.nodes.filter (fun nd => !nd.schema.mechanisms.placement.returnLike)
        let spliced := remapNodesHygienic vmap pfx bodyNodes
        let matchedNodes := matchedIdxs.filterMap (fun i => blkNodes[i]?)
        match applyPropTransforms matchedNodes gm.propTransforms spliced with
        | some finalSpliced => some (replaceMatchedIndices blkNodes matchedIdxs (opBuilt.1 ++ finalSpliced ++ resBuilt.1))
        | none => none
  | _ => none

/-- Find the first illegal DAG subgraph in a block matching any certified `GraphMorphism`. -/
private def findMorphismMatchInBlock (tgt : ConversionTarget) (valDom : ValueId → TermConstraint)
    (morphisms : List CertifiedMorphism) (castSchema : OpSchema) (stepTag : String)
    (blkNodes : List IRNode) (outerUsed : List ValueId) :
    Option (String × List IRNode) :=
  let rec tryMorphs : List CertifiedMorphism → Option (String × List IRNode)
    | [] => none
    | cm :: rest =>
        let gm := cm.gm
        let rec tryPos (idx : Nat) : Nat → Option (String × List IRNode)
          | 0 => none
          | fuel + 1 =>
              match matchPatternAt gm.lhs blkNodes idx outerUsed gm.propTransforms with
              | some (hOps, hRes, matchedIdxs) =>
                  let matchedNodes := (blkNodes.zipIdx.filter (fun (_, i) => matchedIdxs.contains i)).map Prod.fst
                  if matchedNodes.any (fun n => !tgt.isNodeLegal n) then
                    match spliceMatchedMorphism cm valDom castSchema (stepTag ++ "_" ++ gm.name) blkNodes matchedIdxs hOps hRes with
                    | some newNodes => some (gm.name, newNodes)
                    | none => tryPos (idx + 1) fuel
                  else
                    tryPos (idx + 1) fuel
              | none => tryPos (idx + 1) fuel
        match tryPos 0 blkNodes.length with
        | some hit => some hit
        | none => tryMorphs rest
  tryMorphs morphisms

mutual
/-- Recursively apply one certified `GraphMorphism` to an illegal subgraph in a region. -/
def convertOnceInRegion (tgt : ConversionTarget) (valDom : ValueId → TermConstraint)
    (morphisms : List CertifiedMorphism) (castSchema : OpSchema) (stepTag : String)
    (outerUsed : List ValueId) (r : IRRegion) : Option (String × IRRegion) :=
  match convertOnceInBlocks tgt valDom morphisms castSchema stepTag outerUsed r.blocks [] with
  | some (mname, newBlocks) => some (mname, { r with blocks := newBlocks })
  | none => none
termination_by sizeOf r

def convertOnceInBlocks (tgt : ConversionTarget) (valDom : ValueId → TermConstraint)
    (morphisms : List CertifiedMorphism) (castSchema : OpSchema) (stepTag : String)
    (outerUsed : List ValueId) :
    List IRBlock → List IRBlock → Option (String × List IRBlock)
  | [], _ => none
  | b :: bs, prev =>
      have := b.sizeOf_nodes_lt
      let otherUses := collectUsedValsBlocks prev ++ collectUsedValsBlocks bs ++ outerUsed
      match findMorphismMatchInBlock tgt valDom morphisms castSchema stepTag b.nodes otherUses with
      | some (mname, newNodes) => some (mname, prev ++ ({ b with nodes := newNodes } :: bs))
      | none =>
          match convertOnceInNodes tgt valDom morphisms castSchema stepTag otherUses b.nodes [] with
          | some (mname, newNodes) => some (mname, prev ++ ({ b with nodes := newNodes } :: bs))
          | none => convertOnceInBlocks tgt valDom morphisms castSchema stepTag outerUsed bs (prev ++ [b])
termination_by bs => sizeOf bs

def convertOnceInNodes (tgt : ConversionTarget) (valDom : ValueId → TermConstraint)
    (morphisms : List CertifiedMorphism) (castSchema : OpSchema) (stepTag : String)
    (outerUsed : List ValueId) :
    List IRNode → List IRNode → Option (String × List IRNode)
  | [], _ => none
  | n :: ns, prev =>
      have := n.sizeOf_regions_lt
      let sibUses := collectUsedValsNodes prev ++ collectUsedValsNodes ns ++ outerUsed
      match convertOnceInRegions tgt valDom morphisms castSchema stepTag sibUses n.regions [] with
      | some (mname, newRegs) => some (mname, prev ++ ({ n with regions := newRegs } :: ns))
      | none => convertOnceInNodes tgt valDom morphisms castSchema stepTag outerUsed ns (prev ++ [n])
termination_by ns => sizeOf ns

def convertOnceInRegions (tgt : ConversionTarget) (valDom : ValueId → TermConstraint)
    (morphisms : List CertifiedMorphism) (castSchema : OpSchema) (stepTag : String)
    (outerUsed : List ValueId) :
    List IRRegion → List IRRegion → Option (String × List IRRegion)
  | [], _ => none
  | r :: rs, prev =>
      match convertOnceInRegion tgt valDom morphisms castSchema stepTag outerUsed r with
      | some (mname, newR) => some (mname, prev ++ (newR :: rs))
      | none => convertOnceInRegions tgt valDom morphisms castSchema stepTag outerUsed rs (prev ++ [r])
termination_by rs => sizeOf rs
end

/-- Substitute SSA value IDs in `CompositeBoundary.results` after inverse cast cancellation. -/
def substBoundaryResults (subst : List (ValueId × ValueId)) (b : CompositeBoundary) :
    CompositeBoundary :=
  let rep (v : ValueId) : ValueId :=
    match subst.find? (fun kv => kv.1 == v) with
    | some (_, v') => v'
    | none => v
  { b with results := b.results.map (fun (s, vs) => (s, vs.map rep)) }

end Essence
