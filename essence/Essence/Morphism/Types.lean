module

public import Essence.Tau
public import Essence.Query.Subsumption

/-! Type conversion at ordered source positions and its boundary relation. -/

public section

namespace Essence

/-- Boundary port-arity & type-conversion descriptor induced by a `TypeConverter τ`:
    - `operandArities[i]` = number of target ports produced for LHS operand `i` (`0`, `1`, or `N`);
    - `resultArities[j]`  = number of target ports produced for LHS result `j`;
    - `changesTypes`      = `true` for `1:1` cross-type dialect conversions (e.g., `tensor → memref`)
                            that materialize `builtin.unrealized_conversion_cast` bridges;
    - `operandCastMask` / `resultCastMask` = optional per-LHS-port flags selecting which `1:1` ports
                            need cast materialization (ports with `false` are wired directly);
    - `targetOpDomains` / `targetResDomains` = optional target `TermConstraint` domains certified
                            against `derive(rhs)` via `portDomainRefines`;
    - `allowedAddedEffects` = explicitly licensed `EffectKind`s that RHS may add beyond LHS
                            (e.g., `[.alloc]` for `tensor.empty → memref.alloc`, `[.read]` for
                             `tensor.extract → memref.load`); default `[]` forbids any added effects;
    - `allowWeakerSpec`   = whether RHS may weaken `Speculatability` (default `false`). -/
structure BoundaryMorphism where
  operandArities      : List Nat
  resultArities       : List Nat
  /-- Zero-based RHS positions with no source. All other targets are
      linked in order, independently on each side. -/
  createdOperands     : List Nat := []
  createdResults      : List Nat := []
  changesTypes        : Bool := false
  operandCastMask     : List Bool := []
  resultCastMask      : List Bool := []
  targetOpDomains     : List TermConstraint := []
  targetResDomains    : List TermConstraint := []
  allowedAddedEffects : List EffectKind := []
  allowWeakerSpec     : Bool := false
  deriving BEq, Repr

/-- Canonical identity boundary morphism (`1:1` same-type on every operand and result port). -/
def BoundaryMorphism.identity (opCount resCount : Nat) : BoundaryMorphism :=
  { operandArities := List.replicate opCount 1
    resultArities  := List.replicate resCount 1 }

/-- Convert a list of per-source-port arities on `side` into relational `Tau` links (`1:N`)
    and explicit `dropped` ports (`1:0`). -/
def BoundaryMorphism.sideLinksAndDrops (side : PortSide) :
    Nat → Nat → List Nat → List (PortRef × PortRef) × List PortRef
  | _, _, [] => ([], [])
  | srcIdx, tgtOff, ar :: rest =>
      let (restLinks, restDrops) := sideLinksAndDrops side (srcIdx + 1) (tgtOff + ar) rest
      if ar == 0 then
        (restLinks, ⟨side, srcIdx⟩ :: restDrops)
      else
        let hereLinks := (List.range ar).map fun j => (⟨side, srcIdx⟩, ⟨side, tgtOff + j⟩)
        (hereLinks ++ restLinks, restDrops)

/-- Reserve the created slots before placing the ordered source groups. -/
private def linkedPositions (count : Nat) (created : List Nat) : List Nat :=
  (List.range count).filter fun i => !created.contains i

private def placeLinks (count : Nat) (created : List Nat) (links : List (PortRef × PortRef)) :=
  if created.isEmpty then links else
  let positions := linkedPositions count created
  links.map fun (p, q) => (p, { q with index := positions[q.index]?.getD count })

def BoundaryMorphism.toTau (m : BoundaryMorphism) (src tgt : CompositeBoundary) : Tau src tgt :=
  let (ins, inDrops) := sideLinksAndDrops .input 0 0 m.operandArities
  let (outs, outDrops) := sideLinksAndDrops .output 0 0 m.resultArities
  { links := placeLinks tgt.operands.length m.createdOperands ins ++
             placeLinks tgt.results.length m.createdResults outs
    dropped := inDrops ++ outDrops
    created := m.createdOperands.map (PortRef.mk .input) ++ m.createdResults.map (PortRef.mk .output)
    provenance := "BoundaryMorphism.toTau" }

private theorem BoundaryMorphism.sideLinksAndDrops_replicate_one (side : PortSide) :
    ∀ (n k : Nat),
      BoundaryMorphism.sideLinksAndDrops side k k (List.replicate n 1) =
        ((List.range n).map (fun i => (⟨side, k + i⟩, ⟨side, k + i⟩)), [])
  | 0, k => by simp [BoundaryMorphism.sideLinksAndDrops]
  | n + 1, k => by
      simp only [List.replicate_succ, BoundaryMorphism.sideLinksAndDrops,
        List.range_one, List.map_singleton, Nat.add_zero, List.singleton_append]
      rw [sideLinksAndDrops_replicate_one side n (k + 1)]
      rw [List.range_succ_eq_map]
      simp [List.map_map, Function.comp, Nat.add_comm]
      intro a _
      omega

/-- **Fusion Theorem (`BoundaryMorphism.toTau_identity`)**:
    Projecting `BoundaryMorphism.identity` onto `Tau` produces a correspondence
    relationally equivalent (in fact identical) to `Tau.id b`, and always accepted. -/
theorem BoundaryMorphism.toTau_identity_relEquiv (b : CompositeBoundary) :
    Tau.RelEquiv
      ((BoundaryMorphism.identity b.operands.length b.results.length).toTau b b)
      (Tau.id b) := by
  have hIn  := BoundaryMorphism.sideLinksAndDrops_replicate_one .input b.operands.length 0
  have hOut := BoundaryMorphism.sideLinksAndDrops_replicate_one .output b.results.length 0
  simp only [Nat.zero_add] at hIn hOut
  refine ⟨?_, ?_, ?_⟩
  · intro l
    simp only [BoundaryMorphism.toTau, BoundaryMorphism.identity, hIn, hOut, Tau.id,
      CompositeBoundary.ports, List.map_append, List.map_map]
    rfl
  · intro p
    simp [BoundaryMorphism.toTau, BoundaryMorphism.identity, hIn, hOut, Tau.id]
  · intro q
    simp [BoundaryMorphism.toTau, BoundaryMorphism.identity, hIn, hOut, Tau.id]

/-- Check whether `m` is the exact `1:1` same-type identity boundary mapping. -/
def BoundaryMorphism.isIdentity (m : BoundaryMorphism) (opCount resCount : Nat) : Bool :=
  m.createdOperands.isEmpty && m.createdResults.isEmpty && !m.changesTypes &&
  m.targetOpDomains.isEmpty &&
  m.targetResDomains.isEmpty &&
  m.allowedAddedEffects.isEmpty &&
  !m.allowWeakerSpec &&
  m.operandArities == List.replicate opCount 1 &&
  m.resultArities == List.replicate resCount 1

/-- Declarative type-domain conversion rule (`sourceDomain ↦ targetDomain` for `1:1`, or
    `sourceDomain ↦ targetDomains` for `1:N` type unpacking such as `complex<f32> ↦ [f32, f32]`),
    forming the single first-class `TypeConverterSpec` (`τ`) shared across `GraphMorphism`,
    `checkGraphMorphism`, `ConversionTargetSpec`, structural signature conversion, and
    cast materialization. -/
structure TypeConversionRule where
  sourceDomain  : TermConstraint
  targetDomain  : TermConstraint
  targetDomains : List TermConstraint := []
  deriving BEq, Repr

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

/-- **First-Class Declarative `TypeConverterSpec` (`τ`)**:
    A single serializable, executable, and formally checkable type-conversion object shared
    across `GraphMorphism`, `checkGraphMorphism`, `ConversionTargetSpec`, structural
    signature conversion, and `UnrealizedConversionCast` materialization. -/
structure TypeConverterSpec where
  rules : List TypeConversionRule := []
  deriving BEq, Repr

/-- Identity `TypeConverterSpec` (`τ = id`, no rules). -/
def TypeConverterSpec.id : TypeConverterSpec := { rules := [] }

/-- One source position determines an ordered image. An unchanged
    position contributes itself and needs no materialization. -/
structure TypeImage where
  source : TermConstraint
  replacement : Option (List TermConstraint)

def TypeImage.targets (x : TypeImage) := x.replacement.getD [x.source]

abbrev TypePlan := List TypeImage

def TypeConverterSpec.plan (tc : TypeConverterSpec) (ds : List TermConstraint) : TypePlan :=
  ds.map fun d => ⟨d, matchTypeConversionMany tc.rules d⟩

def TypePlan.widths (xs : TypePlan) := xs.map (·.targets.length)
def TypePlan.mask (xs : TypePlan) := xs.map (·.replacement.isSome)
def TypePlan.changed (xs : TypePlan) := xs.any (·.replacement.isSome)
def TypePlan.constraints (xs : TypePlan) := xs.flatMap (·.replacement.getD [.any])

def BoundaryMorphism.ofPlans (ops res : TypePlan)
    (allowedAddedEffects : List EffectKind := []) (allowWeakerSpec : Bool := false) :
    BoundaryMorphism :=
  let anyCh := ops.changed || res.changed
  { operandArities := ops.widths, resultArities := res.widths, changesTypes := anyCh
    operandCastMask := if anyCh then ops.mask else []
    resultCastMask := if anyCh then res.mask else []
    targetOpDomains := if anyCh then ops.constraints else []
    targetResDomains := if anyCh then res.constraints else []
    allowedAddedEffects, allowWeakerSpec }

def TypeConverterSpec.induceBoundary (tc : TypeConverterSpec)
    (ops res : List TermConstraint) (effects : List EffectKind := []) (weaker : Bool := false) :=
  BoundaryMorphism.ofPlans (tc.plan ops) (tc.plan res) effects weaker

theorem TypeConverterSpec.plan_sound (tc : TypeConverterSpec) (ds : List TermConstraint)
    {i : Nat} {x : TypeImage} {ts : List TermConstraint} (pos : (tc.plan ds)[i]? = some x) (matched : x.replacement = some ts) :
    ds[i]? = some x.source ∧ ts ≠ [] ∧
    ∃ r ∈ tc.rules, r.effectiveTargets = ts ∧
      ∀ ρ t, satTermC ρ t x.source → satTermC ρ t r.sourceDomain := by
  simp only [plan, List.getElem?_map, Option.map_eq_some_iff] at pos
  obtain ⟨d, hd, rfl⟩ := pos
  exact ⟨hd, matchTypeConversionMany_sound _ _ _ matched⟩

theorem TypeConverterSpec.induceBoundary_id (ops res : List TermConstraint) :
    TypeConverterSpec.id.induceBoundary ops res = BoundaryMorphism.identity ops.length res.length := by
  have unit (ds) : (TypeConverterSpec.id.plan ds).widths = List.replicate ds.length 1 := by
    simp [plan, id, TypePlan.widths, TypeImage.targets, matchTypeConversionMany, Function.comp_def,
      List.map_const']
  have unchanged (ds) : (TypeConverterSpec.id.plan ds).changed = false := by
    simp [plan, id, TypePlan.changed, matchTypeConversionMany]
  simp [induceBoundary, BoundaryMorphism.ofPlans, unit, unchanged, BoundaryMorphism.identity]

#print axioms TypeConverterSpec.plan_sound

end Essence
