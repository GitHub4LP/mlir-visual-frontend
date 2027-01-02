module

public import Essence.Contract.Evidence
public import Essence.IR.Binding
public import Essence.Morphism.Conversion
public import Essence.Morphism.SSA
public import Essence.Query.Subsumption

/-! Materialize type changes and reconcile certified inverse casts. -/

public section

namespace Essence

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

/-- Match producers by the complete ordered SSA tuple, independently of
    block layout. Structural WF supplies unique definitions across regions. -/
private def castNodes (r : IRRegion) : List IRNode :=
  r.blocks.attach.flatMap fun b => b.val.nodes.attach.flatMap fun n =>
    (if isUnrealizedCastNode n.val && n.val.regions.isEmpty then [n.val] else []) ++
      n.val.regions.attach.flatMap fun child => castNodes child.val
termination_by sizeOf r
decreasing_by
  have h₁ := r.sizeOf_blocks_lt
  have h₂ := b.val.sizeOf_nodes_lt
  have h₃ := n.val.sizeOf_regions_lt
  have h₄ := List.sizeOf_lt_of_mem b.property
  have h₅ := List.sizeOf_lt_of_mem n.property
  have h₆ := List.sizeOf_lt_of_mem child.property
  omega

private def eraseCastDefs (dead : List ValueId) (r : IRRegion) : IRRegion :=
  let blocks := r.blocks.attach.map fun b =>
    let nodes := b.val.nodes.attach.filterMap fun n =>
      if isUnrealizedCastNode n.val && (nodeAllResults n.val).any dead.contains then none
      else
        let children := n.val.regions.attach.map fun child => eraseCastDefs dead child.val
        some { n.val with regions := children }
    { b.val with nodes := nodes }
  { r with blocks }
termination_by sizeOf r
decreasing_by
  have h₁ := r.sizeOf_blocks_lt
  have h₂ := b.val.sizeOf_nodes_lt
  have h₃ := n.val.sizeOf_regions_lt
  have h₄ := List.sizeOf_lt_of_mem b.property
  have h₅ := List.sizeOf_lt_of_mem n.property
  have h₆ := List.sizeOf_lt_of_mem child.property
  omega

/-- Remove the consumer, preserving a producer with any other reader.
    Apply the same redirect to every use, including successor arguments,
    nested captures and uses in a different block. -/
def collectCastCancelsInRegion (outerUsed : List ValueId) (r : IRRegion)
    (core : List Constraint := []) :
    List (IRRegion × SSAMap) :=
  let casts := castNodes r
  let reads := collectUsedValsRegion r ++ outerUsed
  casts.filterMap fun c2 => do
    let mid := nodeAllOperands c2
    let dst := nodeAllResults c2
    guard (!mid.isEmpty && !dst.isEmpty)
    let c1 ← casts.find? (fun n => nodeAllResults n == mid)
    let src := nodeAllOperands c1
    guard (castRoundTripLegal c1 c2 && !src.any dst.contains && !mid.any dst.contains)
    let dead := if mid.all (fun v => reads.count v == 1) then dst ++ mid else dst
    let σ := dst.zip src
    -- An imported cast has no implicit inverse. A typed materialization
    -- pair may still be attempted conditionally under its declared domains.
    let specialized (n : IRNode) :=
      (List.range (nodeAllOperands n).length).any (fun i => castInputDomain n i != .any) ||
      (List.range (nodeAllResults n).length).any (fun i => castOutputDomain n i != .any)
    guard ((specialized c1 && specialized c2) ||
      σ.all (fun (x,y) => coreForcesEq core (valTVar x) (valTVar y)))
    return (substValsRegion σ (eraseCastDefs dead r), σ)

/-- Backwards-compatible single-step cast cancellation (first candidate). -/
def cancelOneCastPairInRegion (outerUsed : List ValueId) (r : IRRegion) :
    Option (IRRegion × List (ValueId × ValueId)) :=
  (collectCastCancelsInRegion outerUsed r (regionFormula r).core).head?

mutual
/-- Strip dangling internal `TermVar`/`IntVar` references from a `TermConstraint` before
    attaching it to a materialized `builtin.unrealized_conversion_cast` bridge, preserving
    all ground/head/constructor type structure (`tensor`, `memref`, `int`, `float`, `index`, ...). -/
private def sanitizeCastDomain : TermConstraint → TermConstraint
  | .any => .any
  | .eqConst t => .eqConst t
  | .base d n => .base d n
  | .test g => .test g
  | .product k ps => .product k (sanitizeCastDomainList ps)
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
  let inRVar := (castSchema.operands.head?.map (·.rangeVar)).getD (.named "inputs")
  let outRVar := (castSchema.results.head?.map (·.rangeVar)).getD (.named "outputs")
  let mkDomCs (rVar : VarId) (pfx : String) (doms : List TermConstraint) : List Constraint :=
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

/-- Substitute SSA value IDs in `CompositeBoundary.results` after inverse cast cancellation. -/
def substBoundaryResults (subst : List (ValueId × ValueId)) (b : CompositeBoundary) :
    CompositeBoundary :=
  { b with results := b.results.map (fun (s, vs) => (s, vs.map (redirected subst))) }

end Essence
