module

public import Essence.Morphism.Subdivision
public import Essence.Morphism.Indexed
public import Essence.Morphism.Hygiene

/-! One signature for all exits of a callable. A source position may
    supply several target values, independently of its SSA spelling. -/

@[expose] public section

namespace Essence

structure SignaturePlan where
  inputs : TypePlan
  outputs : TypePlan

namespace SignaturePlan

def side (p : SignaturePlan) : PortSide → TypePlan
  | .input => p.inputs
  | .output => p.outputs

def widths (p : SignaturePlan) (s : PortSide) := (p.side s).widths

/-- Follow the same ordered image as SSA values. At an unchanged position
    the source fact survives even if a neighboring position was split. -/
def pinImage (p : SignaturePlan) (a : TypePin) : List (PortRef × TermConstraint) :=
  let xs := p.side a.1.side
  let targets := (xs[a.1.index]?.bind (·.replacement)).getD [a.2]
  let positions := Rows.expand xs.widths [a.1.index]
  positions.zipWith (fun i d => (⟨a.1.side, i⟩, d)) targets

/-- A change introduces a requirement even when the old domain was
    inferred from the body. Unchanged positions carry their original facts. -/
def sources (p : SignaturePlan) (b : CompositeBoundary) :=
  let extra (side : PortSide) := (p.side side).zipIdx.filterMap fun (x, i) =>
    let pos := PortRef.mk side i
    if x.replacement.isSome && !b.typePins.any (·.1 == pos) then some (pos, x.source) else none
  b.typePins ++ extra .input ++ extra .output

def reserved (b : CompositeBoundary) :=
  b.extVars.tVars ++ b.typePins.flatMap fun pin => pin.2.tVars ++ pin.2.iVars

def parameters (p : SignaturePlan) (a : TypePin) :=
  (p.pinImage a).flatMap fun pin => pin.2.tVars ++ pin.2.iVars

/-- A converter is applied independently at each source position. The
    members of one image share its parameters, apart from the host. -/
def localize (p : SignaturePlan) (b : CompositeBoundary) (a : TypePin) (v : VarId) : VarId :=
  let side := if a.1.side == .input then "i" else "o"
  .named (VarId.freshPrefix (reserved b) ++ "$" ++ side ++ "_" ++
    Nat.repr a.1.index ++ "_" ++ Nat.repr ((p.parameters a).idxOf v))

def imagePins (p : SignaturePlan) (b : CompositeBoundary) (a : TypePin) :=
  if ((p.side a.1.side)[a.1.index]?.bind (·.replacement)).isSome then
    (p.pinImage a).map (Prod.map id (TermConstraint.mapVars (p.localize b a)))
  else p.pinImage a

def transportPins (p : SignaturePlan) (b : CompositeBoundary) :=
  (p.sources b).flatMap (p.imagePins b)

def concrete (p : SignaturePlan) (b : CompositeBoundary) :=
  (p.transportPins b).all (·.2.fixed?.isSome)

end SignaturePlan

def IRRegion.exits (r : IRRegion) : List (Nat × BlockId × List ValueId) :=
  if r.kind == .ssaCFG then
    r.blocks.zipIdx.filterMap fun (b, i) => b.returned?.map fun vs => (i, b.id, vs)
  else []

theorem IRRegion.exit_rows (r : IRRegion) : r.exits.map (·.2.2) = r.returnRows := by
  have rows (bs : List IRBlock) (i : Nat) :
      ((bs.zipIdx i).filterMap fun (b, j) => b.returned?.map fun vs => (j, b.id, vs)).map
        (·.2.2) = bs.filterMap IRBlock.returned? := by
    induction bs generalizing i with
    | nil => rfl
    | cons b bs ih =>
      cases h : b.returned? <;> simp [List.zipIdx_cons, h, ih]
  unfold exits returnRows
  split
  · exact rows _ _
  · rfl

def jointDomain (dom : ValueId → TermConstraint) (rows : List (List ValueId))
    (i : Nat) (decl : TermConstraint) :=
  (Rows.atIndex rows i).foldr (fun v d => pickDom (dom v) d) decl

theorem jointDomain_iff (dom : ValueId → TermConstraint) (rows : List (List ValueId))
    (i : Nat) (decl : TermConstraint) (ρ : Env) (t : Term) :
    satTermC ρ t (jointDomain dom rows i decl) ↔
      satTermC ρ t decl ∧ ∀ row ∈ rows, ∀ v, row[i]? = some v → satTermC ρ t (dom v) := by
  unfold jointDomain Rows.atIndex
  induction rows with
  | nil => simp
  | cons row rows ih =>
    cases h : row[i]? <;> simp [h, pickDom_iff, ih, and_left_comm]

namespace SignaturePlan

def make (tc : TypeConverterSpec) (dom : ValueId → TermConstraint)
    (ins outs : List TermConstraint) (entry : List ValueId) (rows : List (List ValueId)) : SignaturePlan :=
  let plan (ds : List TermConstraint) (vs : List (List ValueId)) :=
    tc.plan (ds.zipIdx.map fun (d, i) => jointDomain dom vs i d)
  ⟨plan ins [entry], plan outs rows⟩

def ofComposite (tc : TypeConverterSpec) (dom : ValueId → TermConstraint) (c : CompositeDef) :=
  let ins := c.boundary.operands.flatMap Prod.snd
  let outs := c.boundary.results.flatMap Prod.snd
  make tc dom (ins.map dom) (outs.map dom) ins c.body.returnRows

def changed (p : SignaturePlan) := p.inputs.changed || p.outputs.changed

def boundary (p : SignaturePlan) := BoundaryMorphism.ofPlans p.inputs p.outputs

def resultTag (tag : String) (i : Nat) := s!"{tag}_res_{i}"

/-- Entry values become results of inverse materializations. Each exit
    supplies the same ordered slices in the forward direction. -/
def rewrite (p : SignaturePlan) (dom : ValueId → TermConstraint) (cast : OpSchema)
    (tag : String) (r : IRRegion) : IRRegion × ValueTransfers :=
  let blocks := r.blocks.zipIdx.map fun (b, i) =>
    let (args, initial, ins) := if i == 0 then
        ((p.inputs.images (tag ++ "_arg") b.args).flatten,
         p.inputs.casts (tag ++ "_arg") b.args dom cast false, p.inputs.changedAt (tag ++ "_arg") b.args)
      else (b.args, [], [])
    let (tail, outs) := match b.nodes.reverse with
      | last :: rev =>
        if r.kind == .ssaCFG && b.returned?.isSome then
          match Subdivision.operands? last p.outputs dom cast (resultTag tag i) with
          | some (exit, casts, tx) => (rev.reverse ++ casts ++ [exit], tx)
          | none => (b.nodes, [])
        else (b.nodes, [])
      | [] => ([], [])
    ({ b with args, nodes := initial ++ tail }, ins ++ outs)
  ({ r with blocks := blocks.map Prod.fst }, blocks.flatMap Prod.snd)

abbrev Slots := List (PortSlot × List ValueId)

/-- Select a complete slice from a source row at the same position.
    Different result positions may have different representative exits. -/
def select? (vs : List ValueId) (exits : List (List ValueId × List (List ValueId))) :
    Option (List (List ValueId)) :=
  vs.zipIdx.mapM fun (v, i) => do
    let (_, images) ← exits.find? (fun pair => pair.1[i]? == some v)
    images[i]?

def providers (p : SignaturePlan) (tag : String) (c : CompositeDef) :=
  c.body.exits.map fun (i, _, row) => (row, p.outputs.images (resultTag tag i) row)

def transfers (p : SignaturePlan) (tag : String) (r : IRRegion) : ValueTransfers :=
  p.inputs.changedAt (tag ++ "_arg") ((r.blocks.head?.map IRBlock.args).getD []) ++
    r.exits.flatMap fun (i, _, vs) => p.outputs.changedAt (resultTag tag i) vs

/-- A variadic group stays one group even for a single actual value.
    A fixed slot splits into fixed slots. Other roles keep their cardinality. -/
def slotImage (fresh : String) (s : PortSlot) (values : List ValueId) : Slots :=
  if s.variadicity != .single || values.length == 1 then [(s, values)]
  else values.zipIdx.map fun (v, j) =>
    let split := fun (x : String) => s!"{fresh}{j}_{x}"
    ({ s with name := split s.name, rangeVar := split s.rangeVar.spelling
              elemVar? := s.elemVar?.map fun x => .named (split x.spelling) }, [v])

def regroup (fresh : String) (slots : Slots) (images : List (List ValueId)) : Slots :=
  let columns := Rows.positions (slots.map (·.2.length))
  (slots.zip columns).flatMap fun ((s, _), indices) =>
    slotImage fresh s (Rows.column images indices)

def groups? (p : SignaturePlan) (tag : String) (c : CompositeDef) : Option (Slots × Slots) := do
  let b := c.boundary
  let ins := b.operands.flatMap Prod.snd
  let outs := b.results.flatMap Prod.snd
  guard (c.body.blocks.head?.map IRBlock.args == some ins)
  guard (c.body.returnRows.all (·.length == outs.length))
  let inputImages := p.inputs.images (tag ++ "_arg") ins
  let outputImages ← select? outs (p.providers tag c)
  let slotNames := (b.operands ++ b.results).map (fun pair => VarId.named pair.1.name)
  let fresh := VarId.freshPrefix (c.extVars.tVars ++ c.extVars.rVars ++ slotNames)
  return (regroup fresh b.operands inputImages, regroup fresh b.results outputImages)

end SignaturePlan

def convertCompositeBoundary (rules : List TypeConversionRule) (dom : ValueId → TermConstraint)
    (cast : OpSchema) (c : CompositeDef) : CompositeDef × ValueTransfers := Id.run do
  if rules.isEmpty then return (c, [])
  let plan := SignaturePlan.ofComposite ⟨rules⟩ dom c
  if !plan.changed then return (c, [])
  let tag := freshPrefix c "sig" true
  let some (operands, results) := plan.groups? tag c | return (c, [])
  let (body, changes) := plan.rewrite dom cast tag c.body
  let typePins := plan.transportPins c.boundary
  let owner? := c.boundary.owner?.map (IndexedField.update plan.widths)
  return ({ c with body, boundary := { c.boundary with operands, results, typePins, owner? } }, changes)

#print axioms IRRegion.exit_rows
#print axioms jointDomain_iff

end Essence
