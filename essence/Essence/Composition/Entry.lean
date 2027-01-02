module

public import Essence.Composition.Regions

/-! State cardinalities and entry types before selecting a concrete
    partition. A local definition need not have a user. -/

@[expose] public section

namespace Essence.Wiring

def entryPin (r : VarId) (i : Nat) (t : Term) (v : VarId) : List Constraint :=
  [.rangeAt r (.const i) v, .termSat v (.eqConst t)]

theorem entryPin_iff (r i t v) (ρ : Env) :
    satCore ρ (entryPin r i t v) ↔ (ρ.rVal r)[i]? = some t ∧ ρ.tVal v = t := by
  simp [entryPin, satCore, satConstraint, IntExpr.eval, satTermC]
  grind

def Owner.entryFacts (o : Owner) (s : OpSchema) : BuildResult (List Constraint) := do
  let slots := s.regions
  unless slots.length == o.bodies.length && slots.all (·.variadicity == .single) do
    throw (.unknown, s!"expected one body per fixed region on {o.node}")
  let rows ← (slots.zip o.bodies).mapM fun (slot, blocks) => do
    if blocks.tail.any (!·.argumentTypes.isEmpty) then
      throw (.unknown, "literal block types require an entry slot")
    let some b := blocks.head? | return []
    unless b.argumentTypes.all (fun (i, _) => i < b.arguments.length) do
      throw (.reject, s!"missing argument in {o.node}.{slot.name}")
    return b.argumentTypes.map (slot.entryArgRange, ·)
  let fresh := VarId.freshPrefix (s.reservedTerms ++ s.formula.support.tVars)
  return rows.flatten.zipIdx.flatMap fun ((r, i, t), j) =>
    entryPin r i t (.named (fresh ++ toString j))

def Owner.widths (o : Owner) (p : Part) : BuildResult (Option (List Nat)) := do
  let some .returns := o.transfers | return p.outputSizes
  let row :: more := o.blocks.filterMap (·.returns) | return p.outputSizes
  unless more.all (·.length == row.length) do throw (.reject, s!"inconsistent result rows on {o.node}")
  let layout := p.node.schema.outputLayout
  let known := (p.fixed.map Prod.snd).orElse fun _ => p.outputSizes
  let some widths := layout.partition? row.length known |
    throw (if layout.sufficient known then .reject else .unknown, s!"cannot group results of {o.node}")
  return some widths

def Owner.minimum (o : Owner) : Nat × Nat :=
  match o.transfers with
  | some (.links edges _) =>
    let need (side : RegionTransfer → Essence.Endpoint) :=
      PortLayout.extent (edges.flatMap fun e => if (side e).point == 0 then (side e).indices else [])
    (need RegionTransfer.source, need RegionTransfer.target)
  | _ => (0, 0)

def Part.locate (os : List Owner) (p : Part) : BuildResult Part := do
  let some o := os.find? (·.node == p.node.id) | return p
  let outputSizes ← o.widths p
  let pins ← o.entryFacts p.node.schema
  let formula := p.node.schema.formula.append ⟨pins, []⟩
  return { p with outputSizes, minimum := o.minimum, node.schema.formula := formula }

#print axioms entryPin_iff

end Essence.Wiring
