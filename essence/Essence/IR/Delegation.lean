module

public import Essence.IR.Outputs
public import Essence.IR.Binding
public import Essence.IR.BoundaryTypes

/-! Resolve delegated properties, regions and successors at the declared owners. -/

public section

namespace Essence

/-- External links and the control flow that they expose. A missing binding
    is an open obligation. An explicit but dangling binding is a WF error. -/
structure BoundaryDelegation where
  formula : Formula := .empty
  errors : List String := []
  properties : List (PropertySlot × NodeId × PropertySlot) := []
  branches : List RegionBranchEdge := []
  bounds : List InvocationBounds := []

namespace BoundaryDelegation

private def link (d : BoundaryDelegation) (cs : List Constraint) : BoundaryDelegation :=
  { d with formula := d.formula.append ⟨cs, []⟩ }

private def pending (d : BoundaryDelegation) (id : String) (ts rs : List VarId) : BoundaryDelegation :=
  { d with formula := d.formula.append ⟨[], [⟨"boundary." ++ id, ts, [], rs⟩]⟩ }

private def invalid (d : BoundaryDelegation) (reason : String) : BoundaryDelegation :=
  { d with errors := reason :: d.errors }

/-- Keep the owner of each slot. Multiply bounds only along a known single
    execution path. A graph region or a CFG with multiple blocks has no such guarantee. -/
private def owners (r : IRRegion) (visits : InvocationBounds) : List (IRNode × InvocationBounds) :=
  let count := if r.kind == .ssaCFG && r.blocks.length == 1 then visits else {}
  r.blocks.flatMap fun b => b.nodes.flatMap fun n =>
    (n, count) :: n.regions.attach.zipIdx.flatMap fun (⟨child, _⟩, i) =>
      let bound := (n.schema.mechanisms.flow.invocationBounds[i]?).getD {}
      owners child (count.mul bound)
termination_by sizeOf r
decreasing_by
  have := r.sizeOf_blocks_lt
  have := b.sizeOf_nodes_lt
  have := n.sizeOf_regions_lt
  grind [→ List.sizeOf_lt_of_mem]

private def portRange? (slots : List PortSlot) (groups : List (List ValueId))
    (outer : List (PortSlot × List ValueId)) (v : VarId) : Option VarId := do
  let [(_, vs)] := (slots.zip groups).filter (·.1.rangeVar == v) | none
  guard (!vs.isEmpty)
  let [(slot, _)] := outer.filter (·.2 == vs) | none
  return slot.rangeVar

private def exportEdge? (b : CompositeBoundary) (n : IRNode) (e : RegionBranchEdge) :
    Option RegionBranchEdge := do
  let slot := fun i => do
    let reg ← n.regions[i]?
    let inner ← n.schema.regions[i]?
    let [((outer, _), j)] := b.regions.zipIdx.filter (·.1.2 == some reg.id) | none
    return (inner, outer, j)
  let (src, sv) ← match e.src with
    | .parent => do
      let v ← portRange? n.schema.operands n.operandVals b.operands e.srcRangeVar
      pure (RegionBranchPoint.parent, v)
    | .regionTerm i t => do
      let (inner, outer, j) ← slot i
      guard (inner.yieldedRange == e.srcRangeVar)
      pure (RegionBranchPoint.regionTerm j t, outer.yieldedRange)
  let (dst, dv) ← match e.dst with
    | .parentExit => do
      let v ← portRange? n.schema.results n.resultVals b.results e.dstRangeVar
      pure (RegionBranchTarget.parentExit, v)
    | .regionEntry i => do
      let (inner, outer, j) ← slot i
      guard (inner.entryArgRange == e.dstRangeVar)
      pure (RegionBranchTarget.regionEntry j, outer.entryArgRange)
  return { e with src, dst, srcRangeVar := sv, dstRangeVar := dv }

private def resolve (b : CompositeBoundary) (body : IRRegion) : BoundaryDelegation := Id.run do
  if b.properties.isEmpty && b.regions.isEmpty && b.successors.isEmpty then return {}
  let nodes := owners body ⟨1, some 1⟩
  let mut d : BoundaryDelegation := {}
  for (slot, target) in b.properties do
    let some (nid, field) := target
      | d := d.pending s!"property:{slot.name}" slot.variables []; continue
    let [(n, _)] := nodes.filter (·.1.id == nid)
      | d := d.invalid s!"missing or ambiguous property owner '{nid}'"; continue
    let [p] := n.schema.properties.filter (·.matchesField field)
      | d := d.invalid s!"missing or ambiguous property '{nid}.{field}'"; continue
    d := { d with properties := (slot, nid, p) :: d.properties }
    d := d.link (slot.links p (nsVar nid))
    if slot.typeVar?.isSome != p.typeVar?.isSome then
      d := d.pending s!"property-type:{slot.name}" (slot.variables ++ p.variables.map (nsVar nid)) []
  for (slot, i) in b.successors.zipIdx do
    let some (nid, name) := b.successorBindings.lookup i
      | d := d.pending s!"successor:{slot.name}" [] [slot.argRange]; continue
    let [(n, _)] := nodes.filter (·.1.id == nid)
      | d := d.invalid s!"missing or ambiguous successor owner '{nid}'"; continue
    let [s] := n.schema.successors.filter (·.name == name)
      | d := d.invalid s!"missing or ambiguous successor '{nid}.{name}'"; continue
    if n.schema.successors.all (·.variadicity == .single) && !fixedSuccessors n then
      d := d.invalid s!"missing successor edge for '{nid}.{name}'"; continue
    if !fixedSuccessors n || slot.variadicity != .single then
      d := d.pending s!"successor:{nid}.{name}" [] [slot.argRange]
    else
      d := d.link [.rangeEq slot.argRange (nsVar nid s.argRange)]
  for (slot, rid) in b.regions do
    let deps := [slot.entryArgRange, slot.yieldedRange]
    let some id := rid
      | d := d.pending s!"region:{slot.name}" [] deps; d := { d with bounds := d.bounds ++ [{}] }; continue
    let [(n, count, reg, i)] := nodes.flatMap (fun (n, count) =>
        n.regions.zipIdx.filterMap fun (reg, i) => if reg.id == id then some (n, count, reg, i) else none)
      | d := d.invalid s!"missing or ambiguous region '{id}'"; continue
    if reg.kind != slot.kind || (slot.singleBlock && reg.blocks.length > 1) then
      d := d.invalid s!"region '{id}' violates its exported slot"; continue
    let flow := n.schema.mechanisms.flow
    let bound := (flow.invocationBounds[i]?).getD {}
    d := { d with bounds := d.bounds ++ [count.mul bound] }
    if !fixedRegions n || slot.variadicity != .single then
      d := d.pending s!"region:{id}" [] deps; continue
    let some inner := n.schema.regions[i]?
      | d := d.invalid s!"missing region slot for '{id}'"; continue
    d := d.link [.rangeEq slot.entryArgRange (nsVar n.id inner.entryArgRange),
                 .rangeEq slot.yieldedRange (nsVar n.id inner.yieldedRange)]
    for e in flow.regionBranches do
      let touches := (match e.src with | .regionTerm k _ => k == i | _ => false) ||
                     (match e.dst with | .regionEntry k => k == i | _ => false)
      if !touches then continue
      match exportEdge? b n e with
      | some edge => d := { d with branches := d.branches.insert edge }
      | none => d := d.pending s!"flow:{n.id}:{id}" [] (deps ++ [nsVar n.id e.srcRangeVar, nsVar n.id e.dstRangeVar])
  return d

end BoundaryDelegation

@[expose] def CompositeBoundary.validPorts (b : CompositeBoundary) :=
  ((b.operands ++ b.results).all fun (p, xs) => p.variadicity.validCount xs.length) && b.validPins

theorem CompositeBoundary.validCounts {b : CompositeBoundary} (ok : b.validPorts) :
    (b.operands ++ b.results).all fun (p, xs) => p.variadicity.validCount xs.length := by
  simp only [validPorts, Bool.and_eq_true] at ok
  exact ok.1

def CompositeDef.delegation (c : CompositeDef) : BoundaryDelegation :=
  let d := BoundaryDelegation.resolve c.boundary c.body
  { d with
    formula := d.formula.append ⟨[], (checkBoundaryOutputs c).calls c⟩
    errors := if c.boundary.validPorts then d.errors
              else "boundary group size or type position is invalid" :: d.errors }

theorem CompositeDef.delegation_empty (c : CompositeDef) (hp : c.boundary.properties = [])
    (hr : c.boundary.regions = []) (hs : c.boundary.successors = [])
    (visible : (checkBoundaryOutputs c).unresolved = false)
    (sizes : c.boundary.validPorts) : c.delegation = {} := by
  simp [BoundaryOutputReport.unresolved] at visible
  simp [delegation, BoundaryDelegation.resolve, BoundaryOutputReport.calls, visible, sizes, hp, hr, hs,
    Formula.append, Formula.empty]

end Essence
