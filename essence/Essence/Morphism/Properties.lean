import Essence.Morphism.Exit

/-! Specialize explicit property links before SSA renaming. The original
    definition remains reusable at other call sites. -/

namespace Essence.Inline

private abbrev Route := PropertySlot × NodeId × PropertySlot

private def install (call owner : IRNode) (route : Route) : Except Failure IRNode := do
  let (outer, id, inner) := route
  if id != owner.id then return owner
  let some value := outer.payload call.propTerms
    | throw (.unknown, s!"unbound property {outer.name}")
  let ty := call.propTypes.lookup outer.name
  if outer.typeVar?.isSome && ty.isNone then
    throw (.unknown, s!"missing type of {outer.name}")
  -- A default or an earlier link can already constrain the destination.
  if (inner.payload owner.propTerms).any (· != value) ||
      (owner.propTypes.lookup inner.name).any (some · != ty) then
    throw (.reject, s!"conflicting property binding at {id}.{inner.name}")
  return copyNodeProp call outer.name owner inner.name value

private def instantiate (routes : List Route) (call : IRNode) (r : IRRegion) :
    Except Failure IRRegion := do
  let blocks ← r.blocks.attach.mapM fun b => do
    let nodes ← b.val.nodes.attach.mapM fun n => do
      let regions ← n.val.regions.attach.mapM fun child => instantiate routes call child.val
      routes.foldlM (install call) { n.val with regions }
    return { b.val with nodes }
  return { r with blocks }
termination_by sizeOf r
decreasing_by
  have := r.sizeOf_blocks_lt
  have := b.val.sizeOf_nodes_lt
  have := n.val.sizeOf_regions_lt
  have h₁ := List.sizeOf_lt_of_mem b.property
  have h₂ := List.sizeOf_lt_of_mem n.property
  have h₃ := List.sizeOf_lt_of_mem child.property
  omega

def propertyPins (call : IRNode) : Formula :=
  let ps := call.schema.properties
  ⟨PropertySlot.pins ps call.propTerms call.propTypes id,
   PropertySlot.pending ps call.propTerms call.propTypes⟩

/-- Local observations of the call, before prefixing into the caller. -/
def propertyInstance (call : IRNode) : Formula :=
  call.schema.formula.append (propertyPins call)

private def proposeProperties (call : IRNode) (d : CompositeDef) : Except Failure CompositeDef := do
  let b := d.boundary
  let slots := b.properties.map Prod.fst
  if call.schema.properties != slots || call.schema.operands != b.operands.map Prod.fst ||
      call.schema.results != b.results.map Prod.fst then
    throw (.unknown, "call and definition expose different slots")
  let fields := slots.map (·.name)
  let keys := call.propTerms.map Prod.fst
  let types := call.propTypes.map Prod.fst
  unless decide fields.Nodup && decide keys.Nodup && decide types.Nodup &&
      (keys ++ types).all fields.contains do
    throw (.reject, "ambiguous or undeclared property")
  let links := d.delegation
  unless links.errors.isEmpty do throw (.reject, String.intercalate ", " links.errors)
  unless links.formula.opaques.isEmpty && links.properties.length == slots.length do
    throw (.unknown, "unresolved property delegation")
  let body ← instantiate links.properties call d.body
  return { d with body, boundary.properties := [] }

/-- Check both directions with the property assignments hidden. A failed
    search for a witness does not certify a change of contract. -/
def specializeProperties (call : IRNode) (d : CompositeDef) : Except Failure CompositeDef :=
  match proposeProperties call d with
  | .error e => .error e
  | .ok out =>
    let check := (propertyInstance call).compareOn (compositeInlinedFormula out) out.extVars
    if check == .accept then .ok out else .error (check, "property instance contract")

theorem specializeProperties_equiv {call : IRNode} {d out : CompositeDef}
    (ok : specializeProperties call d = .ok out) :
    (propertyInstance call).ExtEquiv out.extVars (compositeInlinedFormula out) := by
  unfold specializeProperties at ok
  split at ok <;> try contradiction
  dsimp only at ok
  split at ok <;> try contradiction
  rename_i checked
  cases ok
  exact Formula.compareOn_accept (beq_iff_eq.mp checked)

#print axioms specializeProperties_equiv

end Essence.Inline
