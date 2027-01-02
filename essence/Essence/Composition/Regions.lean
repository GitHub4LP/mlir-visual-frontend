import Essence.Composition.Incidence
import Essence.Composition.Enclose

/-! A containment tree over the same occurrences as the wire relation.
    An absent block and a block with zero arguments are different. -/

namespace Essence.Wiring

structure Body where
  nodes : List NodeId
  arguments : List (List Endpoint)
  argumentTypes : List (Nat × Term) := []
  returns : Option (List Endpoint)
  exit : Option OpSchema
  sizes : Option (List Nat)

inductive TransferSpec where
  | returns
  | links (edges : List RegionTransfer) (exact : Bool)

structure Owner where
  node : NodeId
  bodies : List (Option Body)
  transfers : Option TransferSpec

def Owner.blocks (o : Owner) := o.bodies.filterMap id
def Owner.children (o : Owner) := o.blocks.flatMap (·.nodes)
def Owner.locals (o : Owner) := o.blocks.flatMap (·.arguments)
def Owner.yields (o : Owner) := o.blocks.flatMap (·.returns.getD [])

def Owner.entries (os : List Owner) (args : List ValueId) :=
  let pieces := (os.map fun o => o.locals.length).splitLengths args
  os.zipWith (fun o vs =>
    let ns := o.bodies.map (fun b => ((b.map (·.arguments)).getD []).length)
    (o.node, ns.splitLengths vs)) pieces

def Body.results (b : Body) (ns : List IRNode) :=
  (b.returns.getD []).mapM (·.read ns IRNode.resultVals)

private def full (i : Nat) (vs : List ValueId) : Essence.Endpoint := ⟨i, List.range vs.length⟩

/-- A caller can require all exit positions to supply the owner's result
    tuple. Entry carries no data in this convention. -/
def exitsToResults (n : IRNode) : List RegionTransfer :=
  let enter := n.regions.zipIdx.filterMap fun (r, i) =>
    r.blocks.head?.map fun _ => RegionTransfer.mk ⟨0, []⟩ ⟨i+1, []⟩
  let leave := n.transferTable.inputs.tail.zipIdx.map fun (vs, i) =>
    RegionTransfer.mk (full (i+1) vs) (full 0 n.resultVals.flatten)
  enter ++ leave

def Owner.route (o : Owner) (n : IRNode) : BuildResult IRNode := do
  let some spec := o.transfers | return n
  let t := n.transferTable
  let (edges, exact) ← match spec with
  | .links edges exact => pure (edges, exact)
  | .returns =>
    unless t.outputs.tail.all List.isEmpty do
      throw (.reject, s!"{n.id} needs an explicit mapping to its entry arguments")
    unless n.regions.all (fun r => r.blocks.isEmpty || r.yields.length == r.blocks.length) do
      throw (.unknown, s!"{n.id} has an exit with no declared transfer")
    pure (exitsToResults n, true)
  let plan : RoutingPlan := ⟨t.inputs.map List.length, t.outputs.map List.length, edges, exact⟩
  unless plan.fits t do throw (.reject, s!"inconsistent transfer positions on {n.id}")
  let routing := n.schema.mechanisms.flow.routing
  if let some old := routing.plan? then
    unless old == plan do throw (.reject, s!"conflicting route on {n.id}")
    return n
  return { n with schema.mechanisms.flow.routing := .declared plan }

/-- Schedule a nested block under its own arguments and actual lexical
    reads. Placement, isolation and dominance are checked in the final tree. -/
def Body.fill (b : Body) (ns : List IRNode) (owner : OpSchema) (slot : RegionSlot)
    (tag : String) (args : List ValueId) (children : List IRNode) : BuildResult IRBlock := do
  let block := IRBlock.mk "entry" args children
  let (nodes, endNode) ← match b.returns with
    | some _ =>
      let some s := b.exit | throw (.unknown, s!"missing exit declaration on {owner.fullName}")
      let some values := b.results ns | throw (.reject, "unbound region result")
      let t ← Enclose.Convention.transfer ⟨owner, s, b.sizes⟩ tag values
      pure (children, [t])
    | none =>
      if blockTerminator? block |>.any (·.schema.mechanisms.placement.isTerminator) then
        pure (children.dropLast, children.getLast?.toList)
      else pure (children, [])
  if let some op := slot.implicitTerminator then
    unless endNode.head?.any (·.schema.fullName == op) do
      throw (.reject, s!"slot {slot.name} requires terminator {op}")
  if slot.kind == .graphRegion then return { block with nodes := nodes ++ endNode }
  let caps := collectFreeCapturesNodes (args ++ nodes.flatMap nodeAllResults) nodes
  let ordered ← Inline.sequence (args ++ caps) nodes
  return { block with nodes := ordered ++ endNode }

private def place (all : List IRNode) (owners : List Owner) (tag : String)
    (entries : List (NodeId × List (List ValueId))) :
    Nat → IRNode → BuildResult IRNode
  | 0, _ => .error (.reject, "cyclic containment")
  | k+1, n => do
    let some o := owners.find? (·.node == n.id) | return n
    let some rows := entries.lookup n.id | throw (.reject, "missing region arguments")
    let slots := n.schema.regions
    let regions ← (slots.zip o.bodies).zipIdx.mapM fun ((slot, body), i) => do
      let rid := "r" ++ toString i
      let some b := body | return IRRegion.mk rid slot.kind []
      let children ← b.nodes.mapM fun key => do
        let some child := all.find? (·.id == key) | throw (.reject, s!"unknown child {key}")
        place all owners tag entries k child
      let some args := rows[i]? | throw (.reject, s!"missing argument group at {n.id}/{i}")
      let block ← b.fill all n.schema slot (tag ++ "_" ++ n.id ++ "_" ++ rid) args children
      return IRRegion.mk rid slot.kind [block]
    o.route { n with regions }

def nest (owners : List Owner) (g : CompositeDef) : BuildResult CompositeDef := do
  if owners.isEmpty then return g
  let [entry] := g.body.blocks | throw (.reject, "expected a single wiring block")
  let ids := entry.nodes.map (·.id)
  let parents := owners.map (·.node)
  let children := owners.flatMap Owner.children
  unless parents.Nodup && children.Nodup && (parents ++ children).all ids.contains do
    throw (.reject, "each body needs an existing owner and each child a unique location")
  let roots := entry.nodes.filter (!children.contains ·.id)
  let count := entry.args.length - (owners.flatMap Owner.locals).length
  let rows := Owner.entries owners (entry.args.drop count)
  let nodes ← roots.mapM (place entry.nodes owners (freshPrefix g "transfer") rows (owners.length+1))
  let block := { entry with args := entry.args.take count, nodes }
  let body := { g.body with blocks := [block] }
  let present := regionAllDefined body .owners
  unless present.Nodup && ids.all present.contains do
    throw (.reject, "cyclic containment or duplicate generated identity")
  return { g with body, boundary.operands := g.boundary.operands.take count }

end Essence.Wiring
