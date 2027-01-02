module

public import Essence.Composition.Blocks

/-! A containment tree over the same occurrences as the wire relation.
    An absent block and a block with zero arguments are different. -/

public section

namespace Essence.Wiring

inductive TransferSpec where
  | returns
  | links (edges : List RegionTransfer) (exact : Bool)

structure Owner where
  node : NodeId
  bodies : List (List Body)
  transfers : Option TransferSpec

def Owner.blocks (o : Owner) := o.bodies.flatten
def Owner.children (o : Owner) := o.blocks.flatMap (·.nodes)
def Owner.locals (o : Owner) := o.blocks.flatMap (·.arguments)
def Owner.yields (o : Owner) := o.blocks.flatMap (·.returns.getD [])

def Owner.entries (os : List Owner) (args : List ValueId) :=
  let pieces := (os.map fun o => o.locals.length).splitLengths args
  os.zipWith (fun o vs =>
    let ns := o.bodies.map (fun bs => (bs.flatMap Body.arguments).length)
    (o.node, ns.splitLengths vs)) pieces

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
    unless n.regions.all (fun r => r.blocks.all fun b =>
        !b.transfers.isEmpty || (blockTerminator? b).any (·.schema.mechanisms.flow.isRegionBranchTerminator)) do
      throw (.unknown, s!"{n.id} has an exit with no declared transfer")
    pure (exitsToResults n, true)
  let plan : RoutingPlan := ⟨t.inputs.map List.length, t.outputs.map List.length, edges, exact⟩
  unless plan.fits t do throw (.reject, s!"inconsistent transfer positions on {n.id}")
  let routing := n.schema.mechanisms.flow.routing
  if let some old := routing.plan? then
    unless old == plan do throw (.reject, s!"conflicting route on {n.id}")
    return n
  return { n with schema.mechanisms.flow.routing := .declared plan }

private def place (all : List IRNode) (inputs : List ValueId) (owners : List Owner) (tag : String)
    (entries : List (NodeId × List (List ValueId))) :
    Nat → IRNode → BuildResult IRNode
  | 0, _ => .error (.reject, "cyclic containment")
  | k+1, n => do
    let some o := owners.find? (·.node == n.id) | return n
    let some rows := entries.lookup n.id | throw (.reject, "missing region arguments")
    let slots := n.schema.regions
    let regions ← (slots.zip o.bodies).zipIdx.mapM fun ((slot, body), i) => do
      let rid := "r" ++ toString i
      let some args := rows[i]? | throw (.reject, s!"missing argument group at {n.id}/{i}")
      let blocks ← fillBlocks body all inputs slot.kind slot.implicitTerminator (tag ++ "_" ++ n.id ++ "_" ++ rid)
        args (place all inputs owners tag entries k)
      return IRRegion.mk rid slot.kind blocks
    o.route { n with regions }

def nest (owners : List Owner) (g : CompositeDef) (blockLocals : Nat) : BuildResult CompositeDef := do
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
  let inputs := entry.args.take (count - blockLocals)
  let nodes ← roots.mapM (place entry.nodes inputs owners (freshPrefix g "transfer") rows (owners.length+1))
  let block := { entry with args := entry.args.take count, nodes }
  let body := { g.body with blocks := [block] }
  let present := regionAllDefined body .owners
  unless present.Nodup && ids.all present.contains do
    throw (.reject, "cyclic containment or duplicate generated identity")
  return { g with body, boundary.operands := g.boundary.operands.take count }

end Essence.Wiring
