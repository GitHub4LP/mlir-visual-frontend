module

public import Essence.IR.Symbols

/-! Bind environmental requirements under their owner and preserve those that remain free. -/

@[expose] public section

namespace Essence

def IRNode.childScope (n : IRNode) : UseScope :=
  { owners := [n.schema.fullName]
    layouts := if n.schema.mechanisms.interfaces.isDataLayout || n.layoutScope?.isSome then
      [n.layoutScope?] else [] }

/-- The owner's requirements stay outside its scope. Only requirements in
    attached regions cross that boundary. -/
def IRNode.environmentUses (n : IRNode) : List EnvironmentUse :=
  let children := n.regions.flatMap fun r => r.blocks.flatMap fun b =>
    b.nodes.flatMap fun child => child.environmentUses
  n.schema.requirements ++ children.filterMap (EnvironmentUse.bind n.childScope)
termination_by sizeOf n
decreasing_by
  have := n.sizeOf_regions_lt
  have := r.sizeOf_blocks_lt
  have := b.sizeOf_nodes_lt
  grind [→ List.sizeOf_lt_of_mem]

def IRRegion.environmentUses (r : IRRegion) :=
  r.blocks.flatMap fun b => b.nodes.flatMap IRNode.environmentUses

def CompositeBoundary.requirements (b : CompositeBoundary) (uses : List EnvironmentUse) :=
  if b.bindsOwner then uses.filterMap (EnvironmentUse.bind { owners := b.enclosingOp?.toList })
  else uses

def CompositeDef.environmentUses (c : CompositeDef) :=
  c.boundary.requirements c.body.environmentUses

def CompositeBoundary.site (b : CompositeBoundary) : UseEnvironment :=
  if b.bindsOwner then b.environment
  else b.environment.enter { owners := b.enclosingOp?.toList }

def CompositeDef.environmentVerdict (c : CompositeDef) :=
  c.boundary.site.check c.environmentUses

def CompositeDef.hasPendingSymbols (c : CompositeDef) : Bool :=
  (collectUnresolvedSymUsesRegion c.boundary.isSymbolTable c.body).any (·.scope?.isSome)

end Essence
