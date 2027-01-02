module

public import Essence.IR.EffectProjection

/-! Derive a boundary effect summary from allocation origins and escaping values. -/

public section

namespace Essence

/-- An unknown aggregate still contains individual allocation declarations.
    Results of unknown producers are possible allocations, never evidence
    for eliminating effects. Follow the same recursion policy as L6. -/
private def allocationSources (inputs : List ValueId) (r : IRRegion) : List (ValueId × Bool) :=
  r.blocks.flatMap fun b => b.nodes.flatMap fun n =>
    let own := match instantiateNodeOwnEffects n with
      | .unknown => (nodeAllResults n).map (·, false)
      | .known es => (collectLocalAllocs (.known es) inputs).map (·, true)
    if n.schema.mechanisms.effect.recursiveMemoryEffects then
      own ++ n.regions.flatMap (fun child => allocationSources inputs child)
    else own
termination_by sizeOf r
decreasing_by
  have := r.sizeOf_blocks_lt
  have := b.sizeOf_nodes_lt
  have := n.sizeOf_regions_lt
  grind [→ List.sizeOf_lt_of_mem]

/-- The same escape analysis serves derivation and rewrite commit checks. -/
structure EffectSummary where
  effect : EffectMech
  localAllocs : List ValueId
  possibleAllocs : List ValueId
  escapingVals : List ValueId

def CompositeDef.effectSummary (c : CompositeDef) : EffectSummary :=
  let boundInputs := c.boundary.operands.flatMap Prod.snd
  let rawEffects := effectiveEffectsRegion c.body
  let (localAllocs, possibleAllocs) := match rawEffects with
    | .known _ => (collectLocalAllocs rawEffects boundInputs, [])
    | .unknown =>
      let (known, unresolved) := (allocationSources boundInputs c.body).partition Prod.snd
      ((known.map Prod.fst).eraseDups, unresolved.map Prod.fst)
  let boundaryOutputs := c.boundary.results.flatMap Prod.snd ++ c.body.returnRows.flatten
  let escapeEdges := collectEscapeEdgesRegion c.body
  let escapingVals := (computeEscapingValues escapeEdges boundaryOutputs).eraseDups
  let projection := c.effectProjection
  let aliases := boundaryAliases c.boundary escapeEdges c.body.returnRows
  let netEffects := exportEffects projection (eliminateLocalEffects rawEffects localAllocs escapingVals projection.edges)
  let netSpec := effectiveSpecRegion c.body
  let effMech : EffectMech :=
    { effects                := netEffects
      recursiveMemoryEffects := false
      speculatability        := netSpec
      aliasing               := aliases
      forwarding             := projection.forwarding aliases
      elements               := c.elementBindings escapeEdges }
  ⟨effMech, localAllocs, possibleAllocs, escapingVals⟩

end Essence
