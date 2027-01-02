module

public import Essence.IR.Delegation

/-! The inlined formula and its public variables. -/

@[expose] public section

namespace Essence

/-- Bind value groups and concrete evidence at their flat positions. -/
def boundaryBindings (b : CompositeBoundary) : List Constraint :=
  let bindSide (pairs : List (PortSlot × List ValueId)) : List Constraint :=
    pairs.foldl (fun acc (slot, vals) => acc ++ slot.bind id vals) []
  bindSide b.operands ++ bindSide b.results ++ b.pinConstraints

def CompositeDef.bindingFormula (c : CompositeDef) : Formula :=
  let symDefCs := bindSymbolTableDefs c.boundary.isSymbolTable c.body
  let links := c.delegation.formula
  let exits := returnBindings (c.boundary.results.flatMap Prod.snd) c.body.returnRows
  ⟨boundaryBindings c.boundary ++ symDefCs ++ (exits ++ links.core), links.opaques⟩

/-- Exact inlined formula of a composite definition `c`. -/
def compositeInlinedFormula (c : CompositeDef) : Formula :=
  (regionFormula c.body).append c.bindingFormula

def CompositeBoundary.extVars (b : CompositeBoundary) : ExtVars :=
  let opT := b.operands.filterMap (fun p => p.1.elemVar?)
  let resT := b.results.filterMap (fun p => p.1.elemVar?)
  let propT := b.properties.flatMap (fun p => p.1.variables)
  let opR := b.operands.map (fun p => p.1.rangeVar)
  let resR := b.results.map (fun p => p.1.rangeVar)
  let regR := b.regions.foldl (fun acc p => acc ++ [p.1.entryArgRange, p.1.yieldedRange]) []
  let succR := b.successors.map (·.argRange)
  { tVars := opT ++ resT ++ propT
    iVars := []
    rVars := opR ++ resR ++ regR ++ succR }

/-- Full external variables of a composite, including unresolved external symbol signature vars. -/
def CompositeDef.extVars (c : CompositeDef) : ExtVars :=
  let base := c.boundary.extVars
  let symT := (collectUnresolvedSymUsesRegion c.boundary.isSymbolTable c.body).filterMap (·.sigVar?)
  { base with tVars := base.tVars ++ symT }

end Essence
