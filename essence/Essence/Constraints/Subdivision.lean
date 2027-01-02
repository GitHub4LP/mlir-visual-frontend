module

public import Essence.Constraints.Widths
public import Essence.IR.Subdivision

/-! Resolve each length field to its own range. Reuse only a complete
    binding, so repeated import introduces no second private witness. -/

public section
namespace Essence

private def Subdivision.extend (s : OpSchema) (core : List Constraint) (d : Subdivision) :
    Except String (List Constraint) := do
  let some slot := s.operands[d.slot]? | throw "subdivision references a missing operand slot"
  let [p] := s.properties.filter (·.name == d.field)
    | throw s!"subdivision needs a unique length field {d.field}"
  let size := s.width slot.rangeVar
  let required := fun v => Subdivision.requires slot.rangeVar p.termVar v size
  let vars := core.flatMap Constraint.tVars
  if vars.any (fun v => (required v).all core.contains) then return core
  let aux : VarId := .named (VarId.freshPrefix (s.reservedTerms ++ s.formula.support.tVars ++ vars) ++ "items")
  return core ++ dedupAdd core (required aux)

def OpSchema.withSubdivisions (s : OpSchema) : Except String OpSchema := do
  let core ← s.mechanisms.segment.subdivisions.foldlM (Subdivision.extend s) s.formula.core
  return { s with formula.core := core }

end Essence
