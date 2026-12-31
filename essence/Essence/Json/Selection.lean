import Lean.Data.Json
import Essence.Constraints.Fields
import Essence.Constraints.Arity
import Essence.Constraints.Ports
import Essence.Unify.Canonical

/-! Read declarations against the schema's ordered slots. Encoding a derived
    schema writes only the resulting kernel formula. -/

namespace Essence.JsonCodec

open Lean (Json)

private def fieldFromJson (decode : Json → Except String TermConstraint) (j : Json) :
    Except String TermProjection.Field := do
  let params (key : String) : Except String (List TermConstraint) := do
    let fields ← j.getObjValAs? (List Json) key
    fields.mapM decode
  return ⟨(← j.getObjValAs? String "dialect"), (← j.getObjValAs? String "name"),
    (← params "before"), (← params "after")⟩

partial def projectionFromJson (decode : Json → Except String TermConstraint) (j : Json) :
    Except String TermProjection := do
  match ← j.getObjValAs? String "kind" with
  | "self" => return .self
  | "project" => return (← fieldFromJson decode j).project
  | "fieldsOrSelf" =>
    let fs ← j.getObjValAs? (List Json) "fields"
    return .fieldsOrSelf (← fs.mapM (fieldFromJson decode))
  | "guard" => return TermProjection.self.restrict (← decode (← j.getObjVal? "constraint"))
  | "compose" =>
    let steps ← j.getObjValAs? (List Json) "steps"
    return (← steps.mapM (projectionFromJson decode)).foldl TermProjection.comp .self
  | "alternatives" =>
    let branches ← j.getObjValAs? (List Json) "branches"
    return .alternatives (← branches.mapM (projectionFromJson decode))
  | kind => throw s!"Unknown projection: {kind}"

private def readView (decode : Json → Except String TermConstraint) (j : Json)
    (fallback := TermProjection.self) : Except String TermProjection :=
  match j.getObjVal? "view" with
  | .ok q => projectionFromJson decode q
  | .error _ => pure fallback

private def selectSlot (decode : Json → Except String TermConstraint) (s : OpSchema)
    (defaultView : TermProjection) (j : Json) : Except String Selection := do
  let (side, i) ← j.getObjValAs? (String × Nat) "slot"
  let view ← readView decode j defaultView
  match side with
  | "operand" | "result" =>
    let slots := if side == "operand" then s.operands else s.results
    let some p := slots[i]? | throw s!"Missing {side} slot {i}"
    return .port p view
  | "property" | "propertyType" =>
    let some p := s.properties[i]? | throw s!"Missing property slot {i}"
    unless p.required || p.defaultVal.isSome do throw s!"Property {p.name} can be absent"
    if side == "property" then return .term p.termVar view
    let some v := p.typeVar? | throw s!"No type observation on {p.name}"
    return .term v view
  | _ => throw s!"Unknown selection source: {side}"

def readSchemaCore (decode : Json → Except String TermConstraint)
    (atom : Json → Except String Constraint) (s : OpSchema) (items : List Json) :
    Except String OpSchema := do
  let mut atoms := #[]
  let mut groups := #[]
  let mut counts := #[]
  for j in items do
    let kind ← j.getObjValAs? String "kind"
    match kind with
    | "each" | "share" | "atLeast" =>
      let view ← readView decode j
      let xs ← (← j.getObjValAs? (List Json) "select").mapM (selectSlot decode s view)
      if kind == "each" then
        let p ← decode (← j.getObjVal? "constraint")
        atoms := atoms ++ (Selection.each xs p.normalize).core.toArray
      else if kind == "share" then
        groups := groups.push xs
      else
        let n ← j.getObjValAs? Nat "count"
        counts := counts.push (n, xs)
    | _ => atoms := atoms.push (← atom j)
  let base := { s with formula.core := atoms.toList }
  let schema := base.shareGroups groups.toList
  let sigVars := s.mechanisms.symbol.symbolUses.flatMap fun use =>
    use.expectedSig.toList.flatMap TermConstraint.iVars
  let f := counts.foldl (fun (f : Formula) (n, xs) =>
    let core := Selection.atLeast (sigVars ++ f.support.iVars) n xs
    f.append ⟨core, []⟩) schema.formula
  return { schema with formula := f }.withPortLaws

end Essence.JsonCodec
