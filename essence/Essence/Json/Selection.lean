module

public import Essence.Constraints.Subdivision
public import Essence.Constraints.Access
public import Lean.Data.Json
public import Essence.Term.Partition
public import Essence.Constraints.Fields
public import Essence.Constraints.Arity
public import Essence.Constraints.Ports
public import Essence.Constraints.Positions
public import Essence.Unify.Canonical

/-! Read declarations against the schema's ordered slots. Encoding a derived
    schema writes only the resulting kernel formula. -/

public section

namespace Essence.JsonCodec

open Lean (Json FromJson ToJson)

instance : FromJson VarId where
  fromJson? j := VarId.named <$> Lean.fromJson? j

instance : ToJson VarId where
  toJson v := .str v.spelling

deriving instance ToJson, FromJson for ShapedLayout, Aspect, ComparisonScope, BindingRef
deriving instance ToJson for GroupRelation

instance : FromJson GroupRelation where
  fromJson? j := do
    let columns ← match j.getObjVal? "columns" with
      | .ok v => Lean.fromJson? (α := List (List Nat)) v
      | .error _ => pure []
    return ⟨← j.getObjValAs? _ "scope", ← j.getObjValAs? _ "aspects",
      ← j.getObjValAs? _ "layouts", columns⟩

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
  | "item" =>
    let around (key : String) := do (← j.getObjValAs? (List Json) key).mapM decode
    return .component .list (← around "before") (← around "after")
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

private def readRelation (s : OpSchema) (item : Json)
    (decode : Json → Except String TermConstraint) : Except String Constraint := do
  let scope ← item.getObjValAs? ComparisonScope "scope"
  let aspects ← item.getObjValAs? (List Aspect) "aspects"
  let extra ← match item.getObjVal? "layouts" with
    | .ok j => Lean.fromJson? (α := List ShapedLayout) j
    | .error _ => pure []
  let layouts := builtinLayouts ++ extra
  unless (layouts.map fun l => (l.dialect, l.name)).Nodup do throw "Repeated shaped constructor"
  let (selected, widths) ← match item.getObjVal? "columns" with
    | .ok j =>
      if (item.getObjVal? "select").isOk then throw "Supply either select or columns"
      let cols ← Lean.fromJson? (α := List (List Json)) j
      if cols.isEmpty then throw "Expected at least one column"
      pure (cols.flatten, cols.map List.length)
    | .error _ => pure (← item.getObjValAs? (List Json) "select", [])
  if (item.getObjVal? "view").isOk || selected.any (·.getObjVal? "view" |>.isOk) then
    throw "Use aspects to specify relation projections"
  let refs ← selected.mapM fun j => return (← selectSlot decode s .self j).ref
  let columns := Rows.positions widths
  return .relate ⟨scope, aspects, layouts, columns⟩ refs

def readSchemaCore (decode : Json → Except String TermConstraint)
    (atom : Json → Except String Constraint) (s : OpSchema) (items : List Json) :
    Except String OpSchema := do
  let mut atoms := #[]
  let mut groups := #[]
  let mut counts := #[]
  for j in items do
    let kind ← j.getObjValAs? String "kind"
    match kind with
    | "relate" => atoms := atoms.push (← readRelation s j decode)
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
  let sigVars := (SymbolUseSpec.support s.mechanisms.symbol.symbolUses).iVars
  let f := counts.foldl (fun (f : Formula) (n, xs) =>
    let core := Selection.atLeast (sigVars ++ f.support.iVars) n xs
    f.append ⟨core, []⟩) schema.formula
  ({ schema with formula := f } : OpSchema).withPortLaws.withWidths.withAccess.withSubdivisions

/-- An instance supplies the grouping in which its methods returned positions.
    The exported wire format uses ordinary formula and segment fields. -/
def readPositionBindings (s : OpSchema) (j : Json) : Except String OpSchema := do
  let .ok evidence := j.getObjVal? "positionBindings" | return s
  let ins ← evidence.getObjValAs? (List Nat) "operands"
  let outs ← evidence.getObjValAs? (List Nat) "results"
  let claims ← (← evidence.getObjValAs? (List Json) "claims").mapM fun c => do
    let test : GroupRelation := {
      scope := ← c.getObjValAs? _ "scope"
      aspects := ← c.getObjValAs? _ "aspects"
      columns := ← c.getObjValAs? _ "columns" }
    let storage ← match c.getObjVal? "storage" with
      | .ok v => Lean.fromJson? (α := Bool) v
      | .error _ => pure false
    return PositionBinding.Claim.mk (← c.getObjValAs? _ "provider") (← c.getObjValAs? _ "methods") test storage
  PositionBinding.apply s ins outs claims

end Essence.JsonCodec
