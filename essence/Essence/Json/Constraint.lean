module

public import Essence.Json.Selection

/-! Domain constraints, opaque requests and formulas. -/

public section

namespace Essence.JsonCodec

open Lean (Json ToJson FromJson toJson fromJson?)
open Lean.Json (mkObj)
open Essence

instance : ToJson IntCmp where
  toJson
    | .eq => "eq"
    | .ne => "ne"
    | .lt => "lt"
    | .le => "le"

instance : FromJson IntCmp where
  fromJson? j := do
    match ← j.getStr? with
    | "eq" => return .eq
    | "ne" => return .ne
    | "lt" => return .lt
    | "le" => return .le
    | other => throw s!"Unknown IntCmp: {other}"

deriving instance ToJson, FromJson for TermMeasure, IntProjection

partial def termConstraintToJson : TermConstraint → Json
  | .any              => mkObj [("kind", "any")]
  | .eqConst t        => mkObj [("kind", "eqConst"), ("term", toJson t)]
  | .test (.compare m cmp n) => mkObj [("kind", "compare"), ("measure", toJson m),
                                      ("cmp", toJson cmp), ("bound", toJson n)]
  | .test (.outside hs) => mkObj [("kind", "outside"), ("heads", toJson hs)]
  | .base d n         => mkObj [("kind", "base"), ("dialect", toJson d), ("name", toJson n)]
  | .param d n ps     => mkObj [("kind", "param"), ("dialect", toJson d), ("name", toJson n),
                                ("params", Json.arr (ps.toArray.map termConstraintToJson))]
  | .items ps         => mkObj [("kind", "items"), ("params", Json.arr (ps.toArray.map termConstraintToJson))]
  | .listOf e len?    => mkObj [("kind", "listOf"), ("elem", termConstraintToJson e), ("len", optJson len?)]
  | .intVal e         => mkObj [("kind", "intVal"), ("expr", toJson e)]
  | .var v inner      => mkObj [("kind", "var"), ("var", toJson v), ("inner", termConstraintToJson inner)]
  | .allOf cs         => mkObj [("kind", "allOf"), ("constraints", Json.arr (cs.toArray.map termConstraintToJson))]
  | .anyOf cs         => mkObj [("kind", "anyOf"), ("constraints", Json.arr (cs.toArray.map termConstraintToJson))]

partial def termConstraintFromJson (j : Json) : Except String TermConstraint := do
  let k ← j.getObjValAs? String "kind"
  match k with
  | "any"     => return .any
  | "eqConst" => return .eqConst (← j.getObjValAs? Term "term")
  | "compare" => return .test (.compare (← j.getObjValAs? TermMeasure "measure")
      (← j.getObjValAs? IntCmp "cmp") (← j.getObjValAs? Int "bound"))
  | "outside" => return .outside (← j.getObjValAs? (List (String × String)) "heads")
  | "base"    => return .base (← j.getObjValAs? String "dialect") (← j.getObjValAs? String "name")
  | "project" =>
      let q ← projectionFromJson termConstraintFromJson j
      return q.pull (← termConstraintFromJson (← j.getObjVal? "inner"))
  | "param"   =>
      let d ← j.getObjValAs? String "dialect"
      let n ← j.getObjValAs? String "name"
      let ps ← getOptListWith termConstraintFromJson j "params"
      return .param d n ps
  | "items"   => return .items (← (← j.getObjValAs? (List Json) "params").mapM termConstraintFromJson)
  | "listOf"  =>
      let e ← termConstraintFromJson (← j.getObjVal? "elem")
      let len? ← getOptOption j "len"
      return .listOf e len?
  | "intVal"  => return .intVal (← j.getObjValAs? IntExpr "expr")
  | "var"     =>
      let v ← j.getObjValAs? String "var"
      let inner ← match j.getObjVal? "inner" with
        | .error _ => .ok TermConstraint.any
        | .ok Json.null => .ok TermConstraint.any
        | .ok iv => termConstraintFromJson iv
      return .var v inner
  | "allOf"   => return .allOf (← getOptListWith termConstraintFromJson j "constraints")
  | "anyOf"   => return .anyOf (← getOptListWith termConstraintFromJson j "constraints")
  | other     => throw s!"Unknown TermConstraint kind: {other}"

instance : ToJson TermConstraint where toJson := termConstraintToJson
instance : FromJson TermConstraint where fromJson? := termConstraintFromJson

partial def rangeConstraintToJson : RangeConstraint → Json
  | .anyRange          => mkObj [("kind", "anyRange")]
  | .single c          => mkObj [("kind", "single"), ("constraint", toJson c)]
  | .rangeOf c         => mkObj [("kind", "rangeOf"), ("constraint", toJson c)]
  | .rangeLen inner le => mkObj [("kind", "rangeLen"), ("inner", rangeConstraintToJson inner), ("len", toJson le)]
  | .rangeVar r inner  => mkObj [("kind", "rangeVar"), ("var", toJson r), ("inner", rangeConstraintToJson inner)]
  | .concat parts      => mkObj [("kind", "concat"), ("parts", Json.arr (parts.toArray.map rangeConstraintToJson))]

partial def rangeConstraintFromJson (j : Json) : Except String RangeConstraint := do
  let k ← j.getObjValAs? String "kind"
  match k with
  | "anyRange" => return .anyRange
  | "single"   => return .single (← j.getObjValAs? TermConstraint "constraint")
  | "rangeOf"  => return .rangeOf (← j.getObjValAs? TermConstraint "constraint")
  | "rangeLen" =>
      let inner ← rangeConstraintFromJson (← j.getObjVal? "inner")
      let le ← j.getObjValAs? IntExpr "len"
      return .rangeLen inner le
  | "rangeVar" =>
      let r ← j.getObjValAs? String "var"
      let inner ← match j.getObjVal? "inner" with
        | .error _ => .ok RangeConstraint.anyRange
        | .ok Json.null => .ok RangeConstraint.anyRange
        | .ok iv => rangeConstraintFromJson iv
      return .rangeVar r inner
  | "concat"   => return .concat (← getOptListWith rangeConstraintFromJson j "parts")
  | other      => throw s!"Unknown RangeConstraint kind: {other}"

instance : ToJson RangeConstraint where toJson := rangeConstraintToJson
instance : FromJson RangeConstraint where fromJson? := rangeConstraintFromJson

instance : ToJson Constraint where
  toJson
    | .termSat v c       => mkObj [("kind", "termSat"), ("var", toJson v), ("constraint", toJson c)]
    | .termEq v₁ v₂      => mkObj [("kind", "termEq"), ("lhs", toJson v₁), ("rhs", toJson v₂)]
    | .relate p xs       => mkObj [("kind", "relation"), ("test", toJson p), ("refs", toJson xs)]
    | .rangeSat r c      => mkObj [("kind", "rangeSat"), ("var", toJson r), ("constraint", toJson c)]
    | .rangeEq r₁ r₂     => mkObj [("kind", "rangeEq"), ("lhs", toJson r₁), ("rhs", toJson r₂)]
    | .rangeAt r idx v   => mkObj [("kind", "rangeAt"), ("range", toJson r), ("index", toJson idx), ("var", toJson v)]
    | .rangeLenEq r len  => mkObj [("kind", "rangeLenEq"), ("range", toJson r), ("len", toJson len)]
    | .intRel cmp a b    => mkObj [("kind", "intRel"), ("cmp", toJson cmp), ("lhs", toJson a), ("rhs", toJson b)]
    | .sum (.range r) (.dimension ax) out => mkObj [("kind", "dimSum"), ("range", toJson r), ("axis", toJson ax), ("out", toJson out)]
    | .sum r m out => mkObj [("kind", "sum"), ("source", toJson r),
        ("project", toJson m), ("out", toJson out)]

instance : FromJson Constraint where
  fromJson? j := do
    let k ← j.getObjValAs? String "kind"
    match k with
    | "termSat"    => return .termSat (← j.getObjValAs? String "var") (← j.getObjValAs? TermConstraint "constraint")
    | "termEq"     => return .termEq (← j.getObjValAs? String "lhs") (← j.getObjValAs? String "rhs")
    | "relation"   => return .relate (← j.getObjValAs? GroupRelation "test") (← j.getObjValAs? (List BindingRef) "refs")
    | "compatShp"  => return .compatShp (← j.getObjValAs? String "lhs") (← j.getObjValAs? String "rhs")
    | "rangeSat"   => return .rangeSat (← j.getObjValAs? String "var") (← j.getObjValAs? RangeConstraint "constraint")
    | "rangeEq"    => return .rangeEq (← j.getObjValAs? String "lhs") (← j.getObjValAs? String "rhs")
    | "rangeAt"    => return .rangeAt (← j.getObjValAs? String "range") (← j.getObjValAs? IntExpr "index") (← j.getObjValAs? String "var")
    | "rangeLenEq" => return .rangeLenEq (← j.getObjValAs? String "range") (← j.getObjValAs? IntExpr "len")
    | "intRel"     => return .intRel (← j.getObjValAs? IntCmp "cmp") (← j.getObjValAs? IntExpr "lhs") (← j.getObjValAs? IntExpr "rhs")
    | "sum" =>
      return .sum (← j.getObjValAs? BindingRef "source") (← j.getObjValAs? IntProjection "project")
        (← j.getObjValAs? IntExpr "out")
    | "dimSum"     => return .dimSum (← j.getObjValAs? String "range") (← j.getObjValAs? IntExpr "axis") (← j.getObjValAs? IntExpr "out")
    | other        => throw s!"Unknown Constraint kind: {other}"

instance : ToJson OpaquePred where
  toJson p := mkObj
    [ ("id", toJson p.id)
    , ("termDeps", toJson p.termDeps)
    , ("intDeps", toJson p.intDeps)
    , ("rangeDeps", toJson p.rangeDeps) ]

instance : FromJson OpaquePred where
  fromJson? j := do
    return
      { id        := ← j.getObjValAs? String "id"
        termDeps  := ← getOpt j "termDeps" []
        intDeps   := ← getOpt j "intDeps" []
        rangeDeps := ← getOpt j "rangeDeps" [] }

instance : ToJson Formula where
  toJson f := mkObj
    [ ("core", toJson f.core)
    , ("opaques", toJson f.opaques) ]

instance : FromJson Formula where
  fromJson? j := do
    return
      { core    := ← getOpt j "core" []
        opaques := ← getOpt j "opaques" [] }

end Essence.JsonCodec
