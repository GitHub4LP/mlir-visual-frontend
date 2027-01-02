module

public import Lean.Data.Json
public import Essence.Term.Value

/-! Shared field readers, scalar values and recursive term codecs. -/

public section

namespace Essence.JsonCodec

open Lean (Json ToJson FromJson toJson fromJson?)
open Lean.Json (mkObj)
open Essence

def getOpt [FromJson α] (j : Json) (field : String) (default : α) : Except String α :=
  match j.getObjVal? field with
  | .error _ => .ok default
  | .ok Json.null => .ok default
  | .ok v => fromJson? v

def getOptOption [FromJson α] (j : Json) (field : String) : Except String (Option α) :=
  match j.getObjVal? field with
  | .error _ => .ok none
  | .ok Json.null => .ok none
  | .ok v => (fromJson? v).map some

def parseArrayWith (f : Json → Except String α) (j : Json) : Except String (List α) := do
  let arr ← j.getArr?
  let mut out : List α := []
  for el in arr do
    out := (← f el) :: out
  return out.reverse

def getOptListWith (f : Json → Except String α) (j : Json) (field : String) :
    Except String (List α) :=
  match j.getObjVal? field with
  | .error _ => .ok []
  | .ok Json.null => .ok []
  | .ok v => parseArrayWith f v

def getListFieldWith (f : Json → Except String α) (j : Json) (field : String) :
    Except String (List α) := do
  let v ← j.getObjVal? field
  parseArrayWith f v

def optJson [ToJson α] : Option α → Json
  | none => Json.null
  | some a => toJson a

instance : FromJson VarId where
  fromJson? j := VarId.named <$> Lean.fromJson? j

instance : ToJson VarId where
  toJson v := .str v.spelling

instance : ToJson Atom where
  toJson
    | .unit        => mkObj [("kind", "unit")]
    | .bool b      => mkObj [("kind", "bool"), ("value", toJson b)]
    | .int v       => mkObj [("kind", "int"), ("value", toJson v)]
    | .str s       => mkObj [("kind", "str"), ("value", toJson s)]
    | .symRef path => mkObj [("kind", "symRef"), ("path", toJson path)]
    | .dynDim      => mkObj [("kind", "dynDim")]

instance : FromJson Atom where
  fromJson? j := do
    let k ← j.getObjValAs? String "kind"
    match k with
    | "unit"   => return .unit
    | "bool"   => return .bool (← j.getObjValAs? Bool "value")
    | "int"    => return .int (← j.getObjValAs? Int "value")
    | "str"    => return .str (← j.getObjValAs? String "value")
    | "symRef" => return .symRef (← j.getObjValAs? (List String) "path")
    | "dynDim" => return .dynDim
    | other    => throw s!"Unknown Atom kind: {other}"

partial def intExprToJson : IntExpr → Json
  | .const k      => mkObj [("kind", "const"), ("value", toJson k)]
  | .var v        => mkObj [("kind", "var"), ("var", toJson v)]
  | .add a b      => mkObj [("kind", "add"), ("lhs", intExprToJson a), ("rhs", intExprToJson b)]
  | .sub a b      => mkObj [("kind", "sub"), ("lhs", intExprToJson a), ("rhs", intExprToJson b)]
  | .mul a b      => mkObj [("kind", "mul"), ("lhs", intExprToJson a), ("rhs", intExprToJson b)]
  | .floorDiv a d => mkObj [("kind", "floorDiv"), ("lhs", intExprToJson a), ("divisor", toJson d)]
  | .ceilDiv a d  => mkObj [("kind", "ceilDiv"), ("lhs", intExprToJson a), ("divisor", toJson d)]
  | .mod a d      => mkObj [("kind", "mod"), ("lhs", intExprToJson a), ("divisor", toJson d)]

partial def intExprFromJson (j : Json) : Except String IntExpr := do
  let k ← j.getObjValAs? String "kind"
  match k with
  | "const"    => return .const (← j.getObjValAs? Int "value")
  | "var"      => return .var (← j.getObjValAs? String "var")
  | "add"      => return .add (← intExprFromJson (← j.getObjVal? "lhs")) (← intExprFromJson (← j.getObjVal? "rhs"))
  | "sub"      => return .sub (← intExprFromJson (← j.getObjVal? "lhs")) (← intExprFromJson (← j.getObjVal? "rhs"))
  | "mul"      => return .mul (← intExprFromJson (← j.getObjVal? "lhs")) (← intExprFromJson (← j.getObjVal? "rhs"))
  | "floorDiv" => return .floorDiv (← intExprFromJson (← j.getObjVal? "lhs")) (← j.getObjValAs? Nat "divisor")
  | "ceilDiv"  => return .ceilDiv (← intExprFromJson (← j.getObjVal? "lhs")) (← j.getObjValAs? Nat "divisor")
  | "mod"      => return .mod (← intExprFromJson (← j.getObjVal? "lhs")) (← j.getObjValAs? Nat "divisor")
  | other      => throw s!"Unknown IntExpr kind: {other}"

instance : ToJson IntExpr where toJson := intExprToJson
instance : FromJson IntExpr where fromJson? := intExprFromJson

instance : ToJson AffineMapTerm where
  toJson m := mkObj
    [ ("numDims", toJson m.numDims)
    , ("numSyms", toJson m.numSyms)
    , ("results", toJson m.results) ]

instance : FromJson AffineMapTerm where
  fromJson? j := do
    return
      { numDims := ← j.getObjValAs? Nat "numDims"
        numSyms := ← j.getObjValAs? Nat "numSyms"
        results := ← getOpt j "results" [] }

instance : ToJson IntegerSetTerm where
  toJson s := mkObj
    [ ("numDims", toJson s.numDims)
    , ("numSyms", toJson s.numSyms)
    , ("conds", Json.arr (s.conds.toArray.map fun (isEq, e) =>
        mkObj [("isEq", toJson isEq), ("expr", toJson e)])) ]

instance : FromJson IntegerSetTerm where
  fromJson? j := do
    let conds ← getOptListWith (fun cj => do
      let isEq ← cj.getObjValAs? Bool "isEq"
      let expr ← cj.getObjValAs? IntExpr "expr"
      return (isEq, expr)) j "conds"
    return
      { numDims := ← j.getObjValAs? Nat "numDims"
        numSyms := ← j.getObjValAs? Nat "numSyms"
        conds   := conds }

partial def termToJson : Term → Json
  | .atom a         => mkObj [("kind", "atom"), ("atom", toJson a)]
  | .ctor d n ps    => mkObj [("kind", "ctor"), ("dialect", toJson d), ("name", toJson n),
                              ("params", Json.arr (ps.toArray.map termToJson))]
  | .list es        => mkObj [("kind", "list"), ("elems", Json.arr (es.toArray.map termToJson))]
  | .dict kvs       => mkObj [("kind", "dict"), ("entries", Json.arr (kvs.toArray.map fun (k, v) =>
                              mkObj [("key", toJson k), ("value", termToJson v)]))]
  | .affine m       => mkObj [("kind", "affine"), ("map", toJson m)]
  | .intSet s       => mkObj [("kind", "intSet"), ("set", toJson s)]

partial def termFromJson (j : Json) : Except String Term := do
  let k ← j.getObjValAs? String "kind"
  match k with
  | "atom"   => return .atom (← j.getObjValAs? Atom "atom")
  | "ctor"   =>
      let d ← j.getObjValAs? String "dialect"
      let n ← j.getObjValAs? String "name"
      let ps ← getOptListWith termFromJson j "params"
      return .ctor d n ps
  | "list"   => return .list (← getOptListWith termFromJson j "elems")
  | "dict"   =>
      let kvs ← getOptListWith (fun ej => do
        let k ← ej.getObjValAs? String "key"
        let v ← termFromJson (← ej.getObjVal? "value")
        return (k, v)) j "entries"
      return .dict kvs
  | "affine" => return .affine (← j.getObjValAs? AffineMapTerm "map")
  | "intSet" => return .intSet (← j.getObjValAs? IntegerSetTerm "set")
  | other    => throw s!"Unknown Term kind: {other}"

instance : ToJson Term where toJson := termToJson
instance : FromJson Term where fromJson? := termFromJson

end Essence.JsonCodec
