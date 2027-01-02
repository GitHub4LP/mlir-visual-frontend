import Lean.Data.Json
import Essence.Term
import Essence.Json.Selection
import Essence.Constraints.Sources
import Essence.IR
import Essence.Formation
import Essence.Unify
import Essence.Unify.Declaration
import Essence.Query
import Essence.Morphism

/-!
# MLIR Essence Metamodel — JSON Wire Codec (`Essence.Json`)

Thin JSON serialization/deserialization layer for `essence_cli` (built on Lean 4's
built-in `Lean.Data.Json`, zero external dependencies).

Not imported by `Essence.Term`, `Essence.IR`, `Essence.Unify`, or `Essence.MetaTheory`,
keeping the formal proof kernel 100% pure core Lean.
-/

namespace Essence.JsonCodec

open Lean (Json ToJson FromJson toJson fromJson?)
open Essence

private def getOpt [FromJson α] (j : Json) (field : String) (default : α) : Except String α :=
  match j.getObjVal? field with
  | .error _ => .ok default
  | .ok Json.null => .ok default
  | .ok v => fromJson? v

private def getOptOption [FromJson α] (j : Json) (field : String) : Except String (Option α) :=
  match j.getObjVal? field with
  | .error _ => .ok none
  | .ok Json.null => .ok none
  | .ok v => (fromJson? v).map some

private def parseArrayWith (f : Json → Except String α) (j : Json) : Except String (List α) := do
  let arr ← j.getArr?
  let mut out : List α := []
  for el in arr do
    out := (← f el) :: out
  return out.reverse

private def getOptListWith (f : Json → Except String α) (j : Json) (field : String) :
    Except String (List α) :=
  match j.getObjVal? field with
  | .error _ => .ok []
  | .ok Json.null => .ok []
  | .ok v => parseArrayWith f v

private def getListFieldWith (f : Json → Except String α) (j : Json) (field : String) :
    Except String (List α) := do
  let v ← j.getObjVal? field
  parseArrayWith f v

private def mkObj (fields : List (String × Json)) : Json :=
  Json.mkObj fields

private def optJson [ToJson α] : Option α → Json
  | none => Json.null
  | some a => toJson a

-- ============================================================================
-- 1. Atom, IntExpr, AffineMapTerm, IntegerSetTerm, Term
-- ============================================================================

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

-- ============================================================================
-- 2. Constraints, OpaquePred, Formula
-- ============================================================================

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

-- ============================================================================
-- 3. Slots & Mechanism Families
-- ============================================================================

instance : ToJson RegionKind where
  toJson
    | .ssaCFG      => "ssaCFG"
    | .graphRegion => "graphRegion"

instance : FromJson RegionKind where
  fromJson? j := do
    match ← j.getStr? with
    | "ssaCFG"      => return .ssaCFG
    | "graphRegion" => return .graphRegion
    | other         => throw s!"Unknown RegionKind: {other}"

instance : ToJson PortVariadicity where
  toJson
    | .single   => "single"
    | .optional => "optional"
    | .variadic => "variadic"

instance : FromJson PortVariadicity where
  fromJson? j := do
    match ← j.getStr? with
    | "single"   => return .single
    | "optional" => return .optional
    | "variadic" => return .variadic
    | other      => throw s!"Unknown PortVariadicity: {other}"

instance : ToJson PortSlot where
  toJson s := mkObj
    [ ("name", toJson s.name)
    , ("variadicity", toJson s.variadicity)
    , ("rangeVar", toJson s.rangeVar)
    , ("elemVar", optJson s.elemVar?) ]

instance : FromJson PortSlot where
  fromJson? j := do
    return
      { name        := ← j.getObjValAs? String "name"
        variadicity := ← getOpt j "variadicity" PortVariadicity.single
        rangeVar    := ← j.getObjValAs? String "rangeVar"
        elemVar?    := ← getOptOption j "elemVar" }

instance : ToJson PropertySlot where
  toJson s := mkObj
    [ ("name", toJson s.name)
    , ("required", toJson s.required)
    , ("defaultVal", optJson s.defaultVal)
    , ("termVar", toJson s.termVar)
    , ("typeVar", optJson s.typeVar?) ]

instance : FromJson PropertySlot where
  fromJson? j := do
    return
      { name       := ← j.getObjValAs? String "name"
        required   := ← getOpt j "required" true
        defaultVal := ← getOptOption j "defaultVal"
        termVar    := ← j.getObjValAs? String "termVar"
        typeVar?   := ← getOptOption j "typeVar" }

instance : ToJson RegionSlot where
  toJson s := mkObj
    [ ("name", toJson s.name)
    , ("variadicity", toJson s.variadicity)
    , ("kind", toJson s.kind)
    , ("singleBlock", toJson s.singleBlock)
    , ("implicitTerminator", optJson s.implicitTerminator)
    , ("entryArgRange", toJson s.entryArgRange)
    , ("yieldedRange", toJson s.yieldedRange) ]

instance : FromJson RegionSlot where
  fromJson? j := do
    return
      { name               := ← j.getObjValAs? String "name"
        variadicity        := ← getOpt j "variadicity" PortVariadicity.single
        kind               := ← getOpt j "kind" RegionKind.ssaCFG
        singleBlock        := ← getOpt j "singleBlock" false
        implicitTerminator := ← getOptOption j "implicitTerminator"
        entryArgRange      := ← j.getObjValAs? String "entryArgRange"
        yieldedRange       := ← j.getObjValAs? String "yieldedRange" }

instance : ToJson SuccessorSlot where
  toJson s := mkObj
    [ ("name", toJson s.name)
    , ("variadicity", toJson s.variadicity)
    , ("argRange", toJson s.argRange) ]

instance : FromJson SuccessorSlot where
  fromJson? j := do
    return
      { name        := ← j.getObjValAs? String "name"
        variadicity := ← getOpt j "variadicity" PortVariadicity.single
        argRange    := ← j.getObjValAs? String "argRange" }

instance : ToJson PlacementMech where
  toJson m := mkObj
    [ ("hasParent", optJson m.hasParent)
    , ("hasAncestor", optJson m.hasAncestor)
    , ("isTerminator", toJson m.isTerminator)
    , ("returnLike", toJson m.returnLike)
    , ("noTerminator", toJson m.noTerminator)
    , ("isolatedFromAbove", toJson m.isolatedFromAbove) ]

instance : FromJson PlacementMech where
  fromJson? j := do
    return
      { hasParent         := ← getOptOption j "hasParent"
        hasAncestor       := ← getOptOption j "hasAncestor"
        isTerminator      := ← getOpt j "isTerminator" false
        returnLike        := ← getOpt j "returnLike" false
        noTerminator      := ← getOpt j "noTerminator" false
        isolatedFromAbove := ← getOpt j "isolatedFromAbove" false }

instance : ToJson RegionBranchPoint where
  toJson
    | .parent             => mkObj [("kind", "parent")]
    | .regionTerm idx op? => mkObj [("kind", "regionTerm"), ("regionIdx", toJson idx), ("termOp", optJson op?)]

instance : FromJson RegionBranchPoint where
  fromJson? j := do
    match ← j.getObjValAs? String "kind" with
    | "parent"     => return .parent
    | "regionTerm" => return .regionTerm (← j.getObjValAs? Nat "regionIdx") (← getOptOption j "termOp")
    | other        => throw s!"Unknown RegionBranchPoint: {other}"

instance : ToJson RegionBranchTarget where
  toJson
    | .regionEntry idx => mkObj [("kind", "regionEntry"), ("regionIdx", toJson idx)]
    | .parentExit      => mkObj [("kind", "parentExit")]

instance : FromJson RegionBranchTarget where
  fromJson? j := do
    match ← j.getObjValAs? String "kind" with
    | "regionEntry" => return .regionEntry (← j.getObjValAs? Nat "regionIdx")
    | "parentExit"  => return .parentExit
    | other         => throw s!"Unknown RegionBranchTarget: {other}"

instance : ToJson SuccessorMode where
  toJson
    | .exact => "exact"
    | .compatible => "compatible"
    | .unresolved => "unresolved"

instance : FromJson SuccessorMode where
  fromJson? j := do
    match ← j.getStr? with
    | "exact" => return .exact
    | "compatible" => return .compatible
    | "unresolved" => return .unresolved
    | other => throw s!"Unknown successor mode {other}"

instance : ToJson CompatMode where
  toJson
    | .exact       => "exact"
    | .compatShape => "compatShape"

instance : FromJson CompatMode where
  fromJson? j := do
    match ← j.getStr? with
    | "exact"       => return .exact
    | "compatShape" => return .compatShape
    | other         => throw s!"Unknown CompatMode: {other}"

instance : ToJson RegionBranchEdge where
  toJson e := mkObj
    [ ("src", toJson e.src)
    , ("dst", toJson e.dst)
    , ("srcRangeVar", toJson e.srcRangeVar)
    , ("dstRangeVar", toJson e.dstRangeVar)
    , ("compatMode", toJson e.compatMode) ]

instance : FromJson RegionBranchEdge where
  fromJson? j := do
    return
      { src         := ← j.getObjValAs? RegionBranchPoint "src"
        dst         := ← j.getObjValAs? RegionBranchTarget "dst"
        srcRangeVar := ← j.getObjValAs? String "srcRangeVar"
        dstRangeVar := ← j.getObjValAs? String "dstRangeVar"
        compatMode  := ← getOpt j "compatMode" CompatMode.exact }

instance : ToJson InvocationBounds where
  toJson b := mkObj [("lower", toJson b.lower), ("upper", optJson b.upper)]

instance : FromJson InvocationBounds where
  fromJson? j := do
    return
      { lower := ← getOpt j "lower" 0
        upper := ← getOptOption j "upper" }

deriving instance ToJson, FromJson for Endpoint, RegionTransfer, RoutingPlan, RegionRouting

instance : ToJson FlowMech where
  toJson m := mkObj
    [ ("isRegionBranchTerminator", toJson m.isRegionBranchTerminator)
    , ("regionBranches", toJson m.regionBranches)
    , ("routing", toJson m.routing)
    , ("invocationBounds", toJson m.invocationBounds) ]

instance : FromJson FlowMech where
  fromJson? j := do
    return
      { isRegionBranchTerminator := ← getOpt j "isRegionBranchTerminator" false
        regionBranches           := ← getOpt j "regionBranches" []
        routing                  := ← getOpt j "routing" .positional
        invocationBounds         := ← getOpt j "invocationBounds" [] }

instance : ToJson Visibility where
  toJson
    | .pub    => "pub"
    | .priv   => "priv"
    | .nested => "nested"

instance : FromJson Visibility where
  fromJson? j := do
    match ← j.getStr? with
    | "pub"    => return .pub
    | "priv"   => return .priv
    | "nested" => return .nested
    | other    => throw s!"Unknown Visibility: {other}"

deriving instance ToJson, FromJson for Span, Forwarded, Invocation, FieldSource

instance : ToJson SymbolUseSpec where
  toJson s := mkObj <|
    [ ("propVar", toJson s.propVar)
    , ("symName", optJson s.symName?)
    , ("sigVar", optJson s.sigVar?)
    , ("expectedOp", optJson s.expectedOp?)
    , ("expectedSig", optJson s.expectedSig) ] ++
      (if s.source == .localKey then [] else [("source", toJson s.source)]) ++
      (s.expectedArity?.toList.map fun sizes => ("expectedArity", toJson sizes)) ++
      s.scope?.toList.map fun scope => ("scope", toJson scope)

instance : FromJson SymbolUseSpec where
  fromJson? j := do
    return
      { propVar     := ← j.getObjValAs? String "propVar"
        source      := ← getOpt j "source" FieldSource.localKey
        symName?    := ← getOptOption j "symName"
        sigVar?     := ← getOptOption j "sigVar"
        expectedOp? := ← getOptOption j "expectedOp"
        expectedSig := ← getOptOption j "expectedSig"
        expectedArity? := ← getOptOption j "expectedArity"
        scope?      := ← getOptOption j "scope" }

instance : ToJson CallableSpec where
  toJson c := mkObj
    [ ("regionIdx", toJson c.regionIdx)
    , ("fnTypePropVar", optJson c.fnTypePropVar?)
    , ("exactBody", toJson c.exactBody) ]

instance : FromJson CallableSpec where
  fromJson? j := do
    return
      { regionIdx      := ← getOpt j "regionIdx" 0
        fnTypePropVar? := ← getOptOption j "fnTypePropVar"
        exactBody     := ← getOpt j "exactBody" false }

deriving instance ToJson, FromJson for PortSide, IndexedField

instance : ToJson SymbolMech where
  toJson m := mkObj <|
    [ ("isSymbolTable", toJson m.isSymbolTable)
    , ("symbolDef", optJson m.symbolDef?)
    , ("symbolNameVar", optJson m.symbolNameVar)
    , ("symbolUses", toJson m.symbolUses)
    , ("callable", optJson m.callable?) ] ++
      (if m.indexedFields.isEmpty then [] else [("indexedFields", toJson m.indexedFields)]) ++
      (m.invocation?.toList.map fun role => ("invocation", toJson role)) ++
      (if m.sameCallTypes then [("sameCallTypes", toJson true)] else []) ++
      (if m.calleeTypeIsSignature then [("calleeTypeIsSignature", toJson true)] else [])

instance : FromJson SymbolMech where
  fromJson? j := do
    return
      { isSymbolTable := ← getOpt j "isSymbolTable" false
        symbolDef?    := ← getOptOption j "symbolDef"
        symbolNameVar := ← getOptOption j "symbolNameVar"
        symbolUses    := ← getOpt j "symbolUses" []
        invocation?   := ← getOptOption j "invocation"
        sameCallTypes := ← getOpt j "sameCallTypes" false
        calleeTypeIsSignature := ← getOpt j "calleeTypeIsSignature" false
        indexedFields := ← getOpt j "indexedFields" []
        callable?     := ← getOptOption j "callable" }

instance : ToJson EffectKind where
  toJson
    | .read  => "read"
    | .write => "write"
    | .alloc => "alloc"
    | .free  => "free"

instance : FromJson EffectKind where
  fromJson? j := do
    match ← j.getStr? with
    | "read"  => return .read
    | "write" => return .write
    | "alloc" => return .alloc
    | "free"  => return .free
    | other   => throw s!"Unknown EffectKind: {other}"

deriving instance ToJson, FromJson for Exposure

instance : ToJson EffectTarget where
  toJson
    | .operandSlot idx => mkObj [("kind", "operandSlot"), ("index", toJson idx)]
    | .resultSlot idx  => mkObj [("kind", "resultSlot"), ("index", toJson idx)]
    | .supported e     => mkObj [("kind", toJson "supported"), ("exposure", toJson e)]
    | .through vs own  => mkObj [("kind", toJson "through"), ("values", toJson vs), ("owners", toJson own)]
    | .val v           => mkObj [("kind", "val"), ("value", toJson v)]
    | .symRef path     => mkObj [("kind", "symRef"), ("path", toJson path)]
    | .global          => mkObj [("kind", "global")]

instance : FromJson EffectTarget where
  fromJson? j := do
    match ← j.getObjValAs? String "kind" with
    | "operandSlot" => return .operandSlot (← j.getObjValAs? Nat "index")
    | "resultSlot"  => return .resultSlot (← j.getObjValAs? Nat "index")
    | "val"         => return .val (← j.getObjValAs? String "value")
    | "symRef"      => return .symRef (← j.getObjValAs? (List String) "path")
    | "global"      => return .global
    | other         => throw s!"Unknown EffectTarget: {other}"

instance : ToJson EffectInstance where
  toJson e := mkObj
    [ ("kind", toJson e.kind)
    , ("resource", toJson e.resource)
    , ("target", toJson e.target) ]

instance : FromJson EffectInstance where
  fromJson? j := do
    return
      { kind     := ← j.getObjValAs? EffectKind "kind"
        resource := ← getOpt j "resource" "DefaultResource"
        target   := ← getOpt j "target" EffectTarget.global }

/-- Older clients see the same conservative targets. The support vector
    preserves conditional visibility through another round trip. -/
private def coarse (e : EffectInstance) : EffectInstance :=
  match e.target with
  | .supported x =>
    let first := x.owners.head?.map (slotOf x.widths)
    let t := if e.kind == .alloc then .global else
      (first.map EffectTarget.resultSlot).getD .global
    { e with target := t }
  | _ => e

private def exposure? (e : EffectInstance) : Option Exposure :=
  match e.target with
  | .supported x => some x
  | _ => none

instance : ToJson EffectSet where
  toJson
    | .known es =>
      let base := [("kind", toJson "known"), ("effects", toJson (es.map coarse))]
      if es.any (exposure? · |>.isSome) then mkObj (base ++ [("supports", toJson (es.map exposure?))])
      else mkObj base
    | .unknown => mkObj [("kind", toJson "unknown")]

instance : FromJson EffectSet where
  fromJson? j := do
    match ← j.getObjValAs? String "kind" with
    | "known" =>
      let es ← getOpt j "effects" ([] : List EffectInstance)
      let .ok supports := j.getObjVal? "supports" | return .known es
      let guards ← fromJson? (α := List (Option Exposure)) supports
      unless guards.length == es.length do throw "Effect support count mismatch"
      let events ← (es.zip guards).mapM fun (e, guard) => do
        let some x := guard | return e
        let event := { e with target := .supported x }
        unless x.valid && coarse event == e do throw "Invalid effect support"
        return event
      return .known events
    | "unknown" => return .unknown
    | other => throw s!"Unknown EffectSet: {other}"

instance : ToJson Speculatability where
  toJson
    | .always      => "always"
    | .conditional => "conditional"
    | .recursive   => "recursive"
    | .never       => "never"

instance : FromJson Speculatability where
  fromJson? j := do
    match ← j.getStr? with
    | "always"      => return .always
    | "conditional" => return .conditional
    | "recursive"   => return .recursive
    | "never"       => return .never
    | other         => throw s!"Unknown Speculatability: {other}"

instance : ToJson AliasingEdge where
  toJson e := mkObj [("resultSlot", toJson e.resultSlot), ("operandSlot", toJson e.operandSlot)]

instance : FromJson AliasingEdge where
  fromJson? j := do
    return
      { resultSlot  := ← j.getObjValAs? Nat "resultSlot"
        operandSlot := ← j.getObjValAs? Nat "operandSlot" }

deriving instance ToJson, FromJson for ElementBindings

instance : ToJson EffectMech where
  toJson m := mkObj <|
    [ ("effects", toJson m.effects)
    , ("recursiveMemoryEffects", toJson m.recursiveMemoryEffects)
    , ("aliasing", toJson m.aliasing)
    , ("forwarding", toJson m.forwarding)
    , ("speculatability", toJson m.speculatability)
    , ("isPure", toJson m.isPure) ] ++
    (m.elements.toList.map fun e => ("elements", toJson e))

instance : FromJson EffectMech where
  fromJson? j := do
    return
      { effects                := ← getOpt j "effects" EffectSet.unknown
        recursiveMemoryEffects := ← getOpt j "recursiveMemoryEffects" false
        aliasing               := ← getOpt j "aliasing" []
        forwarding             := ← getOpt j "forwarding" []
        elements               := ← getOptOption j "elements"
        speculatability        := ← getOpt j "speculatability" Speculatability.never }

deriving instance ToJson, FromJson for Subdivision

instance : ToJson SegmentMech where
  toJson m := mkObj
    [ ("nestedOperandSegments", toJson m.nestedOperandSegments)
    , ("subdivisions", toJson m.subdivisions)
    , ("attrSizedOperandSegments", toJson m.attrSizedOperandSegments)
    , ("attrSizedResultSegments", toJson m.attrSizedResultSegments)
    , ("attrSizedRegionSegments", toJson m.attrSizedRegionSegments)
    , ("attrSizedSuccessorSegments", toJson m.attrSizedSuccessorSegments)
    , ("sameVariadicOperandSize", toJson m.sameVariadicOperandSize)
    , ("sameVariadicResultSize", toJson m.sameVariadicResultSize)
    , ("observed", toJson m.observed?)
    , ("alignments", toJson m.alignments) ]

instance : FromJson SegmentMech where
  fromJson? j := do
    return
      { nestedOperandSegments      := ← getOpt j "nestedOperandSegments" false
        subdivisions               := ← getOpt j "subdivisions" []
        attrSizedOperandSegments   := ← getOpt j "attrSizedOperandSegments" false
        attrSizedResultSegments    := ← getOpt j "attrSizedResultSegments" false
        attrSizedRegionSegments    := ← getOpt j "attrSizedRegionSegments" false
        attrSizedSuccessorSegments := ← getOpt j "attrSizedSuccessorSegments" false
        sameVariadicOperandSize    := ← getOpt j "sameVariadicOperandSize" false
        sameVariadicResultSize     := ← getOpt j "sameVariadicResultSize" false
        observed?                  := ← getOptOption j "observed"
        alignments                 := ← getOpt j "alignments" [] }

deriving instance ToJson for EquationSpec

instance : FromJson EquationSpec where
  fromJson? j := do
    return { inputs := ← j.getObjValAs? _ "inputs", outputs := ← j.getObjValAs? _ "outputs"
             count := ← j.getObjValAs? _ "count", calls := ← j.getObjValAs? _ "calls"
             lhs := ← j.getObjValAs? _ "lhs", rhs := ← j.getObjValAs? _ "rhs"
             conditions := ← getOpt j "conditions" [] }

instance : ToJson AlgebraicMech where
  toJson m := mkObj
    [ ("declaredRelations", toJson m.declaredRelations)
    , ("equations", toJson m.equations)
    , ("sameOperandsAndResultType", toJson m.sameOperandsAndResultType)
    , ("inferableResultSlots", toJson m.inferableResultSlots)
    , ("commutative", toJson m.commutative)
    , ("idempotent", toJson m.idempotent)
    , ("constantLike", toJson m.constantLike) ]

instance : FromJson AlgebraicMech where
  fromJson? j := do
    return
      { declaredRelations := ← getOpt j "declaredRelations" []
        equations := ← getOpt j "equations" []
        sameOperandsAndResultType := ← getOpt j "sameOperandsAndResultType" false
        inferableResultSlots      := ← getOpt j "inferableResultSlots" []
        commutative               := ← getOpt j "commutative" false
        idempotent                := ← getOpt j "idempotent" false
        constantLike              := ← getOpt j "constantLike" false }

def Verdict.toString : Verdict → String
  | .accept  => "accept"
  | .reject  => "reject"
  | .unknown => "unknown"

instance : ToJson Verdict where
  toJson v := toJson (Verdict.toString v)

deriving instance ToJson, FromJson for DataLayoutEntry

instance : ToJson InterfaceDecl where
  toJson m := mkObj [("id", toJson m.id), ("methods", toJson m.methods)]

instance : FromJson InterfaceDecl where
  fromJson? j := do return ⟨← j.getObjValAs? String "id", ← getOpt j "methods" []⟩

instance : ToJson EnvironmentUse where
  toJson
    | .interface d n id method => mkObj [("kind", toJson "interface"), ("dialect", toJson d),
        ("name", toJson n), ("id", toJson id), ("method", toJson method)]
    | .layout e path => mkObj [("kind", toJson "layout"), ("expected", toJson e), ("scopes", toJson path)]
    | .owner src test path => mkObj [("kind", toJson "owner"), ("source", toJson src),
        ("first", toJson test.first), ("allowed", toJson test.allowed), ("inside", toJson path)]

instance : FromJson EnvironmentUse where
  fromJson? j := do
    match ← j.getObjValAs? String "kind" with
    | "interface" =>
      let d ← j.getObjValAs? String "dialect"
      let n ← j.getObjValAs? String "name"
      return .interface d n (← j.getObjValAs? String "id") (← getOptOption j "method")
    | "layout" => return .layout (← j.getObjValAs? DataLayoutEntry "expected") (← getOpt j "scopes" [])
    | "owner" =>
      let test := PathTest.mk (← j.getObjValAs? Bool "first") (← j.getObjValAs? (List String) "allowed")
      return .owner (← j.getObjValAs? String "source") test (← getOpt j "inside" [])
    | k => throw s!"Unknown environment dependency: {k}"

def checksJson (cs : List (EnvironmentUse × Verdict)) :=
  toJson (cs.map fun (q, v) => mkObj [("use", toJson q), ("verdict", toJson v)])

instance : ToJson CompositeFacts where
  toJson f := mkObj [("trailingTypesEqual", toJson f.trailingTypesEqual),
                    ("noExternalEffects", toJson f.noExternalEffects),
                    ("allResultsInferable", toJson f.allResultsInferable)]

instance : FromJson CompositeFacts where
  fromJson? j := do
    return ⟨← j.getObjValAs? Bool "trailingTypesEqual", ← j.getObjValAs? Bool "noExternalEffects",
      ← j.getObjValAs? Bool "allResultsInferable"⟩

instance : ToJson InterfaceMech where
  toJson m := mkObj
    [ ("models", toJson m.models)
    , ("derivedFacts", optJson m.derivedFacts?)
    , ("declarationVerdicts", mkObj (m.declarations.map fun (k, v) => (k, toJson v)))
    , ("isDestinationStyle", toJson m.isDestinationStyle)
    , ("isBufferizable", toJson m.isBufferizable)
    , ("isViewLike", toJson m.isViewLike)
    , ("isOffsetSizeStride", toJson m.isOffsetSizeStride)
    , ("isLoopLike", toJson m.isLoopLike)
    , ("isBranchOp", toJson m.isBranchOp)
    , ("isInferShapedType", toJson m.isInferShapedType)
    , ("isValueBounds", toJson m.isValueBounds)
    , ("isDataLayout", toJson m.isDataLayout) ]

instance : FromJson InterfaceMech where
  fromJson? j := do
    let m : InterfaceMech :=
      { models := ← getOpt j "models" []
        isDestinationStyle := ← getOpt j "isDestinationStyle" false
        isBufferizable     := ← getOpt j "isBufferizable" false
        isViewLike         := ← getOpt j "isViewLike" false
        isOffsetSizeStride := ← getOpt j "isOffsetSizeStride" false
        isLoopLike         := ← getOpt j "isLoopLike" false
        isBranchOp         := ← getOpt j "isBranchOp" false
        isInferShapedType  := ← getOpt j "isInferShapedType" false
        isValueBounds      := ← getOpt j "isValueBounds" false
        isDataLayout       := ← getOpt j "isDataLayout" false }
    match ← getOptOption j "derivedFacts" with
    | some facts => return m.withFacts facts
    | none => return m

instance : ToJson Mechanisms where
  toJson m := mkObj
    [ ("placement", toJson m.placement)
    , ("flow", toJson m.flow)
    , ("symbol", toJson m.symbol)
    , ("effect", toJson m.effect)
    , ("segment", toJson m.segment)
    , ("algebraic", toJson m.algebraic)
    , ("interfaces", toJson m.interfaces) ]

instance : FromJson Mechanisms where
  fromJson? j := do
    return
      { placement  := ← getOpt j "placement" {}
        flow       := ← getOpt j "flow" {}
        symbol     := ← getOpt j "symbol" {}
        effect     := ← getOpt j "effect" {}
        segment    := ← getOpt j "segment" {}
        algebraic  := ← getOpt j "algebraic" {}
        interfaces := ← getOpt j "interfaces" {} }

-- ============================================================================
-- 4. OpSchema, Nested IR, CompositeDef, DerivedComposite
-- ============================================================================

deriving instance ToJson, FromJson for ValueAccess

instance : ToJson OpSchema where
  toJson s := mkObj
    [ ("dialect", toJson s.dialect)
    , ("name", toJson s.name)
    , ("operands", toJson s.operands)
    , ("results", toJson s.results)
    , ("properties", toJson s.properties)
    , ("regions", toJson s.regions)
    , ("successors", toJson s.successors)
    , ("formula", toJson s.formula)
    , ("mechanisms", toJson s.mechanisms)
    , ("valueAccess", toJson s.valueAccess)
    , ("protectedTypes", toJson s.protectedTypes)
    , ("dependencies", toJson s.dependencies) ]

instance : FromJson OpSchema where
  fromJson? j := do
    let f ← getOpt j "formula" (Json.mkObj [])
    let s : OpSchema :=
      { dialect    := ← j.getObjValAs? String "dialect"
        name       := ← j.getObjValAs? String "name"
        operands   := ← getOpt j "operands" []
        results    := ← getOpt j "results" []
        properties := ← getOpt j "properties" []
        regions    := ← getOpt j "regions" []
        successors := ← getOpt j "successors" []
        formula    := ⟨[], ← getOpt f "opaques" []⟩
        mechanisms := ← getOpt j "mechanisms" {}
        valueAccess := ← getOpt j "valueAccess" []
        protectedTypes := ← getOpt j "protectedTypes" []
        dependencies := ← getOpt j "dependencies" [] }
    let base ← readSchemaCore fromJson? fromJson? s (← getOpt f "core" [])
    let out ← readPositionBindings base j
    -- Elaboration can bind auxiliary variables, just like composition.
    return out.bindLocals out.names.eraseDups

deriving instance ToJson, FromJson for ModelSource

instance : ToJson UseEnvironment where
  toJson e := mkObj
    [ ("interfaces", toJson (e.interfaces.entries.map fun ((d, n), src, m) =>
        mkObj [("dialect", toJson d), ("name", toJson n), ("source", toJson src),
          ("id", toJson m.id), ("methods", toJson m.methods)]))
    , ("layouts", toJson (e.layouts.map fun (path, spec) =>
        mkObj [("scopes", toJson path), ("entries", toJson spec.entries)]))
    , ("owners", toJson e.scope.owners), ("ownersComplete", toJson e.closed)
    , ("layoutScopes", toJson e.scope.layouts) ]

instance : FromJson UseEnvironment where
  fromJson? j := do
    let models ← getOptListWith (fun x => do
      let d ← x.getObjValAs? String "dialect"
      let n ← x.getObjValAs? String "name"
      return ((d, n), ← x.getObjValAs? ModelSource "source", ← fromJson? (α := InterfaceDecl) x)) j "interfaces"
    let layouts ← getOptListWith (fun x => do
      let keys ← getOpt x "scopes" ([] : List String)
      return (keys, DataLayoutSpec.mk (← x.getObjValAs? (List DataLayoutEntry) "entries"))) j "layouts"
    let schemas ← getOpt j "declarations" ([] : List OpSchema)
    let scope : UseScope := ⟨← getOpt j "owners" [], ← getOpt j "layoutScopes" []⟩
    return schemas.foldl UseEnvironment.registerSchema
      ⟨⟨models⟩, layouts, scope, ← getOpt j "ownersComplete" false⟩

private def hasMappingHook (s : OpSchema) :=
  s.formula.opaques.any (·.id.startsWith "ir.BranchOpInterface.getSuccessorOperands:")

mutual
partial def irNodeToJson (n : IRNode) : Json :=
  mkObj
    [ ("id", toJson n.id)
    , ("schema", toJson n.schema)
    , ("layoutScope", toJson n.layoutScope?)
    , ("operandVals", toJson n.operandVals)
    , ("resultVals", toJson n.resultVals)
    , ("propTypes", toJson n.propTypes)
    , ("signatureDomains", optJson n.signatureDomains?)
    , ("propTerms", Json.arr (n.propTerms.toArray.map fun (k, v?) =>
        mkObj [("name", toJson k), ("term", optJson v?)]))
    , ("regions", Json.arr (n.regions.toArray.map irRegionToJson))
    , ("successors", Json.arr (n.successors.toArray.map fun (bid, s) =>
        let base := [("blockId", toJson bid), ("args", toJson s.values)]
        if s.mode == .exact && s.produced == 0 && s.operandStart?.isNone && !hasMappingHook n.schema then
          mkObj base
        else mkObj (base ++ [("mode", toJson s.mode), ("produced", toJson s.produced),
                             ("operandStart", optJson s.operandStart?)])))
    , ("discardableAttrs", Json.arr (n.discardableAttrs.toArray.map fun (k, v) =>
        mkObj [("name", toJson k), ("term", toJson v)])) ]

partial def irBlockToJson (b : IRBlock) : Json :=
  mkObj
    [ ("id", toJson b.id)
    , ("args", toJson b.args)
    , ("nodes", Json.arr (b.nodes.toArray.map irNodeToJson)) ]

partial def irRegionToJson (r : IRRegion) : Json :=
  mkObj
    [ ("id", toJson r.id)
    , ("kind", toJson r.kind)
    , ("blocks", Json.arr (r.blocks.toArray.map irBlockToJson)) ]
end

mutual
partial def irNodeFromJson (j : Json) : Except String IRNode := do
  let propTerms ← getOptListWith (fun pj => do
    let name ← pj.getObjValAs? String "name"
    let term? ← getOptOption pj "term"
    return (name, term?)) j "propTerms"
  let regions ← getOptListWith irRegionFromJson j "regions"
  let schema ← j.getObjValAs? OpSchema "schema"
  let operands : List (List ValueId) ← getOpt j "operandVals" []
  -- Old IR imports attached this hook to provisional trailing groups.
  let tentative := hasMappingHook schema
  let successors ← getOptListWith (fun sj => do
    let bid ← sj.getObjValAs? String "blockId"
    let args ← getOptOption (α := List ValueId) sj "args"
    let mode ← getOpt sj "mode" (if tentative || args.isNone then SuccessorMode.unresolved else .exact)
    if mode == .unresolved then return (bid, { mode : SuccessorArgs })
    let some values := args | throw s!"missing forwarded values for successor '{bid}'"
    let start ← getOptOption sj "operandStart"
    if let some i := start then
      unless i ≤ operands.flatten.length && (operands.flatten.drop i).take values.length == values do
        throw s!"successor '{bid}' does not match the stated operand range"
    return (bid, { values, mode, produced := ← getOpt sj "produced" 0, operandStart? := start })) j "successors"
  let discardableAttrs ← getOptListWith (fun aj => do
    let name ← aj.getObjValAs? String "name"
    let term ← aj.getObjValAs? Term "term"
    return (name, term)) j "discardableAttrs"
  return
    { id               := ← j.getObjValAs? String "id"
      schema           := schema
      layoutScope?     := ← getOptOption j "layoutScope"
      operandVals      := operands
      resultVals       := ← getOpt j "resultVals" []
      propTerms        := propTerms
      propTypes        := ← getOpt j "propTypes" []
      signatureDomains? := ← getOptOption j "signatureDomains"
      regions          := regions
      successors       := successors
      discardableAttrs := discardableAttrs }

partial def irBlockFromJson (j : Json) : Except String IRBlock := do
  let nodes ← getOptListWith irNodeFromJson j "nodes"
  return
    { id    := ← j.getObjValAs? String "id"
      args  := ← getOpt j "args" []
      nodes := nodes }

partial def irRegionFromJson (j : Json) : Except String IRRegion := do
  let blocks ← getOptListWith irBlockFromJson j "blocks"
  return
    { id     := ← j.getObjValAs? String "id"
      kind   := ← getOpt j "kind" RegionKind.ssaCFG
      blocks := blocks }
end

instance : ToJson IRNode where toJson := irNodeToJson
instance : FromJson IRNode where fromJson? := irNodeFromJson
instance : ToJson IRBlock where toJson := irBlockToJson
instance : FromJson IRBlock where fromJson? := irBlockFromJson
instance : ToJson IRRegion where toJson := irRegionToJson
instance : FromJson IRRegion where fromJson? := irRegionFromJson

deriving instance ToJson, FromJson for PortRef

instance : ToJson CompositeBoundary where
  toJson b := mkObj
    [ ("operands", Json.arr (b.operands.toArray.map fun (s, vs) =>
        mkObj [("slot", toJson s), ("vals", toJson vs)]))
    , ("results", Json.arr (b.results.toArray.map fun (s, vs) =>
        mkObj [("slot", toJson s), ("vals", toJson vs)]))
    , ("properties", Json.arr (b.properties.toArray.map fun (s, bind?) =>
        mkObj [("slot", toJson s),
               ("binding", match bind? with
                 | none => Json.null
                 | some (nid, pname) => mkObj [("nodeId", toJson nid), ("propName", toJson pname)])]))
    , ("regions", Json.arr (b.regions.toArray.map fun (s, rid?) =>
        mkObj [("slot", toJson s), ("regionId", optJson rid?)]))
    , ("successors", Json.arr (b.successors.zipIdx.toArray.map fun (slot, i) =>
        match b.successorBindings.lookup i with
        | none => toJson slot
        | some (nid, name) => (toJson slot).setObjVal! "binding"
            (mkObj [("nodeId", toJson nid), ("successorName", toJson name)])))
    , ("inputTypes", toJson b.inputTypes)
    , ("resultTypes", toJson b.resultTypes)
    , ("portConstraints", toJson b.portConstraints)
    , ("environment", toJson b.environment)
    , ("isSymbolTable", toJson b.isSymbolTable)
    , ("symbolDef", match b.symbolDef? with
        | none => Json.null
        | some (vis, nm) => mkObj [("visibility", toJson vis), ("name", toJson nm)])
    , ("regionKind", toJson b.regionKind)
    , ("enclosingOp", optJson b.enclosingOp?), ("bindsOwner", toJson b.bindsOwner)
    , ("owner", optJson b.owner?) ]

instance : FromJson CompositeBoundary where
  fromJson? j := do
    let operands ← getOptListWith (fun oj => do
      let slot ← oj.getObjValAs? PortSlot "slot"
      let vals ← getOpt oj "vals" []
      return (slot, vals)) j "operands"
    let results ← getOptListWith (fun rj => do
      let slot ← rj.getObjValAs? PortSlot "slot"
      let vals ← getOpt rj "vals" []
      return (slot, vals)) j "results"
    let properties ← getOptListWith (fun pj => do
      let slot ← pj.getObjValAs? PropertySlot "slot"
      let binding ← match pj.getObjVal? "binding" with
        | .error _ | .ok Json.null => pure none
        | .ok bj =>
            let nid ← bj.getObjValAs? String "nodeId"
            let pname ← bj.getObjValAs? String "propName"
            pure (some (nid, pname))
      return (slot, binding)) j "properties"
    let regions ← getOptListWith (fun gj => do
      let slot ← gj.getObjValAs? RegionSlot "slot"
      let rid? ← getOptOption gj "regionId"
      return (slot, rid?)) j "regions"
    let targets ← getOptListWith (fun sj => do
      let some (bj : Json) ← getOptOption sj "binding" | return none
      let nid ← bj.getObjValAs? String "nodeId"
      let name ← bj.getObjValAs? String "successorName"
      return some (nid, name)) j "successors"
    let symbolDef? ← match j.getObjVal? "symbolDef" with
      | .error _ | .ok Json.null => pure none
      | .ok sj =>
          let vis ← sj.getObjValAs? Visibility "visibility"
          let nm ← sj.getObjValAs? String "name"
          pure (some (vis, nm))
    let inputs ← getOpt j "inputTypes" ([] : List (ValueId × Term))
    let outputs ← getOpt j "resultTypes" ([] : List (Nat × Term))
    let args := CompositeBoundary.nameInputs (operands.flatMap Prod.snd) inputs
    let demands ← getOpt j "portConstraints" ([] : List TypePin)
    return
      { operands      := operands
        results       := results
        properties    := properties
        regions       := regions
        successors    := ← getOpt j "successors" []
        successorBindings := targets.zipIdx.filterMap fun (target, i) => target.map (i, ·)
        typePins      := args ++ outputs.map (fun (i, t) => (⟨.output, i⟩, .eqConst t)) ++ demands
        environment   := ← getOpt j "environment" {}
        isSymbolTable := ← getOpt j "isSymbolTable" false
        symbolDef?    := symbolDef?
        regionKind    := ← getOpt j "regionKind" RegionKind.ssaCFG
        enclosingOp?  := ← getOptOption j "enclosingOp"
        bindsOwner    := ← getOpt j "bindsOwner" false
        owner?        := ← getOptOption j "owner" }

instance : ToJson CompositeDef where
  toJson c := mkObj
    [ ("dialect", toJson c.dialect)
    , ("name", toJson c.name)
    , ("boundary", toJson c.boundary)
    , ("body", toJson c.body) ]

instance : FromJson CompositeDef where
  fromJson? j := do
    return
      { dialect  := ← j.getObjValAs? String "dialect"
        name     := ← j.getObjValAs? String "name"
        boundary := ← j.getObjValAs? CompositeBoundary "boundary"
        body     := ← j.getObjValAs? IRRegion "body" }

instance : ToJson PortProjection where
  toJson p := mkObj
    [ ("slotName", toJson p.slotName)
    , ("varId", toJson p.varId)
    , ("domain", toJson p.domain) ]

instance : ToJson InterPortEq where
  toJson e := mkObj [("lhs", toJson e.lhs), ("rhs", toJson e.rhs)]

instance : ToJson IntBoundProjection where
  toJson b := mkObj
    [ ("varId", toJson b.varId)
    , ("lower", optJson b.lower?)
    , ("upper", optJson b.upper?) ]

instance : ToJson IntOrderProjection where
  toJson o := mkObj
    [ ("lhs", toJson o.lhs)
    , ("rhs", toJson o.rhs)
    , ("strict", toJson o.strict) ]

instance : ToJson WFDiagnostic where
  toJson d := mkObj
    [ ("law", toJson d.law)
    , ("nodeId", optJson d.nodeId)
    , ("blockId", optJson d.blockId)
    , ("message", toJson d.message) ]

def formationJson (j : Json) : Except String Json := do
  let s ← j.getObjValAs? OpSchema "schema"
  let site ← getOpt j "environment" ({} : UseEnvironment)
  return mkObj [("verdict", toJson (s.formationAt site)),
    ("environmentChecks", checksJson (s.requirements.map fun q => (q, q.resolve site))),
    ("opaques", toJson s.formula.opaques),
    ("scopedUses", toJson (s.mechanisms.symbol.symbolUses.filter (·.scope?.isSome)))]

instance : ToJson WFReport where
  toJson r := mkObj
    [ ("wellFormed", toJson r.wellFormed)
    , ("verdict", toJson r.verdict)
    , ("diagnostics", toJson r.diagnostics)
    , ("environmentChecks", checksJson r.environmentChecks) ]

deriving instance ToJson, FromJson for TermHead, TermPath

private partial def sourceJson (s : TypeSource) : Json :=
  match s with
  | .literal t => mkObj [("term", toJson t)]
  | .input v => mkObj [("var", toJson v)]
  | .make .list args => mkObj [("list", toJson (args.map sourceJson))]
  | .make (.ctor d n) args => mkObj [("ctor", mkObj [
      ("dialect", toJson d), ("name", toJson n), ("params", toJson (args.map sourceJson))])]
  | .project (.field .list i .here) base =>
    mkObj [("item", mkObj [("index", toJson i), ("of", sourceJson base)])]
  | .project (.field (.ctor d n) i .here) base => mkObj [("field", mkObj [
      ("dialect", toJson d), ("name", toJson n), ("index", toJson i), ("of", sourceJson base)])]
  | .project p base => mkObj [("project", mkObj [("path", toJson p), ("of", sourceJson base)])]

instance : ToJson TypeSource := ⟨sourceJson⟩

private partial def parseSource (j : Json) : Except String TypeSource := do
  unless (["term", "var", "ctor", "field", "list", "item", "project"].filter fun k => (j.getObjVal? k).isOk).length == 1 do
    throw "Expected one term source"
  if let .ok t := j.getObjVal? "term" then return .literal (← fromJson? t)
  if let .ok v := j.getObjVal? "var" then return .input (← fromJson? v)
  if let .ok p := j.getObjVal? "project" then
    return .project (← p.getObjValAs? TermPath "path") (← parseSource (← p.getObjVal? "of"))
  if let .ok xs := j.getObjVal? "list" then
    return .make .list (← (← fromJson? (α := List Json) xs).mapM parseSource)
  if let .ok f := j.getObjVal? "item" then
    return .field .list (← f.getObjValAs? Nat "index") (← parseSource (← f.getObjVal? "of"))
  if let .ok c := j.getObjVal? "ctor" then
    return .make (.ctor (← c.getObjValAs? String "dialect") (← c.getObjValAs? String "name"))
      (← (← c.getObjValAs? (List Json) "params").mapM parseSource)
  let f ← j.getObjVal? "field"
  return .field (.ctor (← f.getObjValAs? String "dialect") (← f.getObjValAs? String "name"))
    (← f.getObjValAs? Nat "index") (← parseSource (← f.getObjVal? "of"))

instance : FromJson TypeSource := ⟨parseSource⟩

private def resultSourcesJson (s : OpSchema) : Json :=
  let tab := s.sources s.inputTerms
  toJson (s.results.map fun slot =>
    match slot.elemVar?.bind (tab.lookup ·) with
    | none => Json.null
    | some expr =>
      match expr.eval (fun _ => none) with
      | some t => mkObj [("term", toJson t)]
      | none => sourceJson expr)

/-- A boundary assignment is a single joint example. Each pending verifier
    receives concrete arguments from that same example. -/
private def requestsJson (w : BoundaryWitness) : Json :=
  toJson (w.requests.map fun (id, ts, is, rs) => mkObj
    [("id", toJson id), ("terms", toJson ts), ("integers", toJson is), ("ranges", toJson rs)])

def boundaryWitnessJson (w : BoundaryWitness) :=
  mkObj [("terms", toJson w.values.1), ("ranges", toJson w.values.2.2),
         ("requests", requestsJson w)]

private def wireJson (w : BoundaryWitness) :=
  mkObj [("value", optJson w.values.1.head?), ("requests", requestsJson w)]

instance : ToJson DerivedComposite where
  toJson d :=
    let names := d.names
    let f := VarId.exportName names
    let s := d.publicSchema.bindLocals names
    let result := d.assess
    mkObj
    [ ("schema", toJson s)
    , ("unsat", toJson d.unsat)
    , ("constraintVerdict", toJson result.constraints)
    , ("constructibility", toJson result.verdict)
    , ("witness", optJson (result.witness?.map boundaryWitnessJson))
    , ("wellFormed", toJson d.wellFormed)
    , ("wfVerdict", toJson d.wfVerdict)
    , ("wfDiagnostics", toJson d.wfDiagnostics)
    , ("environmentChecks", checksJson d.environmentChecks)
    , ("portDomains", toJson (d.portDomains.map fun p => { p with domain := p.domain.mapVars f }))
    , ("resultTypeSources", resultSourcesJson s)
    , ("interPortEqs", toJson (d.interPortEqs.map fun p => { p with lhs := f p.lhs, rhs := f p.rhs }))
    , ("intBounds", toJson (d.intBounds.map fun b => { b with varId := f b.varId }))
    , ("intOrders", toJson (d.intOrders.map fun p => { p with lhs := f p.lhs, rhs := f p.rhs }))
    , ("localAllocs", toJson d.localAllocs)
    , ("escapingVals", toJson d.escapingVals) ]

instance : ToJson RefinementViolation where
  toJson v := mkObj [("dimension", toJson v.dimension), ("message", toJson v.message)]

instance : ToJson RefinementReport where
  toJson r := mkObj
    [ ("refines", toJson r.refines)
    , ("counterexample", optJson (r.counterexample?.map boundaryWitnessJson))
    , ("constraintVerdict", toJson r.constraintVerdict)
    , ("unmatchedCalls", toJson r.unmatchedCalls)
    , ("verdict", toJson r.verdict)
    , ("violations", toJson r.violations) ]

def connectionJson (c : ConnectabilityReport) (single : Bool) :=
  let support := (c.mergedDomains.flatMap fun d => d.tVars ++ d.iVars).eraseDups
  let rename := TermConstraint.mapVars (VarId.exportName support)
  let domains := if single then ("mergedDomain", toJson (rename c.mergedDomain))
    else ("mergedDomains", toJson (c.mergedDomains.map rename))
  let witness := if single then wireJson else boundaryWitnessJson
  mkObj [("connectable", toJson c.connectable), ("verdict", toJson c.verdict),
    ("constraintVerdict", toJson c.constraintVerdict), ("issue", optJson c.issue?), domains,
    ("witness", optJson (c.witness?.map witness)),
    ("hasOpaques", toJson c.hasOpaques), ("pendingUses", toJson c.pendingUses),
    ("pendingChecks", toJson c.pendingChecks), ("environmentChecks", checksJson c.environmentChecks)]

instance : ToJson ConnectabilityReport where
  toJson c := connectionJson c true

instance : ToJson GraphRewriteReport where
  toJson r := mkObj
    [ ("valid", toJson r.valid)
    , ("verdict", toJson r.verdict)
    , ("lhsWF", toJson r.lhsWF)
    , ("rhsWF", toJson r.rhsWF)
    , ("lhsUnsat", toJson r.lhsUnsat)
    , ("rhsUnsat", toJson r.rhsUnsat)
    , ("refinement", toJson r.refinement)
    , ("protectedTypes", toJson r.protectedTypes)
    , ("sitePremises", toJson r.sitePremises) ]

def inlineJson (j : Json) : Except String Json := do
  let host ← j.getObjValAs? CompositeDef "host"
  let defs ← j.getObjValAs? Inline.Registry "definitions"
  let branch ← getOptOption j "branch"
  let types ← getOptOption j "valueTypes"
  match Inline.run host defs branch types with
  | .error (verdict, reason) =>
    return mkObj [("pathVerdict", toJson verdict), ("error", toJson reason)]
  | .ok r =>
    return mkObj [("host", toJson r.host), ("valueTypes", toJson r.valueTypes),
      ("pathVerdict", toJson r.pathVerdict), ("steps", toJson r.steps),
      ("forward", toJson r.forward), ("reverse", toJson r.reverse),
      ("wfReport", toJson (diagnoseCompositeWF r.host))]

instance : FromJson BoundaryMorphism where
  fromJson? j := do
    let opArities ← getOpt j "operandArities" ([] : List Nat)
    let resArities ← getOpt j "resultArities" ([] : List Nat)
    return
      { operandArities      := opArities
        resultArities       := resArities
        createdOperands     := ← getOpt j "createdOperands" []
        createdResults      := ← getOpt j "createdResults" []
        changesTypes        := ← getOpt j "changesTypes" false
        operandCastMask     := ← getOpt j "operandCastMask" []
        resultCastMask      := ← getOpt j "resultCastMask" []
        targetOpDomains     := ← getOpt j "targetOpDomains" []
        targetResDomains    := ← getOpt j "targetResDomains" []
        allowedAddedEffects := ← getOpt j "allowedAddedEffects" []
        allowWeakerSpec     := ← getOpt j "allowWeakerSpec" false }

instance : ToJson GraphMorphismReport where
  toJson r := mkObj
    [ ("valid", toJson r.valid)
    , ("verdict", toJson r.verdict)
    , ("constraintVerdict", toJson r.constraintVerdict)
    , ("unmatchedCalls", toJson r.unmatchedCalls)
    , ("canSpecialize", toJson r.canSpecialize)
    , ("sitePremises", toJson r.sitePremises)
    , ("isIdentity", toJson r.isIdentity)
    , ("lhsWF", toJson r.lhsWF)
    , ("rhsWF", toJson r.rhsWF)
    , ("lhsUnsat", toJson r.lhsUnsat)
    , ("rhsUnsat", toJson r.rhsUnsat)
    , ("violations", toJson r.violations) ]

deriving instance ToJson for Producer.Site, Producer.Origin, Producer.Change

instance : ToJson ApplyRewriteReport where
  toJson r := mkObj
    [ ("pendingOrigins", toJson r.pendingOrigins)
    , ("pathVerdict", toJson r.pathVerdict)
    , ("applied", toJson r.applied)
    , ("rewrittenHost", optJson r.rewrittenHost)
    , ("rewriteReport", toJson r.rewriteReport)
    , ("wfReport", optJson r.wfReport)
    , ("error", optJson r.error?) ]

instance : FromJson PropTransform where
  fromJson? j := do
    let k ← j.getObjValAs? String "kind"
    match k with
    | "copy" =>
        let sIdx := (j.getObjValAs? Nat "srcNodeIdx").toOption.getD 0
        let sProp ← j.getObjValAs? String "srcProp"
        let dIdx := (j.getObjValAs? Nat "dstNodeIdx").toOption.getD 0
        let dProp := (j.getObjValAs? String "dstProp").toOption.getD sProp
        return .copy sIdx sProp dIdx dProp
    | "mapTable" =>
        let sIdx := (j.getObjValAs? Nat "srcNodeIdx").toOption.getD 0
        let sProp ← j.getObjValAs? String "srcProp"
        let dIdx := (j.getObjValAs? Nat "dstNodeIdx").toOption.getD 0
        let dProp := (j.getObjValAs? String "dstProp").toOption.getD sProp
        let entries ← j.getObjValAs? (List Json) "table"
        let tbl ← entries.mapM fun ej => do
          let kTerm ← ej.getObjValAs? Term "from"
          let vTerm ← ej.getObjValAs? Term "to"
          return (kTerm, vTerm)
        return .mapTable sIdx sProp dIdx dProp tbl
    | "composeAffine" =>
        let oIdx := (j.getObjValAs? Nat "outerNodeIdx").toOption.getD 0
        let oProp ← j.getObjValAs? String "outerProp"
        let iIdx := (j.getObjValAs? Nat "innerNodeIdx").toOption.getD 0
        let iProp := (j.getObjValAs? String "innerProp").toOption.getD oProp
        let dIdx := (j.getObjValAs? Nat "dstNodeIdx").toOption.getD 0
        let dProp := (j.getObjValAs? String "dstProp").toOption.getD oProp
        return .composeAffine oIdx oProp iIdx iProp dIdx dProp
    | other => throw s!"Unknown PropTransform kind: {other}"

instance : FromJson DRRArg where
  fromJson? j := do
    return { slotKind := ← j.getObjValAs? String "slotKind", slot := ← j.getObjValAs? String "slot"
             bind := ← j.getObjValAs? String "bind", kind := ← j.getObjValAs? String "kind"
             optional := ← getOpt j "optional" false
             index := ← getOptOption j "index", value := ← getOptOption j "value"
             text := ← getOpt j "text" "" }

instance : FromJson DRRNode where
  fromJson? j := do
    return { kind := ← j.getObjValAs? String "kind", op := ← j.getObjValAs? String "op"
             arity := ← getOptOption j "arity", bind := ← j.getObjValAs? String "bind"
             args := ← j.getObjValAs? (List DRRArg) "args"
             guardKind := ← getOpt j "guardKind" "", choices := ← getOpt j "choices" [] }

instance : FromJson DRRPattern where
  fromJson? j := do
    return { file := ← j.getObjValAs? String "file", name := ← j.getObjValAs? String "name"
             sourcePattern := ← j.getObjValAs? (List DRRNode) "sourcePattern"
             resultPatterns := ← j.getObjValAs? (List (List DRRNode)) "resultPatterns"
             constraints := ← j.getObjValAs? (List (List DRRNode)) "constraints"
             supplementalPatterns := ← j.getObjValAs? (List (List DRRNode)) "supplementalPatterns"
             benefitDelta := ← j.getObjValAs? Int "benefitDelta" }

instance : FromJson GraphRewrite where
  fromJson? j := do
    let name := (j.getObjValAs? String "name").toOption.getD "rewrite"
    let lhs ← j.getObjValAs? CompositeDef "lhs"
    let rhs ← j.getObjValAs? CompositeDef "rhs"
    let rounds := (j.getObjValAs? Nat "rounds").toOption.getD 8
    let propTransforms ← getOpt j "propTransforms" ([] : List PropTransform)
    return { name := name, lhs := lhs, rhs := rhs, rounds := rounds, propTransforms := propTransforms }

instance : FromJson TypeConversionRule where
  fromJson? j := do
    let src ← j.getObjValAs? TermConstraint "sourceDomain"
    let tgts ← getOpt j "targetDomains" ([] : List TermConstraint)
    let tgt ← match j.getObjValAs? TermConstraint "targetDomain" with
      | .ok t => pure t
      | .error err =>
          match tgts with
          | t0 :: _ => pure t0
          | [] => throw err
    return { sourceDomain := src, targetDomain := tgt, targetDomains := tgts }

instance : FromJson TypeConverterSpec where
  fromJson? j := do
    match j with
    | Json.arr _ =>
        let rs ← fromJson? (α := List TypeConversionRule) j
        return { rules := rs }
    | _ =>
        let rs ← getOpt j "rules" ([] : List TypeConversionRule)
        return { rules := rs }

instance : FromJson GraphMorphism where
  fromJson? j := do
    let name := (j.getObjValAs? String "name").toOption.getD "morphism"
    let lhs ← j.getObjValAs? CompositeDef "lhs"
    let rhs ← j.getObjValAs? CompositeDef "rhs"
    let boundary ← match j.getObjVal? "boundary" with
      | .ok bj => fromJson? (α := BoundaryMorphism) bj
      | .error _ => pure { operandArities := [], resultArities := [] }
    let typeConverter? ← getOptOption (α := TypeConverterSpec) j "typeConverter"
    let rounds := (j.getObjValAs? Nat "rounds").toOption.getD 8
    let propTransforms ← getOpt j "propTransforms" ([] : List PropTransform)
    return
      { name           := name
        lhs            := lhs
        rhs            := rhs
        boundary       := boundary
        rhsTypes       := ← getOpt j "rhsTypes" []
        typeConverter? := typeConverter?
        rounds         := rounds
        propTransforms := propTransforms }

instance : FromJson ConversionMode where
  fromJson? j := do
    match ← j.getStr? with
    | "partial" | "partialConv" => return .partialConv
    | "full"    | "fullConv"    => return .fullConv
    | other => throw s!"Unknown ConversionMode: {other}"

partial def dynamicPredFromJson (j : Json) : Except String DynamicLegalityPred := do
  let k ← j.getObjValAs? String "kind"
  match k with
  | "forbidPortDomain" =>
      return .forbidPortDomain (← j.getObjValAs? TermConstraint "domain")
  | "requirePortDomain" =>
      return .requirePortDomain (← j.getObjValAs? TermConstraint "domain")
  | "requirePure" =>
      return .requirePure
  | "allOf" =>
      let arr ← j.getObjValAs? (Array Json) "preds"
      let preds ← arr.toList.mapM dynamicPredFromJson
      return .allOf preds
  | other => throw s!"Unknown DynamicLegalityPred kind: {other}"

instance : FromJson DynamicLegalityPred where fromJson? := dynamicPredFromJson

instance : FromJson DynamicLegalityRule where
  fromJson? j := do
    let opName? ← getOptOption (α := OpName) j "opName"
    let dialect? ← getOptOption (α := DialectName) j "dialect"
    let pred ← j.getObjValAs? DynamicLegalityPred "pred"
    return { opName? := opName?, dialect? := dialect?, pred := pred }

instance : FromJson ConversionTargetSpec where
  fromJson? j := do
    let tcSpec? ← getOptOption (α := TypeConverterSpec) j "typeConverter"
    let tcRules ← getOpt j "typeConversions" ([] : List TypeConversionRule)
    let mergedRules :=
      match tcSpec? with
      | some tc => if tcRules.isEmpty then tc.rules else tcRules
      | none    => tcRules
    return
      { legalDialects    := ← getOpt j "legalDialects" []
        illegalDialects  := ← getOpt j "illegalDialects" []
        legalOps         := ← getOpt j "legalOps" []
        illegalOps       := ← getOpt j "illegalOps" []
        dynamicRules     := ← getOpt j "dynamicRules" []
        mode             := ← getOpt j "mode" .partialConv
        typeConversions  := mergedRules
        convertSignature := ← getOpt j "convertSignature" false
        atomic           := ← getOpt j "atomic" false }

instance : ToJson GreedyRewriteReport where
  toJson r := mkObj
    [ ("pendingOrigins", toJson r.pendingOrigins)
    , ("pathVerdict", toJson r.pathVerdict)
    , ("status", toJson r.status.toString)
    , ("converged", toJson r.converged)
    , ("stepsApplied", toJson r.stepsApplied)
    , ("appliedRules", toJson r.appliedRules)
    , ("rejectedRules", toJson r.rejectedRules)
    , ("generatedTypes", toJson r.generatedTypes)
    , ("host", toJson r.host)
    , ("wfReport", toJson r.wfReport) ]

instance : ToJson CoConversionReport where
  toJson c := mkObj
    [ ("verdict", toJson c.verdict)
    , ("callSiteVerdict", toJson c.callSiteVerdict)
    , ("regionVerdict", toJson c.regionVerdict)
    , ("successorVerdict", toJson c.successorVerdict) ]

instance : ToJson ModuleSignature.Pending where
  toJson p := mkObj <| [("user", toJson p.user), ("field", toJson p.field), ("target", toJson p.target)] ++
    p.reason.toList.map fun s => ("reason", toJson s)

instance : ToJson DialectConversionReport where
  toJson r :=
    let defs := r.host.boundary.operands.flatMap Prod.snd ++ regionAllDefined r.host.body
    let provider (v : ValueId) := Option.guard defs.contains (r.castRedirects.resolve v)
    mkObj
    [ ("pathVerdict", toJson r.pathVerdict)
    , ("status", toJson r.status.toString)
    , ("constraintVerdict", toJson r.constraintVerdict)
    , ("contractVerdict", toJson r.contractVerdict)
    , ("legalityVerdict", toJson r.legalityVerdict)
    , ("signatureVerdict", toJson r.signatureVerdict)
    , ("pendingSignatureUses", toJson r.pendingSignatureUses)
    , ("coConversion", toJson r.coConversion)
    , ("converted", toJson r.converted)
    , ("fullyLegal", toJson r.fullyLegal)
    , ("castFree", toJson r.castFree)
    , ("rolledBack", toJson r.rolledBack)
    , ("stepsApplied", toJson r.stepsApplied)
    , ("castsCancelled", toJson r.castsCancelled)
    , ("castRedirects", Json.arr (r.castRedirects.toArray.map fun (σ, v) =>
        mkObj [("redirects", toJson σ), ("verdict", toJson v)]))
    , ("generatedTypes", toJson r.generatedTypes)
    , ("appliedMorphisms", toJson r.appliedMorphisms)
    , ("rejectedMorphisms", toJson r.rejectedMorphisms)
    , ("remainingIllegalOps", toJson r.remainingIllegalOps)
    , ("convertedValues", toJson (r.convertedValues.flatMap fun (src, dst) =>
        dst.zipIdx.map fun (v, i) => mkObj [("newVal", toJson v), ("origVal", toJson src),
          ("position", toJson i), ("arity", toJson dst.length), ("finalVal", toJson (provider v))]))
    , ("host", toJson r.host)
    , ("wfReport", toJson r.wfReport) ]

instance : ToJson DowngradeEvent where
  toJson e := mkObj
    [ ("kind", toJson e.kind)
    , ("detail", toJson e.detail) ]

instance : FromJson DowngradeEvent where
  fromJson? j := do
    let kind   ← j.getObjValAs? String "kind"
    let detail ← getOpt (α := String) j "detail" ""
    return { kind, detail }

def FidelityTier.toString : FidelityTier → String
  | .exact          => "exact"
  | .opaqueBoundary => "opaque_boundary"
  | .fallback       => "fallback"

instance : ToJson FidelityTier where
  toJson t := toJson (FidelityTier.toString t)

instance : FromJson TwoAxisStatus where
  fromJson? j := do
    let events           ← getOpt (α := List DowngradeEvent) j "events" []
    let hasFallback      ← getOpt (α := Bool) j "hasFallback" false
    let unaccountedCount ← getOpt (α := Nat)  j "unaccountedCount" 0
    return { events, hasFallback, unaccountedCount }

instance : ToJson TwoAxisStatus where
  toJson s := mkObj
    [ ("status", toJson s.overallTier)
    , ("declarationExact", toJson s.declarationExact)
    , ("bodyModeled", toJson s.bodyModeled)
    , ("declarationReasons", toJson s.declarationReasons)
    , ("bodyReasons", toJson s.bodyReasons) ]

def drrReportJson (p : DRRPattern) (result : Except String GraphRewrite)
    (types : List (ValueId × Term)) : Json :=
  let fields := [("file", toJson p.file), ("name", toJson p.name), ("benefit", toJson p.benefit),
                 ("importStatus", toJson p.importStatus)]
  mkObj (fields ++ match result with
    | .error reason => [("compilation", toJson "unknown"), ("reason", toJson reason)]
    | .ok rw =>
      let report := checkGraphRewrite rw
      let mode := if report.valid then "generic" else if rw.needsInstance report types then "per_match" else "rejected"
      [("compilation", toJson "compiled"), ("check", toJson report), ("mode", toJson mode),
       ("guardCount", toJson rw.guards.length)])

end Essence.JsonCodec
