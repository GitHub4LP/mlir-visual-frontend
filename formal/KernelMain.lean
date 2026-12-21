import Lean.Data.Json
import MetaModel
import CrossDim
import TypeLattice
import KernelCore

/-!
# Executable Lean 4 Metamodel Kernel CLI (`KernelMain`)

Native binary entrypoint (`metamodel-kernel`) exposing the machine-checked
algorithms in `KernelCore` over JSON stdin/stdout RPC:

- `{"cmd": "simplify", "formula": ...}`
- `{"cmd": "derive", "graph": ...}`
- `{"cmd": "edit_incremental", "workspace": ..., "cache": ..., "edit": ...}`

Zero external dependencies. Every core decision runs directly in the
machine-checked Lean 4 kernel (`KernelCore.simplifyFormula`,
`KernelCore.deriveComposite`, `KernelCore.applyEdit`,
`KernelCore.verifyIncremental`).
-/

open Lean (Json ToJson FromJson toJson fromJson?)
open MetaModel
open CrossDim
open TypeLattice
open KernelCore

namespace KernelRPC

-- ============================================================================
-- JSON Codecs for Core Metamodel Types
-- ============================================================================

def signToStr : Sign → String
  | .signless => "signless"
  | .signed   => "signed"
  | .unsigned => "unsigned"

def strToSign : String → Except String Sign
  | "signless" => .ok .signless
  | "signed"   => .ok .signed
  | "unsigned" => .ok .unsigned
  | s          => .error s!"unknown sign: {s}"

def containerToStr : ContainerKind → String
  | .tensor => "tensor"
  | .memref => "memref"
  | .vector => "vector"

def strToContainer : String → Except String ContainerKind
  | "tensor" => .ok .tensor
  | "memref" => .ok .memref
  | "vector" => .ok .vector
  | s        => .error s!"unknown container: {s}"

def tyKindToStr : TyKind → String
  | .int     => "int"
  | .float   => "float"
  | .index   => "index"
  | .complex => "complex"
  | .noneTy  => "none"
  | .tensor  => "tensor"
  | .memref  => "memref"
  | .vector  => "vector"
  | .fn      => "fn"
  | .ext     => "ext"

def strToTyKind : String → Except String TyKind
  | "int"     => .ok .int
  | "float"   => .ok .float
  | "index"   => .ok .index
  | "complex" => .ok .complex
  | "none"    => .ok .noneTy
  | "tensor"  => .ok .tensor
  | "memref"  => .ok .memref
  | "vector"  => .ok .vector
  | "fn"      => .ok .fn
  | "ext"     => .ok .ext
  | s         => .error s!"unknown tyKind: {s}"

def cmpOpToStr : CmpOp → String
  | .eq => "=="
  | .ne => "!="
  | .lt => "<"
  | .le => "<="
  | .gt => ">"
  | .ge => ">="

def strToCmpOp : String → Except String CmpOp
  | "==" => .ok .eq
  | "!=" => .ok .ne
  | "<"  => .ok .lt
  | "<=" => .ok .le
  | ">"  => .ok .gt
  | ">=" => .ok .ge
  | s    => .error s!"unknown cmpOp: {s}"

def dimToJson : Dim → Json
  | .static n => Json.num n
  | .dyn      => Json.str "?"

def dimFromJson (j : Json) : Except String Dim :=
  match j with
  | .str "?" => .ok .dyn
  | .num n   =>
      match n.toString.toNat? with
      | some k => .ok (.static k)
      | none   => .error s!"invalid static dim: {n}"
  | _        => .error s!"invalid dim json: {j}"

def shapeToJson : Shape → Json
  | .unranked  => Json.str "*"
  | .ranked ds => Json.arr (ds.map dimToJson).toArray

def shapeFromJson (j : Json) : Except String Shape :=
  match j with
  | .str "*" => .ok .unranked
  | .arr arr => do
      let ds ← arr.toList.mapM dimFromJson
      .ok (.ranked ds)
  | _ => .error s!"invalid shape json: {j}"

def scalarToJson : ScalarTy → Json
  | .int w s   => Json.mkObj [("kind", "int"), ("width", w), ("sign", signToStr s)]
  | .float w   => Json.mkObj [("kind", "float"), ("width", w)]
  | .index     => Json.mkObj [("kind", "index")]
  | .complex w => Json.mkObj [("kind", "complex"), ("width", w)]
  | .noneTy    => Json.mkObj [("kind", "none")]

def scalarFromJson (j : Json) : Except String ScalarTy := do
  let k ← j.getObjValAs? String "kind"
  match k with
  | "int" =>
      let w ← j.getObjValAs? Nat "width"
      let sStr ← j.getObjValAs? String "sign"
      let s ← strToSign sStr
      .ok (.int w s)
  | "float" =>
      let w ← j.getObjValAs? Nat "width"
      .ok (.float w)
  | "index" => .ok .index
  | "complex" =>
      let w ← j.getObjValAs? Nat "width"
      .ok (.complex w)
  | "none" => .ok .noneTy
  | other => .error s!"unknown scalar kind: {other}"

partial def mlirTyToJson : MlirTy → Json
  | .scalar s =>
      Json.mkObj [("tag", "scalar"), ("scalar", scalarToJson s)]
  | .shaped c sh e =>
      Json.mkObj [("tag", "shaped"), ("container", containerToStr c),
                  ("shape", shapeToJson sh), ("elem", scalarToJson e)]
  | .fn ins outs =>
      Json.mkObj [("tag", "fn"),
                  ("inputs", Json.arr (ins.map mlirTyToJson).toArray),
                  ("outputs", Json.arr (outs.map mlirTyToJson).toArray)]
  | .ext name =>
      Json.mkObj [("tag", "ext"), ("name", name)]

partial def mlirTyFromJson (j : Json) : Except String MlirTy := do
  let tag ← j.getObjValAs? String "tag"
  match tag with
  | "scalar" =>
      let sj ← j.getObjVal? "scalar"
      .ok (.scalar (← scalarFromJson sj))
  | "shaped" =>
      let cStr ← j.getObjValAs? String "container"
      let c ← strToContainer cStr
      let sh ← shapeFromJson (← j.getObjVal? "shape")
      let e ← scalarFromJson (← j.getObjVal? "elem")
      .ok (.shaped c sh e)
  | "fn" =>
      let insArr ← j.getObjValAs? (Array Json) "inputs"
      let outsArr ← j.getObjValAs? (Array Json) "outputs"
      let ins ← insArr.toList.mapM mlirTyFromJson
      let outs ← outsArr.toList.mapM mlirTyFromJson
      .ok (.fn ins outs)
  | "ext" =>
      let name ← j.getObjValAs? String "name"
      .ok (.ext name)
  | other => .error s!"unknown MlirTy tag: {other}"

def typeTermToJson : TypeTerm → Json
  | .var x      => Json.mkObj [("var", x)]
  | .concrete t => Json.mkObj [("concrete", mlirTyToJson t)]

def typeTermFromJson (j : Json) : Except String TypeTerm :=
  match j.getObjValAs? String "var" with
  | .ok x => .ok (.var x)
  | .error _ => do
      let tj ← j.getObjVal? "concrete"
      .ok (.concrete (← mlirTyFromJson tj))

def optIntToJson : Option Int → Json
  | none   => Json.null
  | some n => Json.num n

def optIntFromJson : Json → Except String (Option Int)
  | .null => .ok none
  | j     => do let n : Int ← fromJson? j; .ok (some n)

def optNatToJson : Option Nat → Json
  | none   => Json.null
  | some n => Json.num n

def optNatFromJson : Json → Except String (Option Nat)
  | .null => .ok none
  | j     => do let n : Nat ← fromJson? j; .ok (some n)

partial def constraintToJson : Constraint → Json
  | .eq a b =>
      Json.mkObj [("op", "eq"), ("a", typeTermToJson a), ("b", typeTermToJson b)]
  | .kindIn a ks =>
      Json.mkObj [("op", "kindIn"), ("a", typeTermToJson a),
                  ("kinds", Json.arr (ks.map (fun k => Json.str (tyKindToStr k))).toArray)]
  | .elemKindIn a ks =>
      Json.mkObj [("op", "elemKindIn"), ("a", typeTermToJson a),
                  ("kinds", Json.arr (ks.map (fun k => Json.str (tyKindToStr k))).toArray)]
  | .elemEq a b =>
      Json.mkObj [("op", "elemEq"), ("a", typeTermToJson a), ("b", typeTermToJson b)]
  | .bitwidthCmp a cmp n =>
      Json.mkObj [("op", "bitwidthCmp"), ("a", typeTermToJson a),
                  ("cmp", cmpOpToStr cmp), ("n", n)]
  | .widthOrder a cmp b =>
      Json.mkObj [("op", "widthOrder"), ("a", typeTermToJson a),
                  ("cmp", cmpOpToStr cmp), ("b", typeTermToJson b)]
  | .signless a =>
      Json.mkObj [("op", "signless"), ("a", typeTermToJson a)]
  | .containerEq a b =>
      Json.mkObj [("op", "containerEq"), ("a", typeTermToJson a), ("b", typeTermToJson b)]
  | .rankEq a b =>
      Json.mkObj [("op", "rankEq"), ("a", typeTermToJson a), ("b", typeTermToJson b)]
  | .rankCmp a cmp n =>
      Json.mkObj [("op", "rankCmp"), ("a", typeTermToJson a),
                  ("cmp", cmpOpToStr cmp), ("n", n)]
  | .shapeEq a b =>
      Json.mkObj [("op", "shapeEq"), ("a", typeTermToJson a), ("b", typeTermToJson b)]
  | .shapeCompat a b =>
      Json.mkObj [("op", "shapeCompat"), ("a", typeTermToJson a), ("b", typeTermToJson b)]
  | .isStatic a =>
      Json.mkObj [("op", "isStatic"), ("a", typeTermToJson a)]
  | .permute a b p =>
      Json.mkObj [("op", "permute"), ("a", typeTermToJson a), ("b", typeTermToJson b),
                  ("perm", toJson p)]
  | .broadcastTail a b c =>
      Json.mkObj [("op", "broadcastTail"), ("a", typeTermToJson a),
                  ("b", typeTermToJson b), ("c", typeTermToJson c)]
  | .rankReduce a b =>
      Json.mkObj [("op", "rankReduce"), ("a", typeTermToJson a), ("b", typeTermToJson b)]
  | .reshapeGroup a b g =>
      Json.mkObj [("op", "reshapeGroup"), ("a", typeTermToJson a),
                  ("b", typeTermToJson b), ("groups", toJson g)]
  | .numelEq a b =>
      Json.mkObj [("op", "numelEq"), ("a", typeTermToJson a), ("b", typeTermToJson b)]
  | .sliceShape a b offs szs sts =>
      Json.mkObj [("op", "sliceShape"), ("a", typeTermToJson a), ("b", typeTermToJson b),
                  ("offsets", Json.arr (offs.map optIntToJson).toArray),
                  ("sizes", Json.arr (szs.map optIntToJson).toArray),
                  ("strides", Json.arr (sts.map optIntToJson).toArray)]
  | .indexingMap ms ps =>
      Json.mkObj [("op", "indexingMap"),
                  ("maps", Json.arr (ms.map (fun m => Json.arr (m.map optNatToJson).toArray)).toArray),
                  ("ports", Json.arr (ps.map typeTermToJson).toArray)]
  | .layoutCompat a b =>
      Json.mkObj [("op", "layoutCompat"), ("a", typeTermToJson a), ("b", typeTermToJson b)]
  | .andC c1 c2 =>
      Json.mkObj [("op", "and"), ("left", constraintToJson c1), ("right", constraintToJson c2)]
  | .orC c1 c2 =>
      Json.mkObj [("op", "or"), ("left", constraintToJson c1), ("right", constraintToJson c2)]

partial def constraintFromJson (j : Json) : Except String Constraint := do
  let op ← j.getObjValAs? String "op"
  match op with
  | "eq" =>
      .ok (.eq (← typeTermFromJson (← j.getObjVal? "a"))
               (← typeTermFromJson (← j.getObjVal? "b")))
  | "kindIn" =>
      let a ← typeTermFromJson (← j.getObjVal? "a")
      let ksArr ← j.getObjValAs? (Array String) "kinds"
      let ks ← ksArr.toList.mapM strToTyKind
      .ok (.kindIn a ks)
  | "elemKindIn" =>
      let a ← typeTermFromJson (← j.getObjVal? "a")
      let ksArr ← j.getObjValAs? (Array String) "kinds"
      let ks ← ksArr.toList.mapM strToTyKind
      .ok (.elemKindIn a ks)
  | "elemEq" =>
      .ok (.elemEq (← typeTermFromJson (← j.getObjVal? "a"))
                   (← typeTermFromJson (← j.getObjVal? "b")))
  | "bitwidthCmp" =>
      .ok (.bitwidthCmp (← typeTermFromJson (← j.getObjVal? "a"))
                        (← strToCmpOp (← j.getObjValAs? String "cmp"))
                        (← j.getObjValAs? Nat "n"))
  | "widthOrder" =>
      .ok (.widthOrder (← typeTermFromJson (← j.getObjVal? "a"))
                       (← strToCmpOp (← j.getObjValAs? String "cmp"))
                       (← typeTermFromJson (← j.getObjVal? "b")))
  | "signless" =>
      .ok (.signless (← typeTermFromJson (← j.getObjVal? "a")))
  | "containerEq" =>
      .ok (.containerEq (← typeTermFromJson (← j.getObjVal? "a"))
                        (← typeTermFromJson (← j.getObjVal? "b")))
  | "rankEq" =>
      .ok (.rankEq (← typeTermFromJson (← j.getObjVal? "a"))
                   (← typeTermFromJson (← j.getObjVal? "b")))
  | "rankCmp" =>
      .ok (.rankCmp (← typeTermFromJson (← j.getObjVal? "a"))
                    (← strToCmpOp (← j.getObjValAs? String "cmp"))
                    (← j.getObjValAs? Nat "n"))
  | "shapeEq" =>
      .ok (.shapeEq (← typeTermFromJson (← j.getObjVal? "a"))
                    (← typeTermFromJson (← j.getObjVal? "b")))
  | "shapeCompat" =>
      .ok (.shapeCompat (← typeTermFromJson (← j.getObjVal? "a"))
                        (← typeTermFromJson (← j.getObjVal? "b")))
  | "isStatic" =>
      .ok (.isStatic (← typeTermFromJson (← j.getObjVal? "a")))
  | "permute" =>
      .ok (.permute (← typeTermFromJson (← j.getObjVal? "a"))
                    (← typeTermFromJson (← j.getObjVal? "b"))
                    (← j.getObjValAs? (List Nat) "perm"))
  | "broadcastTail" =>
      .ok (.broadcastTail (← typeTermFromJson (← j.getObjVal? "a"))
                          (← typeTermFromJson (← j.getObjVal? "b"))
                          (← typeTermFromJson (← j.getObjVal? "c")))
  | "rankReduce" =>
      .ok (.rankReduce (← typeTermFromJson (← j.getObjVal? "a"))
                       (← typeTermFromJson (← j.getObjVal? "b")))
  | "reshapeGroup" =>
      .ok (.reshapeGroup (← typeTermFromJson (← j.getObjVal? "a"))
                         (← typeTermFromJson (← j.getObjVal? "b"))
                         (← j.getObjValAs? (List (List Nat)) "groups"))
  | "numelEq" =>
      .ok (.numelEq (← typeTermFromJson (← j.getObjVal? "a"))
                    (← typeTermFromJson (← j.getObjVal? "b")))
  | "sliceShape" =>
      let offs ← (← j.getObjValAs? (Array Json) "offsets").toList.mapM optIntFromJson
      let szs ← (← j.getObjValAs? (Array Json) "sizes").toList.mapM optIntFromJson
      let sts ← (← j.getObjValAs? (Array Json) "strides").toList.mapM optIntFromJson
      .ok (.sliceShape (← typeTermFromJson (← j.getObjVal? "a"))
                       (← typeTermFromJson (← j.getObjVal? "b"))
                       offs szs sts)
  | "indexingMap" =>
      let msArr ← j.getObjValAs? (Array (Array Json)) "maps"
      let ms ← msArr.toList.mapM (fun row => row.toList.mapM optNatFromJson)
      let psArr ← j.getObjValAs? (Array Json) "ports"
      let ps ← psArr.toList.mapM typeTermFromJson
      .ok (.indexingMap ms ps)
  | "layoutCompat" =>
      .ok (.layoutCompat (← typeTermFromJson (← j.getObjVal? "a"))
                         (← typeTermFromJson (← j.getObjVal? "b")))
  | "and" =>
      .ok (.andC (← constraintFromJson (← j.getObjVal? "left"))
                 (← constraintFromJson (← j.getObjVal? "right")))
  | "or" =>
      .ok (.orC (← constraintFromJson (← j.getObjVal? "left"))
                (← constraintFromJson (← j.getObjVal? "right")))
  | other => .error s!"unknown constraint op: {other}"

def extToJson (e : ExtConstraint) : Json :=
  Json.mkObj [("tag", e.tag), ("deps", toJson e.deps)]

def extFromJson (j : Json) : Except String ExtConstraint := do
  let tag ← j.getObjValAs? String "tag"
  let deps ← j.getObjValAs? (List String) "deps"
  .ok { tag := tag, deps := deps }

def formulaFromJson (j : Json) : Except String Formula := do
  let coreArr ← j.getObjValAs? (Array Json) "core"
  let core ← coreArr.toList.mapM constraintFromJson
  let extArr ← match j.getObjValAs? (Array Json) "ext" with
    | .ok arr => .ok arr
    | .error _ => .ok #[]
  let ext ← extArr.toList.mapM extFromJson
  .ok { core := core, ext := ext }

def effectKindToStr : EffectKind → String
  | .Read  => "read"
  | .Write => "write"
  | .Alloc => "alloc"
  | .Free  => "free"

def strToEffectKind : String → Except String EffectKind
  | "read"  => .ok .Read
  | "write" => .ok .Write
  | "alloc" => .ok .Alloc
  | "free"  => .ok .Free
  | s       => .error s!"unknown effect kind: {s}"

def effectToJson (e : Effect) : Json :=
  Json.mkObj [("kind", effectKindToStr e.kind),
              ("target", match e.target with | none => Json.null | some v => Json.str v)]

def effectFromJson (j : Json) : Except String Effect := do
  let k ← strToEffectKind (← j.getObjValAs? String "kind")
  let tgt ← match j.getObjVal? "target" with
    | .ok .null    => .ok none
    | .ok (.str v) => .ok (some v)
    | .error _     => .ok none
    | .ok other    => .error s!"invalid effect target: {other}"
  .ok { kind := k, target := tgt }

def attrDomToJson : AttrDomain → Json
  | .any => Json.mkObj [("kind", "any")]
  | .empty => Json.mkObj [("kind", "empty")]
  | .enumVals vs => Json.mkObj [("kind", "enum"), ("values", toJson vs)]
  | .intRange lo hi =>
      Json.mkObj [("kind", "int_range"), ("lo", optIntToJson lo), ("hi", optIntToJson hi)]
  | .boolDom none => Json.mkObj [("kind", "bool"), ("allowed", Json.null)]
  | .boolDom (some b) => Json.mkObj [("kind", "bool"), ("allowed", toJson b)]

def attrDomFromJson (j : Json) : Except String AttrDomain := do
  let k ← j.getObjValAs? String "kind"
  match k with
  | "any"   => .ok .any
  | "empty" => .ok .empty
  | "enum"  => .ok (.enumVals (← j.getObjValAs? (List String) "values"))
  | "int_range" =>
      let lo ← match j.getObjVal? "lo" with | .ok v => optIntFromJson v | .error _ => .ok none
      let hi ← match j.getObjVal? "hi" with | .ok v => optIntFromJson v | .error _ => .ok none
      .ok (.intRange lo hi)
  | "bool" =>
      let al ← match j.getObjVal? "allowed" with
        | .ok .null => .ok none
        | .ok (.bool b) => .ok (some b)
        | .error _ => .ok none
        | .ok other => .error s!"invalid bool domain allowed: {other}"
      .ok (.boolDom al)
  | other => .error s!"unknown attr domain kind: {other}"

def regionFlowFromJson (j : Json) : Except String RegionFlowEdge := do
  let src ← j.getObjValAs? String "src"
  let dst ← j.getObjValAs? String "dst"
  let compat ← match j.getObjValAs? Bool "compat" with
    | .ok b => .ok b | .error _ => .ok false
  .ok { src := src, dst := dst, compat := compat }

def visibilityFromStr : String → Except String Visibility
  | "public"  => .ok .pub
  | "nested"  => .ok .nested
  | "private" => .ok .priv
  | s         => .error s!"unknown visibility: {s}"

def symSigEntryFromJson (j : Json) : Except String SymSigEntry := do
  let name ← j.getObjValAs? String "name"
  let vis ← visibilityFromStr (← match j.getObjValAs? String "visibility" with
    | .ok s => .ok s | .error _ => .ok "public")
  let insArr ← match j.getObjValAs? (Array Json) "inTypes" with
    | .ok a => .ok a | .error _ => .ok #[]
  let outsArr ← match j.getObjValAs? (Array Json) "outTypes" with
    | .ok a => .ok a | .error _ => .ok #[]
  let ins ← insArr.toList.mapM mlirTyFromJson
  let outs ← outsArr.toList.mapM mlirTyFromJson
  .ok { name := name, vis := vis, inTypes := ins, outTypes := outs }

def symUseFromJson (j : Json) : Except String SymUse := do
  let name ← j.getObjValAs? String "symName"
  let cross ← match j.getObjValAs? Bool "crossTable" with
    | .ok b => .ok b | .error _ => .ok false
  let args ← match j.getObjValAs? (List String) "argPorts" with
    | .ok l => .ok l | .error _ => .ok []
  let ress ← match j.getObjValAs? (List String) "resPorts" with
    | .ok l => .ok l | .error _ => .ok []
  .ok { symName := name, crossTable := cross, argPorts := args, resPorts := ress }

def portArityFromStr : String → Except String PortArity
  | "one" => .ok .one
  | "opt" => .ok .opt
  | "var" => .ok .var
  | s     => .error s!"unknown port arity: {s}"

def portGroupFromJson (j : Json) : Except String PortGroupSpec := do
  .ok { name := (← j.getObjValAs? String "name"),
        arity := (← portArityFromStr (← j.getObjValAs? String "arity")) }

def natIntervalToJson (iv : NatInterval) : Json :=
  Json.mkObj [
    ("lo", toJson iv.lo),
    ("hi", optNatToJson iv.hi),
    ("excluded", toJson iv.excluded)
  ]

def portLatticeToJson (pl : PortLattice) : Json :=
  Json.mkObj [
    ("port", pl.port),
    ("allowedKinds", match pl.allowedKinds with
      | none    => Json.null
      | some ks => Json.arr (ks.map (fun k => Json.str (tyKindToStr k))).toArray),
    ("allowedElemKinds", match pl.allowedElemKinds with
      | none    => Json.null
      | some ks => Json.arr (ks.map (fun k => Json.str (tyKindToStr k))).toArray),
    ("bitwidth", if pl.hasBitwidthBound then natIntervalToJson pl.bitwidth else Json.null),
    ("rank", if pl.hasRankBound then natIntervalToJson pl.rank else Json.null),
    ("signless", toJson pl.signless),
    ("isStatic", toJson pl.isStatic),
    ("concreteType", match pl.concreteType with
      | none    => Json.null
      | some ty => mlirTyToJson ty),
    ("eqPorts", toJson pl.eqPorts),
    ("elemEqPorts", toJson pl.elemEqPorts),
    ("shapeEqPorts", toJson pl.shapeEqPorts),
    ("containerEqPorts", toJson pl.containerEqPorts),
    ("rankEqPorts", toJson pl.rankEqPorts)
  ]

def portDomainToJson (pd : PortDomain) : Json :=
  Json.mkObj [
    ("port", pd.port),
    ("allowedKinds", match pd.allowedKinds with
      | none    => Json.null
      | some ks => Json.arr (ks.map (fun k => Json.str (tyKindToStr k))).toArray),
    ("allowedElemKinds", match pd.allowedElemKinds with
      | none    => Json.null
      | some ks => Json.arr (ks.map (fun k => Json.str (tyKindToStr k))).toArray),
    ("signless", toJson pd.signless),
    ("isStatic", toJson pd.isStatic),
    ("concreteType", match pd.concreteType with
      | none    => Json.null
      | some ty => mlirTyToJson ty),
    ("eqPorts", toJson pd.eqPorts)
  ]

def nodeFromJson (j : Json) : Except String NodeInst := do
  let id ← j.getObjValAs? String "id"
  let csArr ← match j.getObjValAs? (Array Json) "constraints" with
    | .ok a => .ok a | .error _ => .ok #[]
  let cs ← csArr.toList.mapM constraintFromJson
  let extArr ← match j.getObjValAs? (Array Json) "ext" with
    | .ok a => .ok a | .error _ => .ok #[]
  let ext ← extArr.toList.mapM extFromJson
  let caps ← match j.getObjValAs? (List String) "captures" with
    | .ok l => .ok l | .error _ => .ok []
  let syms ← match j.getObjValAs? (List String) "freeSyms" with
    | .ok l => .ok l | .error _ => .ok []
  let effArr ← match j.getObjValAs? (Array Json) "effects" with
    | .ok a => .ok a | .error _ => .ok #[]
  let effs ← effArr.toList.mapM effectFromJson
  let ub ← match j.getObjValAs? Bool "mayUb" with
    | .ok b => .ok b | .error _ => .ok false
  let rfArr ← match j.getObjValAs? (Array Json) "regionFlows" with
    | .ok a => .ok a | .error _ => .ok #[]
  let rfs ← rfArr.toList.mapM regionFlowFromJson
  let laArr ← match j.getObjValAs? (Array Json) "liftedAttrs" with
    | .ok a => .ok a | .error _ => .ok #[]
  let las ← laArr.toList.mapM fun pair => do
    let name ← pair.getObjValAs? String "name"
    let dom ← attrDomFromJson (← pair.getObjVal? "domain")
    .ok (name, dom)
  let suArr ← match j.getObjValAs? (Array Json) "symUses" with
    | .ok a => .ok a | .error _ => .ok #[]
  let sus ← suArr.toList.mapM symUseFromJson
  .ok { id := id, constraints := cs, ext := ext, captures := caps,
        freeSyms := syms, effects := effs, mayUb := ub,
        regionFlows := rfs, liftedAttrs := las, symUses := sus }

def graphFromJson (j : Json) : Except String CompositeGraph := do
  let ins ← match j.getObjValAs? (List String) "inputs" with
    | .ok l => .ok l | .error _ => .ok []
  let outs ← match j.getObjValAs? (List String) "outputs" with
    | .ok l => .ok l | .error _ => .ok []
  let nodesArr ← match j.getObjValAs? (Array Json) "nodes" with
    | .ok a => .ok a | .error _ => .ok #[]
  let nodes ← nodesArr.toList.mapM nodeFromJson
  let edgesArr ← match j.getObjValAs? (Array (Array String)) "edges" with
    | .ok a => .ok a | .error _ => .ok #[]
  let edges ← edgesArr.toList.mapM fun pair =>
    if h : pair.size = 2 then .ok (pair[0], pair[1])
    else .error "edge must be a 2-element string array"
  let locals ← match j.getObjValAs? (List String) "localPorts" with
    | .ok l => .ok l | .error _ => .ok []
  let rfArr ← match j.getObjValAs? (Array Json) "regionFlows" with
    | .ok a => .ok a | .error _ => .ok #[]
  let rfs ← rfArr.toList.mapM regionFlowFromJson
  let stArr ← match j.getObjValAs? (Array Json) "symTable" with
    | .ok a => .ok a | .error _ => .ok #[]
  let st ← stArr.toList.mapM symSigEntryFromJson
  .ok { inputs := ins, outputs := outs, nodes := nodes,
        edges := edges, localPorts := locals,
        regionFlows := rfs, symTable := st }

def simplStatusToStr : SimplStatus → String
  | .unsat    => "unsat"
  | .taut     => "taut"
  | .residual => "residual"

def substsToJson (subs : List (Var × TypeTerm)) : Json :=
  Json.arr (subs.map fun (x, t) =>
    Json.mkObj [("var", x), ("term", typeTermToJson t)]).toArray

def simplResultToJson (r : SimplResult) : Json :=
  Json.mkObj [
    ("status", simplStatusToStr r.status),
    ("substs", substsToJson r.substs),
    ("residual", Json.arr (r.residual.map constraintToJson).toArray),
    ("ext", Json.arr (r.ext.map extToJson).toArray)
  ]

def derivedSchemaToJson (s : DerivedSchema) : Json :=
  Json.mkObj [
    ("inputs", toJson s.inputs),
    ("outputs", toJson s.outputs),
    ("status", simplStatusToStr s.status),
    ("substs", substsToJson s.substs),
    ("residual", Json.arr (s.residual.map constraintToJson).toArray),
    ("ext", Json.arr (s.ext.map extToJson).toArray),
    ("portDomains", Json.arr (s.portDomains.map portDomainToJson).toArray),
    ("portLattices", Json.arr (s.portLattices.map portLatticeToJson).toArray),
    ("widthLtPairs", Json.arr (s.widthLtPairs.map fun (a, b) => Json.arr #[Json.str a, Json.str b]).toArray),
    ("liftedAttrs", Json.arr (s.liftedAttrs.map fun (k, d) =>
      Json.mkObj [("name", k), ("domain", attrDomToJson d)]).toArray),
    ("symError", match s.symError with | none => Json.null | some e => Json.str e),
    ("captures", toJson s.captures),
    ("isolated", toJson s.isolated),
    ("freeSyms", toJson s.freeSyms),
    ("effects", Json.arr (s.effects.map effectToJson).toArray),
    ("allocEscapes", toJson s.allocEscapes),
    ("isPure", toJson s.isPure),
    ("mayUb", toJson s.mayUb),
    ("isSpeculatable", toJson s.isSpeculatable),
    ("sameOperandsResult", toJson s.sameOperandsResult),
    ("inferType", toJson s.inferType)
  ]

def editOpFromJson (j : Json) : Except String EditOp := do
  let kind ← j.getObjValAs? String "kind"
  match kind with
  | "setOp" =>
      .ok (.setOp (← j.getObjValAs? String "name")
                  (← graphFromJson (← j.getObjVal? "graph")))
  | "deleteOp" =>
      .ok (.deleteOp (← j.getObjValAs? String "name"))
  | "addNode" =>
      .ok (.addNode (← j.getObjValAs? String "opName")
                    (← nodeFromJson (← j.getObjVal? "node")))
  | "removeNode" =>
      .ok (.removeNode (← j.getObjValAs? String "opName")
                       (← j.getObjValAs? String "nodeId"))
  | "connectEdge" =>
      .ok (.connectEdge (← j.getObjValAs? String "opName")
                        (← j.getObjValAs? String "src")
                        (← j.getObjValAs? String "dst"))
  | "disconnectEdge" =>
      .ok (.disconnectEdge (← j.getObjValAs? String "opName")
                           (← j.getObjValAs? String "src")
                           (← j.getObjValAs? String "dst"))
  | other => .error s!"unknown edit kind: {other}"

def handleRequest (req : Json) : Except String Json := do
  let cmd ← req.getObjValAs? String "cmd"
  match cmd with
  | "simplify" =>
      let f ← formulaFromJson (← req.getObjVal? "formula")
      let res := KernelCore.simplifyFormula f
      .ok (Json.mkObj [("ok", true), ("result", simplResultToJson res)])
  | "derive" =>
      let g ← graphFromJson (← req.getObjVal? "graph")
      let schema := KernelCore.deriveComposite g
      .ok (Json.mkObj [("ok", true), ("schema", derivedSchemaToJson schema)])
  | "edit_incremental" =>
      let opsArr ← req.getObjValAs? (Array Json) "ops"
      let ops ← opsArr.toList.mapM fun entry => do
        let name ← entry.getObjValAs? String "name"
        let g ← graphFromJson (← entry.getObjVal? "graph")
        .ok (name, g)
      let edit ← editOpFromJson (← req.getObjVal? "edit")
      let ws : Workspace := { ops := ops }
      -- Compute baseline cache (full), apply total edit, then run proven
      -- incremental verification touching ONLY `[editTarget edit]`.
      let baseCache := KernelCore.verifyFull ws.ops
      let ws' := KernelCore.applyEdit ws edit
      let dirty := [KernelCore.editTarget edit]
      let incRes := KernelCore.verifyIncremental ws'.ops baseCache dirty
      let outArr := incRes.map fun (name, s) =>
        Json.mkObj [("name", name), ("schema", derivedSchemaToJson s)]
      .ok (Json.mkObj [
        ("ok", true),
        ("dirty", toJson dirty),
        ("schemas", Json.arr outArr.toArray)
      ])
  | "bind_ports" =>
      let groups ← (← req.getObjValAs? (Array Json) "groups").toList.mapM portGroupFromJson
      let segs ← req.getObjValAs? (List Nat) "segs"
      let actuals ← req.getObjValAs? (List String) "actuals"
      match CrossDim.bindPortGroups groups segs actuals with
      | some bound =>
          let arr := bound.map fun (name, vs) => Json.mkObj [("group", name), ("ports", toJson vs)]
          .ok (Json.mkObj [("ok", true), ("valid", true), ("bound", Json.arr arr.toArray)])
      | none =>
          .ok (Json.mkObj [("ok", true), ("valid", false), ("bound", Json.null)])
  | "check_dominance" =>
      let kindStr ← req.getObjValAs? String "kind"
      let kind : RegionKind ← match kindStr with
        | "SSACFG" => .ok .ssaCfg
        | "Graph"  => .ok .graph
        | s        => .error s!"unknown region kind: {s}"
      let numBlocks ← req.getObjValAs? Nat "numBlocks"
      let entry ← req.getObjValAs? Nat "entry"
      let succsList ← req.getObjValAs? (List (List Nat)) "succs"
      let domsList ← req.getObjValAs? (List (List Nat)) "doms"
      let usesArr ← req.getObjValAs? (Array Json) "uses"
      let uses ← usesArr.toList.mapM fun u => do
        .ok { val := (← u.getObjValAs? String "val"),
              defBlock := (← u.getObjValAs? Nat "defBlock"),
              useBlock := (← u.getObjValAs? Nat "useBlock") }
      let cfg : CFG := { entry := entry, succs := fun b => succsList.getD b [] }
      let D : Nat → List Nat := fun b => domsList.getD b []
      let valid := CrossDim.checkRegionDominance kind cfg numBlocks D uses
      .ok (Json.mkObj [("ok", true), ("valid", toJson valid)])
  | "project_schema" =>
      let f ← formulaFromJson (← req.getObjVal? "formula")
      let ports ← req.getObjValAs? (List String) "ports"
      let res := KernelCore.simplifyFormula f
      let platts := ports.map (KernelCore.projectPortLattice res.substs res.residual ports)
      let wlt := KernelCore.projectWidthLtPairs res.substs res.residual ports
      .ok (Json.mkObj [
        ("ok", true),
        ("status", simplStatusToStr res.status),
        ("portLattices", Json.arr (platts.map portLatticeToJson).toArray),
        ("widthLtPairs", Json.arr (wlt.map fun (a, b) => Json.arr #[Json.str a, Json.str b]).toArray),
        ("ext", Json.arr (res.ext.map extToJson).toArray)
      ])
  | "derive_nested" =>
      -- Derive inner composite op, instantiate it via `schemaAsNodeInst` as an
      -- isomorphic node in an outer graph, and derive the outer composite op.
      let sub ← graphFromJson (← req.getObjVal? "subGraph")
      let subSchema := KernelCore.deriveComposite sub
      let callId ← req.getObjValAs? String "callId"
      let bindsArr ← req.getObjValAs? (Array (Array String)) "bindings"
      let bindings ← bindsArr.toList.mapM fun pair =>
        if h : pair.size = 2 then .ok (pair[0], pair[1])
        else .error "binding must be [formal, actual]"
      let subNode := KernelCore.schemaAsNodeInst callId subSchema bindings
      let outerBase ← graphFromJson (← req.getObjVal? "outerGraph")
      let outerGraph : CompositeGraph := { outerBase with nodes := outerBase.nodes ++ [subNode] }
      let outerSchema := KernelCore.deriveComposite outerGraph
      .ok (Json.mkObj [
        ("ok", true),
        ("subSchema", derivedSchemaToJson subSchema),
        ("outerSchema", derivedSchemaToJson outerSchema)
      ])
  | other => .error s!"unknown command: {other}"

end KernelRPC

partial def serveLines (stdin : IO.FS.Stream) (stdout : IO.FS.Stream) : IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then
    return ()
  let trimmed := line.trimAscii.toString
  if trimmed.isEmpty then
    serveLines stdin stdout
  else
    match Json.parse trimmed with
    | .error err =>
        stdout.putStrLn (Json.mkObj [("ok", false), ("error", s!"json parse error: {err}")]).compress
    | .ok req =>
        match KernelRPC.handleRequest req with
        | .ok resp => stdout.putStrLn resp.compress
        | .error err =>
            stdout.putStrLn (Json.mkObj [("ok", false), ("error", err)]).compress
    stdout.flush
    serveLines stdin stdout

def main (args : List String) : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  if args.contains "--serve" then
    serveLines stdin stdout
  else
    let input ← stdin.readToEnd
    match Json.parse input with
    | .error err =>
        IO.println (Json.mkObj [("ok", false), ("error", s!"json parse error: {err}")]).compress
    | .ok req =>
        match KernelRPC.handleRequest req with
        | .ok resp => IO.println resp.compress
        | .error err =>
            IO.println (Json.mkObj [("ok", false), ("error", err)]).compress
