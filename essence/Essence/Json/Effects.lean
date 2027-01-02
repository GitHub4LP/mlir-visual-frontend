module

public import Essence.Json.Value
public import Essence.IR.Positions

/-! Effect providers, storage targets and alias bounds. -/

public section

namespace Essence.JsonCodec

open Lean (Json ToJson FromJson toJson fromJson?)
open Lean.Json (mkObj)
open Essence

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
def coarse (e : EffectInstance) : EffectInstance :=
  match e.target with
  | .supported x =>
    let first := x.owners.head?.map (slotOf x.widths)
    let t := if e.kind == .alloc then .global else
      (first.map EffectTarget.resultSlot).getD .global
    { e with target := t }
  | _ => e

def exposure? (e : EffectInstance) : Option Exposure :=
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

end Essence.JsonCodec
