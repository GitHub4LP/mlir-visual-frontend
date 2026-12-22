import Lean.Data.Json
import Essence
import Essence.Examples
import Essence.Json

open Essence
open Essence.Examples
open Essence.JsonCodec
open Lean (Json toJson fromJson?)

private def readAllStdin : IO String := do
  let stdin ← IO.getStdin
  let mut acc := ByteArray.empty
  repeat do
    let chunk ← stdin.read 65536
    if chunk.isEmpty then break
    acc := acc ++ chunk
  return String.fromUTF8! acc

def runSelftest : IO UInt32 := do
  let checks := runAllWalkthroughs
  let mut failed : Nat := 0
  IO.println "=== MLIR Essence Metamodel Walkthrough Suite ==="
  for chk in checks do
    let tag := if chk.passed then "[PASS]" else "[FAIL]"
    IO.println s!"{tag} {chk.name}: {chk.detail}"
    if !chk.passed then
      failed := failed + 1
  if failed == 0 then
    IO.println s!"ALL {checks.length}/{checks.length} WALKTHROUGHS PASSED."
    return 0
  else
    IO.eprintln s!"{failed}/{checks.length} WALKTHROUGHS FAILED."
    return 1

def runDerive (rounds : Nat := 8) : IO UInt32 := do
  let raw ← readAllStdin
  match Json.parse raw with
  | .error e =>
      IO.eprintln s!"JSON parse error: {e}"
      return 1
  | .ok j =>
      match (fromJson? j : Except String CompositeDef) with
      | .error e =>
          IO.eprintln s!"CompositeDef decode error: {e}"
          return 1
      | .ok comp =>
          let derived := deriveComposite comp rounds
          IO.println (toJson derived).compress
          return 0

def runCheckWF : IO UInt32 := do
  let raw ← readAllStdin
  match Json.parse raw with
  | .error e =>
      IO.eprintln s!"JSON parse error: {e}"
      return 1
  | .ok j =>
      match (fromJson? j : Except String CompositeDef) with
      | .error e =>
          IO.eprintln s!"CompositeDef decode error: {e}"
          return 1
      | .ok comp =>
          let rep := diagnoseCompositeWF comp
          IO.println (toJson rep).compress
          return 0

def runInspectSchemas : IO UInt32 := do
  let raw ← readAllStdin
  match Json.parse raw with
  | .error e =>
      IO.eprintln s!"JSON parse error: {e}"
      return 1
  | .ok j =>
      match (fromJson? j : Except String (List OpSchema)) with
      | .error e =>
          IO.eprintln s!"OpSchema[] decode error: {e}"
          return 1
      | .ok schemas =>
          let total := schemas.length
          let pureCount := (schemas.filter fun s => s.mechanisms.isPure).length
          let noMemCount := (schemas.filter fun s => s.mechanisms.effect.effects.isEmpty).length
          let memEffCount := (schemas.filter fun s =>
            match s.mechanisms.effect.effects with
            | .known (_ :: _) => true
            | _ => false).length
          let recEffCount := (schemas.filter fun s => s.mechanisms.effect.recursiveMemoryEffects).length
          let isoCount := (schemas.filter fun s => s.mechanisms.placement.isolatedFromAbove).length
          let termCount := (schemas.filter fun s => s.mechanisms.placement.isTerminator).length
          let symTableCount := (schemas.filter fun s => s.mechanisms.symbol.isSymbolTable).length
          let symDefCount := (schemas.filter fun s => s.mechanisms.symbol.symbolDef?.isSome).length
          let symUserCount := (schemas.filter fun s => !s.mechanisms.symbol.symbolUses.isEmpty).length
          let sameTyCount := (schemas.filter fun s => s.mechanisms.algebraic.sameOperandsAndResultType).length
          let attrSegCount := (schemas.filter fun s =>
            s.mechanisms.segment.attrSizedOperandSegments || s.mechanisms.segment.attrSizedResultSegments).length
          let opaqueCount := (schemas.filter fun s => !s.formula.opaques.isEmpty).length
          let aliasCount := (schemas.filter fun s => !s.mechanisms.effect.aliasing.isEmpty).length
          let summary := Json.mkObj
            [ ("totalSchemas", toJson total)
            , ("pure", toJson pureCount)
            , ("noMemoryEffect", toJson noMemCount)
            , ("explicitMemoryEffects", toJson memEffCount)
            , ("recursiveMemoryEffects", toJson recEffCount)
            , ("isolatedFromAbove", toJson isoCount)
            , ("terminators", toJson termCount)
            , ("symbolTables", toJson symTableCount)
            , ("symbolDefs", toJson symDefCount)
            , ("symbolUsers", toJson symUserCount)
            , ("sameOperandsAndResultType", toJson sameTyCount)
            , ("attrSizedSegments", toJson attrSegCount)
            , ("aliasingOps", toJson aliasCount)
            , ("withOpaqueVerifier", toJson opaqueCount) ]
          IO.println summary.compress
          return 0

def runRefine : IO UInt32 := do
  let raw ← readAllStdin
  match Json.parse raw with
  | .error e =>
      IO.eprintln s!"JSON parse error: {e}"
      return 1
  | .ok j =>
      match (j.getObjValAs? OpSchema "user"), (j.getObjValAs? OpSchema "derived") with
      | .ok u, .ok d =>
          let rep := checkSchemaRefinement u d
          IO.println (toJson rep).compress
          return 0
      | .error e, _ =>
          IO.eprintln s!"user OpSchema decode error: {e}"
          return 1
      | _, .error e =>
          IO.eprintln s!"derived OpSchema decode error: {e}"
          return 1

def runConnectable (rounds : Nat := 8) : IO UInt32 := do
  let raw ← readAllStdin
  match Json.parse raw with
  | .error e =>
      IO.eprintln s!"JSON parse error: {e}"
      return 1
  | .ok j =>
      let res : Except String ConnectabilityReport := do
        let src ← j.getObjValAs? OpSchema "srcSchema"
        let srcIdx ← j.getObjValAs? Nat "srcIdx"
        let dst ← j.getObjValAs? OpSchema "dstSchema"
        let dstIdx ← j.getObjValAs? Nat "dstIdx"
        return checkPortConnectable src srcIdx dst dstIdx rounds
      match res with
      | .error e =>
          IO.eprintln s!"connectable request decode error: {e}"
          return 1
      | .ok rep =>
          IO.println (toJson rep).compress
          return 0

def main (args : List String) : IO UInt32 := do
  match args with
  | [] | ["selftest"] => runSelftest
  | ["derive"] => runDerive 8
  | ["derive", "--rounds", nStr] =>
      match nStr.toNat? with
      | some n => runDerive n
      | none =>
          IO.eprintln s!"Invalid --rounds argument: {nStr}"
          return 2
  | ["check-wf"] => runCheckWF
  | ["inspect-schemas"] => runInspectSchemas
  | ["refine"] => runRefine
  | ["connectable"] => runConnectable 8
  | _ =>
      IO.eprintln "Usage: essence_cli [selftest | derive [--rounds N] | check-wf | inspect-schemas | refine | connectable]"
      return 2
