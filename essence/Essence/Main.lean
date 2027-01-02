module

import Lean.Data.Json
import Essence.Examples.Walkthrough
import Essence.Json
import Essence.Json.Partition
import Essence.Json.Assembly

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

private def runRequest (name : String) (decode : Json → Except String Json) : IO UInt32 := do
  match Json.parse (← readAllStdin) >>= decode with
  | .error e =>
    IO.eprintln s!"{name} request decode error: {e}"
    return 1
  | .ok rep =>
    IO.println rep.compress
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
        let env ← match j.getObjVal? "environment" with
          | .error _ | .ok Json.null => pure ({} : UseEnvironment)
          | .ok v => fromJson? v
        return checkPortConnectable src srcIdx dst dstIdx rounds env
      match res with
      | .error e =>
          IO.eprintln s!"connectable request decode error: {e}"
          return 1
      | .ok rep =>
          IO.println (toJson rep).compress
          return 0

def runCheckRewrite (rounds : Nat := 8) : IO UInt32 := do
  let raw ← readAllStdin
  match Json.parse raw with
  | .error e =>
      IO.eprintln s!"JSON parse error: {e}"
      return 1
  | .ok j =>
      let res : Except String GraphRewriteReport := do
        let name := (j.getObjValAs? String "name").toOption.getD "rewrite"
        let lhs ← j.getObjValAs? CompositeDef "lhs"
        let rhs ← j.getObjValAs? CompositeDef "rhs"
        return checkGraphRewrite { name := name, lhs := lhs, rhs := rhs, rounds := rounds }
      match res with
      | .error e =>
          IO.eprintln s!"check-rewrite request decode error: {e}"
          return 1
      | .ok rep =>
          IO.println (toJson rep).compress
          return 0

def runCheckMorphism (rounds : Nat := 8) : IO UInt32 := do
  let raw ← readAllStdin
  match Json.parse raw with
  | .error e =>
      IO.eprintln s!"JSON parse error: {e}"
      return 1
  | .ok j =>
      let res : Except String GraphMorphismReport := do
        let gm ← fromJson? (α := GraphMorphism) j
        return checkGraphMorphism { gm with rounds := if gm.rounds == 8 then rounds else gm.rounds }
      match res with
      | .error e =>
          IO.eprintln s!"check-morphism request decode error: {e}"
          return 1
      | .ok rep =>
          IO.println (toJson rep).compress
          return 0

def runApplyRewrite (rounds : Nat := 8) : IO UInt32 := do
  let raw ← readAllStdin
  match Json.parse raw with
  | .error e =>
      IO.eprintln s!"JSON parse error: {e}"
      return 1
  | .ok j =>
      let res : Except String Json := do
        let name := (j.getObjValAs? String "name").toOption.getD "rewrite"
        let host ← j.getObjValAs? CompositeDef "host"
        let lhs ← j.getObjValAs? CompositeDef "lhs"
        let rhs ← j.getObjValAs? CompositeDef "rhs"
        let blockIdx ← j.getObjValAs? Nat "blockIdx"
        let startIdx ← j.getObjValAs? Nat "startIdx"
        let endIdx ← j.getObjValAs? Nat "endIdx"
        let opVals ← j.getObjValAs? (List String) "operandVals"
        let resVals ← j.getObjValAs? (List String) "resultVals"
        let types ← match j.getObjVal? "valueTypes" with
          | .ok v => fromJson? (α := List (ValueId × Term)) v
          | .error _ => pure []
        let rep := applyGraphRewrite host { name := name, lhs := lhs, rhs := rhs, rounds := rounds }
          blockIdx startIdx endIdx opVals resVals types
        let known := rep.rewrittenHost.map fun out =>
          (Inline.solve out (out.instanceFormula types)).2
        return (toJson rep).setObjVal! "valueTypes" (toJson (known.getD []))
      match res with
      | .error e =>
          IO.eprintln s!"apply-rewrite request decode error: {e}"
          return 1
      | .ok rep =>
          IO.println rep.compress
          return 0

def runGreedyRewriteCLI : IO UInt32 := do
  let raw ← readAllStdin
  match Json.parse raw with
  | .error e =>
      IO.eprintln s!"JSON parse error: {e}"
      return 1
  | .ok j =>
      let res : Except String Json := do
        let host ← j.getObjValAs? CompositeDef "host"
        let items ← j.getObjValAs? (List Json) "rules"
        let schemas ← match j.getObjVal? "schemas" with
          | .ok v => fromJson? (α := List OpSchema) v
          | .error _ => pure []
        let types ← match j.getObjVal? "valueTypes" with
          | .ok v => fromJson? (α := List (ValueId × Term)) v
          | .error _ => pure []
        let enableDCE := (j.getObjValAs? Bool "enableDCE").toOption.getD true
        let maxSteps := (j.getObjValAs? Nat "maxSteps").toOption.getD 16
        let mut rules := #[]
        let mut audit := #[]
        for item in items do
          if (item.getObjVal? "sourcePattern").isOk then
            let p ← fromJson? (α := DRRPattern) item
            let result := DRR.compile schemas p
            audit := audit.push (drrReportJson p result types)
            if let .ok rw := result then rules := rules.push rw
          else rules := rules.push (← fromJson? item)
        let report := toJson (runGreedyRewrites host rules.toList enableDCE maxSteps types)
        return if audit.isEmpty then report else report.setObjVal! "drr" (.arr audit)
      match res with
      | .error e =>
          IO.eprintln s!"greedy-rewrite request decode error: {e}"
          return 1
      | .ok rep =>
          IO.println rep.compress
          return 0

def runDialectConvertCLI : IO UInt32 := do
  let raw ← readAllStdin
  match Json.parse raw with
  | .error e =>
      IO.eprintln s!"JSON parse error: {e}"
      return 1
  | .ok j =>
      let res : Except String DialectConversionReport := do
        let host ← j.getObjValAs? CompositeDef "host"
        let targetSpec ← j.getObjValAs? ConversionTargetSpec "target"
        let morphisms ← j.getObjValAs? (List GraphMorphism) "morphisms"
        let castSchema ← j.getObjValAs? OpSchema "castSchema"
        let maxSteps := (j.getObjValAs? Nat "maxSteps").toOption.getD 16
        let types ← match j.getObjVal? "valueTypes" with
          | .ok v => fromJson? (α := List (ValueId × Term)) v
          | .error _ => pure []
        return runDialectConversion host targetSpec morphisms castSchema maxSteps types
      match res with
      | .error e =>
          IO.eprintln s!"dialect-convert request decode error: {e}"
          return 1
      | .ok rep =>
          IO.println (toJson rep).compress
          return 0

def runAuditImport : IO UInt32 := do
  let raw ← readAllStdin
  match Json.parse raw with
  | .error e =>
      IO.eprintln s!"JSON parse error: {e}"
      return 1
  | .ok j =>
      match j with
      | .arr elems =>
          let mut out : Array Json := #[]
          for elem in elems do
            match (fromJson? elem : Except String TwoAxisStatus) with
            | .error e =>
                IO.eprintln s!"TwoAxisStatus decode error: {e}"
                return 1
            | .ok st =>
                out := out.push (toJson st)
          IO.println (Json.arr out).compress
          return 0
      | _ =>
          match (fromJson? j : Except String TwoAxisStatus) with
          | .error e =>
              IO.eprintln s!"TwoAxisStatus decode error: {e}"
              return 1
          | .ok st =>
              IO.println (toJson st).compress
              return 0

public def main (args : List String) : IO UInt32 := do
  match args with
  | ["observe"] =>
      match (Json.parse (← readAllStdin)).bind Observation.Query.run with
      | .ok j => IO.println j.compress; return 0
      | .error msg => IO.eprintln s!"Observation query: {msg}"; return 1
  | [] | ["selftest"] => runSelftest
  | ["derive"] => runRequest "derive" (Observation.Query.derive 8)
  | ["derive", "--rounds", nStr] =>
      match nStr.toNat? with
      | some n => runRequest "derive" (Observation.Query.derive n)
      | none =>
          IO.eprintln s!"Invalid --rounds argument: {nStr}"
          return 2
  | ["inline"] => runRequest "inline" inlineJson
  | ["instantiate"] => runRequest "instantiate" instantiateJson
  | ["formation"] => runRequest "formation" formationJson
  | ["check-wf"] => runCheckWF
  | ["partitions"] => runRequest "partitions" partitions
  | ["inspect-schemas"] => runInspectSchemas
  | ["refine"] => runRefine
  | ["connectable"] => runConnectable 8
  | ["wiring"] => runRequest "wiring" wiringJson
  | ["assemble"] => runRequest "assemble" assembleJson
  | ["program"] => runRequest "program" programJson
  | ["specialize"] => runRequest "specialize" specializeJson
  | ["check-rewrite"] => runCheckRewrite 8
  | ["check-morphism"] => runCheckMorphism 8
  | ["apply-rewrite"] => runApplyRewrite 8
  | ["greedy-rewrite"] => runGreedyRewriteCLI
  | ["dialect-convert"] => runDialectConvertCLI
  | ["audit-import"] => runAuditImport
  | _ =>
      IO.eprintln "Usage: essence_cli [selftest | derive [--rounds N] | observe | inline | instantiate | formation | check-wf | partitions | inspect-schemas | refine | connectable | wiring | assemble | program | specialize | check-rewrite | check-morphism | apply-rewrite | greedy-rewrite | dialect-convert | audit-import]"
      return 2
