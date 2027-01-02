module

public import Essence.Json.Report
public import Essence.Morphism.DRR
public import Essence.Morphism.Inline
public import Essence.Morphism.Rewrite

/-! Rewrite plans and results, inlining and declarative patterns. -/

public section

namespace Essence.JsonCodec

open Lean (Json ToJson FromJson toJson fromJson?)
open Lean.Json (mkObj)
open Essence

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
