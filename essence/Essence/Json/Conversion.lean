module

public import Essence.Json.Rewrite
public import Essence.Morphism.Convert

/-! Type conversion rules, legality and graph morphism reports. -/

public section

namespace Essence.JsonCodec

open Lean (Json ToJson FromJson toJson fromJson?)
open Lean.Json (mkObj)
open Essence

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

end Essence.JsonCodec
