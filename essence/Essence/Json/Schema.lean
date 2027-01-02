module

public import Essence.Json.Slots
public import Essence.Json.Effects
public import Essence.Json.Constraint
public import Essence.Unify.Declaration

/-! Read a schema with one binding of its slots and private variables. -/

public section

namespace Essence.JsonCodec

open Lean (Json ToJson FromJson toJson fromJson?)
open Lean.Json (mkObj)
open Essence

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
    let f ← getOpt j "formula" (mkObj [])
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

end Essence.JsonCodec
