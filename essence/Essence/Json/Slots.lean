module

public import Essence.Json.Value
public import Essence.IR.Schema

/-! Ordered slots, placement, transfers and equations. -/

public section

namespace Essence.JsonCodec

open Lean (Json ToJson FromJson toJson fromJson?)
open Lean.Json (mkObj)
open Essence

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

end Essence.JsonCodec
