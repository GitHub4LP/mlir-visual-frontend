module

public import Essence.Json.Schema

/-! Use environments, nested IR, boundaries and formation checks. -/

public section

namespace Essence.JsonCodec

open Lean (Json ToJson FromJson toJson fromJson?)
open Lean.Json (mkObj)
open Essence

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

def hasMappingHook (s : OpSchema) :=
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

end Essence.JsonCodec
