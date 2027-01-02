module

public import Essence.Json.Assignment
public import Essence.Composition.Containment
public import Essence.Composition.Reference
public import Essence.Composition.Program
public import Essence.Observation.Query

/-! Pass the generated definition to the ordinary publication path. -/

public section

namespace Essence.JsonCodec
open Lean (Json toJson FromJson ToJson)

deriving instance FromJson for Wiring.Reference

instance : FromJson Wiring.Provider where
  fromJson? j := do
    if let .ok i := j.getNat? then return .input i
    if let .ok i := j.getObjValAs? Nat "argument" then return .argument i
    return .result (← Lean.fromJson? j)
instance : FromJson Wiring.Request where
  fromJson? j := do
    return { node := ← j.getObjValAs? IRNode "node", sizes := ← j.getObjValAs? (Option Wiring.Shape) "sizes"
             callee := ← j.getObjValAs? (Option Wiring.Reference) "callee" }
deriving instance FromJson for Wiring.Jump, Wiring.Body, Wiring.TransferSpec, Wiring.Owner
deriving instance ToJson for Wiring.Endpoint
deriving instance FromJson for Enclose.Convention, Enclose.Destination

def specializeJson (j : Json) : Except String Json := do
  let host ← j.getObjValAs? CompositeDef "host"
  let types ← j.getObjValAs? Inline.Types "valueTypes"
  match Enclose.present host types with
  | .error (v, msg) => return Json.mkObj [("verdict", toJson v), ("error", toJson msg)]
  | .ok h => return Json.mkObj [("host", toJson h)]

def programJson (j : Json) : Except String Json := do
  let sources ← j.getObjValAs? Inline.Registry "sources"
  let defs ← j.getObjValAs? Inline.Registry "definitions"
  let branch ← j.getObjValAs? (Option OpSchema) "branch"
  let env ← j.getObjValAs? UseEnvironment "environment"
  let p ← j.getObjValAs? (Option Enclose.Convention) "convention"
  let dest ← j.getObjValAs? Enclose.Destination "destination"
  match Enclose.run sources defs branch p dest env with
  | .error (v, msg) => return Json.mkObj [("verdict", toJson v), ("error", toJson msg)]
  | .ok r =>
    return Json.mkObj [("host", toJson r.host), ("valueTypes", toJson r.types),
      ("verdict", toJson r.verdict), ("pathVerdict", toJson r.path),
      ("wfReport", toJson r.wf), ("constraintVerdict", toJson r.constraints),
      ("pending", toJson r.pending), ("scopedUses", toJson r.host.symbolRequirements)]

def assembleJson (j : Json) : Except String Json := do
  let name ← j.getObjValAs? String "name"
  let dialect ← j.getObjValAs? String "dialect"
  let requests ← j.getObjValAs? (List Wiring.Request) "parts"
  let owners ← j.getObjValAs? (List Wiring.Owner) "owners"
  let blocks ← j.getObjValAs? (List Wiring.Body) "blocks"
  let budget ← j.getObjValAs? Nat "budget"
  let links ← j.getObjValAs? (List Wiring.Link) "links"
  let inputs ← j.getObjValAs? (Option (List (List Wiring.Endpoint))) "inputs"
  let outputs ← j.getObjValAs? (List Wiring.Provider) "outputs"
  let env ← j.getObjValAs? UseEnvironment "environment"
  match (requests.mapM Wiring.Request.prepare).bind
      (fun parts => Wiring.assembleNested dialect name parts links inputs outputs env owners blocks budget) with
  | .error (v, msg) => return Json.mkObj [("graph", .null), ("verdict", toJson v), ("issue", toJson msg)]
  | .ok a =>
    let report ← Observation.Query.deriveGraph 8 a.graph (j.getObjVal? "observations").toOption
    let publicInputs := a.incidence.inputs.take a.graph.boundary.entryValues.length
    let layout := Json.mkObj [("inputs", toJson publicInputs), ("chosenWidths", toJson a.chosen)]
    return Json.mkObj [("graph", toJson a.graph), ("verdict", ← report.getObjVal? "constructibility"),
      ("derived", report.setObjVal! "assembly" layout)]

end Essence.JsonCodec
