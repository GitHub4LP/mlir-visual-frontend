import Essence.Json.Assignment
import Essence.Composition.Assembly
import Essence.Composition.Program
import Essence.Observation.Query

/-! Pass the generated definition to the ordinary publication path. -/

namespace Essence.JsonCodec
open Lean (Json toJson FromJson ToJson)

deriving instance FromJson for Wiring.Part
deriving instance ToJson for Wiring.Endpoint
deriving instance FromJson for Enclose.Convention

def specializeJson (j : Json) : Except String Json := do
  let host ← j.getObjValAs? CompositeDef "host"
  let types ← j.getObjValAs? Inline.Types "valueTypes"
  match Enclose.specialize host types with
  | .error (v, msg) => return Json.mkObj [("verdict", toJson v), ("error", toJson msg)]
  | .ok h => return Json.mkObj [("host", toJson h)]

def programJson (j : Json) : Except String Json := do
  let host ← j.getObjValAs? CompositeDef "host"
  let defs ← j.getObjValAs? Inline.Registry "definitions"
  let branch ← j.getObjValAs? (Option OpSchema) "branch"
  let types ← j.getObjValAs? Inline.Types "valueTypes"
  let p ← j.getObjValAs? Enclose.Convention "convention"
  let table ← j.getObjValAs? OpSchema "table"
  match Enclose.run host defs branch types p table with
  | .error (v, msg) => return Json.mkObj [("verdict", toJson v), ("error", toJson msg)]
  | .ok r =>
    let verdict := r.path.and (r.wf.verdict.and r.constraints)
    return Json.mkObj [("host", toJson r.host), ("valueTypes", toJson r.types),
      ("verdict", toJson verdict), ("pathVerdict", toJson r.path),
      ("wfReport", toJson r.wf), ("constraintVerdict", toJson r.constraints),
      ("pending", toJson r.pending), ("scopedUses", toJson r.host.symbolRequirements)]

def assembleJson (j : Json) : Except String Json := do
  let name ← j.getObjValAs? String "name"
  let dialect ← j.getObjValAs? String "dialect"
  let parts ← j.getObjValAs? (List Wiring.Part) "parts"
  let links ← j.getObjValAs? (List Wiring.Link) "links"
  let inputs ← j.getObjValAs? (Option (List (List Wiring.Endpoint))) "inputs"
  let outputs ← j.getObjValAs? (List Wiring.Endpoint) "outputs"
  let env ← j.getObjValAs? UseEnvironment "environment"
  match Wiring.assembleGraph dialect name parts links inputs outputs env with
  | .error (v, msg) => return Json.mkObj [("graph", .null), ("verdict", toJson v), ("issue", toJson msg)]
  | .ok a =>
    let report ← Observation.Query.deriveGraph 8 a.graph (j.getObjVal? "observations").toOption
    let layout := Json.mkObj [("inputs", toJson a.incidence.inputs), ("chosenWidths", toJson a.chosen)]
    return Json.mkObj [("graph", toJson a.graph), ("verdict", ← report.getObjVal? "constructibility"),
      ("derived", report.setObjVal! "assembly" layout)]

end Essence.JsonCodec
