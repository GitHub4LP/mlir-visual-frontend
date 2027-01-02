module

public import Essence.Json.Report

/-! Named partial bindings and positional replay of boundary observations.
    Requests in an example confer no approval. Recompute them at the new site. -/

public section

namespace Essence.JsonCodec
open Lean (Json toJson FromJson ToJson)

deriving instance FromJson for Assignment

def instantiateJson (j : Json) : Except String Json := do
  let s ← j.getObjValAs? OpSchema "schema"
  let site ← j.getObjValAs? UseEnvironment "environment"
  let pins ← j.getObjValAs? Assignment "bindings"
  let b := s.contract
  unless pins.publicFor b do throw "Only public term and range variables can be fixed"
  let inputs ← match j.getObjVal? "example" with
    | .error _ | .ok .null => pure pins
    | .ok sample => do
      let terms ← sample.getObjValAs? (List Term) "terms"
      let ranges ← sample.getObjValAs? (List (List Term)) "ranges"
      unless terms.length == b.terms.length && ranges.length == b.ranges.length do
        throw "The example does not match the number of public terms and ranges"
      let fixed := b.atValues (terms, [], ranges)
      pure (Assignment.mk (pins.terms ++ fixed.terms) (pins.ranges ++ fixed.ranges))
  let result := s.instantiate inputs site
  return Json.mkObj [
    ("constraintVerdict", toJson result.constraints), ("verdict", toJson result.verdict),
    ("witness", toJson (result.witness?.map boundaryWitnessJson)),
    ("environmentChecks", checksJson (s.requirements.map fun q => (q, q.resolve site))),
    ("symbolUses", toJson s.mechanisms.symbol.symbolUses),
    ("invocation", toJson s.mechanisms.symbol.invocation?)]

deriving instance FromJson for Wiring.Endpoint, Wiring.Occurrence

def wiringJson (j : Json) : Except String Json := do
  let ns ← j.getObjValAs? (List Wiring.Occurrence) "nodes"
  let ls ← j.getObjValAs? (List Wiring.Link) "links"
  let site ← j.getObjValAs? UseEnvironment "environment"
  return connectionJson (checkWiring ns ls 8 site) false

end Essence.JsonCodec
