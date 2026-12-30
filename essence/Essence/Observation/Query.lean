import Essence.Observation.Rewire
import Essence.Json

/-! JSON for observation queries. All derivation and binding live in Lean. -/

namespace Essence.Observation.Query

open Lean (Json toJson fromJson?)

private def expr {X : Type} (var : X → Json) : signature.Term X → Json
  | .var i => var i
  | .func f ts =>
    let k : Symbol := f
    Json.mkObj [("op", toJson (k.dialect, k.name)), ("result", toJson k.position),
      ("inputs", toJson k.inputs), ("outputs", toJson k.outputs),
      ("args", toJson (List.ofFn fun i => expr var (ts i)))]

private def premise {n} (p : Premise signature (Fin n)) : Except String Json := do
  match p.claim with
  | .rel pred args =>
    let input : Fin n ⊕ Fin 0 → Json := Sum.elim (fun i => toJson i.val) Fin.elim0
    let label : String := pred
    return Json.mkObj [("source", toJson p.source), ("predicate", toJson label),
      ("args", toJson (List.ofFn fun i => expr input (args i)))]
  | _ => throw "Expected a declared observation predicate"

private def evidence {n} : Evidence (Premise signature (Fin n)) → Except String Json
  | .proved => pure (toJson "proved")
  | .missing => pure (toJson "unknown")
  | .need p => premise p
  | .both a b => do return Json.mkObj [("all", toJson [← evidence a, ← evidence b])]
  | .either a b => do return Json.mkObj [("any", toJson [← evidence a, ← evidence b])]

private def action (j : Json) : Except String Action := do
  return {
    inputs := ← j.getObjValAs? _ "inputs"
    outputs := ← j.getObjValAs? _ "outputs"
    arguments := ← j.getObjValAs? _ "arguments"
    results := ← j.getObjValAs? _ "results"
    conditions := ← (j.getObjVal? "conditions").toOption.mapM fromJson? |>.map (·.getD [])
  }

private abbrev Env := Library signature

private def graph (lib : Env) (j : Json) : Except String CompositeDef := do
  let body ← j.getObjVal? "body"
  let blocks ← body.getObjValAs? (List Json) "blocks"
  let bound ← blocks.mapM fun block => do
    let nodes ← block.getObjValAs? (List Json) "nodes"
    let uses ← nodes.mapM fun node => do
      let .ok key := node.getObjVal? "use" | return node
      if (node.getObjVal? "schema").isOk then throw "Specify either use or schema"
      let (d, n) ← (fromJson? key : Except String (String × String))
      let some schema := lib.lookup d n | throw s!"Unknown declaration {d}.{n}"
      return node.setObjVal! "schema" (toJson schema)
    return block.setObjVal! "nodes" (toJson uses)
  fromJson? (j.setObjVal! "body" (body.setObjVal! "blocks" (toJson bound)))

/-- Rows follow the transformed outputs, columns the original outputs. -/
def run (j : Json) : Except String Json := do
  let mut lib : Env := .empty
  let mut laws : Laws signature := .empty
  for decl in ← j.getObjValAs? (List Json) "declarations" do
    let s ← decl.getObjValAs? OpSchema "schema"
    lib ← (lib.declare s (Symbol.ofSchema s)).mapError reprStr
    for raw in ← decl.getObjValAs? (List Json) "actions" do
      let a ← action raw
      let some next := a.register s laws | throw s!"Invalid action for {s.fullName}"
      laws := next
  let mut checks := #[]
  for raw in ← j.getObjValAs? (List Json) "definitions" do
    let c ← graph lib raw
    let (next, entry) ← (lib.define c).mapError reprStr
    checks := checks.push (entry.schema.fullName, diagnoseCompositeWF c)
    lib := next
  let source ← graph lib (← j.getObjVal? "graph")
  let (env, a) ← (lib.define source).mapError reprStr
  checks := checks.push (a.schema.fullName, diagnoseCompositeWF source)
  let mut b := a
  if let .ok raw := j.getObjVal? "replacement" then
    let candidate ← graph env raw
    let (_, entry) ← (env.define candidate).mapError reprStr
    b := entry
    checks := checks.push (b.schema.fullName, diagnoseCompositeWF candidate)
  let some σ := selection b.inputs.sum a.inputs.sum (← j.getObjValAs? _ "arguments")
    | throw "Invalid input wiring"
  let outputs ← match j.getObjVal? "results" with
    | .ok indices => fromJson? indices
    | .error _ =>
      unless a.outputs.sum == b.outputs.sum do throw "Supply a result map for different arities"
      pure (List.range a.outputs.sum)
  let some ρ := selection b.outputs.sum a.outputs.sum outputs | throw "Invalid result wiring"
  let w : Rewire a b := ⟨σ, ρ⟩
  let depth ← j.getObjValAs? Nat "depth"
  let answers ← (List.finRange b.outputs.sum).mapM fun i =>
    (List.finRange a.outputs.sum).mapM fun k =>
      evidence (laws.explain depth ((b.observations.output i).relabel σ) (a.observations.output k))
  let types := w.check
  let proofs := w.explain laws depth
  let report := Json.mkObj [("types", toJson types), ("equations", ← evidence proofs),
    ("verdict", toJson (Rewire.verdict types proofs))]
  return Json.mkObj [("schema", toJson a.schema), ("correspondence", toJson answers),
    ("transport", report),
    ("wellFormedness", toJson checks)]

end Essence.Observation.Query
