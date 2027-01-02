module

public import Essence.Observation.Publication
public import Essence.Observation.Declaration
public import Essence.Observation.Permutation

/-! JSON for observation queries. All derivation and binding live in Lean. -/

public section

namespace Essence.Observation.Query

open Lean (Json toJson fromJson?)

private def premise {n} (p : Premise signature (Input n)) : Except String Json := do
  match p.claim with
  | .rel pred args =>
    let input : Input n ⊕ Fin 0 → Json := Sum.elim Publication.input Fin.elim0
    let label : String := pred
    return Json.mkObj [("source", toJson p.source), ("predicate", toJson label),
      ("args", toJson (List.ofFn fun i => Publication.expr input (args i)))]
  | _ => throw "Expected a declared observation predicate"

private def evidence {n} : Evidence (Premise signature (Input n)) → Except String Json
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

private def setup (j : Json) : Except String (Env × Laws signature) := do
  let mut lib : Env := .empty
  let mut laws : Laws signature := .empty
  for decl in ← j.getObjValAs? (List Json) "declarations" do
    let s ← decl.getObjValAs? OpSchema "schema"
    lib ← (lib.declare s (Symbol.ofSchema s)).mapError reprStr
    let algebra := s.mechanisms.algebraic
    if algebra.commutative then laws := laws.permute (dataPositions s)
    let extra ← (decl.getObjVal? "equations").toOption.mapM (fromJson? (α := List EquationSpec))
    for equation in algebra.equations ++ extra.getD [] do
      let some rule := compile s equation | throw s!"Invalid equation for {s.fullName}"
      laws := rule.register laws
    let actions ← (decl.getObjVal? "actions").toOption.mapM (fromJson? (α := List Json))
    for raw in actions.getD [] do
      let a ← action raw
      let some next := a.register s laws | throw s!"Invalid action for {s.fullName}"
      laws := next
  let primitives := lib
  if let .ok contracts := j.getObjVal? "contracts" then
    for raw in ← (fromJson? contracts : Except String (List Json)) do
      lib ← Publication.load raw primitives lib
  return (lib, laws)

private def issue : Issue → Json
  | .incompatible n s => Json.mkObj [("kind", toJson "incompatible"), ("node", toJson n), ("name", toJson s)]
  | .unsupported s => Json.mkObj [("kind", toJson "unsupported"), ("name", toJson s)]
  | .duplicate s => Json.mkObj [("kind", toJson "duplicate"), ("name", toJson s)]

/-- Optional observations decorate the ordinary derivation. Failure to
    supply a model never turns into a symbolic primitive by default. -/
def deriveGraph (rounds : Nat) (c : CompositeDef) (data? : Option Json) : Except String Json := do
  let some data := data? | return toJson (deriveComposite c rounds)
  let (lib, _) ← setup data
  let (d, result) := Summary.elaborate lib.observe c rounds
  let report := toJson d
  if !d.wellFormed || d.unsat then return report
  let some s := result | return report.setObjVal! "observationIssue" (issue (lib.diagnose c))
  let p : Publication := ⟨s, lib.dependencies c⟩
  return report.setObjVal! "contract" (← p.publish)

def derive (rounds : Nat) (j : Json) : Except String Json := do
  deriveGraph rounds (← fromJson? j) (j.getObjVal? "observations").toOption

private def select (lib : Env) (j : Json) :
    Except String (Env × Publication × Array (String × WFReport)) := do
  if let .ok key := j.getObjVal? "use" then
    if (j.getObjVal? "body").isOk then throw "Specify either use or body"
    let (d, n) ← (fromJson? key : Except String (String × String))
    let some (s, deps) := lib.published d n | throw s!"Unknown published definition {d}.{n}"
    return (lib, ⟨s, deps⟩, #[])
  let c ← graph lib j
  let (next, s) ← (lib.define c).mapError reprStr
  return (next, ⟨s, lib.dependencies c⟩, #[(s.schema.fullName, diagnoseCompositeWF c)])

/-- Rows follow the transformed outputs, columns the original outputs. -/
def run (j : Json) : Except String Json := do
  let (initial, laws) ← setup j
  let mut lib := initial
  let mut checks := #[]
  for raw in ← j.getObjValAs? (List Json) "definitions" do
    let c ← graph lib raw
    let (next, entry) ← (lib.define c).mapError reprStr
    checks := checks.push (entry.schema.fullName, diagnoseCompositeWF c)
    lib := next
  let (env, contract, srcChecks) ← select lib (← j.getObjVal? "graph")
  checks := checks ++ srcChecks
  let a := contract.entry
  let mut b := a
  if let .ok raw := j.getObjVal? "replacement" then
    let (_, candidate, dstChecks) ← select env raw
    b := candidate.entry
    checks := checks ++ dstChecks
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
      evidence (w.equation laws depth i k)
  let types := w.check
  let proofs := w.explain laws depth
  let report := Json.mkObj [("types", toJson types), ("equations", ← evidence proofs),
    ("verdict", toJson (Rewire.verdict types proofs))]
  return Json.mkObj [("schema", toJson a.schema), ("contract", ← contract.publish),
    ("correspondence", toJson answers),
    ("transport", report),
    ("wellFormedness", toJson checks)]

end Essence.Observation.Query
