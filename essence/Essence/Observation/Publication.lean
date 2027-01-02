module

public import Essence.Observation.Rewire
public import Essence.Json.Report
import Batteries.Data.Except

/-! A reusable grouped signature and symbolic tuple. Laws stay in the caller's theory. -/

public section

namespace Essence.Observation

open Lean (Json toJson fromJson?)

structure Publication where
  entry : Summary signature
  requires : List OpSchema
  deriving DecidableEq

namespace Publication

def expr {X : Type} (var : X → Json) : signature.Term X → Json
  | .var i => var i
  | .func f ts =>
    let k : Symbol := f
    Json.mkObj [("op", toJson (k.dialect, k.name)), ("result", toJson k.position),
      ("inputs", toJson k.inputs), ("outputs", toJson k.outputs),
      ("args", toJson (List.ofFn fun i => expr var (ts i)))]

deriving instance Lean.ToJson, Lean.FromJson for Symbol

def input {n} : Input n → Json
  | .inl i => toJson i.val
  | .inr p => Json.mkObj [("parameter", toJson p)]

private def need : Missing → Json
  | .result s => toJson s
  | .feedback s => Json.mkObj [("feedback", toJson s)]
  | .parameter d n v => Json.mkObj [("dialect", toJson d), ("name", toJson n), ("field", toJson v)]

private def readNeed (j : Json) : Except String Missing := do
  if let .ok raw := j.getObjVal? "field" then
    return .parameter (← j.getObjValAs? String "dialect") (← j.getObjValAs? String "name") (← fromJson? raw)
  let cycle := (j.getObjVal? "feedback").toOption
  let s ← fromJson? (α := Symbol) (cycle.getD j)
  unless s.position < s.outputs.sum do throw "Invalid pending result"
  return if cycle.isSome then .feedback s else .result s

private def encodeOutput {n} : Reading (signature.Term (Input n)) → Json
  | .known t => expr input t
  | .pending ds => Json.mkObj [("pending", toJson (ds.map need))]

private def encode (p : Publication) : Json :=
  let s := p.entry
  Json.mkObj [("schema", toJson s.schema), ("inputs", toJson s.inputs),
    ("outputs", toJson s.outputs), ("requires", toJson p.requires),
    ("terms", toJson (List.ofFn fun i => encodeOutput (s.observations.output i)))]

private def tuple {α : Type} (n : Nat) (xs : List α) : Except String (Fin n → α) :=
  if h : xs.length = n then .ok fun i => xs.get (Fin.cast h.symm i)
  else .error "Contract tuple length mismatch"

private partial def term (deps : List OpSchema) (vars : List VarId) (n : Nat) (j : Json) :
    Except String (signature.Term (Input n)) := do
  if let .ok i := j.getNat? then
    if h : i < n then return .var (.inl ⟨i, h⟩)
    throw "Unbound contract input"
  if let .ok raw := j.getObjVal? "parameter" then
    if (j.getObjVal? "op").isOk then throw "Ambiguous observation expression"
    let p ← fromJson? (α := TypeSource) raw
    unless p.inputs.all vars.contains do throw "Unbound contract field"
    return .var (.inr p)
  let (d, name) ← j.getObjValAs? (String × String) "op"
  let some s := deps.find? (fun s => s.dialect == d && s.name == name)
    | throw s!"Undeclared contract symbol {d}.{name}"
  let ins ← j.getObjValAs? (List Nat) "inputs"
  let outs ← j.getObjValAs? (List Nat) "outputs"
  unless fitsGroups s.operands ins && fitsGroups s.results outs do
    throw s!"Invalid groups for {s.fullName}"
  let pos ← j.getObjValAs? Nat "result"
  if h : pos < outs.sum then
    let args ← (← j.getObjValAs? (List Json) "args").mapM (term deps vars n)
    return .func (Symbol.ofSchema s ins outs ⟨pos, h⟩) (← tuple (ins.sum + (fields s).length) args)
  throw s!"Invalid result for {s.fullName}"

private def output (deps : List OpSchema) (vars : List VarId) (n : Nat) (j : Json) :
    Except String (Reading (signature.Term (Input n))) := do
  let .ok raw := j.getObjVal? "pending" | return .known (← term deps vars n j)
  let ds ← (← fromJson? (α := List Json) raw).mapM readNeed
  unless !ds.isEmpty && ["op", "parameter"].all (fun k => !(j.getObjVal? k).isOk) do
    throw "Invalid pending output"
  return .pending ds

def decode (j : Json) : Except String Publication := do
  let s ← j.getObjValAs? OpSchema "schema"
  let ins ← j.getObjValAs? (List Nat) "inputs"
  let outs ← j.getObjValAs? (List Nat) "outputs"
  let deps ← j.getObjValAs? (List OpSchema) "requires"
  let ts ← (← j.getObjValAs? (List Json) "terms").mapM (output deps (fields s) ins.sum)
  let entry : Summary signature := ⟨s, ins, outs, ⟨← tuple outs.sum ts⟩⟩
  unless checkNodeSegments_L3 entry.instanceNode do throw s!"Invalid groups for {s.fullName}"
  return ⟨entry, deps⟩

/-- Check the actual wire format, including schema elaboration, before publishing. -/
def publish (p : Publication) : Except String Json :=
  let j := p.encode
  if decode j = .ok p then .ok j else .error "Contract did not round-trip"

theorem publish_sound {p : Publication} {j : Json} (ok : p.publish = .ok j) :
    decode j = .ok p := by
  dsimp only [publish] at ok
  split at ok
  · cases ok
    assumption
  · cases ok

/-- Require the same primitive schemas. Laws are supplied by this caller. -/
def load (j : Json) (primitives lib : Library signature) : Except String (Library signature) :=
  match decode j with
  | .error e => .error e
  | .ok p =>
    match p.requires.find? (fun s => primitives.lookup s.dialect s.name != some s) with
    | some s => .error s!"Missing or changed contract dependency {s.fullName}"
    | none => (lib.provide p.entry p.requires).mapError reprStr

/-- Hidden providers may be absent in the new library. Only the other names
    used directly by the caller must agree. Covers success and failure. -/
theorem reuse {lib full primitives base loaded : Library signature} {body rounds s j}
    (localDef : lib.define body rounds = .ok (full, s))
    (sent : publish ⟨s, lib.dependencies body⟩ = .ok j)
    (received : load j primitives base = .ok loaded)
    (caller : CompositeDef) (k : Nat)
    (other : ∀ n ∈ caller.body.blocks.flatMap IRBlock.nodes,
      (s.schema.dialect == n.schema.dialect && s.schema.name == n.schema.name) = false →
        lib.binding n = base.binding n) :
    Summary.derive full.observe caller k = Summary.derive loaded.observe caller k ∧
      full.dependencies caller = loaded.dependencies caller := by
  have bound : base.provide s (lib.dependencies body) = .ok loaded := by
    simp only [load, publish_sound sent] at received
    split at received
    · contradiction
    · cases h : base.provide s (lib.dependencies body) <;> simp [h, Except.mapError] at received
      rw [received]
  apply Library.binding_congr
  intro n hn
  rw [Library.binding_provide (Library.define_provides localDef).2,
      Library.binding_provide bound]
  split
  · rfl
  · rename_i miss
    exact other n hn (Bool.eq_false_iff.mpr miss)

#print axioms publish_sound
#print axioms reuse

end Publication
end Essence.Observation
