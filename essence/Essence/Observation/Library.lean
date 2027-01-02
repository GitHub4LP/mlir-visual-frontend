module

public import Essence.Observation.Stability
import all Essence.Environment

/-! Explicit declaration identity for one observation environment. -/

public section

namespace Essence.Observation

open FirstOrder

variable {L : Language}

/-- Select by declaration identity. The chosen provider checks the use,
    including its schema and segment lengths. -/
private inductive Provider (L : Language) where
  | primitive (schema : OpSchema) (atUse : Resolver L)
  | definition (entry : Summary L) (deps : List OpSchema)

private def Provider.schema : Provider L → OpSchema
  | .primitive s _ => s
  | .definition s _ => s.schema

private def Provider.atUse : Provider L → Resolver L
  | .primitive _ f => f
  | .definition s _ => s.instantiate

private def Provider.requires : Provider L → List OpSchema
  | .primitive s _ => [s]
  | .definition _ deps => deps

structure Library (L : Language) where
  private mk ::
  private entries : InterfaceRegistry (Provider L)

inductive Issue where
  | duplicate (name : String)
  | incompatible (node : NodeId) (name : String)
  | unsupported (name : String)
  deriving Repr, DecidableEq

namespace Library

def empty : Library L := ⟨.empty⟩

def lookup (lib : Library L) (dialect name : String) : Option OpSchema :=
  (lib.entries.lookup? dialect name).map (·.schema)

/-- Query exactly the definition used by the resolver, without replaying its body. -/
def published (lib : Library L) (dialect name : String) :
    Option (Summary L × List OpSchema) := do
  let .definition s deps ← lib.entries.lookup? dialect name | none
  return (s, deps)

def resolve (lib : Library L) : Resolver L := fun n => do
  let provider ← lib.entries.lookup? n.schema.dialect n.schema.name
  provider.atUse n

/-- A static declaration alone leaves every computed result independent.
    A conflicting registered contract remains an error. -/
def observe (lib : Library L) : Resolver L := fun n =>
  match lib.entries.lookup? n.schema.dialect n.schema.name with
  | some p => p.atUse n
  | none => some ⟨fun i => .pending [.result ⟨n.schema.dialect, n.schema.name,
      n.operandVals.map List.length, n.resultVals.map List.length, i.val⟩]⟩

private def needs (lib : Library L) (n : IRNode) :=
  ((lib.entries.lookup? n.schema.dialect n.schema.name).map (·.requires)).getD []

/-- The binding includes static dependencies even if no output is read. -/
def binding (lib : Library L) (n : IRNode) := (lib.observe n, lib.needs n)

def dependencies (lib : Library L) (c : CompositeDef) : List OpSchema :=
  ((c.body.blocks.flatMap IRBlock.nodes).flatMap lib.needs).eraseDups

theorem binding_congr {a b : Library L} (c : CompositeDef) (k : Nat)
    (agree : ∀ n ∈ c.body.blocks.flatMap IRBlock.nodes, a.binding n = b.binding n) :
    Summary.derive a.observe c k = Summary.derive b.observe c k ∧
      a.dependencies c = b.dependencies c := by
  constructor
  · exact Summary.derive_congr c k fun n hn => congrArg Prod.fst (agree n hn)
  · unfold dependencies
    simp only [List.flatMap_def]
    congr 2
    exact List.map_congr_left fun n hn => congrArg Prod.snd (agree n hn)

private def insert (lib : Library L) (p : Provider L) : Except Issue (Library L) :=
  if (lib.entries.lookup? p.schema.dialect p.schema.name).isSome then .error (.duplicate p.schema.fullName)
  else .ok ⟨lib.entries.registerExtension p.schema.dialect p.schema.name p⟩

/-- Give the whole family of specializations a model at declaration time.
    Supplying one assumes total observations under the declaration's premises. -/
def declare (lib : Library L) (s : OpSchema)
    (symbols : ∀ (ins outs : List Nat), Fin outs.sum → L.Functions (ins.sum + (fields s).length)) :
    Except Issue (Library L) :=
  lib.insert <| .primitive s fun n =>
    let ins := n.operandVals.map List.length
    let outs := n.resultVals.map List.length
    (Summary.primitive s ins outs (symbols ins outs)).instantiate n

/-- Report the first use lacking evidence. A failed symbolic derivation does
    not refute the graph's static requirements. -/
def diagnose (lib : Library L) (c : CompositeDef) : Issue := Id.run do
  for b in c.body.blocks do
    for n in b.nodes do
      if (lib.observe n).isNone then return .incompatible n.id n.schema.fullName
  return .unsupported (c.dialect ++ "." ++ c.name)

/-- Bind the public contract alone. External declarations are assumptions.
    A local definition obtains the same contract by derivation. -/
def provide (lib : Library L) (s : Summary L) (deps : List OpSchema) : Except Issue (Library L) :=
  lib.insert (.definition s deps)

/-- No body is retained by the resolver. -/
def define (lib : Library L) (c : CompositeDef) (rounds : Nat := 8) :
    Except Issue (Library L × Summary L) := do
  let some s := Summary.derive lib.observe c rounds | throw (lib.diagnose c)
  let next ← lib.provide s (lib.dependencies c)
  return (next, s)

private theorem insert_preserves {lib next : Library L} {p : Provider L}
    (ok : lib.insert p = .ok next) : Preserves lib.resolve next.resolve := by
  unfold insert at ok
  split at ok
  · contradiction
  · rename_i fresh
    cases ok
    intro n f found
    by_cases same : (p.schema.dialect == n.schema.dialect && p.schema.name == n.schema.name) = true
    · simp only [Bool.and_eq_true, beq_iff_eq] at same
      have absent := Option.not_isSome_iff_eq_none.mp fresh
      simp [resolve, ← same.1, ← same.2, absent] at found
    · unfold resolve at *
      rw [interfaceRegistry_register_preserves_other _ _ _ _ _ _ (by simpa using same)]
      exact found

theorem binding_provide {lib next : Library L} {s : Summary L} {deps}
    (ok : lib.provide s deps = .ok next) (n : IRNode) :
    next.binding n =
      if s.schema.dialect == n.schema.dialect && s.schema.name == n.schema.name then
        (s.instantiate n, deps) else lib.binding n := by
  unfold provide insert at ok
  split at ok
  · contradiction
  · cases ok
    by_cases h : (s.schema.dialect == n.schema.dialect && s.schema.name == n.schema.name) = true <;>
      simp [binding, needs, observe, InterfaceRegistry.registerExtension, InterfaceRegistry.lookup?,
        Provider.schema, Provider.atUse, Provider.requires, h]

theorem published_provide {lib next : Library L} {s : Summary L} {deps}
    (ok : lib.provide s deps = .ok next) :
    next.published s.schema.dialect s.schema.name = some (s, deps) := by
  unfold provide insert at ok
  split at ok
  · contradiction
  · cases ok
    simp [published, InterfaceRegistry.registerExtension, InterfaceRegistry.lookup?, Provider.schema]

#print axioms published_provide

theorem declare_preserves {lib next : Library L} {s : OpSchema} {symbols}
    (ok : lib.declare s symbols = .ok next) : Preserves lib.resolve next.resolve :=
  insert_preserves ok

theorem provide_sound {lib next : Library L} {s : Summary L} {deps}
    (ok : lib.provide s deps = .ok next) :
    Preserves lib.resolve next.resolve ∧
      ∀ n : IRNode, n.schema = s.schema → next.observe n = s.instantiate n :=
  ⟨insert_preserves ok, fun n eq => by
    have same := binding_provide ok n
    simp only [eq, beq_self_eq_true, Bool.and_self, ↓reduceIte] at same
    exact congrArg Prod.fst same⟩

theorem define_provides {lib next : Library L} {c : CompositeDef} {rounds} {s}
    (ok : lib.define c rounds = .ok (next, s)) :
    Summary.derive lib.observe c rounds = some s ∧
    lib.provide s (lib.dependencies c) = .ok next := by
  unfold define at ok
  split at ok
  · rename_i summary derived
    cases step : lib.provide summary (lib.dependencies c) with
    | error => simp [step] at ok
    | ok result =>
      simp [step] at ok
      rcases ok with ⟨rfl, rfl⟩
      exact ⟨derived, step⟩
  · contradiction

theorem define_sound {lib next : Library L} {c : CompositeDef} {rounds} {s}
    (ok : lib.define c rounds = .ok (next, s)) :
    Summary.derive lib.observe c rounds = some s ∧ Preserves lib.resolve next.resolve ∧
      ∀ n : IRNode, n.schema = s.schema → next.observe n = s.instantiate n :=
  ⟨(define_provides ok).1, provide_sound (define_provides ok).2⟩

end Library
end Essence.Observation
