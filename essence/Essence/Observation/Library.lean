import Essence.Observation.Stability

/-! Explicit declaration identity for one observation environment. -/

namespace Essence.Observation

open FirstOrder

variable {L : Language}

/-- Select by declaration identity. The chosen provider checks the use,
    including its schema and segment lengths. -/
private structure Provider (L : Language) where
  schema : OpSchema
  atUse : Resolver L

structure Library (L : Language) where
  private mk ::
  private entries : InterfaceRegistry (Provider L)

inductive Issue where
  | duplicate (name : String)
  | unbound (node : NodeId) (name : String)
  | incompatible (node : NodeId) (name : String)
  | unsupported (name : String)
  deriving Repr, DecidableEq

namespace Library

def empty : Library L := ⟨.empty⟩

def lookup (lib : Library L) (dialect name : String) : Option OpSchema :=
  (lib.entries.lookup? dialect name).map (·.schema)

def resolve (lib : Library L) : Resolver L := fun n => do
  let provider ← lib.entries.lookup? n.schema.dialect n.schema.name
  provider.atUse n

private def insert (lib : Library L) (s : OpSchema) (apply : Resolver L) :
    Except Issue (Library L) :=
  if (lib.entries.lookup? s.dialect s.name).isSome then .error (.duplicate s.fullName)
  else .ok ⟨lib.entries.registerExtension s.dialect s.name ⟨s, apply⟩⟩

/-- Give the whole family of specializations a model at declaration time.
    Supplying one assumes total observations under the declaration's premises. -/
def declare (lib : Library L) (s : OpSchema)
    (symbols : ∀ (ins outs : List Nat), Fin outs.sum → L.Functions ins.sum) :
    Except Issue (Library L) :=
  lib.insert s fun n =>
    let ins := n.operandVals.map List.length
    let outs := n.resultVals.map List.length
    (Summary.primitive s ins outs (symbols ins outs)).instantiate n

/-- Report the first use lacking evidence. A failed symbolic derivation does
    not refute the graph's static requirements. -/
private def diagnose (lib : Library L) (c : CompositeDef) : Issue := Id.run do
  for b in c.body.blocks do
    for n in b.nodes do
      if (lib.lookup n.schema.dialect n.schema.name).isNone then
        return .unbound n.id n.schema.fullName
      if (lib.resolve n).isNone then return .incompatible n.id n.schema.fullName
  return .unsupported (c.dialect ++ "." ++ c.name)

/-- Only a summary derived within this environment may become a definition.
    The result can be used by later definitions with no hand-written resolver. -/
def define (lib : Library L) (c : CompositeDef) (rounds : Nat := 8) :
    Except Issue (Library L × Summary L) := do
  let some s := Summary.derive lib.resolve c rounds | throw (lib.diagnose c)
  let next ← lib.insert s.schema s.instantiate
  return (next, s)

private theorem insert_preserves {lib next : Library L} {s : OpSchema} {apply : Resolver L}
    (ok : lib.insert s apply = .ok next) : Preserves lib.resolve next.resolve := by
  unfold insert at ok
  split at ok
  · contradiction
  · rename_i fresh
    cases ok
    intro n f found
    by_cases same : (s.dialect == n.schema.dialect && s.name == n.schema.name) = true
    · simp only [Bool.and_eq_true, beq_iff_eq] at same
      have absent := Option.not_isSome_iff_eq_none.mp fresh
      simp [resolve, ← same.1, ← same.2, absent] at found
    · unfold resolve at *
      rw [interfaceRegistry_register_preserves_other _ _ _ _ _ _ (by simpa using same)]
      exact found

private theorem insert_at {lib next : Library L} {s : OpSchema} {apply : Resolver L}
    (ok : lib.insert s apply = .ok next) (n : IRNode) (bound : n.schema = s) :
    next.resolve n = apply n := by
  unfold insert at ok
  split at ok
  · contradiction
  · cases ok
    simp [resolve, InterfaceRegistry.registerExtension, InterfaceRegistry.lookup?, bound]

theorem declare_preserves {lib next : Library L} {s : OpSchema} {symbols}
    (ok : lib.declare s symbols = .ok next) : Preserves lib.resolve next.resolve :=
  insert_preserves ok

theorem define_sound {lib next : Library L} {c : CompositeDef} {rounds} {s}
    (ok : lib.define c rounds = .ok (next, s)) :
    Summary.derive lib.resolve c rounds = some s ∧ Preserves lib.resolve next.resolve ∧
      ∀ n : IRNode, n.schema = s.schema → next.resolve n = s.instantiate n := by
  unfold define at ok
  split at ok
  · rename_i summary derived
    cases step : lib.insert summary.schema summary.instantiate with
    | error => simp [step] at ok
    | ok result =>
      simp [step] at ok
      rcases ok with ⟨rfl, rfl⟩
      exact ⟨derived, insert_preserves step, insert_at step⟩
  · contradiction

end Library
end Essence.Observation
