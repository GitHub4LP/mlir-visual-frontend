module

public import Essence.Observation.Circuit

/-! A complete left pattern binds every variable in the declared equation.
    The guard and both expressions use that same assignment. -/

@[expose] public section

namespace Essence.Observation

open FirstOrder

abbrev Equation := Σ n : Nat, signature.Functions n × Clause signature n

def compile (s : OpSchema) (e : EquationSpec) : Option Equation := do
  guard (fitsGroups s.operands e.inputs && fitsGroups s.results e.outputs)
  let some (.func f args, rhs) := Circuit.terms s e | none
  guard (∀ i, ∃ j, i ∈ (args j).varFinset)
  let guards ← premises s (Circuit.width s e) e.conditions
  return ⟨_, f, _, args, rhs, Evidence.all guards .need⟩

def Equation.register (e : Equation) (laws : Laws signature) :=
  laws.insert e.2.1 e.2.2

variable {M : Type} [signature.Structure M]

/-- The declaration means equality of the two selected positions whenever
    its premises hold, in a fixed interpretation of the primitive. -/
def Promises (s : OpSchema) (e : EquationSpec) (M : Type) [signature.Structure M] : Prop :=
  ∃ guards, premises s (Circuit.width s e) e.conditions = some guards ∧
    ∀ x : Fin (Circuit.width s e) → M, (∀ p ∈ guards, p.claim.Realize x) →
      ∃ v, Circuit.pair s e model x = some (v, v)

theorem compile_iff {s : OpSchema} {e : EquationSpec} {r : Equation}
    (ok : compile s e = some r) :
    Pattern.complete r.2.2.arguments ∧
      (r.2.2.Holds (M := M) r.2.1 ↔ Promises s e M) := by
  simp only [compile, guard, Option.bind_eq_bind] at ok
  split at ok <;> try contradiction
  simp only [Option.pure_def, Option.bind_some] at ok
  split at ok <;> try contradiction
  rename_i n f args rhs terms
  split at ok <;> try contradiction
  rename_i bound
  simp only [Option.bind_some, Option.bind_eq_some_iff, Option.some.injEq] at ok
  obtain ⟨guards, ps, rfl⟩ := ok
  refine ⟨bound, ?_⟩
  simp only [Promises, ps, Option.some.injEq, exists_eq_left', Clause.Holds, Alternative.Enabled,
    Evidence.valid_all, Evidence.Valid, Circuit.terms_realize terms, Prod.mk.injEq,
    Language.Term.realize_func]
  exact forall_congr' fun _ => imp_congr_right fun _ => eq_comm

theorem Equation.register_sound {laws : Laws signature} {s : OpSchema} {e : EquationSpec} {r : Equation}
    (given : laws.Holds M) (ok : compile s e = some r) (law : Promises s e M) :
    (r.register laws).Holds M :=
  Laws.holds_insert given ((compile_iff ok).2.mpr law)

#print axioms compile_iff
#print axioms Equation.register_sound

end Essence.Observation
