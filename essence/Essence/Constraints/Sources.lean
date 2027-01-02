module

public import Essence.Constraints.Derive
public import Essence.IR.Schema

/-! Result expressions relative to an explicit set of public bindings. -/

@[expose] public section

namespace Essence.OpSchema

def inputTerms (s : OpSchema) : List VarId :=
  s.operands.filterMap (·.elemVar?) ++ (s.properties.filter (·.required)).flatMap (·.variables)

def sources (s : OpSchema) (known : List VarId) := TypeSource.derive s.formula.core known

def source? (s : OpSchema) (known : List VarId) (slot : PortSlot) : Option TypeSource :=
  slot.elemVar?.bind ((s.sources known).lookup ·)

theorem source_sound {s : OpSchema} {known : List VarId} {slot : PortSlot} {src : TypeSource}
    (found : s.source? known slot = some src) :
    ∃ v, slot.elemVar? = some v ∧ ∀ ρ, satCore ρ s.formula.core →
      ∀ read, (∀ x ∈ known, read x = some (ρ.tVal x)) → src.eval read = some (ρ.tVal v) := by
  obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.mp found
  exact ⟨v, hv, fun _ hs _ supplied => TypeSource.forced h hs supplied⟩

def inferredTerms (s : OpSchema) (known : List VarId) : List VarId :=
  let tab := s.sources known
  s.results.filterMap fun slot => slot.elemVar?.bind fun v =>
    if (tab.lookup v).isSome then some v else none

theorem inferredTerms_determined (s : OpSchema) (known : List VarId) (ρ σ : Env)
    (a : satCore ρ s.formula.core) (b : satCore σ s.formula.core)
    (agree : ∀ x ∈ known, ρ.tVal x = σ.tVal x) :
    ∀ v ∈ s.inferredTerms known, ρ.tVal v = σ.tVal v := by
  intro v hv
  obtain ⟨slot, _, found⟩ := List.mem_filterMap.mp hv
  simp only [Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq,
    Option.isSome_iff_exists] at found
  obtain ⟨_, _, ⟨src, hs⟩, rfl⟩ := found
  exact TypeSource.determined hs a b agree

#print axioms source_sound
#print axioms inferredTerms_determined

end Essence.OpSchema
