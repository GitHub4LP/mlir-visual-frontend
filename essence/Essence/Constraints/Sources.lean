import Essence.Unify.Canonical

/-! Result types relative to an explicit set of known bindings. -/

namespace Essence.OpSchema

def inputTerms (s : OpSchema) : List VarId :=
  s.operands.filterMap (·.elemVar?) ++ (s.properties.filter (·.required)).flatMap (·.variables)

def source? (s : OpSchema) (known : List VarId) (slot : PortSlot) : Option (Term ⊕ VarId) :=
  slot.elemVar?.bind fun v => resultTypeSource? s.formula.core v (known.map fun x => (x, x))

/-- A source is a constant or a read from the given observation. -/
theorem source_sound {s : OpSchema} {known : List VarId} {slot : PortSlot} {src : Term ⊕ VarId}
    (found : s.source? known slot = some src) :
    ∃ v, slot.elemVar? = some v ∧ ∀ ρ, satCore ρ s.formula.core →
      match src with
      | .inl t => ρ.tVal v = t
      | .inr x => x ∈ known ∧ ρ.tVal v = ρ.tVal x := by
  obtain ⟨v, h, source⟩ := Option.bind_eq_some_iff.mp found
  refine ⟨v, h, fun ρ sat => ?_⟩
  have ok := resultTypeSource_sound _ _ _ _ source ρ sat
  cases src with
  | inl => exact ok
  | inr =>
    obtain ⟨x, hx, eq⟩ := ok
    obtain ⟨_, mem, pair⟩ := List.mem_map.mp hx
    cases pair
    exact ⟨mem, eq⟩

def inferredTerms (s : OpSchema) (known : List VarId) : List VarId :=
  s.results.filterMap fun slot => (s.source? known slot).bind fun _ => slot.elemVar?

theorem inferredTerms_determined (s : OpSchema) (known : List VarId) (ρ σ : Env)
    (a : satCore ρ s.formula.core) (b : satCore σ s.formula.core)
    (agree : ∀ x ∈ known, ρ.tVal x = σ.tVal x) :
    ∀ v ∈ s.inferredTerms known, ρ.tVal v = σ.tVal v := by
  intro v hv
  obtain ⟨slot, _, hv⟩ := List.mem_filterMap.mp hv
  obtain ⟨src, found, value⟩ := Option.bind_eq_some_iff.mp hv
  obtain ⟨w, hw, h⟩ := source_sound found
  have vw := Option.some.inj (value.symm.trans hw)
  subst w
  cases src with
  | inl => exact (h ρ a).trans (h σ b).symm
  | inr x => exact (h ρ a).2.trans ((agree x (h ρ a).1).trans (h σ b).2.symm)

#print axioms source_sound
#print axioms inferredTerms_determined

end Essence.OpSchema
