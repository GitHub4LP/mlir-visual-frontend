module

public import Essence.Composition.Reindex
import Essence.Term.Append

/-! Transport an accepted or still possible assignment through a presentation. -/

@[expose] public section

namespace Essence

variable {f : Formula} {e : ExtVars} {ρ : Env} {o : ExtOracle}

/-- Use the same witness argument for acceptance and non-rejection. -/
def Holds (strict : Bool) (o : ExtOracle) (ρ : Env) (f : Formula) :=
  if strict then f.Accepts o ρ else ¬ f.Rejects o ρ

variable {strict : Bool} {η : Env}

theorem Holds.append {f g} : Holds strict o ρ (f.append g) ↔ Holds strict o ρ f ∧ Holds strict o ρ g := by
  cases strict <;> simp [Holds, Formula.append_accepts_iff, Formula.append_rejects_iff]

theorem Holds.congr {f g : Formula}
    (h : (f.Accepts o ρ ↔ g.Accepts o η) ∧ (f.Rejects o ρ ↔ g.Rejects o η)) :
    Holds strict o ρ f ↔ Holds strict o η g := by simp only [Holds, h.1, h.2]

theorem Holds.core {f} (h : Holds strict o ρ f) : satCore ρ f.core := by
  cases strict <;> simp [Holds, Formula.Accepts, Formula.Rejects] at h <;> exact h.1

theorem Holds.of_accepts {f : Formula} (h : f.Accepts o ρ) : Holds strict o ρ f := by
  cases strict
  · exact Formula.accepts_not_rejects h
  · exact h

theorem Formula.Presents.witnesses {g : Formula} {p : VarId → VarId}
    (h : f.Presents g e p) (strict : Bool) (o : ExtOracle) (ρ : Env) :
    (∃ σ, Env.agreeOnExt (e.mapVars p) ρ σ ∧ Holds strict o σ g) ↔
    (∃ η, Env.agreeOnExt e (ρ.pull p) η ∧ Holds strict o η f) := by
  cases strict
  · classical
    simpa [Holds, AllReject, Classical.not_forall, not_imp] using not_congr (h o ρ).2
  · exact (h o ρ).1

theorem Formula.extEquiv_iff_witnesses {g : Formula} :
    ExtEquiv e f g ↔ ∀ strict o ρ,
      (∃ σ, Env.agreeOnExt e ρ σ ∧ Holds strict o σ f) ↔
      (∃ σ, Env.agreeOnExt e ρ σ ∧ Holds strict o σ g) := by
  constructor
  · intro eq strict o ρ
    have step := (Formula.presents_id.mpr eq).witnesses strict o ρ
    rw [ExtVars.map_id] at step
    exact step.symm
  · intro h
    refine ⟨h true, fun o ρ => ?_⟩
    classical
    apply Decidable.not_iff_not.mp
    simpa [Holds, AllReject, Classical.not_forall, not_imp] using h false o ρ

theorem Holds.transport {g : Formula} (eq : Formula.ExtEquiv e f g)
    (w : Holds strict o ρ f) : ∃ η, Env.agreeOnExt e ρ η ∧ Holds strict o η g :=
  (Formula.extEquiv_iff_witnesses.mp eq strict o ρ).mp ⟨ρ, Env.agreeOnExt_refl _ _, w⟩

#print axioms Formula.Presents.witnesses
#print axioms Formula.extEquiv_iff_witnesses
#print axioms Holds.transport

end Essence
