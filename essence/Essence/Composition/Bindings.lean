import Essence.Unify.Meet

/-! Ordered observations and gluing for term, integer and range variables. -/

namespace Essence

namespace ExtVars

abbrev Values := List Term × List Int × List (List Term)

def read (s : ExtVars) (ρ : Env) : Values :=
  (s.tVars.map ρ.tVal, s.iVars.map ρ.iVal, s.rVars.map ρ.rVal)

theorem read_eq {s : ExtVars} {ρ σ : Env} :
    s.read ρ = s.read σ ↔ Env.agreeOnExt s ρ σ := by
  simp only [read, Prod.mk.injEq, List.map_inj_left, Env.agreeOnExt, Env.agreeOn]

def append (a b : ExtVars) : ExtVars :=
  ⟨a.tVars ++ b.tVars, a.iVars ++ b.iVars, a.rVars ++ b.rVars⟩

/-- A sufficient separator. Keep the order of the first observation. -/
def shared (a b : ExtVars) : ExtVars :=
  ⟨a.tVars.filter b.tVars.contains, a.iVars.filter b.iVars.contains,
   a.rVars.filter b.rVars.contains⟩

end ExtVars

namespace Env

theorem agreeOnExt_append {a b : ExtVars} {ρ σ : Env} :
    agreeOnExt (a.append b) ρ σ ↔ agreeOnExt a ρ σ ∧ agreeOnExt b ρ σ := by
  simp only [ExtVars.append, agreeOnExt, agreeOn, List.mem_append, or_imp,
    forall_and, and_assoc, and_left_comm]

def overlay (vars : ExtVars) (base other : Env) : Env :=
  { tVal := fun v => if vars.tVars.contains v then other.tVal v else base.tVal v
    iVal := fun v => if vars.iVars.contains v then other.iVal v else base.iVal v
    rVal := fun v => if vars.rVars.contains v then other.rVal v else base.rVal v }

/-- Two assignments have a joint extension exactly when their common reads agree. -/
theorem join_iff {a b : ExtVars} {ρ σ : Env} :
    (∃ τ, agreeOnExt a ρ τ ∧ agreeOnExt b σ τ) ↔ agreeOnExt (a.shared b) ρ σ := by
  constructor
  · rintro ⟨τ, ⟨at', ai, ar⟩, ⟨bt, bi, br⟩⟩
    simp only [ExtVars.shared, agreeOnExt, agreeOn, List.mem_filter, List.contains_iff_mem]
    exact ⟨fun v h => (at' v h.1).trans (bt v h.2).symm,
      fun v h => (ai v h.1).trans (bi v h.2).symm,
      fun v h => (ar v h.1).trans (br v h.2).symm⟩
  · intro h
    simp only [ExtVars.shared, agreeOnExt, agreeOn, List.mem_filter, List.contains_iff_mem] at h
    refine ⟨overlay b ρ σ, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
    · intro v hv
      simp [overlay]
      exact fun k => h.1 v ⟨hv, k⟩
    · intro v hv
      simp [overlay]
      exact fun k => h.2.1 v ⟨hv, k⟩
    · intro v hv
      simp [overlay]
      exact fun k => h.2.2 v ⟨hv, k⟩
    all_goals intro v hv; simp [overlay, hv]

end Env

end Essence
