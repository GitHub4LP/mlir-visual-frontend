module

public import Essence.Constraints.Boundary

/-! Ordered observations and gluing for term, integer and range variables. -/

@[expose] public section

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

/-- Only variables on the cut may be read on both sides of a binding.
    The caller's exported variables count as reads, too. -/
def Formula.Separated (f : Formula) (cut : ExtVars) (frame : Formula) (pub : ExtVars) : Prop :=
  (∀ v ∈ f.support.tVars, v ∈ frame.support.tVars ++ pub.tVars → v ∈ cut.tVars) ∧
  (∀ v ∈ f.support.iVars, v ∈ frame.support.iVars ++ pub.iVars → v ∈ cut.iVars) ∧
  (∀ v ∈ f.support.rVars, v ∈ frame.support.rVars ++ pub.rVars → v ∈ cut.rVars)

instance (f cut frame pub) : Decidable (Formula.Separated f cut frame pub) := by
  unfold Formula.Separated
  infer_instance

theorem Formula.Separated.join {f g : Formula} {cut pub : ExtVars} {δ σ : Env}
    (sep : f.Separated cut g pub) (same : Env.agreeOnExt cut δ σ) :
    ∃ τ, Env.agreeOnExt pub δ τ ∧ Env.agreeOnExt g.support δ τ ∧ Env.agreeOnExt f.support σ τ := by
  have agree : Env.agreeOnExt (f.support.shared (g.support.append pub)) σ δ := by
    simp only [ExtVars.shared, ExtVars.append, Env.agreeOnExt, Env.agreeOn,
      List.mem_filter, List.contains_iff_mem]
    exact ⟨fun v h => (same.1 v (sep.1 v h.1 h.2)).symm,
      fun v h => (same.2.1 v (sep.2.1 v h.1 h.2)).symm,
      fun v h => (same.2.2 v (sep.2.2 v h.1 h.2)).symm⟩
  obtain ⟨τ, take, keep⟩ := Env.join_iff.mpr agree
  obtain ⟨frame, ports⟩ := Env.agreeOnExt_append.mp keep
  exact ⟨τ, ports, frame, take⟩

#print axioms Formula.Separated.join

/-- Once the last client of an internal observation has been discharged,
    equality of the joint observations descends to the public boundary. -/
theorem Formula.ExtEquiv.hide {pub hidden : ExtVars} {f g : Formula}
    (h : Formula.ExtEquiv (pub.append hidden) f g) : Formula.ExtEquiv pub f g := by
  have move {ρ σ τ : Env} (a : Env.agreeOnExt pub ρ σ)
      (b : Env.agreeOnExt (pub.append hidden) σ τ) : Env.agreeOnExt pub ρ τ :=
    ExtVars.read_eq.mp ((ExtVars.read_eq.mpr a).trans
      (ExtVars.read_eq.mpr (Env.agreeOnExt_append.mp b).1))
  have accept {x y : Formula} (e : Formula.ExtEquiv (pub.append hidden) x y) (o ρ) :
      x.ExistsAccepts pub o ρ → y.ExistsAccepts pub o ρ := by
    rintro ⟨σ, a, ok⟩
    obtain ⟨τ, b, ht⟩ := (e.1 o σ).mp ⟨σ, Env.agreeOnExt_refl .., ok⟩
    exact ⟨τ, move a b, ht⟩
  have reject {x y : Formula} (e : Formula.ExtEquiv (pub.append hidden) x y) (o ρ) :
      x.AllReject pub o ρ → y.AllReject pub o ρ := by
    intro fail σ a
    exact (e.2 o σ).mp (fun τ b => fail τ (move a b)) σ (Env.agreeOnExt_refl ..)
  exact ⟨fun o ρ => ⟨accept h o ρ, accept h.symm o ρ⟩, fun o ρ => ⟨reject h o ρ, reject h.symm o ρ⟩⟩

#print axioms Formula.ExtEquiv.hide

end Essence
