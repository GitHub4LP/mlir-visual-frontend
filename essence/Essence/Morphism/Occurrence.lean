import Essence.Morphism.Renaming
import Essence.Morphism.Exit

/-! Reuse a boundary equivalence at a named occurrence. The surrounding
    formula can share public names and must leave private witnesses alone. -/

namespace Essence.Formula

open Inline

def ApartFrom (f : Formula) (e : ExtVars) (p : String) (frame : Formula) (pub : ExtVars) : Prop :=
  ((BoundaryContract.mk e.tVars e.rVars f).prefixed p).Hygienic frame pub.tVars pub.rVars

variable {a b frame : Formula} {e pub : ExtVars} {p : String}

private theorem moveWitness (step : a.ExtEquiv e b)
    (apart : b.ApartFrom e p frame pub) (ints : pub.iVars = [])
    (strict : Bool) (o : ExtOracle) (ρ : Env)
    (w : Holds strict o ρ ((a.prefixVars p).append frame)) :
    ∃ σ, Env.agreeOnExt pub ρ σ ∧ Holds strict o σ ((b.prefixVars p).append frame) := by
  obtain ⟨here, rest⟩ := Holds.append.mp w
  obtain ⟨δ, same, localB⟩ := Holds.transport step
    ((Holds.congr (a.prefixVars_spec p ρ o)).mp here)
  obtain ⟨τ, eq⟩ := Env.under_surjective p δ
  change τ.under p = δ at eq
  subst δ
  unfold ApartFrom at apart
  obtain ⟨σ, ext, keep, take⟩ := apart.join (δ := ρ) (σ := τ)
    (by intro x hx; obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx; exact same.1 v hv)
    (by intro x hx; obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx; exact same.2.2 v hv)
  have pref := (Holds.congr (b.prefixVars_spec p τ o)).mpr localB
  exact ⟨σ, ⟨ext.1, by simp [ints], ext.2.2⟩, Holds.append.mpr
    ⟨(Holds.congr ((b.prefixVars p).congr_support o take)).mp pref,
      (Holds.congr (frame.congr_support o keep)).mp rest⟩⟩

/-- The prefix and the frame may differ at each use. The same oracle
    evaluates the retained observations on both sides of a replacement. -/
theorem ExtEquiv.atOccurrence (eq : a.ExtEquiv e b) (ints : pub.iVars = [])
    (left : a.ApartFrom e p frame pub) (right : b.ApartFrom e p frame pub) :
    ((a.prefixVars p).append frame).ExtEquiv pub ((b.prefixVars p).append frame) := by
  have move {x y : Formula} (h : x.ExtEquiv e y) (apart : y.ApartFrom e p frame pub)
      (strict : Bool) (o : ExtOracle) (ρ : Env) :
      (∃ δ, Env.agreeOnExt pub ρ δ ∧ Holds strict o δ ((x.prefixVars p).append frame)) →
      ∃ σ, Env.agreeOnExt pub ρ σ ∧ Holds strict o σ ((y.prefixVars p).append frame) := by
    rintro ⟨δ, ext, w⟩
    obtain ⟨σ, keep, out⟩ := moveWitness h apart ints strict o δ w
    exact ⟨σ, agree ext keep, out⟩
  constructor
  · exact fun o ρ => ⟨move eq right true o ρ, move eq.symm left true o ρ⟩
  · intro o ρ
    classical
    apply Decidable.not_iff_not.mp
    simpa [Holds, AllReject, Classical.not_forall, not_imp] using
      Iff.intro (move eq right false o ρ) (move eq.symm left false o ρ)

#print axioms ExtEquiv.atOccurrence
end Essence.Formula
