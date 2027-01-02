module

public import Essence.Morphism.Renaming
public import Essence.Morphism.Exit

/-! Reuse a boundary equivalence at a named occurrence. The surrounding
    formula can share public names and must leave private witnesses alone. -/

public section

namespace Essence.Formula

open Inline

variable {a b frame : Formula} {e pub : ExtVars} {p : String}

/-- The prefix and the frame may differ at each use. The same oracle
    evaluates the retained observations on both sides of a replacement. -/
theorem ExtEquiv.atOccurrence (eq : a.ExtEquiv e b)
    (left : a.ApartFrom e p frame pub) (right : b.ApartFrom e p frame pub) :
    ((a.prefixVars p).append frame).ExtEquiv pub ((b.prefixVars p).append frame) := by
  have move {x y : Formula} (h : x.ExtEquiv e y) (apart : y.ApartFrom e p frame pub)
      (strict : Bool) (o : ExtOracle) (ρ : Env) :
      (∃ δ, Env.agreeOnExt pub ρ δ ∧ Holds strict o δ ((x.prefixVars p).append frame)) →
      ∃ σ, Env.agreeOnExt pub ρ σ ∧ Holds strict o σ ((y.prefixVars p).append frame) := by
    rintro ⟨δ, ext, w⟩
    obtain ⟨here, rest⟩ := Holds.append.mp w
    obtain ⟨η, same, localOk⟩ := Holds.transport h
      ((Holds.congr (x.prefixVars_spec p δ o)).mp here)
    obtain ⟨σ, keep, out⟩ := apart.attach same localOk rest
    exact ⟨σ, agree ext keep, out⟩
  exact extEquiv_iff_witnesses.mpr fun strict o ρ =>
    ⟨move eq right strict o ρ, move eq.symm left strict o ρ⟩

#print axioms ExtEquiv.atOccurrence
end Essence.Formula
