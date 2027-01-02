module

public import Essence.Unify.Intersection
import Essence.Unify.MeetSpec

/-! Intersect conjunctions where they occur, before projecting or joining slots. -/

public section

namespace Essence

private def contradictsPin (cs : List TermConstraint) : Bool :=
  cs.any fun c => match c with
    | .eqConst t => cs.any fun d => (meetTermC (.eqConst t) d).isNone
    | _ => false

private theorem no_conflict (ρ : Env) (t : Term) (cs : List TermConstraint)
    (h : satTermCAll ρ t cs) : contradictsPin cs = false := by
  have all := (satTermCAll_iff_forall ρ t cs).mp h
  apply Bool.eq_false_iff.mpr
  intro bad
  obtain ⟨c, hc, hd⟩ := List.any_eq_true.mp bad
  cases c <;> try contradiction
  rename_i v
  obtain ⟨d, hd, none⟩ := List.any_eq_true.mp hd
  have both := (meetTermC_spec ρ t (.eqConst v) d).mp ⟨all _ hc, all _ hd⟩
  rw [Option.isNone_iff_eq_none.mp none] at both
  exact both

private def foldMeet : List TermConstraint → Option TermConstraint
  | [] => some .any
  | c :: cs => (foldMeet cs).bind (meetTermC c)

private theorem foldMeet_iff (ρ : Env) (t : Term) (cs : List TermConstraint) :
    satTermCAll ρ t cs ↔ match foldMeet cs with
      | some d => satTermC ρ t d
      | none => False := by
  induction cs with
  | nil => simp [foldMeet, satTermC, satTermCAll]
  | cons c cs ih =>
    rw [foldMeet, satTermCAll, ih]
    cases foldMeet cs with
    | none => simp
    | some d => exact meetTermC_spec ρ t c d

/-- A fixed value must match every conjunct, including conditions left in
    a residual conjunction by earlier pairwise intersections. -/
def intersectAll (cs : List TermConstraint) : Option TermConstraint :=
  if contradictsPin cs then none else foldMeet cs

theorem satTermC_intersectAll (ρ : Env) (t : Term) (cs : List TermConstraint) :
    satTermCAll ρ t cs ↔ match intersectAll cs with
      | some d => satTermC ρ t d
      | none => False := by
  unfold intersectAll
  cases bad : contradictsPin cs with
  | false => exact foldMeet_iff ρ t cs
  | true =>
    simp only [↓reduceIte]
    exact ⟨fun h => by rw [no_conflict ρ t cs h] at bad; contradiction, False.elim⟩

#print axioms satTermC_intersectAll

end Essence
