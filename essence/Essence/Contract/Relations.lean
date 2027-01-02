module

public import Essence.Contract.Evidence

/-! Reuse comparisons at equal argument values, including dependency aliases. -/

public section

namespace Essence.BoundaryContract

private def sameRef (cs : List Constraint) : BindingRef → BindingRef → Bool
  | .term x, .term y => coreForcesEq cs x y
  | .range x, .range y => sameRange cs x y
  | _, _ => false

private theorem sameRef_sound {cs : List Constraint} {ρ : Env} (h : satCore ρ cs)
    (x y : BindingRef) (eq : sameRef cs x y) :
    x.values ρ.tVal ρ.rVal = y.values ρ.tVal ρ.rVal := by
  cases x <;> cases y <;> try contradiction
  · exact congrArg (fun t => [t]) (coreForcesEq_sound _ _ _ _ eq h)
  · exact sameRange_sound h _ _ eq

private def constant (cs : List Constraint) : List VarId → Bool
  | [] => true
  | x :: xs => xs.all (coreForcesEq cs x)

def coversRelation (cs : List Constraint) (p : GroupRelation) (xs : List BindingRef) : Bool :=
  (RelationEvidence.rows? cs p xs).any (·.all (constant cs)) ||
  cs.any fun c => match c with
    | .relate q ys => p == q && xs.isEqv ys (sameRef cs)
    | _ => false

theorem coversRelation_sound {cs : List Constraint} {ρ : Env} (h : satCore ρ cs)
    {p : GroupRelation} {xs : List BindingRef} (ok : coversRelation cs p xs) :
    satConstraint ρ (.relate p xs) := by
  simp only [coversRelation, Bool.or_eq_true] at ok
  rcases ok with same | known
  · cases found : RelationEvidence.rows? cs p xs with
    | none => simp [found] at same
    | some rows =>
      simp only [found, Option.any_some, List.all_eq_true] at same
      apply (RelationEvidence.rows_iff h found).mpr
      intro vs hv
      have eq := same vs hv
      cases vs with
      | nil => simp [GroupRelation.check]
      | cons x xs =>
        apply p.of_constant _ (ρ.tVal x)
        simp only [List.forall_mem_map, List.mem_cons]
        rintro y (rfl | hy)
        · rfl
        · exact (coreForcesEq_sound _ _ _ _ (List.all_eq_true.mp eq y hy) h).symm
  · obtain ⟨c, hc, test⟩ := List.any_eq_true.mp known
    cases c <;> try contradiction
    simp only [Bool.and_eq_true, beq_iff_eq] at test
    obtain ⟨rfl, he⟩ := test
    rw [satConstraint, same_values (BindingRef.values ρ.tVal ρ.rVal) (sameRef_sound h) he]
    exact h _ hc

#print axioms coversRelation_sound

end Essence.BoundaryContract
