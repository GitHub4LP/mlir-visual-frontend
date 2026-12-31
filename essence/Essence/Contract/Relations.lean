import Essence.Contract.Evidence

/-! Reuse comparisons at equal argument values, including dependency aliases. -/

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

def coversRelation (cs : List Constraint) (p : GroupRelation) (xs : List BindingRef) : Bool :=
  (match xs with
   | [] => true
   | .term v :: vs => (.term v :: vs).all (sameRef cs (.term v))
   | _ => false) ||
  cs.any fun c => match c with
    | .relate q ys => p == q && xs.isEqv ys (sameRef cs)
    | _ => false

theorem coversRelation_sound {cs : List Constraint} {ρ : Env} (h : satCore ρ cs)
    {p : GroupRelation} {xs : List BindingRef} (ok : coversRelation cs p xs) :
    satConstraint ρ (.relate p xs) := by
  rw [satConstraint]
  simp only [coversRelation, Bool.or_eq_true] at ok
  rcases ok with same | known
  · cases xs with
    | nil => simp [GroupRelation.check]
    | cons x xs =>
      cases x with
      | range => contradiction
      | term v =>
        apply p.of_constant _ (ρ.tVal v)
        intro t ht
        obtain ⟨x, hx, hm⟩ := List.mem_flatMap.mp ht
        rw [← sameRef_sound h (.term v) x (List.all_eq_true.mp same x hx)] at hm
        exact List.mem_singleton.mp hm
  · obtain ⟨c, hc, test⟩ := List.any_eq_true.mp known
    cases c <;> try contradiction
    simp only [Bool.and_eq_true, beq_iff_eq] at test
    obtain ⟨rfl, he⟩ := test
    have eq := same_values (BindingRef.values ρ.tVal ρ.rVal) (sameRef_sound h) he
    rw [List.flatMap_def, eq, ← List.flatMap_def]
    exact h _ hc

#print axioms coversRelation_sound

end Essence.BoundaryContract
