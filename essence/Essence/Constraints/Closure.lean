module

public import Essence.Constraints.Equality
public import Mathlib.Logic.Relation

/-! Exact characterization of the executable equality test on explicit equations. -/

public section

namespace Essence.Equations

theorem linked_iff (es : Edges) (x y : VarId) :
    linked es x y = true ↔ Relation.EqvGen (fun u v => (u, v) ∈ es) x y := by
  constructor
  · intro h
    exact Quot.eqvGen_exact (linked_sound (Quot.mk (fun u v => (u,v) ∈ es))
      (fun _ _ e => Quot.sound e) h)
  · intro h
    simp only [linked, Bool.or_eq_true, List.contains_iff_mem, mem_computeEscapingValues_iff]
    right
    have path : ∀ a b, Relation.EqvGen (fun u v => (u, v) ∈ es) a b →
        (Escapes (symmetric es) [x] a ↔ Escapes (symmetric es) [x] b) := by
      intro a b e
      induction e with
      | rel a b hab =>
        exact ⟨.step (List.mem_append_left _ hab), .step (List.mem_append_right _
          (List.mem_map.mpr ⟨(a,b), hab, rfl⟩))⟩
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ l r => exact l.trans r
    exact (path _ _ h).mp (.seed (by simp))

#print axioms linked_iff

end Essence.Equations
