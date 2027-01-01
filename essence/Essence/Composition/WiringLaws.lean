module

public import Batteries.Data.List.Basic
import Mathlib.Data.List.Forall2

/-! Ordered observations can be related by index or by a pointwise
    relation on lists. Concatenation preserves the cut between groups. -/

public section
namespace Essence.Wiring

variable {α β : Type} {ts : List α} {xs ys : List β} {R : α → β → Prop}

theorem aligned_iff :
    (ts.length = xs.length ∧ ∀ p ∈ xs.zipIdx, ∃ t, ts[p.2]? = some t ∧ R t p.1) ↔
      List.Forall₂ R ts xs := by
  rw [List.forall₂_iff_get]
  refine and_congr_right fun len => ?_
  constructor
  · intro h i ht hx
    obtain ⟨t, same, ok⟩ := h (xs[i], i) (List.mem_zipIdx_iff_getElem?.mpr
      (List.getElem?_eq_getElem hx))
    change ts[i]? = some t at same
    rw [List.getElem?_eq_getElem ht] at same
    cases same
    exact ok
  · rintro h ⟨e, i⟩ mem
    have found : xs[i]? = some e := List.mem_zipIdx_iff_getElem?.mp mem
    obtain ⟨hx, rfl⟩ := List.getElem?_eq_some_iff.mp found
    have ht : i < ts.length := by omega
    exact ⟨_, List.getElem?_eq_getElem ht, h i ht hx⟩

theorem aligned_append :
    List.Forall₂ R ts (xs ++ ys) ↔
      ∃ us vs, ts = us ++ vs ∧ List.Forall₂ R us xs ∧ List.Forall₂ R vs ys := by
  constructor
  · intro read
    exact ⟨ts.take xs.length, ts.drop xs.length, (List.take_append_drop ..).symm,
      List.forall₂_take_append ts xs ys read, List.forall₂_drop_append ts xs ys read⟩
  · rintro ⟨us, vs, rfl, left, right⟩
    exact List.rel_append left right

#print axioms aligned_iff
#print axioms aligned_append

end Essence.Wiring
