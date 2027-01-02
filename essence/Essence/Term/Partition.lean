module

import Mathlib.Data.List.SplitLengths
import Mathlib.Data.List.Forall2
import Batteries.Data.List.Lemmas

/-! Preserve column boundaries when serializing an ordered selection. -/

namespace Essence.Rows

public theorem select_all (xs : List α) :
    (List.range xs.length).mapM (fun i => xs[i]?) = some xs := by
  rw [List.mapM_eq_some_iff_forall₂]
  exact List.forall₂_iff_get.mpr ⟨by simp, by simp⟩

public def positions (widths : List Nat) :=
  widths.splitLengths (List.range widths.sum)

public theorem positions_complete (widths : List Nat) :
    (positions widths).flatten = List.range widths.sum ∧
      (positions widths).map List.length = widths := by
  unfold positions
  constructor
  · apply List.flatten_splitLengths
    simp
  · apply List.map_splitLengths_length
    simp

#print axioms positions_complete

end Essence.Rows
