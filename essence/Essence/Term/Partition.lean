module

public import Mathlib.Data.List.SplitLengths
import Mathlib.Data.List.Forall2
import Batteries.Data.List.Lemmas

/-! Preserve column boundaries when serializing an ordered selection. -/

namespace Essence.Rows

public theorem select_all (xs : List α) :
    (List.range xs.length).mapM (fun i => xs[i]?) = some xs := by
  rw [List.mapM_eq_some_iff_forall₂]
  exact List.forall₂_iff_get.mpr ⟨by simp, by simp⟩

/-- Cardinality of each original group's entire positional image. -/
@[expose] public def resegment (sizes widths : List Nat) :=
  (sizes.splitLengths widths).map List.sum

public theorem resegment_total (sizes widths : List Nat) (complete : sizes.sum = widths.length) :
    (resegment sizes widths).length = sizes.length ∧ (resegment sizes widths).sum = widths.sum := by
  simp [resegment, ← List.sum_flatten, List.flatten_splitLengths _ _ complete.ge]

private theorem rebuild (xs : List (List α)) :
    (xs.map List.length).splitLengths xs.flatten = xs := by
  induction xs <;> simp [*]

/-- Reading a transported partition is the same as replacing each
    occurrence inside its old group. This retains empty groups. -/
public theorem resegment_read (sizes : List Nat) (images : List (List α))
    (complete : sizes.sum = images.length) :
    (resegment sizes (images.map List.length)).splitLengths images.flatten =
      (sizes.splitLengths images).map List.flatten := by
  have mapped (ns : List Nat) (xs : List (List α)) :
      ns.splitLengths (xs.map List.length) = (ns.splitLengths xs).map (List.map List.length) := by
    induction ns generalizing xs <;> simp [*, ← List.map_take, ← List.map_drop]
  let pieces := (sizes.splitLengths images).map List.flatten
  have flat : pieces.flatten = images.flatten := by
    simp [pieces, ← List.flatten_flatten, List.flatten_splitLengths _ _ complete.ge]
  have sizes' : resegment sizes (images.map List.length) = pieces.map List.length := by
    simp [resegment, pieces, mapped, Function.comp_def, List.length_flatten]
  rw [sizes', ← flat]
  exact rebuild _

#print axioms resegment_read
#print axioms resegment_total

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
