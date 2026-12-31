module

import Mathlib.Data.List.SplitLengths

/-! Preserve column boundaries when serializing an ordered selection. -/

namespace Essence.Rows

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
