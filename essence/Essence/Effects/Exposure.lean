module

/-! Finite support of an observation. Columns list the private sources
    visible from each public position. The source names never cross the cut. -/

@[expose] public section
namespace Essence

structure Exposure where
  widths : List Nat
  positions : List Nat
  /-- Positions guaranteed to name this resource on every exit. -/
  owners : List Nat := []
  deriving Repr, DecidableEq

namespace Exposure

def valid (e : Exposure) : Bool :=
  !e.positions.isEmpty && e.positions.all (· < e.widths.sum) &&
    e.owners.all e.positions.contains

variable {α β : Type}

variable [DecidableEq α] in

/-- Pull a set of origins back to all public observations which can reach it. -/
def support (reads : List (List α)) (targets : List α) : List Nat :=
  reads.zipIdx.filterMap fun (xs, i) => if xs.any targets.contains then some i else none

theorem mem_support [DecidableEq α] {reads : List (List α)} {targets : List α} {i : Nat} :
    i ∈ support reads targets ↔
      ∃ xs, reads[i]? = some xs ∧ ∃ x ∈ xs, x ∈ targets := by
  simp only [support, List.mem_filterMap, List.mem_zipIdx_iff_getElem?, List.any_eq_true,
    List.contains_iff_mem, Prod.exists]
  constructor
  · rintro ⟨xs, n, mem, h⟩
    split at h <;> try contradiction
    exact ⟨xs, by simpa only [Option.some.inj h] using mem, by assumption⟩
  · rintro ⟨xs, mem, hit⟩
    exact ⟨xs, i, mem, by simp [hit]⟩

def read (indices : List Nat) (values : List α) := indices.filterMap (values[·]?)

theorem mem_read {indices : List Nat} {values : List α} {a : α} :
    a ∈ read indices values ↔ ∃ i ∈ indices, values[i]? = some a :=
  List.mem_filterMap

/-- Read the outer indices first, or compose the columns and hide the
    intermediate positions. Both produce the same public support. -/
theorem compose [DecidableEq α] (outer : List (List Nat)) (inner : List (List α)) (targets : List α) :
    support (outer.map fun is => (read is inner).flatten) targets =
      support outer (support inner targets) := by
  have hit (is : List Nat) :
      (read is inner).flatten.any targets.contains = is.any (support inner targets).contains := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, List.contains_iff_mem, List.mem_flatten, mem_read, mem_support]
    grind
  rw [support, support, List.zipIdx_map, List.filterMap_map]
  congr 1
  funext a
  change (if (read a.1 inner).flatten.any targets.contains then some a.2 else none) =
    (if a.1.any (support inner targets).contains then some a.2 else none)
  rw [hit]

theorem read_map (indices : List Nat) (values : List α) (f : α → β) :
    read indices (values.map f) = (read indices values).map f := by
  simp [read, List.map_filterMap]

#print axioms mem_support
#print axioms compose
#print axioms read_map

end Exposure
end Essence
