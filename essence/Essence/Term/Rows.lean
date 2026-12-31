module

/-! Index relations by the positions shared by several ordered selections.
    A column can concatenate any number of groups, including empty ones. -/

@[expose] public section
namespace Essence.Rows

universe u v
variable {α : Type u} {β : Type v}

/-- Read one position across all columns after checking their lengths. -/
def atIndex (cols : List (List α)) (i : Nat) : List α :=
  cols.filterMap fun c => c[i]?

def align (cols : List (List α)) : Option (List (List α)) :=
  let n := (cols.headD []).length
  if cols.all (fun c => c.length == n) then
    some ((List.range n).map (atIndex cols))
  else none

/-- A column is an ordered selection of groups. Reordering and repeated
    positions are allowed. The enclosing construction checks every index. -/
def column (groups : List (List α)) (indices : List Nat) : List α :=
  (indices.filterMap fun i => groups[i]?).flatten

/-- No columns denotes one relation on the whole concatenated sequence. -/
def make (cols : List (List Nat)) (groups : List (List α)) : Option (List (List α)) :=
  if cols.isEmpty then some [groups.flatten]
  else if cols.flatten.all (· < groups.length) then
    align (cols.map (column groups))
  else none

theorem column_cons {groups : List (List α)} {i : Nat} {xs : List α}
    (found : groups[i]? = some xs) (is : List Nat) :
    column groups (i :: is) = xs ++ column groups is := by
  simp [column, found]

theorem align_iff {cols rs : List (List α)} :
    align cols = some rs ↔
    (∀ c ∈ cols, c.length = (cols.headD []).length) ∧
      rs = (List.range (cols.headD []).length).map (atIndex cols) := by
  simp only [align, List.all_eq_true, beq_iff_eq]
  split
  · rename_i h
    rw [Option.some.injEq]
    exact ⟨fun eq => ⟨h, eq.symm⟩, fun v => v.2.symm⟩
  · rename_i h
    exact iff_of_false (by simp) (fun v => h v.1)

theorem atIndex_exact (cols : List (List α)) (i : Nat) (h : ∀ c ∈ cols, i < c.length) :
    (atIndex cols i).length = cols.length ∧
      ∀ j : Nat, (atIndex cols i)[j]? = cols[j]?.bind fun c : List α => c[i]? := by
  induction cols with
  | nil => simp [atIndex]
  | cons c cs ih =>
    obtain ⟨len, cells⟩ := ih fun t ht => h _ (List.mem_cons_of_mem _ ht)
    have read : atIndex (c :: cs) i = c[i]'(h c (by simp)) :: atIndex cs i := by
      simp [atIndex, List.getElem?_eq_getElem (h c (by simp))]
    rw [read]
    exact ⟨by simp [len], by
      rintro (_ | j)
      · simp [List.getElem?_eq_getElem (h c (by simp))]
      · simpa using cells j⟩

theorem align_map (f : α → β) (cols : List (List α)) :
    align (cols.map (List.map f)) = (align cols).map (List.map (List.map f)) := by
  have len : ((cols.map (List.map f)).headD []).length = (cols.headD []).length := by
    cases cols <;> simp
  have cell : atIndex (cols.map (List.map f)) = (List.map f) ∘ atIndex cols := by
    funext i
    simp [atIndex, List.filterMap_map, List.map_filterMap, Function.comp_def]
  simp only [align, len, List.all_map, Function.comp_def, List.length_map, cell]
  split <;> simp [List.map_map, Function.comp_def]

theorem column_map (f : α → β) (xs : List (List α)) :
    column (xs.map (List.map f)) = List.map f ∘ column xs := by
  funext indices
  simp [column, List.map_filterMap]

/-- The same incidence maps apply to SSA identities, type variables and values. -/
theorem make_map (f : α → β) (cols : List (List Nat)) (xs : List (List α)) :
    make cols (xs.map (List.map f)) = (make cols xs).map (List.map (List.map f)) := by
  simp only [make, List.length_map, column_map, ← List.map_map]
  split
  · simp
  split
  · exact align_map _ _
  · rfl

#print axioms align_iff
#print axioms atIndex_exact
#print axioms make_map

end Essence.Rows
