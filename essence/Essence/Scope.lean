module

public import Essence.Verdict

/-! A site can have a known lexical prefix while the outer context is still open. -/

@[expose] public section
namespace Essence

/-- Owners are read from a use outward. Layout paths run from the root inward. -/
structure UseScope where
  owners : List String := []
  layouts : List (Option String) := []
  deriving DecidableEq, Repr

def UseScope.enter (outer inner : UseScope) : UseScope :=
  ⟨inner.owners ++ outer.owners, outer.layouts ++ inner.layouts⟩

/-- Existential membership over the first position or the entire path. -/
structure PathTest (α : Type) where
  first : Bool
  allowed : List α
  deriving DecidableEq, Repr

namespace PathTest

variable {α : Type} [DecidableEq α] (q : PathTest α) (xs : List α) (closed : Bool)

def holds : Bool :=
  (if q.first then xs.take 1 else xs).any q.allowed.contains

def check : Verdict :=
  if q.holds xs then .accept
  else if closed || q.allowed.isEmpty || (q.first && !xs.isEmpty) then .reject
  else .unknown

/-- A positive witness in the visible prefix survives every extension. -/
theorem accept_iff :
    q.check xs closed = .accept ↔
      ∀ tail, (closed = true → tail = []) → q.holds (xs ++ tail) = true := by
  have yes : q.check xs closed = .accept ↔ q.holds xs = true := by
    unfold check
    split <;> simp_all
    split <;> simp
  rw [yes]
  constructor
  · intro h tail _
    cases q with
    | mk first allowed =>
      cases first <;> cases xs <;> simp [holds, List.any_append] at h ⊢ <;> grind
  · intro h
    simpa using h [] (fun _ => rfl)

/-- A negative answer rules out even an arbitrarily chosen outer context. -/
theorem reject_iff :
    q.check xs closed = .reject ↔
      ∀ tail, (closed = true → tail = []) → q.holds (xs ++ tail) = false := by
  constructor
  · intro h tail ok
    cases closed
    · cases q with
      | mk first allowed =>
        cases first <;> cases xs <;> cases allowed <;> simp [check, holds] at h ⊢ <;> grind
    · rw [ok rfl, List.append_nil]
      unfold check at h
      split at h <;> simp_all
  · intro h
    have miss : q.holds xs = false := by simpa using h [] (fun _ => rfl)
    simp only [check, miss, Bool.false_eq_true, ↓reduceIte]
    cases closed
    · cases q with
      | mk first allowed =>
        cases allowed with
        | nil => simp
        | cons a rest =>
          have bad := h [a] (by simp)
          cases first <;> cases xs <;> simp [holds, List.any_append] at bad ⊢
    · simp

/-- Tests on an unbound first position must share the same choice. -/
def headDomain (q : PathTest α) (xs : List α) :=
  if q.first && xs.isEmpty then some q.allowed else none

def compatible (domains : List (List α)) : Bool :=
  match domains with
  | [] => true
  | d :: ds => d.any fun a => ds.all fun t => t.contains a

theorem compatible_iff [Inhabited α] (ds : List (List α)) :
    compatible ds = true ↔ ∃ a : α, ∀ d ∈ ds, a ∈ d := by
  cases ds with
  | nil => simp [compatible]
  | cons d ds => simp [compatible, List.any_eq_true, List.all_eq_true]

theorem head_mem [Inhabited α] {tail domain : List α}
    (h : q.holds (xs ++ tail) = true) (hd : q.headDomain xs = some domain) :
    tail.headD default ∈ domain := by
  simp [headDomain] at hd
  obtain ⟨⟨first, rfl⟩, rfl⟩ := hd
  cases tail <;> simp [holds, first] at h ⊢
  exact h

/-- Every remaining existential search can be witnessed farther out.
    A single suffix can include the alternatives of every test. -/
theorem extend (a : α) (rest : List α)
    (head : ∀ d, q.headDomain xs = some d → a ∈ d)
    (cover : q.allowed ⊆ rest) (ok : q.check xs false ≠ .reject) :
    q.holds (xs ++ a :: rest) = true := by
  cases q with
  | mk first allowed =>
    cases first
    · cases allowed with
      | nil => simp [check, holds] at ok
      | cons b bs =>
        simp only [holds, Bool.false_eq_true, ↓reduceIte, List.any_eq_true, List.contains_iff_mem]
        exact ⟨b, List.mem_append_right _ (List.mem_cons_of_mem _ (cover (by simp))), by simp⟩
    · cases xs with
      | nil => simpa [holds] using head allowed (by simp [headDomain])
      | cons b bs => simpa [check, holds] using ok

#print axioms compatible_iff
#print axioms head_mem
#print axioms extend

#print axioms accept_iff
#print axioms reject_iff

end PathTest
end Essence
