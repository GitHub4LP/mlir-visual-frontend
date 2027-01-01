module

/-! A call forwards contiguous operand and result ranges. A symbol
    reference alone supplies neither range nor a type equality law. -/

@[expose] public section
namespace Essence

structure Span where
  start : Nat
  count : Nat
  deriving DecidableEq, Repr

namespace Span

def fits (s : Span) (n : Nat) := s.start + s.count ≤ n

instance (s : Span) (n : Nat) : Decidable (s.fits n) := inferInstanceAs (Decidable (s.start + s.count ≤ n))

def select (s : Span) (xs : List α) := (xs.drop s.start).take s.count

theorem length (s : Span) {xs : List α} (h : s.fits xs.length) :
    (s.select xs).length = s.count := by
  unfold fits at h
  simp [select]; omega

theorem select_map (s : Span) (f : α → β) (xs : List α) :
    s.select (xs.map f) = (s.select xs).map f := by
  simp [select, List.map_take, List.map_drop]

def replace (s : Span) (xs ys : List α) :=
  xs.take s.start ++ ys ++ xs.drop (s.start + s.count)

def resize (s : Span) (k : Nat) := { s with count := k }

theorem replace_select (s : Span) {xs : List α} :
    s.replace xs (s.select xs) = xs := by
  rw [replace, select, ← List.drop_drop, List.append_assoc, List.take_append_drop, List.take_append_drop]

theorem select_replace (s : Span) {xs : List α} (ok : s.fits xs.length) (ys : List α) :
    (s.resize ys.length).select (s.replace xs ys) = ys := by
  unfold fits at ok
  have len : (xs.take s.start).length = s.start := by simp; omega
  simp only [resize, select, replace, List.append_assoc]
  rw [List.drop_append_of_le_length (by omega : s.start ≤ (xs.take s.start).length)]
  simp [List.drop_take_self]

#print axioms select_map
#print axioms replace_select
#print axioms select_replace

end Span

structure Forwarded where
  args : Span
  results : Span
  deriving DecidableEq, Repr

def Forwarded.arity (f : Forwarded) := (f.args.count, f.results.count)

/-- The field identifies a use in the declaration. An SSA target
    identifies a value through an operand position. -/
inductive Invocation where
  | pending
  | direct (field : String) (ports : Forwarded)
  | indirect (operand : Nat) (ports : Forwarded)
  deriving DecidableEq, Repr

def Invocation.fits (args results : Nat) (fields : List String) : Invocation → Bool
  | .pending => true
  | .direct key f =>
    fields.count key == 1 && f.args.fits args && f.results.fits results
  | .indirect i f =>
    i < args && f.args.fits args && f.results.fits results

def Invocation.direct? (field : String) : Invocation → Option Forwarded
  | .direct key f => if field == key then some f else none
  | _ => none

end Essence
