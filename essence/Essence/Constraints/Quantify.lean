module

public import Essence.Term.Semantics
import Essence.Term.Append

@[expose] public section

/-! Quantification over selected bindings or tuples, including opaque checks. -/

namespace Essence.Formula

variable {α : Type}

def every (xs : List α) (test : α → Formula) : Formula :=
  xs.foldr (fun x rest => (test x).append rest) .empty

theorem accepts_every (xs : List α) (test : α → Formula) (o : ExtOracle) (ρ : Env) :
    (every xs test).Accepts o ρ ↔ ∀ x ∈ xs, (test x).Accepts o ρ := by
  induction xs with
  | nil => simp [every, empty, Accepts, satCore, evalOpaques]
  | cons x xs ih =>
    change ((test x).append (every xs test)).Accepts o ρ ↔ _
    simp [append_accepts_iff, ih]

theorem rejects_every (xs : List α) (test : α → Formula) (o : ExtOracle) (ρ : Env) :
    (every xs test).Rejects o ρ ↔ ∃ x ∈ xs, (test x).Rejects o ρ := by
  induction xs with
  | nil => simp [every, empty, Rejects, satCore, evalOpaques]
  | cons x xs ih =>
    change ((test x).append (every xs test)).Rejects o ρ ↔ _
    simp [append_rejects_iff, ih]

def pairs (test : α → α → Formula) : List α → Formula
  | [] => .empty
  | x :: xs => (every xs (test x)).append (pairs test xs)

theorem accepts_pairs (test : α → α → Formula) (xs : List α) (o : ExtOracle) (ρ : Env) :
    (pairs test xs).Accepts o ρ ↔ xs.Pairwise (fun x y => (test x y).Accepts o ρ) := by
  induction xs <;> simp [pairs, append_accepts_iff, accepts_every, List.pairwise_cons, *]
  simp [empty, Accepts, satCore, evalOpaques]

theorem possible_pairs (test : α → α → Formula) (xs : List α) (o : ExtOracle) (ρ : Env) :
    ¬ (pairs test xs).Rejects o ρ ↔ xs.Pairwise (fun x y => ¬ (test x y).Rejects o ρ) := by
  induction xs <;> simp [pairs, append_rejects_iff, rejects_every, List.pairwise_cons, *, not_or]
  simp [empty, Rejects, satCore, evalOpaques]

theorem anchor_iff (R : α → α → Prop) :
    (∀ (a : α) (xs : List α), (a :: xs).Pairwise R ↔ ∀ b ∈ xs, R a b) ↔
      ∀ a b c, R a b → R a c → R b c := by
  constructor
  · intro h a b c ab ac
    have abc := (h a [b, c]).mpr (by simp [ab, ac])
    exact (List.pairwise_cons.mp (List.pairwise_cons.mp abc).2).1 c (by simp)
  · intro h a xs
    rw [List.pairwise_cons]
    exact ⟨And.left, fun each => ⟨each, List.pairwise_of_forall_mem_list fun b hb c hc =>
      h a b c (each b hb) (each c hc)⟩⟩

/-- Exactly when a linear comparison against one anchor preserves both decisions. -/
theorem anchor_exact (test : α → α → Formula) (o : ExtOracle) (ρ : Env) :
    (∀ a xs, ((pairs test (a :: xs)).Accepts o ρ ↔ (every xs (test a)).Accepts o ρ) ∧
      ((pairs test (a :: xs)).Rejects o ρ ↔ (every xs (test a)).Rejects o ρ)) ↔
    (∀ a b c, (test a b).Accepts o ρ → (test a c).Accepts o ρ → (test b c).Accepts o ρ) ∧
    (∀ a b c, ¬ (test a b).Rejects o ρ → ¬ (test a c).Rejects o ρ → ¬ (test b c).Rejects o ρ) := by
  have dual (p q : Prop) : (p ↔ q) ↔ (¬ p ↔ ¬ q) := by grind
  have reject (a : α) (xs : List α) :
      ((pairs test (a :: xs)).Rejects o ρ ↔ (every xs (test a)).Rejects o ρ) ↔
        ((a :: xs).Pairwise (fun b c => ¬ (test b c).Rejects o ρ) ↔
          ∀ b ∈ xs, ¬ (test a b).Rejects o ρ) := by
    rw [dual ((pairs test (a :: xs)).Rejects o ρ), possible_pairs, rejects_every]
    simp
  simp only [reject, accepts_pairs, accepts_every, forall_and]
  exact and_congr (anchor_iff _) (anchor_iff _)

#print axioms accepts_every
#print axioms rejects_every
#print axioms accepts_pairs
#print axioms possible_pairs
#print axioms anchor_exact

end Essence.Formula
