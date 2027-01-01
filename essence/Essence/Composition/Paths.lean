module

public import Essence.Composition.Closure
public import Mathlib.Logic.Relation

/-! Positive dependency paths distinguish feedback from a read that
    merely happens to occur in a pending equation. -/

@[expose] public section
namespace Essence.Dependency

variable {V : Type} [DecidableEq V]

def pathTable (xs : List V) (reads : V → List V) :=
  layers (fun _ => []) (fun x reach => (reads x ++ (reads x).flatMap reach).eraseDups) xs xs.length

def paths (xs : List V) (reads : V → List V) :=
  fetch (fun _ => []) (pathTable xs reads)

def predecessors (reads : V → List V) (v : V) : Set V →o Set V where
  toFun S := {x | v ∈ reads x ∨ ∃ y ∈ reads x, y ∈ S}
  monotone' := by
    rintro s t sub x (h | ⟨y, h, hy⟩)
    · exact .inl h
    · exact .inr ⟨y, h, sub hy⟩

def edge (xs : List V) (reads : V → List V) (x y : V) := x ∈ xs ∧ y ∈ reads x

theorem mem_paths {xs : List V} (nd : xs.Nodup) (reads : V → List V) (x v : V) :
    v ∈ paths xs reads x ↔ Relation.TransGen (edge xs reads) x v := by
  let rule := predecessors reads v
  let sys := system (∅ : Set V) rule xs
  have compute : v ∈ paths xs reads x ↔ x ∈ sys.lfp := by
    have none : (∅ : Set V) = { _y | v ∈ ([] : List V)} := by ext; simp
    unfold sys
    rw [none]
    refine exact_lfp (fun vs : List V => v ∈ vs) (fun _ => [])
      (fun y reach => (reads y ++ (reads y).flatMap reach).eraseDups) rule ?_ xs nd ?_ x
    · simp [rule, predecessors, List.mem_flatMap]
    · simp
  rw [compute]
  clear compute
  constructor
  · suffices sub : sys.lfp ≤ {y | Relation.TransGen (edge xs reads) y v} from fun h => sub h
    apply sys.lfp_le
    intro y hy
    by_cases h : y ∈ xs
    · simp [sys, rule, system, predecessors, h] at hy
      rcases hy with direct | ⟨z, step, tail⟩
      · exact Relation.TransGen.single ⟨h, direct⟩
      · exact Relation.TransGen.head ⟨h, step⟩ tail
    · simp [sys, system, h] at hy
  · intro path
    induction path using Relation.TransGen.head_induction_on with
    | single h => rw [available, ite_eq_left h.1]; exact .inl h.2
    | head h _ ih => rw [available, ite_eq_left h.1]; exact .inr ⟨_, h.2, ih⟩

#print axioms mem_paths

end Essence.Dependency
