module

public import Essence.Composition.Dependency
public import Mathlib.Order.FixedPoints
public import Mathlib.Data.Set.BooleanAlgebra

/-! Availability of evidence is inductive. The values themselves need no order. -/

@[expose] public section
namespace Essence.Dependency

variable {V A : Type} [DecidableEq V]

private theorem smaller {x : V} {xs : List V} (h : x ∈ xs) : (xs.erase x).length < xs.length := by
  rw [List.length_erase_of_mem h]
  have := List.length_pos_of_mem h
  omega

/-- Disable the definitions outside the remaining domain. -/
def system (base : Set V) (rule : Set V →o Set V) (xs : List V) : Set V →o Set V where
  toFun s := {x | if x ∈ xs then x ∈ rule s else x ∈ base}
  monotone' := by
    intro s t h x hx
    simp only [Set.mem_ofPred_eq] at *
    by_cases mem : x ∈ xs <;> simp only [mem, ↓reduceIte] at hx ⊢
    · exact rule.monotone h hx
    · exact hx

theorem available (base : Set V) (rule : Set V →o Set V) (xs : List V) (x : V) :
    x ∈ (system base rule xs).lfp ↔
    if x ∈ xs then x ∈ rule (system base rule xs).lfp else x ∈ base := by
  exact Set.ext_iff.mp (system base rule xs).map_lfp.symm x

private theorem disable_le {xs : List V} {x : V} {base : Set V} (rule : Set V →o Set V)
    (nd : xs.Nodup) (absent : x ∉ base) :
    system base rule (xs.erase x) ≤ system base rule xs := by
  intro s y
  by_cases h : y = x
  · subst y; simp [system, nd.not_mem_erase, absent]
  · simp [system, List.mem_erase_of_ne h]

/-- An unavailable variable cannot be its own justification. -/
theorem eliminate {xs : List V} {x : V} {base : Set V} (rule : Set V →o Set V)
    (nd : xs.Nodup) (mem : x ∈ xs) (absent : x ∉ base) :
    x ∈ (system base rule xs).lfp ↔ x ∈ rule (system base rule (xs.erase x)).lfp := by
  let small := system base rule (xs.erase x)
  let full := system base rule xs
  have less : small ≤ full := disable_le rule nd absent
  have blocked : x ∉ small.lfp := by
    simp only [small, available base rule (xs.erase x) x, ite_eq_right nd.not_mem_erase, absent, not_false_eq_true]
  constructor
  · intro ok
    by_contra h
    have pre : full small.lfp ≤ small.lfp := by
      intro y hy
      rw [available base rule (xs.erase x) y]
      by_cases eq : y = x
      · subst y
        exact (h (by simpa [full, system, mem, small] using hy)).elim
      · simpa [full, small, system, List.mem_erase_of_ne eq] using hy
    exact blocked (full.lfp_le pre ok)
  · intro h
    rw [available, ite_eq_left mem]
    exact rule.monotone (OrderHom.lfp.monotone less) h

omit [DecidableEq V] in
private theorem iterate_le {f g : Set V →o Set V} (le : f ≤ g) (s : Set V) (k : Nat) :
    f^[k] s ≤ g^[k] s := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (le _).trans (g.monotone ih)

/-- Each round suffices for another distinct required definition.
    Eliminating one binder decreases the bound even in a cyclic system. -/
theorem finite_closure (base : Set V) (rule : Set V →o Set V) (xs : List V)
    (nd : xs.Nodup) (absent : ∀ x ∈ xs, x ∉ base) :
    (system base rule xs)^[xs.length] base = (system base rule xs).lfp := by
  let full := system base rule xs
  have low : base ≤ full.lfp := by
    intro x hx
    rw [available, ite_eq_right (fun h => absent x h hx)]
    exact hx
  apply le_antisymm
  · change full^[xs.length] base ≤ full.lfp
    generalize xs.length = k
    induction k with
    | zero => exact low
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (full.monotone ih).trans full.map_lfp.le
  · intro x ok
    by_cases hx : x ∈ xs
    · have ready := (eliminate rule nd hx (absent x hx)).mp ok
      let small := system base rule (xs.erase x)
      have le := disable_le rule nd (absent x hx)
      have ih := finite_closure base rule (xs.erase x) (nd.erase x)
        (fun y h => absent y (List.mem_of_mem_erase h))
      have sub : small.lfp ≤ full^[(xs.erase x).length] base :=
        ih.ge.trans (iterate_le le _ _)
      have len : xs.length = (xs.erase x).length + 1 := by
        rw [List.length_erase_of_mem hx]
        have := List.length_pos_of_mem hx
        omega
      rw [len, Function.iterate_succ_apply']
      simpa [full, system, hx] using rule.monotone sub ready
    · rw [available, ite_eq_right hx] at ok
      change x ∈ full^[xs.length] base
      generalize xs.length = k
      cases k with
      | zero => exact ok
      | succ k => rw [Function.iterate_succ_apply']; simpa [full, system, hx] using ok
termination_by xs.length
decreasing_by apply smaller; assumption

theorem exact_lfp (known : A → Prop) (a : V → A) (s : Step V A) (rule : Set V →o Set V)
    (step : ∀ x f, known (s x f) ↔ x ∈ rule {y | known (f y)})
    (xs : List V) (nd : xs.Nodup) (bottom : ∀ x ∈ xs, ¬ known (a x)) (x : V) :
    known (expand a s xs x) ↔ x ∈ (system {y | known (a y)} rule xs).lfp := by
  let init := {y | known (a y)}
  have sim (k : Nat) : {y | known (stage a s xs k y)} = (system init rule xs)^[k] init := by
    induction k with
    | zero => simp [init]
    | succ k ih =>
      rw [Function.iterate_succ_apply', ← ih]
      ext y
      by_cases h : y ∈ xs <;> simp [stage_succ, h, step, system, init]
  exact Set.ext_iff.mp ((sim xs.length).trans (finite_closure init rule xs nd bottom)) x

#print axioms finite_closure
#print axioms exact_lfp
#print axioms eliminate

end Essence.Dependency
