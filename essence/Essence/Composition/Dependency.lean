module

public import Mathlib.Data.List.Perm.Basic

/-! Tabulate equations by identity. Each round reads the complete previous
    table, independently of storage order and the number of paths to a value. -/

@[expose] public section
namespace Essence.Dependency

variable {V A B : Type} [DecidableEq V]

abbrev Step (V A : Type) := V → (V → A) → A

def fetch (base : V → A) (cache : List (V × A)) (x : V) :=
  match cache.lookup x with
  | some a => a
  | none => base x

theorem fetch_map (base f : V → A) (xs : List V) (x : V) :
    fetch base (xs.map fun y => (y, f y)) x = if x ∈ xs then f x else base x := by
  induction xs with
  | nil => simp [fetch]
  | cons y ys ih =>
    by_cases eq : x = y
    · simp [fetch, eq]
    · have miss : (x == y) = false := Bool.eq_false_iff.mpr (fun h => eq (beq_iff_eq.mp h))
      simpa [fetch, List.lookup_cons, miss, eq] using ih

def layers (base : V → A) (s : Step V A) (xs : List V) : Nat → List (V × A)
  | 0 => []
  | k + 1 =>
    let prev := layers base s xs k
    xs.map fun x => (x, s x (fetch base prev))

def stage (base : V → A) (s : Step V A) (xs : List V) (k : Nat) :=
  fetch base (layers base s xs k)

@[simp] theorem stage_zero (base : V → A) (s : Step V A) (xs : List V) :
    stage base s xs 0 = base := by funext x; simp [stage, layers, fetch]

theorem stage_succ (base : V → A) (s : Step V A) (xs : List V) (k : Nat) (x : V) :
    stage base s xs (k + 1) x = if x ∈ xs then s x (stage base s xs k) else base x := by
  rw [stage, layers]
  exact fetch_map base (fun y => s y (stage base s xs k)) xs x

def expand (base : V → A) (s : Step V A) (xs : List V) := stage base s xs xs.length

theorem perm (base : V → A) (s : Step V A) {xs ys : List V} (p : xs.Perm ys) :
    expand base s xs = expand base s ys := by
  unfold expand
  rw [p.length_eq]
  generalize ys.length = k
  induction k with
  | zero => simp
  | succ k ih =>
    funext x
    simp only [stage_succ, p.mem_iff, ih]

theorem map (g : A → B) (a : V → A) (b : V → B) (s : Step V A) (t : Step V B)
    (seed : ∀ x, g (a x) = b x) (step : ∀ x f, g (s x f) = t x (g ∘ f))
    (xs : List V) (x : V) : g (expand a s xs x) = expand b t xs x := by
  unfold expand
  generalize xs.length = k
  induction k generalizing x with
  | zero => simp [seed]
  | succ k ih =>
    have eq : g ∘ stage a s xs k = stage b t xs k := funext ih
    simp only [stage_succ, apply_ite g, step, eq, seed]

theorem invariant (P : V → A → Prop) (a : V → A) (s : Step V A)
    (seed : ∀ x, P x (a x)) (step : ∀ x f, (∀ y, P y (f y)) → P x (s x f))
    (xs : List V) (x : V) : P x (expand a s xs x) := by
  unfold expand
  generalize xs.length = k
  induction k generalizing x with
  | zero => simpa using seed x
  | succ k ih =>
    rw [stage_succ]
    split
    · exact step _ _ ih
    · exact seed _

#print axioms perm
#print axioms map
#print axioms invariant

end Essence.Dependency
