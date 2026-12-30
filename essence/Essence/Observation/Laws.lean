module

public import Essence.Observation.Contract

/-! Checking consequences of local equations on symbolic contracts. -/

@[expose] public section

namespace Essence.Observation

open FirstOrder

variable {L : Language} {X Y M : Type}

/-- A declaration can supply equations f(x₀,…,xₙ) = t(x₀,…,xₙ).
    Right sides may duplicate, discard or transform arguments. -/
structure Laws (L : Language) where
  alternatives : ∀ {n}, L.Functions n → List (L.Term (Fin n))

namespace Laws

def Holds (laws : Laws L) (M : Type) [L.Structure M] : Prop :=
  ∀ {n} (f : L.Functions n) (t), t ∈ laws.alternatives f →
    ∀ x : Fin n → M, Language.Structure.funMap f x = t.realize x

def empty : Laws L := ⟨fun _ => []⟩

/-- Extend only this theory. No registration changes the ambient Lean context. -/
def add [∀ n, DecidableEq (L.Functions n)] (laws : Laws L) {n}
    (symbol : L.Functions n) (rhs : L.Term (Fin n)) : Laws L where
  alternatives {m} f :=
    if h : n = m then
      if (h ▸ symbol : L.Functions m) = f then (h ▸ rhs) :: laws.alternatives f
      else laws.alternatives f
    else laws.alternatives f

theorem holds_add [∀ n, DecidableEq (L.Functions n)] [L.Structure M]
    {laws : Laws L} {n} {f : L.Functions n} {rhs : L.Term (Fin n)}
    (base : laws.Holds M) (law : ∀ x : Fin n → M, Language.Structure.funMap f x = rhs.realize x) :
    (laws.add f rhs).Holds M := by
  intro m g t mem
  by_cases h : n = m
  · subst m
    by_cases eq : f = g
    · subst g
      simp only [add, ↓reduceDIte, ↓reduceIte, List.mem_cons] at mem
      rcases mem with rfl | mem
      · exact law
      · exact base _ _ mem
    · exact base _ _ (by simpa [add, eq] using mem)
  · exact base _ _ (by simpa [add, h] using mem)

def expand (laws : Laws L) : L.Term X → List (L.Term X)
  | .var _ => []
  | .func f args => (laws.alternatives f).map (·.subst args)

theorem expand_sound {laws : Laws L} [L.Structure M] (h : laws.Holds M)
    {a b : L.Term X} (step : b ∈ laws.expand a) (x : X → M) :
    a.realize x = b.realize x := by
  cases a with
  | var => simp [expand] at step
  | func f args =>
    obtain ⟨t, mem, rfl⟩ := List.mem_map.mp step
    rw [Language.Term.realize_subst]
    exact h f t mem _

variable [∀ n, DecidableEq (L.Functions n)]

def congruent (test : L.Term X → L.Term X → Bool) : L.Term X → L.Term X → Bool
  | .func (l := m) f a, .func (l := n) g b =>
    if h : m = n then
      decide (h ▸ f = g) && decide (∀ i, test (a i) (b (Fin.cast h i)) = true)
    else false
  | _, _ => false

private theorem congruent_sound [L.Structure M] {test : L.Term X → L.Term X → Bool}
    (x : X → M) (ih : ∀ a b, test a b = true → a.realize x = b.realize x)
    {a b : L.Term X} (h : congruent test a b = true) : a.realize x = b.realize x := by
  cases a with
  | var => simp [congruent] at h
  | @func m f args =>
    cases b with
    | var => simp [congruent] at h
    | @func n g bs =>
      by_cases he : m = n
      · subst n
        simp only [congruent, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨rfl, same⟩ := h
        exact congrArg (Language.Structure.funMap f) (funext fun i => ih _ _ (same i))
      · simp [congruent, he] at h

variable [DecidableEq X]

/-- Bounded search. Failure supplies no evidence against the equation. -/
def proves (laws : Laws L) : Nat → L.Term X → L.Term X → Bool
  | 0, a, b => decide (a = b)
  | k+1, a, b =>
    let test := laws.proves k
    decide (a = b) || congruent test a b ||
      (laws.expand a).any (test · b) || (laws.expand b).any (test a ·)

theorem proves_sound {laws : Laws L} [L.Structure M] (valid : laws.Holds M)
    {k : Nat} {a b : L.Term X} (ok : laws.proves k a b = true) (x : X → M) :
    a.realize x = b.realize x := by
  induction k generalizing a b with
  | zero => rw [show a = b by simpa [proves] using ok]
  | succ k ih =>
    simp only [proves, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at ok
    rcases ok with ((rfl | h) | ⟨c, hc, eq⟩) | ⟨c, hc, eq⟩
    · rfl
    · exact congruent_sound x (fun _ _ => ih) h
    · exact (expand_sound valid hc x).trans (ih eq)
    · exact (ih eq).trans (expand_sound valid hc x).symm

end Laws

namespace Contract

variable [∀ n, DecidableEq (L.Functions n)] [DecidableEq X]

/-- Infer which outputs coincide when one input tuple is obtained from the
    other by a supplied wiring. The correspondence need not be bijective. -/
def corresponds (f : Contract L X Y) (laws : Laws L) (depth : Nat) (wireIn : X → X)
    (i j : Y) : Bool :=
  laws.proves depth ((f.output i).relabel wireIn) (f.output j)

theorem corresponds_sound {laws : Laws L} [L.Structure M] (valid : laws.Holds M)
    (f : Contract L X Y) (depth : Nat) (wireIn : X → X) :
    f.Transports (M := M) (fun x x' => x' = x ∘ wireIn)
      (fun y y' => ∀ i j, f.corresponds laws depth wireIn i j = true → y' i = y j) := by
  rintro x _ rfl i j h
  unfold corresponds at h
  have eq := Laws.proves_sound valid h x
  rwa [Language.Term.realize_relabel] at eq

/-- Without additional equations, syntactic comparison is complete for all
    interpretations. Taking the terms themselves as observations separates
    any two different expressions. -/
theorem free_iff {L₀ : Language.{0,0}} [∀ n, DecidableEq (L₀.Functions n)]
    (f : Contract L₀ X Y) (wireIn : X → X) (i j : Y) :
    f.corresponds .empty 0 wireIn i j = true ↔
      ∀ (A : Type) [L₀.Structure A] (x : X → A), f.eval (x ∘ wireIn) i = f.eval x j := by
  simp only [corresponds, Laws.proves, decide_eq_true_eq]
  constructor
  · intro eq A inst x
    simpa only [eval, Language.Term.realize_relabel] using
      congrArg (fun t : L₀.Term X => t.realize x) eq
  · intro h
    let _ : L₀.Structure (L₀.Term X) :=
      { funMap := fun symbol args => .func symbol args, RelMap := fun _ _ => False }
    have free (t : L₀.Term X) : t.realize (fun i => Language.Term.var (L := L₀) i) = t := by
      induction t with
      | var => rfl
      | func symbol args ih =>
        rw [Language.Term.realize_func]
        exact congrArg (Language.Term.func symbol) (funext ih)
    have eq := h (L₀.Term X) (fun i => .var i)
    unfold eval at eq
    rw [← Language.Term.realize_relabel, free, free] at eq
    exact eq

end Contract
end Essence.Observation
