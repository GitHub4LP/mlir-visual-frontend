module

public import Essence.Observation.Equations

/-! Derive sufficient public conditions for an output correspondence. -/

@[expose] public section

namespace Essence.Observation

open FirstOrder

variable {L : Language} {X Y M : Type}

namespace Laws

variable [∀ n, DecidableEq (L.Functions n)]

def congruent (test : L.Term X → L.Term X → Evidence (Premise L X)) :
    L.Term X → L.Term X → Evidence (Premise L X)
  | .func (l := m) f a, .func (l := n) g b =>
    if h : m = n then
      if (h ▸ f : L.Functions n) = g then
        Evidence.all (List.finRange m) fun i => test (a i) (b (Fin.cast h i))
      else .missing
    else .missing
  | _, _ => .missing

private theorem congruent_sound [L.Structure M]
    {test : L.Term X → L.Term X → Evidence (Premise L X)}
    (x : X → M) (ih : ∀ a b, (test a b).Valid (fun p => p.claim.Realize x) → a.realize x = b.realize x)
    {a b : L.Term X} (h : (congruent test a b).Valid (fun p => p.claim.Realize x)) :
    a.realize x = b.realize x := by
  cases a with
  | var => simp [congruent, Evidence.Valid] at h
  | @func m f args =>
    cases b with
    | var => simp [congruent, Evidence.Valid] at h
    | @func n g bs =>
      by_cases he : m = n
      · subst n
        by_cases eq : f = g
        · subst g
          simp [congruent] at h
          exact congrArg (Language.Structure.funMap f) (funext fun i => ih _ _ (h i))
        · simp [congruent, eq, Evidence.Valid] at h
      · simp [congruent, he, Evidence.Valid] at h

variable [DecidableEq X]

/-- Equality follows by identity, congruence, or a guarded equation at either root.
    Premises enter the result only for routes that reach the requested equation. -/
def explain (laws : Laws L) : Nat → L.Term X → L.Term X → Evidence (Premise L X)
  | 0, a, b => if a = b then .proved else .missing
  | k+1, a, b =>
    if a = b then .proved else
    let test := laws.explain k
    (congruent test a b).orElse fun _ =>
      (Evidence.any (laws.expand a) fun r =>
        r.condition.andThen fun _ => test r.rhs b).orElse fun _ =>
      Evidence.any (laws.expand b) fun r =>
        r.condition.andThen fun _ => test a r.rhs

theorem explain_sound {laws : Laws L} [L.Structure M] (valid : laws.Holds M)
    {k : Nat} {a b : L.Term X} (x : X → M)
    (ok : (laws.explain k a b).Valid (fun p => p.claim.Realize x)) :
    a.realize x = b.realize x := by
  induction k generalizing a b with
  | zero =>
    by_cases h : a = b
    · rw [h]
    · simp [explain, h, Evidence.Valid] at ok
  | succ k ih =>
    by_cases h : a = b
    · rw [h]
    simp only [explain, ite_eq_right h, Evidence.valid_orElse, Evidence.valid_any, Evidence.valid_andThen] at ok
    rcases ok with same | ⟨r, hr, guard, eq⟩ | ⟨r, hr, guard, eq⟩
    · exact congruent_sound x (fun _ _ => ih) same
    · exact (expand_sound valid hr x guard).trans (ih eq)
    · exact (ih eq).trans (expand_sound valid hr x guard).symm

def proves (laws : Laws L) (k : Nat) (a b : L.Term X) : Bool :=
  (laws.explain k a b).closed

theorem proves_sound {laws : Laws L} [L.Structure M] (valid : laws.Holds M)
    {k : Nat} {a b : L.Term X} (ok : laws.proves k a b = true) (x : X → M) :
    a.realize x = b.realize x :=
  explain_sound valid x (Evidence.valid_of_closed ok _)

end Laws

namespace Contract

variable [∀ n, DecidableEq (L.Functions n)] [DecidableEq X]

/-- Return the conditions on the public inputs sufficient for this output pair. -/
def explain (f : Contract L X Y) (laws : Laws L) (depth : Nat) (wireIn : X → X)
    (i j : Y) : Evidence (Premise L X) :=
  laws.explain depth ((f.output i).relabel wireIn) (f.output j)

theorem explain_sound {laws : Laws L} [L.Structure M] (valid : laws.Holds M)
    (f : Contract L X Y) (depth : Nat) (wireIn : X → X) (i j : Y) (x : X → M)
    (ok : (f.explain laws depth wireIn i j).Valid fun p => p.claim.Realize x) :
    f.eval (x ∘ wireIn) i = f.eval x j := by
  unfold explain at ok
  have eq := Laws.explain_sound valid x ok
  rwa [Language.Term.realize_relabel] at eq

/-- The Boolean query requires a proof with no outstanding premises. -/
def corresponds (f : Contract L X Y) (laws : Laws L) (depth : Nat) (wireIn : X → X)
    (i j : Y) : Bool :=
  (f.explain laws depth wireIn i j).closed

theorem corresponds_sound {laws : Laws L} [L.Structure M] (valid : laws.Holds M)
    (f : Contract L X Y) (depth : Nat) (wireIn : X → X) :
    f.Transports (M := M) (fun x x' => x' = x ∘ wireIn)
      (fun y y' => ∀ i j, f.corresponds laws depth wireIn i j = true → y' i = y j) := by
  rintro x _ rfl i j h
  exact f.explain_sound valid depth wireIn i j x (Evidence.valid_of_closed h _)

/-- Without additional equations, syntactic comparison is complete for all
    interpretations. Taking the terms themselves as observations separates
    any two different expressions. -/
theorem free_iff {L₀ : Language.{0,0}} [∀ n, DecidableEq (L₀.Functions n)]
    (f : Contract L₀ X Y) (wireIn : X → X) (i j : Y) :
    f.corresponds .empty 0 wireIn i j = true ↔
      ∀ (A : Type) [L₀.Structure A] (x : X → A), f.eval (x ∘ wireIn) i = f.eval x j := by
  have direct : f.corresponds .empty 0 wireIn i j = true ↔
      (f.output i).relabel wireIn = f.output j := by
    simp only [corresponds, explain, Laws.explain]
    split <;> simp_all [Evidence.closed]
  rw [direct]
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
