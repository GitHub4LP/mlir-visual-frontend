module

public import Essence.Observation.Program

/-! Evaluate a list of local applications in any algebra. The input
    positions are fixed. Each row appends an ordered tuple of results. -/

public section

namespace Essence.Observation.Circuit

open FirstOrder

variable {A B M : Type} {n m k : Nat}

private def arguments (n : Nat) (xs : List A) (positions : List Nat) :=
  (selection n xs.length positions).map fun pick => xs.get ∘ pick

private theorem arguments_map (g : A → B) (xs : List A) (ps : List Nat) :
    arguments n (xs.map g) ps = (arguments n xs ps).map (g ∘ ·) := by
  simp only [arguments, selection, List.length_map]
  split <;> simp [Function.comp_def]

def run (f : (Fin n → A) → Fin m → A) : List (List Nat) → List A → Option (List A)
  | [], xs => some xs
  | ps :: rest, xs => do
    let args ← arguments n xs ps
    run f rest (xs ++ List.ofFn (f args))

theorem run_map (f : (Fin n → A) → Fin m → A) (h : (Fin n → B) → Fin m → B)
    (g : A → B) (hom : ∀ xs, h (g ∘ xs) = g ∘ f xs) (calls : List (List Nat)) (xs : List A) :
    run h calls (xs.map g) = (run f calls xs).map (List.map g) := by
  induction calls generalizing xs with
  | nil => rfl
  | cons ps rest ih =>
    rw [run, run, arguments_map]
    cases arguments n xs ps with
    | none => rfl
    | some args =>
      simpa only [Option.map_some, Option.bind_eq_bind, Option.bind_some, hom, List.map_append,
        List.map_ofFn] using ih (xs ++ List.ofFn (f args))

abbrev width (s : OpSchema) (e : EquationSpec) := e.count + (fields s).length

private def readPair (e : EquationSpec) (xs : Option (List A)) : Option (A × A) := do
  let terms ← xs
  return (← terms[e.lhs]?, ← terms[e.rhs]?)

private theorem readPair_map (e : EquationSpec) (xs : Option (List A)) (ys : Option (List B))
    (g : A → B) (h : ys = xs.map (List.map g)) :
    readPair e ys = (readPair e xs).map (Prod.map g g) := by
  subst ys
  cases xs with
  | none => rfl
  | some xs =>
    simp only [readPair, Option.map_some, Option.bind_eq_bind, Option.bind_some, List.getElem?_map]
    cases xs[e.lhs]? <;> cases xs[e.rhs]? <;> rfl

def pair (s : OpSchema) (e : EquationSpec) (op : Algebra signature A) (x : Fin (width s e) → A) :
    Option (A × A) := do
  let k := (fields s).length
  let first := fun i : Fin e.count => x (Fin.castAdd k i)
  let fixed := fun i : Fin k => x (Fin.natAdd e.count i)
  let f := fun args j => op (Symbol.ofSchema s e.inputs e.outputs j) (Fin.append args fixed)
  readPair e (run f e.calls (List.ofFn first))

def terms (s : OpSchema) (e : EquationSpec) :
    Option (signature.Term (Fin (width s e)) × signature.Term (Fin (width s e))) :=
  pair s e (fun f args => .func f args) .var

theorem pair_map (s : OpSchema) (e : EquationSpec) (op : Algebra signature A) (x : Fin (width s e) → A)
    (op' : Algebra signature B) (g : A → B)
    (hom : ∀ {l} (f : signature.Functions l) args, op' f (g ∘ args) = g (op f args)) :
    pair s e op' (g ∘ x) = (pair s e op x).map (Prod.map g g) := by
  have fixed {n k : Nat} (ys : Fin n → A) (zs : Fin k → A) :
      Fin.append (g ∘ ys) (g ∘ zs) = g ∘ Fin.append ys zs := by
    funext i
    cases i using Fin.addCases <;> simp
  let p := fun i : Fin (fields s).length => x (Fin.natAdd e.count i)
  let f := fun args j => op (Symbol.ofSchema s e.inputs e.outputs j) (Fin.append args p)
  let h := fun args j => op' (Symbol.ofSchema s e.inputs e.outputs j) (Fin.append args (g ∘ p))
  have comm (args) : h (g ∘ args) = g ∘ f args := by
    funext j
    unfold h
    rw [fixed, hom]
    rfl
  let start := fun i : Fin e.count => x (Fin.castAdd (fields s).length i)
  have eq := run_map f h g comm e.calls (List.ofFn start)
  rw [List.map_ofFn] at eq
  exact readPair_map e _ _ g eq

theorem terms_realize [signature.Structure M] {s : OpSchema} {e : EquationSpec} {u v}
    (ok : terms s e = some (u,v)) (x : Fin (width s e) → M) :
    pair s e model x = some (u.realize x, v.realize x) := by
  unfold terms at ok
  have eq := pair_map s e (A := signature.Term (Fin (width s e)))
    (fun f args => .func f args) .var model (fun t => t.realize x) (by intros; rfl)
  rw [ok] at eq
  exact eq

#print axioms run_map
#print axioms terms_realize

end Essence.Observation.Circuit
