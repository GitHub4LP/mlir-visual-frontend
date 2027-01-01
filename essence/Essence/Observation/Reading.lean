module

public import Essence.Observation.Contract

/-! Private results with no declared behavior remain arbitrary. A term
    reads its own arguments, so unused unknowns cannot block other outputs. -/

@[expose] public section
namespace Essence.Observation

/-- A position in a declaration, independent of private SSA names. -/
structure Symbol where
  dialect : String
  name : String
  inputs : List Nat
  outputs : List Nat
  position : Nat
  deriving DecidableEq, Repr

inductive Missing where
  | result (provider : Symbol)
  | feedback (provider : Symbol)
  | parameter (dialect name field : String)
  deriving DecidableEq

inductive Reading (A : Type) where
  | known (value : A)
  | pending (needs : List Missing)
  deriving DecidableEq

namespace Reading

variable {A B C : Type} {n : Nat}

def map (g : A → B) : Reading A → Reading B
  | .known a => .known (g a)
  | .pending ds => .pending ds

def bind (g : A → Reading B) : Reading A → Reading B
  | .known a => g a
  | .pending ds => .pending ds

def allows : Reading A → A → Prop
  | .known a, b => a = b
  | .pending _, _ => True

def needs : Reading A → List Missing
  | .known _ => []
  | .pending ds => ds

def value? : Reading A → Option A
  | .known a => some a
  | .pending _ => none

def gather (xs : Fin n → Reading A) : Reading (Fin n → A) :=
  if h : ∀ i, (xs i).value?.isSome then
    .known fun i => (xs i).value?.get (h i)
  else .pending (((List.finRange n).flatMap fun i => (xs i).needs).eraseDups)

@[simp] theorem map_map (f : A → B) (g : B → C) (x : Reading A) :
    map g (map f x) = map (g ∘ f) x := by cases x <;> rfl

theorem gather_map (g : A → B) (xs : Fin n → Reading A) :
    gather (map g ∘ xs) = map (g ∘ ·) (gather xs) := by
  have get (x : Reading A) : (x.map g).value? = x.value?.map g := by cases x <;> rfl
  have deps (x : Reading A) : (x.map g).needs = x.needs := by cases x <;> rfl
  simp only [gather, Function.comp_apply, get, Option.isSome_map, deps]
  split <;> simp [map, Function.comp_def]

theorem allows_map {r : Reading A} {a : A} (h : r.allows a) (g : A → B) :
    (r.map g).allows (g a) := by
  cases r with
  | pending => trivial
  | known => exact congrArg g h

theorem allows_gather {rs : Fin n → Reading A} {xs : Fin n → A}
    (h : ∀ i, (rs i).allows (xs i)) : (gather rs).allows xs := by
  unfold gather
  split
  · rename_i known
    apply funext
    intro i
    have read (x : Reading A) (p : x.value?.isSome) (ok : x.allows (xs i)) :
        x.value?.get p = xs i := by cases x <;> first | exact ok | contradiction
    exact read _ _ (h i)
  · trivial

end Reading

open FirstOrder
variable {L : Language} {X Y A B M : Type}

abbrev Algebra (L : Language) (A : Type) :=
  ∀ {n : Nat}, L.Functions n → (Fin n → A) → A

def interpret (op : Algebra L A) (xs : X → Reading A) : L.Term X → Reading A
  | .var i => xs i
  | .func f ts => (Reading.gather fun i => interpret op xs (ts i)).map (op f)

theorem interpret_map (a : Algebra L A) (b : Algebra L B) (g : A → B)
    (hom : ∀ {n} (f : L.Functions n) xs, g (a f xs) = b f (g ∘ xs))
    (xs : X → Reading A) (t : L.Term X) :
    interpret b (Reading.map g ∘ xs) t = (interpret a xs t).map g := by
  induction t with
  | var => rfl
  | func f ts ih =>
    simp only [interpret, ih]
    rw [← Function.comp_def (Reading.map g), Reading.gather_map, Reading.map_map, Reading.map_map]
    simp [Function.comp_def, hom]

variable [L.Structure M]

def model : Algebra L M := fun f => Language.Structure.funMap f

theorem interpret_allows {xs : X → Reading M} {x : X → M}
    (h : ∀ i, (xs i).allows (x i)) (t : L.Term X) :
    (interpret model xs t).allows (t.realize x) := by
  induction t with
  | var i => exact h i
  | func f ts ih => exact Reading.allows_map (Reading.allows_gather ih) (model f)

end Essence.Observation
