module

public import Essence.Observation.Reading

/-! A response can be known at some positions and open at others. Only
    equations between known expressions may enter a proof. -/

@[expose] public section
namespace Essence.Observation

open FirstOrder

structure Outputs (L : Language) (X Y : Type) where
  output : Y → Reading (L.Term X)

namespace Outputs

variable {L : Language} {X Y Z A B M : Type}

def total (c : Contract L X Y) : Outputs L X Y :=
  ⟨fun i => .known (c.output i)⟩

def complete? {n} (f : Outputs L X (Fin n)) : Option (Contract L X (Fin n)) :=
  (Reading.gather f.output).value?.map Contract.mk

theorem complete_total {n} (c : Contract L X (Fin n)) :
    (total c).complete? = some c := by
  simp [complete?, total, Reading.gather, Reading.value?]

#print axioms complete_total

def apply (op : Algebra L A) (f : Outputs L X Y) (xs : X → Reading A) (i : Y) :=
  (f.output i).bind (interpret op xs)

def substitute (f : Outputs L X Y) (xs : X → Reading (L.Term Z)) : Y → Reading (L.Term Z) :=
  f.apply (fun g args => .func g args) xs

theorem apply_map (a : Algebra L A) (b : Algebra L B) (g : A → B)
    (hom : ∀ {n} (f : L.Functions n) xs, g (a f xs) = b f (g ∘ xs))
    (f : Outputs L X Y) (xs : X → Reading A) :
    Reading.map g ∘ f.apply a xs = f.apply b (Reading.map g ∘ xs) := by
  funext i
  rw [Function.comp_apply]
  unfold apply
  cases f.output i with
  | pending => rfl
  | known t => exact (interpret_map a b g hom xs t).symm

variable [L.Structure M]

def eval (f : Outputs L X Y) (x : X → M) : Y → Reading M :=
  fun i => (f.output i).map (·.realize x)

theorem substitute_eval (f : Outputs L X Y) (xs : X → Reading (L.Term Z)) (z : Z → M) :
    Reading.map (fun t : L.Term Z => t.realize z) ∘ f.substitute xs =
      f.apply model (Reading.map (fun t : L.Term Z => t.realize z) ∘ xs) :=
  apply_map _ _ _ (by intros; rfl) f xs

/-- At a pending output the implementation may supply any value. -/
def admits (f : Outputs L X Y) (x : X → M) (y : Y → M) : Prop :=
  ∀ i, (f.eval x i).allows (y i)

theorem apply_allows (f : Outputs L X Y) {xs : X → Reading M} {x : X → M} {y : Y → M}
    (reads : ∀ j, (xs j).allows (x j)) (actual : f.admits x y) :
    ∀ i, (f.apply model xs i).allows (y i) := by
  intro i
  have ok := actual i
  unfold eval at ok
  unfold apply
  cases h : f.output i with
  | pending => trivial
  | known t =>
    simp only [h, Reading.map, Reading.allows] at ok
    rw [← ok]
    exact interpret_allows reads t

theorem total_eval (c : Contract L X Y) (x : X → M) :
    (total c).eval x = Reading.known ∘ c.eval x := rfl

#print axioms apply_map
#print axioms substitute_eval
#print axioms apply_allows
#print axioms total_eval

end Outputs
end Essence.Observation
