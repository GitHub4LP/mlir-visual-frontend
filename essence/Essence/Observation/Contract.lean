module

public import Mathlib.ModelTheory.Semantics

/-! A public tuple of symbolic observations. Every use has the same interpretation
of its declaration symbols. Variables refer only to the public boundary. -/

@[expose] public section

namespace Essence.Observation

open FirstOrder

variable {L : Language} {X Y Z W M : Type}

/-- Symbols stand for declared total functions on an observation domain.
    This assumption must be justified independently of structural well-formedness. -/
structure Contract (L : Language) (X Y : Type) where
  output : Y → L.Term X

namespace Contract

def wire (read : Y → X) : Contract L X Y := ⟨fun i => .var (read i)⟩

/-- Plug all uses of a boundary into the same tuple, including repeated uses. -/
def comp (f : Contract L X Y) (g : Contract L Y Z) : Contract L X Z :=
  ⟨fun i => (g.output i).subst f.output⟩

def eval [L.Structure M] (f : Contract L X Y) (x : X → M) : Y → M :=
  fun i => (f.output i).realize x

theorem eval_comp [L.Structure M] (f : Contract L X Y) (g : Contract L Y Z) (x : X → M) :
    (f.comp g).eval x = g.eval (f.eval x) := by
  funext i
  exact Language.Term.realize_subst

private theorem subst_assoc (t : L.Term Z) (g : Z → L.Term Y) (f : Y → L.Term X) :
    (t.subst g).subst f = t.subst (fun i => (g i).subst f) := by
  induction t with
  | var => rfl
  | func _ _ ih => simp only [Language.Term.subst, ih]

theorem comp_assoc (f : Contract L W X) (g : Contract L X Y) (h : Contract L Y Z) :
    (f.comp g).comp h = f.comp (g.comp h) :=
  congrArg Contract.mk (funext fun i => (subst_assoc (h.output i) g.output f.output).symm)

/-- A public law relates two uses, under possibly different inputs. -/
def Transports [L.Structure M] (f : Contract L X Y)
    (R : (X → M) → (X → M) → Prop) (S : (Y → M) → (Y → M) → Prop) : Prop :=
  ∀ x x', R x x' → S (f.eval x) (f.eval x')

theorem Transports.comp [L.Structure M] {f : Contract L X Y} {g : Contract L Y Z}
    {R : (X → M) → (X → M) → Prop} {S : (Y → M) → (Y → M) → Prop}
    {T : (Z → M) → (Z → M) → Prop} (hf : f.Transports R S) (hg : g.Transports S T) :
    (f.comp g).Transports R T := by
  intro x x' h
  rw [eval_comp, eval_comp]
  exact hg _ _ (hf x x' h)

end Contract
end Essence.Observation
