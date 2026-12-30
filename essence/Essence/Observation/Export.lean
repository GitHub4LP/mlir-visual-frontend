module

public import Essence.Observation.Laws

/-! Export an inferred relation as a local equation on the public symbols. -/

@[expose] public section

namespace Essence.Observation.Contract

open FirstOrder

variable {L : Language} {Y M : Type} {n : Nat}

def Represents [L.Structure M] (f : Contract L (Fin n) Y)
    (names : Y → L.Functions n) : Prop :=
  ∀ (x : Fin n → M) i, Language.Structure.funMap (names i) x = f.eval x i

variable [∀ k, DecidableEq (L.Functions k)]

/-- Register the observation equation outⱼ(x) = outᵢ(σ x) with its original
    proof conditions. Later uses substitute actual terms for the public inputs. -/
def publish (f : Contract L (Fin n) Y) (names : Y → L.Functions n)
    (laws : Laws L) (depth : Nat) (σ : Fin n → Fin n) (i j : Y) : Laws L :=
  laws.extend (names j)
    ⟨.func (names i) (fun k => .var (σ k)), f.explain laws depth σ i j⟩

theorem publish_sound [L.Structure M] {laws : Laws L} (valid : laws.Holds M)
    {f : Contract L (Fin n) Y} {names : Y → L.Functions n}
    (binding : f.Represents (M := M) names)
    (depth : Nat) (σ : Fin n → Fin n) (i j : Y) :
    (f.publish names laws depth σ i j).Holds M := by
  apply Laws.holds_extend valid
  intro x ok
  change Language.Structure.funMap (names j) x =
    Language.Structure.funMap (names i) (x ∘ σ)
  rw [binding, binding]
  exact (f.explain_sound valid depth σ i j x ok).symm

end Essence.Observation.Contract
