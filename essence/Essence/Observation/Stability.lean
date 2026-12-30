import Essence.Observation.Summary

/-! Extending a binding environment preserves successful symbolic derivations. -/

namespace Essence.Observation

open FirstOrder

variable {L : Language} {r s : Resolver L}

def Preserves (r s : Resolver L) : Prop :=
  ∀ n f, r n = some f → s n = some f

namespace Preserves

theorem run (same : Preserves r s) {A : Type} (apply : Wiring.Apply L A)
    (outs : List ValueId) (nodes : List IRNode) (env : Wiring.Scope A) {out}
    (ok : Wiring.run r apply outs nodes env = some out) :
    Wiring.run s apply outs nodes env = some out := by
  induction nodes generalizing env with
  | nil => exact ok
  | cons n ns ih =>
    simp only [Wiring.run, guard, Option.bind_eq_bind] at ok ⊢
    split at ok
    · rename_i hg
      rw [ite_eq_left hg]
      cases h : r n with
      | none => simp [h] at ok
      | some contract =>
        rw [same n _ h]
        cases k : Wiring.read env n.operandVals.flatten <;> simp [h, k] at ok ⊢
        exact ih _ ok
    · contradiction

theorem bind (same : Preserves r s) (ns : List IRNode) (ins outs : List ValueId) {summary}
    (ok : Wiring.bind r ns ins outs = some summary) :
    Wiring.bind s ns ins outs = some summary := by
  simp only [Wiring.bind, guard, Option.bind_eq_bind] at ok ⊢
  split at ok
  · rename_i h
    rw [ite_eq_left h]
    simp only [Option.pure_def, Option.bind_some, Option.bind_eq_some_iff] at ok ⊢
    obtain ⟨x, hx, h⟩ := ok
    exact ⟨x, same.run _ _ _ _ hx, h⟩
  · contradiction

theorem derive (same : Preserves r s) (c : CompositeDef) (k : Nat) {summary}
    (ok : Summary.derive r c k = some summary) :
    Summary.derive s c k = some summary := by
  simp only [Summary.derive, guard, Option.bind_eq_bind] at ok ⊢
  split at ok <;> simp_all
  split at ok <;> simp_all
  split at ok
  · split at ok <;> simp_all
    obtain ⟨x, hx, he⟩ := Option.bind_eq_some_iff.mp ok
    exact Option.bind_eq_some_iff.mpr ⟨x, same.bind _ _ _ hx, he⟩
  · contradiction

end Preserves
end Essence.Observation
