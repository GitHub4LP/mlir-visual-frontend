module

public import Essence.Constraints.Boundary

/-! Rebuild a hidden term from visible fields, retaining their predicates. -/

@[expose] public section

namespace Essence.BoundaryContract

structure Builder (α : Type) (sat : Env → α → Prop) where
  needs : List Constraint
  make : Env → α
  sound : ∀ ρ, satCore ρ needs → sat ρ (make ρ)

mutual
def buildTerm : (d : TermConstraint) → Option (Builder Term (fun ρ t => satTermC ρ t d))
  | .any => some ⟨[], fun _ => Term.unitAttr, by simp [satTermC]⟩
  | .eqConst t => some ⟨[], fun _ => t, by simp [satTermC]⟩
  | .base d n => some ⟨[], fun _ => .ctor d n [], by simp [satTermC]⟩
  | .intVal i => some ⟨[], fun ρ => .atom (.int (i.eval ρ.iVal)), by simp [satTermC]⟩
  | .listOf _ none => some ⟨[], fun _ => .list [], by simp [satTermC, satTermCListOf]⟩
  | .var v d => some ⟨[.termSat v d], fun ρ => ρ.tVal v, by
      intro ρ h
      rw [satTermC]
      exact ⟨rfl, h (.termSat v d) (by simp)⟩⟩
  | .product k ps => do
    let b ← buildParams ps
    return ⟨b.needs, fun ρ => k.pack (b.make ρ), fun ρ h => by
      simpa [satTermC] using b.sound ρ h⟩
  | _ => none

def buildParams : (ds : List TermConstraint) →
    Option (Builder (List Term) (fun ρ ts => satTermCParams ρ ts ds))
  | [] => some ⟨[], fun _ => [], by simp [satTermCParams]⟩
  | d :: ds => do
    let b ← buildTerm d
    let bs ← buildParams ds
    return ⟨b.needs ++ bs.needs, fun ρ => b.make ρ :: bs.make ρ, by
      intro ρ h
      rw [satTermCParams]
      exact ⟨b.sound ρ fun _ hc => h _ (List.mem_append_left _ hc),
        bs.sound ρ fun _ hc => h _ (List.mem_append_right _ hc)⟩⟩
end

#print axioms buildTerm
#print axioms buildParams

end Essence.BoundaryContract
