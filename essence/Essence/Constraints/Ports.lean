module

public import Essence.Constraints.Boundary
public import Essence.Constraints.Selection
import all Essence.IR
import all Essence.Term

/-! The scalar and range views of one SSA group must agree before it is wired. -/

@[expose] public section

namespace Essence

def PortSlot.laws (p : PortSlot) : List Constraint :=
  match p.variadicity with
  | .single => .rangeLenEq p.rangeVar (.const 1) ::
      p.elemVar?.toList.map (Constraint.rangeAt p.rangeVar (.const 0))
  | _ => []

theorem PortSlot.laws_iff (p : PortSlot) (ρ : Env) :
    satCore ρ p.laws ↔
      (p.variadicity = .single → (ρ.rVal p.rangeVar).length = 1) ∧
      (Selection.port p).values ρ = ρ.rVal p.rangeVar := by
  have one (n : Nat) : (↑n : Int) = 1 ↔ n = 1 := by omega
  cases h : p.variadicity <;> cases v : p.elemVar? <;>
    simp [laws, Selection.port, Selection.values, h, v, satCore, satConstraint, IntExpr.eval, one]
  cases ρ.rVal p.rangeVar <;> simp [eq_comm]
  exact fun h _ => h

/-- A well-sized concrete binding already entails the declaration's laws. -/
theorem PortSlot.laws_of_binding (p : PortSlot) (pfx : String) (xs : List ValueId) (ρ : Env)
    (size : p.variadicity.validCount xs.length = true)
    (bind : satCore ρ (bindPortSlot pfx p xs)) :
    satCore ρ (p.laws.map (Constraint.prefixVars pfx)) := by
  cases h : p.variadicity with
  | single =>
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp (by simpa [h, PortVariadicity.validCount] using size)
    cases v : p.elemVar? <;>
      simp [laws, h, v, bindPortSlot, PortSlot.bind, bindValues, satCore, satConstraint,
        Constraint.prefixVars, IntExpr.prefixVars, IntExpr.eval] at bind ⊢ <;> grind
  | _ => simp [laws, h, satCore]

/-- Elaborate the same declaration at any depth, including a derived schema. -/
def OpSchema.withPortLaws (s : OpSchema) : OpSchema :=
  let extra := (s.operands ++ s.results).flatMap PortSlot.laws
  { s with formula.core := s.formula.core ++ dedupAdd s.formula.core extra }

theorem OpSchema.withPortLaws_iff (s : OpSchema) (ρ : Env) :
    satCore ρ s.withPortLaws.formula.core ↔
      satCore ρ s.formula.core ∧ ∀ p ∈ s.operands ++ s.results, satCore ρ p.laws := by
  rw [withPortLaws, satCore_dedupAdd]
  simp only [satCore, List.forall_mem_flatMap]

theorem OpSchema.withPortLaws_idem (s : OpSchema) :
    s.withPortLaws.withPortLaws = s.withPortLaws := by
  simp only [withPortLaws, dedupAdd_twice, List.append_nil]

#print axioms PortSlot.laws_iff
#print axioms PortSlot.laws_of_binding
#print axioms OpSchema.withPortLaws_iff
#print axioms OpSchema.withPortLaws_idem

end Essence
