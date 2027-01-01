module

public import Essence.Term
import all Essence.Term

/-! Indexing and length observations describe the same finite range. -/

@[expose] public section
namespace Essence

def rangeLength? (cs : List Constraint) (r : VarId) :=
  cs.findSome? fun c => match c with
    | .rangeLenEq v e => if v == r then some e else none
    | _ => none

theorem rangeLength_sound {ρ : Env} {cs r e}
    (h : satCore ρ cs) (read : rangeLength? cs r = some e) :
    e.eval ρ.iVal = (ρ.rVal r).length := by
  obtain ⟨c, mem, eq⟩ := List.exists_of_findSome?_eq_some read
  cases c <;> try contradiction
  rename_i v i
  simp at eq
  obtain ⟨rfl, rfl⟩ := eq
  exact (h _ mem).symm

def Constraint.lengthFact? (r : VarId) (n : IntExpr) : Constraint → Option Constraint
  | .rangeAt s i _ => if s == r then some (.intRel .lt i n) else none
  | .rangeLenEq s m => if s == r && m != n then some (.intRel .eq n m) else none
  | _ => none

/-- Concrete lengths and indices are already checked by the contradiction test. -/
def lengthFacts (r : VarId) (n : IntExpr) (cs : List Constraint) : List Constraint :=
  match n with
  | .const _ => []
  | _ => .intRel .le (.const 0) n :: cs.filterMap (Constraint.lengthFact? r n)

theorem lengthFacts_sound {ρ : Env} {cs r n} (h : satCore ρ cs)
    (size : satConstraint ρ (.rangeLenEq r n)) : satCore ρ (lengthFacts r n cs) := by
  simp only [satConstraint] at size
  unfold lengthFacts
  split
  · simp [satCore]
  · simp only [satCore, List.forall_mem_cons, List.forall_mem_filterMap]
    constructor
    · simp [satConstraint, IntCmp.eval, IntExpr.eval, ← size]
    · intro c mem
      have ok := h c mem
      cases c <;> simp [Constraint.lengthFact?]
      · rename_i s i v
        intro eq
        subst s
        simp only [satConstraint, IntCmp.eval] at ok ⊢
        have idx := List.getElem?_eq_some_iff.mp ok.2
        obtain ⟨lt, _⟩ := idx
        omega
      · rename_i s m
        intro eq _
        subst s
        simp only [satConstraint, IntCmp.eval] at ok ⊢
        exact size.symm.trans ok

#print axioms lengthFacts_sound

end Essence
