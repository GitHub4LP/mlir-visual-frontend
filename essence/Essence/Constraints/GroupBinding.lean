module

public import Essence.Term
import all Essence.Term

/-! Relate an ordered group to one term variable per position. -/

@[expose] public section
namespace Essence.PositionBinding

def bindGroup (r : VarId) (xs : List VarId) : List Constraint :=
  .rangeLenEq r (.const xs.length) ::
    xs.zipIdx.map fun (v, i) => .rangeAt r (.const i) v

theorem bindGroup_iff (ρ : Env) (r : VarId) (xs : List VarId) :
    satCore ρ (bindGroup r xs) ↔ ρ.rVal r = xs.map ρ.tVal := by
  simp only [satCore, bindGroup, List.mem_cons, forall_eq_or_imp, satConstraint, IntExpr.eval,
    List.forall_mem_map]
  constructor
  · rintro ⟨len, ok⟩
    apply List.ext_getElem (by simp; omega)
    intro i hi hj
    have hx : i < xs.length := by simpa using hj
    have he := ok (xs[i], i) (List.mem_zipIdx_iff_getElem?.mpr (by simp [hx]))
    simpa [satConstraint, IntExpr.eval, List.getElem?_eq_getElem hi] using he.2
  · intro eq
    refine ⟨by simp [eq], ?_⟩
    rintro ⟨x,i⟩ hi
    have hx : xs[i]? = some x := List.mem_zipIdx_iff_getElem?.mp hi
    simp [eq, hx]

#print axioms bindGroup_iff

end Essence.PositionBinding
