module

public import Essence.IR.Formula
import Essence.Constraints.Boundary

/-! Positional type equality across transfers and every return. -/

public section

namespace Essence

/-- A branch and a boundary return share the same ordered SSA type equations. -/
theorem forwardingEq_iff (ρ : Env) (xs ys : List ValueId) :
    xs.length = ys.length ∧ satCore ρ ((xs.zip ys).map forwardingEq) ↔
      ys.map (ρ.tVal ∘ valTVar) = xs.map (ρ.tVal ∘ valTVar) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [satCore]
  | cons x xs ih =>
    cases ys with
    | nil => simp
    | cons y ys =>
      simp only [List.zip_cons_cons, List.map_cons, List.cons.injEq, List.length_cons,
        Nat.succ.injEq, ← ih, satCore, List.forall_mem_cons, forwardingEq, satConstraint, Function.comp_apply]
      exact and_left_comm

theorem returnBindings_iff (ρ : Env) (results : List ValueId) (rows : List (List ValueId)) :
    satCore ρ (returnBindings results rows) ↔ ∀ row ∈ rows,
      row.map (ρ.tVal ∘ valTVar) = results.map (ρ.tVal ∘ valTVar) := by
  exact bindRows_iff ρ forwardingEq (ρ.tVal ∘ valTVar)
    (by simp [forwardingEq, satConstraint]) results rows

/-- A result demand follows the position to every exit in the same
    assignment, even when the representative tuple repeats one value. -/
theorem CompositeDef.types_at_exits {c : CompositeDef} {ρ : Env}
    (h : satCore ρ c.bindingFormula.core) {i : Nat} {d : TermConstraint}
    (pin : (PortRef.mk .output i, d) ∈ c.boundary.typePins) :
    ∀ row ∈ c.body.returnRows, ∃ v, row[i]? = some v ∧ satTermC ρ (ρ.tVal (valTVar v)) d := by
  simp only [bindingFormula, boundaryBindings, satCore_append] at h
  obtain ⟨v, hv, sat⟩ := (c.boundary.pins_iff ρ).mp h.1.1.2 _ pin
  change c.boundary.resultValues[i]? = some v at hv
  intro row mem
  have eq := (returnBindings_iff ..).mp h.2.1 row mem
  change row.map (ρ.tVal ∘ valTVar) = c.boundary.resultValues.map (ρ.tVal ∘ valTVar) at eq
  have read := congrArg (fun xs => xs[i]?) eq
  simp only [List.getElem?_map, hv, Option.map_some] at read
  obtain ⟨u, hu, same⟩ := Option.map_eq_some_iff.mp read
  change ρ.tVal (valTVar u) = ρ.tVal (valTVar v) at same
  refine ⟨u, hu, ?_⟩
  rw [same]
  exact sat

#print axioms CompositeDef.types_at_exits

end Essence
