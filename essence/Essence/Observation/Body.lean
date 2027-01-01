import Essence.Observation.Joint
import Essence.Morphism.Instantiation

/-! Read one interpreted body with the exact public assignment used for
    comparing the schema. Input and output occurrences retain their order. -/

namespace Essence.Observation

open FirstOrder
variable {L : Language} {M : Type} [L.Structure M]

private theorem atPositions {m n : Nat} {xs ys : List ValueId}
    {a : Outputs L (Input m) (Fin n)} {b : Outputs L (Input xs.length) (Fin ys.length)}
    (same : HEq a b) (ρ : ValueId → M) {x : Fin m → M} {y : Fin n → M}
    (ins : List.ofFn x = xs.map ρ) (outs : List.ofFn y = ys.map ρ) (fields : Parameter → M)
    (valid : b.admits (Sum.elim (Wiring.tuple ρ xs) fields) (Wiring.tuple ρ ys)) :
    a.admits (Sum.elim x fields) y := by
  have i : m = xs.length := by simpa using congrArg List.length ins
  have j : n = ys.length := by simpa using congrArg List.length outs
  subst m n
  cases eq_of_heq same
  have align (vs : List ValueId) : List.ofFn (Wiring.tuple ρ vs) = vs.map ρ := by
    simp [Wiring.tuple, ← List.map_ofFn]
  rw [List.ofFn_inj.mp (ins.trans (align xs).symm), List.ofFn_inj.mp (outs.trans (align ys).symm)]
  exact valid

namespace Summary

variable {s : Summary L} {r : Resolver L} {c : CompositeDef} {k : Nat}

/-- Projecting through the schema does not change any actual observable
    result, even when private fields are constructed from public parameters. -/
theorem admits_body (ok : derive r c k = some s) (ρ η : Env) (values : ValueId → M)
    (encode : Option Term → M) (x : Fin s.inputs.sum → M) (y : Fin s.outputs.sum → M)
    (inputs : List.ofFn x = (c.boundary.operands.flatMap Prod.snd).map values)
    (outputs : List.ofFn y = (c.boundary.results.flatMap Prod.snd).map values)
    (visible : Env.agreeOnExt c.extVars (ρ.under s.instanceNode.id) η)
    (sat : satCore η (compositeInlinedFormula c).core)
    (model : ∀ b ∈ c.body.blocks, Wiring.realizes r b.nodes values (Wiring.arguments η encode)) :
    s.observations.admits (s.atAssignment ρ encode x) y := by
  obtain ⟨decl, _, block, t, bs, bound, equal⟩ := derive_sound ok
  have supplied (v) (h : v ∈ c.boundary.properties.flatMap (fun p => p.1.variables)) :
      s.read ρ v = some (η.tVal v) := by
    have field : v ∈ fields s.schema := by
      rw [decl]
      change v ∈ (c.boundary.properties.map Prod.fst).flatMap PropertySlot.variables
      simpa only [List.flatMap_map, Function.comp_def] using h
    rw [read_field s ρ v field]
    apply congrArg some
    apply visible.1
    exact List.mem_append_left _ (List.mem_append_right _ h)
  have valid := model block (by simp [bs])
  apply atPositions equal values (by simpa only [List.flatMap_def] using inputs)
    (by simpa only [List.flatMap_def] using outputs) (fun p => encode (p.eval (s.read ρ)))
  intro i
  unfold Outputs.eval
  cases ht : t.output i with
  | pending => trivial
  | known u => exact Wiring.known_output bound values η encode valid sat _ supplied ht

#print axioms admits_body

end Summary
end Essence.Observation
