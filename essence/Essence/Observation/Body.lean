module

public import Essence.Observation.Joint
public import Essence.Morphism.Abstraction
import all Essence.Observation.Rewire

/-! Read one interpreted body with the exact public assignment used for
    comparing the schema. Input and output occurrences retain their order. -/

public section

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
    (visible : Env.agreeOnExt c.boundary.extVars (ρ.under s.instanceNode.id) η)
    (sat : satCore η (compositeInlinedFormula c).core)
    (model : ∀ b ∈ c.body.blocks, Wiring.realizes r b.nodes values (Wiring.arguments η encode)) :
    s.observations.admits (s.atAssignment ρ encode x) y := by
  obtain ⟨decl, _, _, _, block, t, bs, bound, equal⟩ := derive_sound ok
  have supplied (v) (h : v ∈ c.boundary.properties.flatMap (fun p => p.1.variables)) :
      s.read ρ v = some (η.tVal v) := by
    have field : v ∈ fields s.schema := by
      rw [decl]
      change v ∈ (c.boundary.properties.map Prod.fst).flatMap PropertySlot.variables
      simpa only [List.flatMap_map, Function.comp_def] using h
    rw [read_field s ρ v field]
    apply congrArg some
    apply visible.1
    exact List.mem_append_right _ h
  have valid := model block (by simp [bs])
  apply atPositions equal values (by simpa only [List.flatMap_def] using inputs)
    (by simpa only [List.flatMap_def] using outputs) (fun p => encode (p.eval (s.read ρ)))
  intro i
  unfold Outputs.eval
  cases ht : t.output i with
  | pending => trivial
  | known u => exact Wiring.known_output bound values η encode valid sat _ supplied ht

private theorem fits (ports : List (PortSlot × List ValueId)) (actual : List (List ValueId))
    (sizes : actual.map List.length = (ports.map Prod.snd).map List.length)
    (valid : ∀ g ∈ ports, g.1.variadicity.validCount g.2.length = true) :
    actual.length = (ports.map Prod.fst).length ∧
    ((ports.map Prod.fst).zip actual).all (fun (p, vs) => p.variadicity.validCount vs.length) = true := by
  induction ports generalizing actual with
  | nil => simp_all
  | cons g gs ih =>
    cases actual with
    | nil => simp at sizes
    | cons vs rest =>
      simp only [List.map_cons, List.cons.injEq, List.forall_mem_cons] at sizes valid
      obtain ⟨len, ok⟩ := ih rest sizes.2 valid.2
      simp only [List.map_cons, List.length_cons, List.zip_cons_cons, List.all_cons, sizes.1, valid.1,
        len, ok, Bool.and_self, and_self]

theorem validInstance (ok : derive r c k = some s) : checkNodeSegments_L3 s.instanceNode := by
  obtain ⟨decl, ⟨wf, _⟩, ins, outs, _⟩ := derive_sound ok
  have size := List.forall_mem_append.mp (List.all_eq_true.mp (CompositeBoundary.validCounts (CompositeDef.valid_ports wf)))
  have a := fits _ _ (s.instance_sizes.1.trans ins) size.1
  have b := fits _ _ (s.instance_sizes.2.trans outs) size.2
  have op : s.instanceNode.schema.operands = c.boundary.operands.map Prod.fst := by rw [instanceNode, decl]; rfl
  have res : s.instanceNode.schema.results = c.boundary.results.map Prod.fst := by rw [instanceNode, decl]; rfl
  have i : s.instanceNode.schema.mechanisms.segment.sameVariadicOperandSize = false := by
    rw [instanceNode, decl]; rfl
  have j : s.instanceNode.schema.mechanisms.segment.sameVariadicResultSize = false := by
    rw [instanceNode, decl]; rfl
  rw [checkNodeSegments_L3_groups, op, res]
  exact ⟨a, b, by simp [i], by simp [j]⟩

/-- A single assignment of the comparison contract recovers the body,
    the actual grouped bindings and all symbolic outputs. Conditional on
    an interpretation of the providers, no independent field choice remains. -/
theorem realize (ok : derive r c k = some s)
    (atoms : ∀ v ∈ c.boundary.extVars.names, ∃ name, v = VarId.named name)
    {strict : Bool} {o : ExtOracle} {ρ : Env} (holds : Holds strict o ρ s.constraints) :
    ∃ δ η, Env.agreeOnExt s.publicVars ρ δ ∧
      s.instanceNode.BoundTo c δ η (deriveComposite c k).exportName ∧
      Holds strict o η (compositeInlinedFormula c) ∧
      ∀ (values : ValueId → M) (encode : Option Term → M) (x : Fin s.inputs.sum → M) (y : Fin s.outputs.sum → M),
        List.ofFn x = (c.boundary.operands.flatMap Prod.snd).map values →
        List.ofFn y = (c.boundary.results.flatMap Prod.snd).map values →
        (∀ b ∈ c.body.blocks, Wiring.realizes r b.nodes values (Wiring.arguments η encode)) →
        s.observations.admits (s.atAssignment ρ encode x) y := by
  obtain ⟨decl, ⟨wf, _⟩, _⟩ := derive_sound ok
  have presented : s.instanceNode.schema.Presents c k (deriveComposite c k).exportName := by
    change s.schema.Presents _ _ _
    rw [decl]
    exact OpSchema.Presents.published c k wf atoms
  obtain ⟨δ, same, site⟩ := holds.transport s.constraints_exact.symm
  obtain ⟨η, bound, _, body⟩ := s.instanceNode.realize presented (validInstance ok) site
  refine ⟨δ, η, same, bound, body, ?_⟩
  intro values encode x y ins outs model
  have readEq : s.read ρ = s.read δ := by
    funext v
    simp only [read]
    split
    · rename_i seen
      exact congrArg some (same.1 _ (List.mem_append_right _ (List.contains_iff_mem.mp seen)))
    · rfl
  unfold atAssignment
  rw [readEq]
  exact admits_body ok δ η values encode x y ins outs (bound.boundary presented) body.core model

#print axioms admits_body
#print axioms validInstance
#print axioms realize

end Summary
end Essence.Observation
