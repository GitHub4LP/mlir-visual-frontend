import Essence.Observation.Wiring
import Essence.Constraints.Ports
import Essence.Unify.Canonical

/-! Pair the ordinary derived schema with reusable observations of a dataflow graph. -/

namespace Essence.Observation

open FirstOrder

variable {L : Language}

/-- Group lengths describe the specialization of the observation contract.
    Only positions survive. Private SSA names never cross this boundary. -/
structure Summary (L : Language) where
  schema : OpSchema
  inputs : List Nat
  outputs : List Nat
  observations : Contract L (Fin inputs.sum) (Fin outputs.sum)

namespace Summary

/-- Includes every group boundary and the complete symbolic tuple. -/
instance [∀ n, DecidableEq (L.Functions n)] : DecidableEq (Summary L)
  | ⟨a, i, o, ⟨x⟩⟩, ⟨b, j, p, ⟨y⟩⟩ => by
    by_cases h : i = j
    · subst j
      by_cases k : o = p
      · subst p
        simp only [Summary.mk.injEq, heq_eq_eq, Contract.mk.injEq]
        infer_instance
      · exact isFalse fun e => k (congrArg Summary.outputs e)
    · exact isFalse fun e => h (congrArg Summary.inputs e)

/-- A primitive can give each observed result a symbol on the complete
    argument tuple. Sharing a symbol across uses fixes its interpretation. -/
def primitive (schema : OpSchema) (inputs outputs : List Nat)
    (symbols : Fin outputs.sum → L.Functions inputs.sum) : Summary L :=
  ⟨schema, inputs, outputs, ⟨fun i => .func (symbols i) (fun j => .var j)⟩⟩

/-- Apply a summary supplied by the binding environment. Schema equality
    checks compatibility. It cannot identify the definition to bind. -/
def instantiate (s : Summary L) : Resolver L := fun n => do
  guard (n.schema == s.schema && checkNodeSegments_L3 n)
  guard (n.propTerms.isEmpty && n.propTypes.isEmpty && n.regions.isEmpty &&
    n.successors.isEmpty && n.discardableAttrs.isEmpty)
  if h : n.operandVals.map List.length = s.inputs ∧ n.resultVals.map List.length = s.outputs then
    return cast (by rw [List.length_flatten, List.length_flatten, h.1, h.2]) s.observations
  else none

/-- Interpret a single dataflow block in dependency order. All uses require an
    explicit contract at this site. Guard evaluation, effects and environment
    requirements remain obligations of the ordinary schema. -/
def derive (resolve : Resolver L) (c : CompositeDef) (rounds : Nat := 8) :
    Option (Summary L) := do
  let d := deriveComposite c rounds
  guard (d.wellFormed && !d.unsat)
  guard (c.boundary.properties.isEmpty && c.boundary.regions.isEmpty &&
    c.boundary.successors.isEmpty && c.boundary.inputTypes.isEmpty)
  let [block] := c.body.blocks | none
  guard (block.nodes.all fun n => n.successors.isEmpty && !n.schema.mechanisms.placement.isTerminator)
  let ins := c.boundary.operands.map Prod.snd
  let outs := c.boundary.results.map Prod.snd
  let result ← Wiring.bind resolve block.nodes ins.flatten outs.flatten
  -- Canonicalization can redirect a singleton read to an equal variable.
  -- Expose the same scalar/range laws as any declaration at the public boundary.
  return ⟨d.schema.withPortLaws, ins.map List.length, outs.map List.length,
    cast (by rw [List.length_flatten, List.length_flatten]) result⟩

/-- Reuse transports only position indices. The actual term tuple is unchanged. -/
theorem instantiate_preserves {s : Summary L} {node : IRNode} {actual}
    (ok : s.instantiate node = some actual) : HEq actual s.observations := by
  unfold instantiate at ok
  simp only [guard, Option.bind_eq_bind] at ok
  split at ok <;> simp at ok
  split at ok <;> simp at ok
  obtain ⟨_, rfl⟩ := ok
  exact cast_heq _ _

/-- A successful public derivation retains the elaborated schema and the complete
    observation for each result position in the source graph. -/
theorem derive_sound {resolve : Resolver L} {c : CompositeDef} {rounds : Nat} {s : Summary L}
    (ok : derive resolve c rounds = some s) :
    s.schema = (deriveComposite c rounds).schema.withPortLaws ∧
    ∃ block terms, c.body.blocks = [block] ∧
      Wiring.bind resolve block.nodes (c.boundary.operands.map Prod.snd).flatten
        (c.boundary.results.map Prod.snd).flatten = some terms ∧ HEq s.observations terms := by
  unfold derive at ok
  simp only [guard, Option.bind_eq_bind] at ok
  split at ok <;> simp at ok
  split at ok <;> simp at ok
  split at ok
  · rename_i block hblock
    split at ok <;> simp at ok
    obtain ⟨terms, bound, eq⟩ := Option.bind_eq_some_iff.mp ok
    cases Option.some.inj eq
    exact ⟨rfl, block, terms, hblock, bound, cast_heq _ _⟩
  · contradiction

end Summary
end Essence.Observation
