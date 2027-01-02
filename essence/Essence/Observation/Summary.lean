module

public import Essence.Observation.Completion
public import Essence.Constraints.Ports
public import Essence.Unify.Declaration
import Essence.MetaTheory.Scope

/-! Pair the ordinary derived schema with reusable observations of a dataflow graph. -/

@[expose] public section

namespace Essence.Observation

open FirstOrder

variable {L : Language}

/-- Group lengths describe the specialization of the observation contract.
    Only positions survive. Private SSA names never cross this boundary. -/
structure Summary (L : Language) where
  schema : OpSchema
  inputs : List Nat
  outputs : List Nat
  observations : Outputs L (Input inputs.sum) (Fin outputs.sum)

namespace Summary

/-- Includes every group boundary and the complete symbolic tuple. -/
instance [∀ n, DecidableEq (L.Functions n)] : DecidableEq (Summary L)
  | ⟨a, i, o, ⟨x⟩⟩, ⟨b, j, p, ⟨y⟩⟩ => by
    by_cases h : i = j
    · subst j
      by_cases k : o = p
      · subst p
        simp only [Summary.mk.injEq, heq_eq_eq, Outputs.mk.injEq]
        infer_instance
      · exact isFalse fun e => k (congrArg Summary.outputs e)
    · exact isFalse fun e => h (congrArg Summary.inputs e)

/-- A primitive can give each observed result a symbol on the complete
    argument tuple. Sharing a symbol across uses fixes its interpretation. -/
def primitive (schema : OpSchema) (inputs outputs : List Nat)
    (symbols : Fin outputs.sum → L.Functions (inputs.sum + (fields schema).length)) : Summary L :=
  let args : Fin (inputs.sum + (fields schema).length) → L.Term (Input inputs.sum) :=
    Fin.append (fun i => .var (.inl i)) (fun i => .var (.inr (.input ((fields schema).get i))))
  ⟨schema, inputs, outputs, Outputs.total ⟨fun i => .func (symbols i) args⟩⟩

/-- Apply a summary supplied by the binding environment. Schema equality
    checks compatibility. It cannot identify the definition to bind. -/
def instantiate (s : Summary L) : Resolver L := fun n => do
  guard (n.schema == s.schema && checkNodeSegments_L3 n)
  guard (validFields n && n.regions.isEmpty &&
    n.successors.isEmpty && n.discardableAttrs.isEmpty && n.signatureDomains?.isNone)
  if h : n.operandVals.map List.length = s.inputs ∧ n.resultVals.map List.length = s.outputs then
    return cast (by rw [List.length_flatten, List.length_flatten, h.1, h.2]) s.observations
  else none

/-- Keep the entire block, including any final transfer. Observation reads
    the same ordered result tuple as the definition. Nothing is erased. -/
def dataflow (b : IRBlock) (c : CompositeDef) : Bool :=
  b.nodes.all (·.successors.isEmpty) &&
  match blockTerminator? b with
  | none => true
  | some t =>
    (!t.schema.mechanisms.placement.isTerminator && !t.schema.mechanisms.placement.returnLike) ||
      (t.resultVals.flatten.isEmpty && b.returned? == some (c.boundary.results.flatMap Prod.snd))

/-- Solve result equations in one dataflow block. Formation, effects and
    environment requirements remain in the ordinary schema. -/
def attach (resolve : Resolver L) (c : CompositeDef) (d : DerivedComposite) :
    Option (Summary L) := do
  guard (d.wellFormed && !d.unsat)
  guard (c.boundary.regions.isEmpty && c.boundary.successors.isEmpty)
  let [block] := c.body.blocks | none
  guard (dataflow block c)
  let ins := c.boundary.operands.map Prod.snd
  let outs := c.boundary.results.map Prod.snd
  let result ← Wiring.bind resolve (parameters c) block.nodes ins.flatten outs.flatten
  -- Canonicalization can redirect a singleton read to an equal variable.
  -- Expose the same scalar/range laws as any declaration at the public boundary.
  return ⟨d.declaration, ins.map List.length, outs.map List.length,
    cast (by rw [List.length_flatten, List.length_flatten]) result⟩

/-- Derive once. A missing observation cannot erase the static contract. -/
def elaborate (resolve : Resolver L) (c : CompositeDef) (rounds : Nat) :=
  let d := deriveComposite c rounds
  (d, attach resolve c d)

def derive (resolve : Resolver L) (c : CompositeDef) (rounds : Nat := 8) :=
  (elaborate resolve c rounds).2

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
    s.schema = (deriveComposite c rounds).declaration ∧
    ((diagnoseCompositeWF c).wellFormed ∧ (deriveComposite c rounds).unsat = false) ∧
    s.inputs = (c.boundary.operands.map Prod.snd).map List.length ∧
    s.outputs = (c.boundary.results.map Prod.snd).map List.length ∧
    ∃ block terms, c.body.blocks = [block] ∧
      Wiring.bind resolve (parameters c) block.nodes (c.boundary.operands.map Prod.snd).flatten
        (c.boundary.results.map Prod.snd).flatten = some terms ∧ HEq s.observations terms := by
  simp only [derive, elaborate, attach] at ok
  simp only [guard, Option.bind_eq_bind] at ok
  split at ok <;> simp at ok
  split at ok <;> simp at ok
  split at ok
  · rename_i block hblock
    split at ok <;> simp at ok
    obtain ⟨terms, bound, eq⟩ := Option.bind_eq_some_iff.mp ok
    cases Option.some.inj eq
    refine ⟨rfl, ?_, rfl, rfl, block, terms, hblock, bound, cast_heq _ _⟩
    change ((deriveComposite c rounds).wellFormed ∧ _)
    grind
  · contradiction

/-- The same public entry recovers constraints and formation at any site. -/
theorem recover {resolve : Resolver L} {c : CompositeDef} {rounds : Nat} {s : Summary L}
    (ok : derive resolve c rounds = some s) :
    (compositeInlinedFormula c).Presents s.schema.formula c.retainedVars
      (deriveComposite c rounds).exportName ∧
    ∀ e, s.schema.formationAt e = (diagnoseDefinitionWF c true e).verdict := by
  obtain ⟨decl, ⟨wf, _⟩, _⟩ := derive_sound ok
  rw [decl]
  refine ⟨derive_declaration c rounds wf, fun e => ?_⟩
  have intrinsic : (diagnoseDefinitionWF c).wellFormed = true := by
    have admissible : (diagnoseCompositeWF c).verdict ≠ .reject := by
      intro bad
      rw [diagnoseCompositeWF_verdict_reject_iff, wf] at bad
      contradiction
    unfold diagnoseCompositeWF at admissible
    rw [derive_formation c rounds] at admissible
    split at admissible <;> first | assumption | contradiction
  rw [DerivedComposite.declaration, OpSchema.bindLocals_formation, derive_formation c rounds e, ite_eq_left intrinsic]
  rfl

#print axioms recover

end Summary
end Essence.Observation
