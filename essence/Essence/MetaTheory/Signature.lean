module

public import Essence.Unify.Canonical
import all Essence.Unify.Projection

/-! Shape, term equalities and inference facts derived from the signature. -/

public section

namespace Essence

/-- **Theorem 3d (Family 5 — Segment Layout Synthesis Soundness)**:
    `AttrSized{Operand,Result}Segments` is synthesized iff there are more than
    one variadic/optional operand or result slots. -/
theorem synth_segments_iff (c : CompositeDef) (rounds : Nat := 8) :
    ((deriveComposite c rounds).schema.mechanisms.segment.attrSizedOperandSegments = true ↔
      (c.boundary.operands.filter fun p => p.1.variadicity != .single).length > 1) ∧
    ((deriveComposite c rounds).schema.mechanisms.segment.attrSizedResultSegments = true ↔
      (c.boundary.results.filter fun p => p.1.variadicity != .single).length > 1) := by
  simp [deriveComposite]

/-- **Theorem 3e (Family 6a — `SameOperandsAndResultType` Soundness)**:
    Whenever `sameOperandsAndResultType` is synthesized, every single operand
    and result port variable evaluates to the exact same MLIR `Term` across all
    models of the canonical formula. -/
theorem synth_sameOperandsAndResultType_sound (c : CompositeDef) (rounds : Nat := 8)
    (hsame : (deriveComposite c rounds).schema.mechanisms.algebraic.sameOperandsAndResultType = true)
    (ρ : Env) (hsat : satCore ρ (deriveComposite c rounds).schema.formula.core) :
    let singlePortVars :=
      c.boundary.operands.filterMap (fun p => p.1.elemVar?) ++
      c.boundary.results.filterMap (fun p => p.1.elemVar?)
    ∀ v₁ ∈ singlePortVars, ∀ v₂ ∈ singlePortVars, ρ.tVal v₁ = ρ.tVal v₂ := by
  simp only [deriveComposite, Bool.and_eq_true] at hsame
  exact allVarsTermEq_sound ρ _ _ hsat hsame.2

/-- Every inferred slot, at its actual index, is determined by the operand
    types in all models. This does not require a registered interface. -/
theorem synth_inferableResultSlot_at (c : CompositeDef) (rounds : Nat := 8)
    (idx : Nat)
    (hidx : idx ∈ (deriveComposite c rounds).schema.mechanisms.algebraic.inferableResultSlots) :
    ∃ pair, c.boundary.results[idx]? = some pair ∧ ∃ rv, pair.1.elemVar? = some rv ∧
      ∀ ρ₁ ρ₂,
        satCore ρ₁ (deriveComposite c rounds).schema.formula.core →
        satCore ρ₂ (deriveComposite c rounds).schema.formula.core →
        (∀ ov ∈ c.boundary.operands.filterMap (fun p => p.1.elemVar?), ρ₁.tVal ov = ρ₂.tVal ov) →
        ρ₁.tVal rv = ρ₂.tVal rv := by
  simp only [deriveComposite, detectInferableResults, List.mem_filterMap] at hidx
  obtain ⟨⟨pair, i⟩, mem, found⟩ := hidx
  obtain ⟨_, lt, eq⟩ := List.mem_zipIdx mem
  simp only [Nat.zero_add, Nat.sub_zero] at lt eq
  simp only [Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq,
    Option.isSome_iff_exists] at found
  obtain ⟨rv, elem, ⟨src, hs⟩, rfl⟩ := found
  refine ⟨pair, by rw [List.getElem?_eq_getElem lt, eq], rv, elem, ?_⟩
  intro ρ δ hρ hδ same
  exact TypeSource.determined hs hρ hδ same

theorem synth_inferableResultSlots_functional (c : CompositeDef) (rounds : Nat := 8)
    (idx : Nat)
    (hidx : idx ∈ (deriveComposite c rounds).schema.mechanisms.algebraic.inferableResultSlots) :
    ∃ pair ∈ c.boundary.results, ∃ rv, pair.1.elemVar? = some rv ∧
      ∀ ρ₁ ρ₂,
        satCore ρ₁ (deriveComposite c rounds).schema.formula.core →
        satCore ρ₂ (deriveComposite c rounds).schema.formula.core →
        (∀ ov ∈ c.boundary.operands.filterMap (fun p => p.1.elemVar?), ρ₁.tVal ov = ρ₂.tVal ov) →
        ρ₁.tVal rv = ρ₂.tVal rv := by
  obtain ⟨p, hp, h⟩ := synth_inferableResultSlot_at c rounds idx hidx
  exact ⟨p, List.mem_of_getElem? hp, h⟩

/-- **Theorem 4b (Multi-Level Nesting — L3 Segment Preservation)**:
    Instantiating any derived composite schema `S := (deriveComposite c).schema`
    as an `IRNode` inside an outer MLIR region with arity-conforming operands
    and results ALWAYS passes L3 segment validation (`checkNodeSegments_L3`). -/
theorem derived_node_preserves_L3 (c : CompositeDef) (rounds : Nat := 8)
    (node : IRNode)
    (hschema : node.schema = (deriveComposite c rounds).schema)
    (hopLen : node.operandVals.length = (deriveComposite c rounds).schema.operands.length)
    (hresLen : node.resultVals.length = (deriveComposite c rounds).schema.results.length)
    (hopArity : ∀ p ∈ (deriveComposite c rounds).schema.operands.zip node.operandVals,
      p.1.variadicity.validCount p.2.length = true)
    (hresArity : ∀ p ∈ (deriveComposite c rounds).schema.results.zip node.resultVals,
      p.1.variadicity.validCount p.2.length = true) :
    checkNodeSegments_L3 node = true := by
  simp only [checkNodeSegments_L3_groups, hschema, List.all_eq_true]
  exact ⟨⟨hopLen, hopArity⟩, ⟨hresLen, hresArity⟩, by simp [deriveComposite], by simp [deriveComposite]⟩

/-- **Theorem 4c (Multi-Level Nesting — L1 Leaf Encapsulation)**:
    When a derived composite is instantiated as an atomic node (`regions = []`)
    inside an outer region, its free SSA captures are strictly a subset of its
    explicit boundary operand values — internal SSA values from `c.body` can
    never escape or violate outer dominance. -/
theorem derived_node_L1_encapsulation (node : IRNode)
    (hleaf : node.regions = []) (defined : List ValueId) :
    ∀ v ∈ collectFreeCapturesNodes defined [node],
      v ∈ nodeAllOperands node ∧ !defined.contains v := by
  intro v hv
  unfold collectFreeCapturesNodes at hv
  simp only [hleaf, collectFreeCapturesRegions, collectFreeCapturesNodes,
    List.mem_union_iff, List.not_mem_nil, or_false, List.mem_filter] at hv
  exact hv

/-- **Theorem 4d (Multi-Level Nesting — L4 Non-Terminator Safety)**:
    A derived composite schema has `isRegionBranchTerminator = false` and
    preserves the exported successor slots. A block terminator with CFG
    successors is distinct from a region branch terminator. -/
theorem derived_node_L4_non_branch_terminator (c : CompositeDef) (rounds : Nat := 8) :
    (deriveComposite c rounds).schema.mechanisms.flow.isRegionBranchTerminator = false ∧
    (deriveComposite c rounds).schema.successors = c.boundary.successors :=
  ⟨rfl, rfl⟩

/-- Graph facts alone cannot establish an interface declaration. -/
theorem synth_interface_declarations_unknown (c : CompositeDef) (rounds : Nat) :
    ∀ p ∈ (deriveComposite c rounds).schema.mechanisms.interfaces.declarations,
      p.2 = .unknown := by
  intro p hp
  simp only [InterfaceMech.declarations, deriveComposite, InterfaceMech.withFacts,
    Option.isNone_some, Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
    List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> rfl

/-- The legacy destination flag certifies trailing type equalities.
    Whenever `deriveComposite` synthesizes `interfaces.isDestinationStyle = true`,
    the composite has `results.length > 0`, `operands.length ≥ results.length`, and
    in EVERY model `ρ` of the canonical formula, each trailing `outs` operand slot
    has the exact same MLIR `Term` type as its paired result slot. -/
theorem synth_destinationStyle_sound (c : CompositeDef) (rounds : Nat := 8)
    (hdps : (deriveComposite c rounds).schema.mechanisms.interfaces.isDestinationStyle = true)
    (ρ : Env) (hsat : satCore ρ (deriveComposite c rounds).schema.formula.core) :
    c.boundary.results.length > 0 ∧
    c.boundary.operands.length ≥ c.boundary.results.length ∧
    ∀ pair ∈ (c.boundary.operands.drop (c.boundary.operands.length - c.boundary.results.length)).zip c.boundary.results,
      ∃ ov rv, pair.1.1.elemVar? = some ov ∧ pair.2.1.elemVar? = some rv ∧
        ρ.tVal ov = ρ.tVal rv := by
  simp only [deriveComposite, InterfaceMech.withFacts, Bool.and_eq_true, Bool.not_eq_true',
    List.isEmpty_eq_false_iff, decide_eq_true_eq, List.all_eq_true] at hdps
  rcases hdps with ⟨⟨hne, hge⟩, hall⟩
  refine ⟨List.length_pos_iff.mpr hne, hge, ?_⟩
  intro pair hmem
  have hp := hall pair hmem
  cases ho : pair.1.1.elemVar? with
  | none => simp [ho] at hp
  | some ov =>
      cases hr : pair.2.1.elemVar? with
      | none => simp [ho, hr] at hp
      | some rv =>
          refine ⟨ov, rv, rfl, rfl, ?_⟩
          simp only [ho, hr] at hp
          simp only [deriveComposite] at hsat
          exact coreTermVarsEq_sound ρ _ ov rv hsat hp

/-- The legacy inference flag records that every result slot was inferred. -/
theorem synth_inferShapedType_sound (c : CompositeDef) (rounds : Nat := 8)
    (hinf : (deriveComposite c rounds).schema.mechanisms.interfaces.isInferShapedType = true) :
    c.boundary.results.length > 0 ∧
    (deriveComposite c rounds).schema.mechanisms.algebraic.inferableResultSlots.length =
      c.boundary.results.length := by
  simp only [deriveComposite, InterfaceMech.withFacts, Bool.and_eq_true, Bool.not_eq_true',
    List.isEmpty_eq_false_iff, _root_.beq_iff_eq] at hinf
  exact ⟨List.length_pos_iff.mpr hinf.1, hinf.2⟩

end Essence
