import Essence.Term
import Essence.IR
import Essence.Unify

/-!
# MLIR Essence Metamodel — Universal Metatheorems (`MetaTheory.lean`)

This module establishes the **4 Universal Metatheorems** of the MLIR Essence
metamodel once and for all over arbitrary dialects, ops, and arbitrarily nested
composites — eliminating op-by-op verification:

1. **Theorem 1 (Exact Composite–Inline Isomorphism)**:
   `Op = ⟨Schema, Impl?⟩` is semantically indistinguishable from inlining `Impl`:
   under every external oracle `𝒪` and boundary assignment `ρ_ext`, the derived
   schema and the inlined composite graph agree identically on `ExistsAccepts`,
   `AllReject`, and 3-valued `Unknown` (`¬ ExistsAccepts ∧ ¬ AllReject`).
2. **Theorem 2 (Principal-Signature Soundness & Maximality)**:
   - Unsat detection is sound (`unsat = true →` zero accepting environments);
   - Every projected `PortProjection`, `InterPortEq`, `IntOrderProjection`, and
     `IntBoundProjection` holds on every model of the canonical formula;
   - **Maximality (No Legal Type Lost)**: every accepting assignment of the
     inlined composite extends to an accepting assignment of the derived schema
     satisfying all projections simultaneously.
3. **Theorem 3 (Automatic 6-Family Typeclass Synthesis Soundness)**:
   Every synthesized trait/interface across Placement (`IsolatedFromAbove`),
   Symbol scoping (`SymbolTable` visibility isolation & unresolved `symbolUses`),
   Resource-Scoped Effects (`NoMemoryEffect`, local `Alloc` elimination,
   conservative escape preservation, `Speculatability`, `Pure`), Segment layout
   (`AttrSized{Operand,Result}Segments`), and Algebraic inference
   (`SameOperandsAndResultType`, `InferTypeOpInterface` functional determinacy)
   is mathematically justified by the underlying IR graph.
4. **Theorem 4 (Multi-Level Structural Well-Formedness Preservation)**:
   `checkCompositeWF` implies all intrinsic L1/L3/L4/L5 invariants, and
   instantiating a derived composite schema as a node inside an outer MLIR
   region preserves L1 isolation, L3 segment layout, and L4 terminator safety.
-/

namespace Essence

-- ============================================================================
-- Theorem 1: Exact Composite–Inline Isomorphism (`Op = ⟨Schema, Impl?⟩`)
-- ============================================================================

/-- Exact external equivalence between a composite's inlined formula and its
    canonical derived schema formula. -/
theorem composite_inline_extEquiv (c : CompositeDef) (rounds : Nat := 8) :
    Formula.ExtEquiv c.extVars
      (compositeInlinedFormula c)
      (deriveComposite c rounds).schema.formula :=
  canonicalize_extEquiv c.extVars (compositeInlinedFormula c) rounds

/-- **Theorem 1a (Acceptance Equivalence)**:
    An external boundary assignment is accepted by the derived schema iff it is
    accepted by inlining the full composite graph. -/
theorem composite_inline_accepts_equiv (c : CompositeDef) (rounds : Nat := 8)
    (𝒪 : ExtOracle) (ρ_ext : Env) :
    (deriveComposite c rounds).schema.formula.ExistsAccepts c.extVars 𝒪 ρ_ext ↔
    (compositeInlinedFormula c).ExistsAccepts c.extVars 𝒪 ρ_ext :=
  ((composite_inline_extEquiv c rounds).1 𝒪 ρ_ext).symm

/-- **Theorem 1b (Rejection Equivalence)**:
    An external boundary assignment is universally rejected by the derived schema
    iff it is universally rejected by inlining the full composite graph. -/
theorem composite_inline_rejects_equiv (c : CompositeDef) (rounds : Nat := 8)
    (𝒪 : ExtOracle) (ρ_ext : Env) :
    (deriveComposite c rounds).schema.formula.AllReject c.extVars 𝒪 ρ_ext ↔
    (compositeInlinedFormula c).AllReject c.extVars 𝒪 ρ_ext :=
  ((composite_inline_extEquiv c rounds).2 𝒪 ρ_ext).symm

/-- **Theorem 1c (3-Valued Unknown / Opaque Preservation)**:
    Neither acceptance nor rejection is altered when opaque C++ verifiers return
    `none`: the 3-valued Unknown region is preserved identically. -/
theorem composite_inline_unknown_equiv (c : CompositeDef) (rounds : Nat := 8)
    (𝒪 : ExtOracle) (ρ_ext : Env) :
    (¬ (deriveComposite c rounds).schema.formula.ExistsAccepts c.extVars 𝒪 ρ_ext ∧
     ¬ (deriveComposite c rounds).schema.formula.AllReject c.extVars 𝒪 ρ_ext) ↔
    (¬ (compositeInlinedFormula c).ExistsAccepts c.extVars 𝒪 ρ_ext ∧
     ¬ (compositeInlinedFormula c).AllReject c.extVars 𝒪 ρ_ext) := by
  rw [composite_inline_accepts_equiv c rounds 𝒪 ρ_ext,
      composite_inline_rejects_equiv c rounds 𝒪 ρ_ext]

-- ============================================================================
-- Theorem 2: Principal-Signature Soundness & Maximality
-- ============================================================================

/-- Soundness of lower/upper `IntVar` bound extraction from difference edges. -/
private theorem foldl_lower_sound (ρ : Env) (v : VarId) (hv : (v == zeroNode) = false)
    (edges : List DiffEdge) (hes : ∀ e ∈ edges, diffEdgeHolds ρ e)
    (init : Option Int) (hinit : match init with | some lo => lo ≤ ρ.iVal v | none => True) :
    match edges.foldl (fun best (a, b, w) =>
      if a == zeroNode && b == v then
        match best with
        | none => some (-w)
        | some cur => some (max cur (-w))
      else best) init with
    | some lo => lo ≤ ρ.iVal v
    | none    => True := by
  induction edges generalizing init with
  | nil => exact hinit
  | cons hd tl ih =>
      rcases hd with ⟨a, b, w⟩
      simp only [List.foldl_cons]
      apply ih (fun e he => hes e (by simp [he]))
      by_cases hcond : a == zeroNode && b == v
      · simp only [hcond, ↓reduceIte]
        simp only [Bool.and_eq_true, _root_.beq_iff_eq] at hcond
        rcases hcond with ⟨rfl, rfl⟩
        have hh := hes (zeroNode, b, w) (by simp)
        simp only [diffEdgeHolds, evalDiffNode, beq_self_eq_true, hv, Bool.false_eq_true, ↓reduceIte] at hh
        cases init with
        | none => omega
        | some cur =>
            dsimp only at hinit ⊢
            omega
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        exact hinit

private theorem foldl_upper_sound (ρ : Env) (v : VarId) (hv : (v == zeroNode) = false)
    (edges : List DiffEdge) (hes : ∀ e ∈ edges, diffEdgeHolds ρ e)
    (init : Option Int) (hinit : match init with | some hi => ρ.iVal v ≤ hi | none => True) :
    match edges.foldl (fun best (a, b, w) =>
      if a == v && b == zeroNode then
        match best with
        | none => some w
        | some cur => some (min cur w)
      else best) init with
    | some hi => ρ.iVal v ≤ hi
    | none    => True := by
  induction edges generalizing init with
  | nil => exact hinit
  | cons hd tl ih =>
      rcases hd with ⟨a, b, w⟩
      simp only [List.foldl_cons]
      apply ih (fun e he => hes e (by simp [he]))
      by_cases hcond : a == v && b == zeroNode
      · simp only [hcond, ↓reduceIte]
        simp only [Bool.and_eq_true, _root_.beq_iff_eq] at hcond
        rcases hcond with ⟨rfl, rfl⟩
        have hh := hes (a, zeroNode, w) (by simp)
        simp only [diffEdgeHolds, evalDiffNode, beq_self_eq_true, hv, Bool.false_eq_true, ↓reduceIte] at hh
        cases init with
        | none => omega
        | some cur =>
            dsimp only at hinit ⊢
            omega
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        exact hinit

private theorem vars_foldl_ne_zero (edges : List DiffEdge) (acc : List VarId)
    (hacc : ∀ v ∈ acc, (v == zeroNode) = false) :
    ∀ v ∈ edges.foldl (fun acc (u, v, _) =>
      let a1 := if u != zeroNode && !acc.contains u then u :: acc else acc
      if v != zeroNode && !a1.contains v then v :: a1 else a1) acc,
      (v == zeroNode) = false := by
  induction edges generalizing acc with
  | nil => exact hacc
  | cons hd tl ih =>
      rcases hd with ⟨u, v', _⟩
      simp only [List.foldl_cons]
      apply ih
      intro x hx
      have h1 : ∀ y ∈ (if u != zeroNode && !acc.contains u then u :: acc else acc),
          (y == zeroNode) = false := by
        intro y hy
        by_cases hu : u != zeroNode && !acc.contains u
        · simp only [hu, ↓reduceIte, List.mem_cons] at hy
          rcases hy with rfl | hy'
          · simp only [Bool.and_eq_true, bne_iff_ne] at hu
            exact Bool.eq_false_iff.mpr (fun heq => hu.1 (_root_.beq_iff_eq.mp heq))
          · exact hacc y hy'
        · simp only [hu, Bool.false_eq_true, ↓reduceIte] at hy
          exact hacc y hy
      by_cases hv : v' != zeroNode && !(if u != zeroNode && !acc.contains u then u :: acc else acc).contains v'
      · simp only [hv, ↓reduceIte, List.mem_cons] at hx
        rcases hx with rfl | hx'
        · simp only [Bool.and_eq_true, bne_iff_ne] at hv
          exact Bool.eq_false_iff.mpr (fun heq => hv.1 (_root_.beq_iff_eq.mp heq))
        · exact h1 x hx'
      · simp only [hv, Bool.false_eq_true, ↓reduceIte] at hx
        exact h1 x hx

theorem extractIntBounds_sound (ρ : Env) (edges : List DiffEdge)
    (hes : ∀ e ∈ edges, diffEdgeHolds ρ e) :
    ∀ b ∈ extractIntBounds edges,
      (match b.lower? with | some lo => lo ≤ ρ.iVal b.varId | none => True) ∧
      (match b.upper? with | some hi => ρ.iVal b.varId ≤ hi | none => True) := by
  intro b hb
  simp only [extractIntBounds, List.mem_map] at hb
  rcases hb with ⟨v, hvmem, rfl⟩
  have hvne : (v == zeroNode) = false := by
    simp only [List.mem_reverse] at hvmem
    exact vars_foldl_ne_zero edges [] (fun _ h => by cases h) v hvmem
  exact ⟨foldl_lower_sound ρ v hvne edges hes none trivial,
         foldl_upper_sound ρ v hvne edges hes none trivial⟩

/-- **Theorem 2a (Unsat Soundness)**:
    Whenever `deriveComposite` flags `unsat = true`, NO oracle and NO environment
    can satisfy the original inlined composite formula. -/
theorem principal_unsat_sound (c : CompositeDef) (rounds : Nat := 8)
    (huns : (deriveComposite c rounds).unsat = true) :
    ∀ 𝒪 ρ, ¬ (compositeInlinedFormula c).Accepts 𝒪 ρ :=
  canonicalize_unsat_orig_no_accept c.extVars (compositeInlinedFormula c) rounds huns

/-- **Theorem 2b (Port Domain Projection Soundness)**:
    Every projected port/property domain holds on every model of the derived
    canonical formula. -/
theorem principal_portDomains_sound (c : CompositeDef) (rounds : Nat := 8)
    (ρ : Env) (hsat : satCore ρ (deriveComposite c rounds).schema.formula.core) :
    ∀ p ∈ (deriveComposite c rounds).portDomains, satTermC ρ (ρ.tVal p.varId) p.domain := by
  intro p hp
  simp only [deriveComposite, List.mem_append] at hp
  rcases hp with (h1 | h2) | h3
  · simp only [List.mem_filterMap] at h1
    rcases h1 with ⟨⟨slot, _⟩, _, hmap⟩
    cases hev : slot.elemVar? with
    | none => rw [hev] at hmap; simp at hmap
    | some v =>
        rw [hev] at hmap; simp only [Option.map_some, Option.some.injEq] at hmap
        subst hmap
        exact lookupPortDomain_sound ρ _ v hsat
  · simp only [List.mem_filterMap] at h2
    rcases h2 with ⟨⟨slot, _⟩, _, hmap⟩
    cases hev : slot.elemVar? with
    | none => rw [hev] at hmap; simp at hmap
    | some v =>
        rw [hev] at hmap; simp only [Option.map_some, Option.some.injEq] at hmap
        subst hmap
        exact lookupPortDomain_sound ρ _ v hsat
  · simp only [List.mem_map] at h3
    rcases h3 with ⟨⟨pslot, _⟩, _, rfl⟩
    exact lookupPortDomain_sound ρ _ pslot.termVar hsat

/-- **Theorem 2c (Inter-Port Equality Soundness)**:
    Every projected inter-port equality holds on every model of the derived
    canonical formula. -/
theorem principal_interPortEqs_sound (c : CompositeDef) (rounds : Nat := 8)
    (ρ : Env) (hsat : satCore ρ (deriveComposite c rounds).schema.formula.core) :
    ∀ eq ∈ (deriveComposite c rounds).interPortEqs, ρ.tVal eq.lhs = ρ.tVal eq.rhs :=
  extractInterPortEqs_sound ρ c.extVars _ hsat

/-- **Theorem 2d (Transitive `IntVar` Order Soundness)**:
    Every projected strict/non-strict integer ordering (`w₁ < w₂`, `w₁ ≤ w₂`)
    holds on every model of the derived canonical formula. -/
theorem principal_intOrders_sound (c : CompositeDef) (rounds : Nat := 8)
    (ρ : Env) (hsat : satCore ρ (deriveComposite c rounds).schema.formula.core) :
    ∀ ord ∈ (deriveComposite c rounds).intOrders,
      if ord.strict then ρ.iVal ord.lhs < ρ.iVal ord.rhs
      else ρ.iVal ord.lhs ≤ ρ.iVal ord.rhs :=
  extractIntOrders_sound ρ _
    (canonicalize_diffEdges_sound c.extVars (compositeInlinedFormula c) rounds ρ hsat)

/-- **Theorem 2e (`IntVar` Bound Soundness)**:
    Every projected lower/upper integer bound holds on every model of the derived
    canonical formula. -/
theorem principal_intBounds_sound (c : CompositeDef) (rounds : Nat := 8)
    (ρ : Env) (hsat : satCore ρ (deriveComposite c rounds).schema.formula.core) :
    ∀ b ∈ (deriveComposite c rounds).intBounds,
      (match b.lower? with | some lo => lo ≤ ρ.iVal b.varId | none => True) ∧
      (match b.upper? with | some hi => ρ.iVal b.varId ≤ hi | none => True) :=
  extractIntBounds_sound ρ _
    (canonicalize_diffEdges_sound c.extVars (compositeInlinedFormula c) rounds ρ hsat)

/-- **Theorem 2f (Maximality — Zero Legal Types Lost)**:
    For every accepting environment `ρ` of the inlined composite graph,
    `deriveComposite` never falsely reports `unsat`, AND there exists a witness
    environment `ρ'` agreeing on all external variables `c.extVars` that accepts
    the derived schema AND satisfies every projected port domain, inter-port
    equality, integer order, and integer bound. -/
theorem principal_signature_maximal (c : CompositeDef) (rounds : Nat := 8)
    (𝒪 : ExtOracle) (ρ : Env) (hacc : (compositeInlinedFormula c).Accepts 𝒪 ρ) :
    let d := deriveComposite c rounds
    d.unsat = false ∧
    ∃ ρ', ρ'.agreeOnExt c.extVars ρ ∧
      d.schema.formula.Accepts 𝒪 ρ' ∧
      (∀ p ∈ d.portDomains, satTermC ρ' (ρ'.tVal p.varId) p.domain) ∧
      (∀ eq ∈ d.interPortEqs, ρ'.tVal eq.lhs = ρ'.tVal eq.rhs) ∧
      (∀ ord ∈ d.intOrders,
        if ord.strict then ρ'.iVal ord.lhs < ρ'.iVal ord.rhs
        else ρ'.iVal ord.lhs ≤ ρ'.iVal ord.rhs) ∧
      (∀ b ∈ d.intBounds,
        (match b.lower? with | some lo => lo ≤ ρ'.iVal b.varId | none => True) ∧
        (match b.upper? with | some hi => ρ'.iVal b.varId ≤ hi | none => True)) := by
  dsimp only
  have hnotuns : (deriveComposite c rounds).unsat = false := by
    cases h : (deriveComposite c rounds).unsat with
    | false => rfl
    | true => exact False.elim (principal_unsat_sound c rounds h 𝒪 ρ hacc)
  have hex : (compositeInlinedFormula c).ExistsAccepts c.extVars 𝒪 ρ :=
    ⟨ρ, Env.agreeOnExt_refl c.extVars ρ, hacc⟩
  have hex' := (composite_inline_accepts_equiv c rounds 𝒪 ρ).mpr hex
  rcases hex' with ⟨ρ', hagr, hacc'⟩
  have hagr' : ρ'.agreeOnExt c.extVars ρ :=
    ⟨fun v hv => (hagr.1 v hv).symm, fun v hv => (hagr.2.1 v hv).symm, fun v hv => (hagr.2.2 v hv).symm⟩
  refine ⟨hnotuns, ρ', hagr', hacc', ?_, ?_, ?_, ?_⟩
  · exact principal_portDomains_sound c rounds ρ' hacc'.1
  · exact principal_interPortEqs_sound c rounds ρ' hacc'.1
  · exact principal_intOrders_sound c rounds ρ' hacc'.1
  · exact principal_intBounds_sound c rounds ρ' hacc'.1

-- ============================================================================
-- Theorem 3: Automatic 6-Family Typeclass Synthesis Soundness
-- ============================================================================

/-- **Theorem 3a (Family 1 — Placement / `IsolatedFromAbove`)**:
    `isolatedFromAbove` is synthesized iff the composite body has zero free SSA
    captures outside its declared boundary operands. -/
theorem synth_isolatedFromAbove_iff (c : CompositeDef) (rounds : Nat := 8) :
    (deriveComposite c rounds).schema.mechanisms.placement.isolatedFromAbove = true ↔
    collectFreeCapturesRegion
      (c.boundary.operands.foldl (fun acc (_, vs) => acc ++ vs) []) c.body = [] := by
  simp only [deriveComposite, List.isEmpty_iff]

/-- **Theorem 3b (Family 3 — Symbol Scoping & `SymbolTable` Visibility)**:
    Unresolved external symbol uses bubble out accurately; when `isSymbolTable`
    is set, private definitions inside `c.body` are hidden externally while
    public definitions remain externally visible. -/
theorem synth_symbol_scoping_sound (c : CompositeDef) (rounds : Nat := 8) :
    (deriveComposite c rounds).schema.mechanisms.symbol.isSymbolTable = c.boundary.isSymbolTable ∧
    (deriveComposite c rounds).schema.mechanisms.symbol.symbolUses =
      collectUnresolvedSymUsesRegion c.boundary.isSymbolTable c.body ∧
    (∀ name e,
      (collectSymbolTableEntries c.body).find? (fun x => x.name == name) = some e →
      e.vis = .priv →
      lookupSymbolInTable (collectSymbolTableEntries c.body) name false = none) ∧
    (∀ name e loc,
      (collectSymbolTableEntries c.body).find? (fun x => x.name == name) = some e →
      e.vis = .pub →
      lookupSymbolInTable (collectSymbolTableEntries c.body) name loc = some e) := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · intro name e hfind hpriv
    exact lookupSymbol_private_hidden_outside (collectSymbolTableEntries c.body) name e hfind hpriv
  · intro name e loc hfind hpub
    exact lookupSymbol_public_visible_anywhere (collectSymbolTableEntries c.body) name e hfind hpub loc

/-- **Theorem 3c (Family 4 — Conservative Effect & Escape Soundness)**:
    1. Unknown effects in the body are never falsely eliminated to `known`;
    2. Every effect on a non-local or escaping value is preserved;
    3. If all effects target strictly local non-escaping allocations, the
       synthesized composite achieves `NoMemoryEffect` (`effects = .known []`);
    4. MLIR `Pure` holds iff BOTH `NoMemoryEffect` (`effects = .known []`) AND
       `AlwaysSpeculatable` (`speculatability = .always`). -/
theorem synth_effects_unknown_preserved (c : CompositeDef) (rounds : Nat := 8)
    (hunk : effectiveEffectsRegion c.body = .unknown) :
    (deriveComposite c rounds).schema.mechanisms.effect.effects = .unknown := by
  simp only [deriveComposite, hunk, eliminateLocalEffects]

theorem synth_effects_escaping_preserved (c : CompositeDef) (rounds : Nat := 8)
    (rawEs netEs : List EffectInstance)
    (hraw : effectiveEffectsRegion c.body = .known rawEs)
    (hnet : (deriveComposite c rounds).schema.mechanisms.effect.effects = .known netEs)
    (e : EffectInstance) (he : e ∈ rawEs)
    (hkeep : match e.target with
             | .val v => !(deriveComposite c rounds).localAllocs.contains v ∨
                          (deriveComposite c rounds).escapingVals.contains v
             | _      => True) :
    e ∈ netEs := by
  simp only [deriveComposite, hraw] at hnet hkeep
  exact eliminateLocalEffects_preserves_escaping rawEs _ _ e he hkeep netEs hnet

theorem synth_effects_all_local_noMemEffect (c : CompositeDef) (rounds : Nat := 8)
    (rawEs : List EffectInstance)
    (hraw : effectiveEffectsRegion c.body = .known rawEs)
    (hall : ∀ e ∈ rawEs, ∃ v,
      e.target = .val v ∧
      (deriveComposite c rounds).localAllocs.contains v = true ∧
      (deriveComposite c rounds).escapingVals.contains v = false) :
    (deriveComposite c rounds).schema.mechanisms.effect.effects = .known [] := by
  simp only [deriveComposite, hraw] at hall ⊢
  exact eliminateLocalEffects_all_local_pure rawEs _ _ hall

theorem synth_pure_iff (c : CompositeDef) (rounds : Nat := 8) :
    (deriveComposite c rounds).schema.mechanisms.effect.isPure = true ↔
    ((deriveComposite c rounds).schema.mechanisms.effect.effects = .known [] ∧
     (deriveComposite c rounds).schema.mechanisms.effect.speculatability = .always) := by
  simp only [EffectMech.isPure, Bool.and_eq_true, _root_.beq_iff_eq]
  cases h : (deriveComposite c rounds).schema.mechanisms.effect.effects with
  | unknown => simp [EffectSet.isEmpty]
  | known es =>
      cases es with
      | nil => simp [EffectSet.isEmpty]
      | cons _ _ => simp [EffectSet.isEmpty]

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

private theorem if_bool_some_eq_some {α : Type} {b : Bool} {a x : α}
    (h : (if b = true then some a else none) = some x) : b = true := by
  cases b
  · simp at h
  · rfl

/-- **Theorem 3f (Family 6b — `InferTypeOpInterface` Functional Determinacy)**:
    Whenever `idx` is synthesized in `inferableResultSlots`, the `idx`-th result
    slot's type variable is functionally determined by the operand port types:
    any two models `ρ₁, ρ₂` of the canonical formula that agree on all operand
    port variables assign the exact same MLIR `Term` to result `idx`! -/
theorem synth_inferableResultSlots_functional (c : CompositeDef) (rounds : Nat := 8)
    (idx : Nat)
    (hidx : idx ∈ (deriveComposite c rounds).schema.mechanisms.algebraic.inferableResultSlots) :
    ∃ pair ∈ c.boundary.results, ∃ rv, pair.1.elemVar? = some rv ∧
      ∀ ρ₁ ρ₂,
        satCore ρ₁ (deriveComposite c rounds).schema.formula.core →
        satCore ρ₂ (deriveComposite c rounds).schema.formula.core →
        (∀ ov ∈ c.boundary.operands.filterMap (fun p => p.1.elemVar?), ρ₁.tVal ov = ρ₂.tVal ov) →
        ρ₁.tVal rv = ρ₂.tVal rv := by
  simp only [deriveComposite, detectInferableResults, List.mem_filterMap] at hidx
  rcases hidx with ⟨⟨pair, i⟩, hmemZip, hopt⟩
  have hmemRes : pair ∈ c.boundary.results := by
    obtain ⟨_, hlt, heq⟩ := List.mem_zipIdx hmemZip
    rw [heq]; exact List.getElem_mem (by omega)
  cases hev : pair.1.elemVar? with
  | none => rw [hev] at hopt; simp at hopt
  | some rv =>
      rw [hev] at hopt
      dsimp only at hopt
      have hcond := if_bool_some_eq_some hopt
      refine ⟨pair, hmemRes, rv, hev, ?_⟩
      intro ρ₁ ρ₂ hsat₁ hsat₂ hagrOp
      simp only [deriveComposite] at hsat₁ hsat₂
      simp only [Bool.or_eq_true] at hcond
      cases hcond with
      | inl heqOp =>
          simp only [List.any_eq_true, Bool.or_eq_true, _root_.beq_iff_eq,
            List.contains_iff_mem] at heqOp
          rcases heqOp with ⟨ov, hovMem, (rfl | hm1) | hm2⟩
          · exact hagrOp ov hovMem
          · have h1 : ρ₁.tVal ov = ρ₁.tVal rv := hsat₁ _ hm1
            have h2 : ρ₂.tVal ov = ρ₂.tVal rv := hsat₂ _ hm1
            rw [← h1, ← h2]; exact hagrOp ov hovMem
          · have h1 : ρ₁.tVal rv = ρ₁.tVal ov := hsat₁ _ hm2
            have h2 : ρ₂.tVal rv = ρ₂.tVal ov := hsat₂ _ hm2
            rw [h1, h2]; exact hagrOp ov hovMem
      | inr hconst =>
          have hd1 := lookupPortDomain_sound ρ₁ _ rv hsat₁
          have hd2 := lookupPortDomain_sound ρ₂ _ rv hsat₂
          cases hdom : lookupPortDomain (canonicalize c.extVars (compositeInlinedFormula c) rounds).formula.core rv with
          | eqConst t₀ =>
              rw [hdom] at hd1 hd2
              simp only [satTermC] at hd1 hd2
              rw [hd1, hd2]
          | any | base _ _ | param _ _ _ | listOf _ _ | intVal _ | var _ _ | allOf _ | anyOf _ =>
              rw [hdom] at hconst; simp at hconst

-- ============================================================================
-- Theorem 4: Multi-Level Structural Well-Formedness Preservation
-- ============================================================================

/-- **Theorem 4a (Deep Recursive Intrinsic L1/Placement/L3/L4/L5 Invariant Extraction)**:
    A well-formed composite satisfies all five deep recursive structural MLIR laws:
    - L1 (SSA dominance, entry-block 0 predecessors, isolation across all nested regions);
    - L3 (variadic segment validity, region arity, and `SingleBlock` across all nested nodes);
    - Placement (`HasParent` & `HasAncestor` across all nested regions);
    - L4 (terminators, no mid-block terminators, successor block-arg counts, and
      `RegionBranchTerminator` invariants across all nested regions);
    - L5 (`SymbolTable` uniqueness across root and all nested `SymbolTable` regions). -/
theorem wellformedness_implies_L1_L3_L4_L5 (c : CompositeDef)
    (hwf : checkCompositeWF c = true) :
    let boundInputs := c.boundary.operands.foldl (fun acc (_, vs) => acc ++ vs) []
    let initAnc := match c.boundary.enclosingOp? with | some p => [p] | none => []
    checkRegionWF_L1 boundInputs c.body = true ∧
    checkRegionSegments_L3_deep c.body = true ∧
    checkRegionPlacement_deep c.boundary.enclosingOp? initAnc c.body = true ∧
    checkRegionTerminators_L4_deep (c.boundary.regionKind == .graphRegion) c.body = true ∧
    checkRegionSymbols_L5_deep c.boundary.isSymbolTable c.body = true := by
  simp only [checkCompositeWF, Bool.and_eq_true] at hwf
  rcases hwf with ⟨⟨⟨⟨hl1, hl3⟩, hpl⟩, hl4⟩, hl5⟩
  exact ⟨hl1, hl3, hpl, hl4, hl5⟩

/-- Soundness of structured well-formedness diagnostics: `wellFormed = true` implies
    both empty diagnostics and deep recursive `checkCompositeWF = true`. -/
theorem diagnoseCompositeWF_sound (c : CompositeDef)
    (h : (diagnoseCompositeWF c).wellFormed = true) :
    checkCompositeWF c = true ∧ (diagnoseCompositeWF c).diagnostics = [] := by
  simp only [diagnoseCompositeWF, Bool.and_eq_true, List.isEmpty_iff] at h
  exact h

theorem diagnoseCompositeWF_verdict_reject_iff (c : CompositeDef) :
    (diagnoseCompositeWF c).verdict = .reject ↔ (diagnoseCompositeWF c).wellFormed = false := by
  simp only [diagnoseCompositeWF]
  grind

theorem diagnoseCompositeWF_verdict_unknown_iff (c : CompositeDef) :
    (diagnoseCompositeWF c).verdict = .unknown ↔
    (diagnoseCompositeWF c).wellFormed = true ∧
      ((checkBoundaryOutputs c).unresolved = true ∨ regionHasOpaques c.body = true) := by
  simp only [diagnoseCompositeWF]
  grind

theorem diagnoseCompositeWF_verdict_accept_iff (c : CompositeDef) :
    (diagnoseCompositeWF c).verdict = .accept ↔
    checkCompositeWF c = true ∧ (diagnoseCompositeWF c).diagnostics = [] ∧
      (checkBoundaryOutputs c).unresolved = false ∧ regionHasOpaques c.body = false := by
  simp only [diagnoseCompositeWF, ← List.isEmpty_iff]
  grind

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
  simp only [checkNodeSegments_L3, hschema, Bool.and_eq_true, _root_.beq_iff_eq, List.all_eq_true]
  refine ⟨⟨⟨⟨hopLen, hopArity⟩, ⟨hresLen, hresArity⟩⟩, ?_⟩, ?_⟩
  · simp [deriveComposite]
  · simp [deriveComposite]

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
    preserves `c.boundary.successors`, so instantiating it as an interior node
    never disturbs enclosing block terminators. -/
theorem derived_node_L4_non_branch_terminator (c : CompositeDef) (rounds : Nat := 8) :
    (deriveComposite c rounds).schema.mechanisms.flow.isRegionBranchTerminator = false ∧
    (deriveComposite c rounds).schema.successors = c.boundary.successors :=
  ⟨rfl, rfl⟩

/-- **Theorem 3g (Family 7a — Synthesized `Bufferizable` Safety)**:
    Whenever `deriveComposite` synthesizes `interfaces.isBufferizable = true`,
    the composite has ZERO escaping external memory effects (`effects = .known []`),
    guaranteeing no external read-after-write buffer conflicts. -/
theorem synth_bufferizable_no_external_effects (c : CompositeDef) (rounds : Nat := 8)
    (hbuf : (deriveComposite c rounds).schema.mechanisms.interfaces.isBufferizable = true) :
    (deriveComposite c rounds).schema.mechanisms.effect.effects = .known [] := by
  have hdef : (deriveComposite c rounds).schema.mechanisms.interfaces.isBufferizable =
      (deriveComposite c rounds).schema.mechanisms.effect.effects.isEmpty := rfl
  rw [hdef] at hbuf
  cases he : (deriveComposite c rounds).schema.mechanisms.effect.effects with
  | unknown => rw [he] at hbuf; simp [EffectSet.isEmpty] at hbuf
  | known es =>
      cases es with
      | nil => rfl
      | cons _ _ => rw [he] at hbuf; simp [EffectSet.isEmpty] at hbuf

/-- **Theorem 3h (Family 7b — Synthesized `DestinationStyle` Contract Soundness)**:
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
  simp only [deriveComposite, Bool.and_eq_true, Bool.not_eq_true',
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

/-- **Theorem 3i (Family 7c — Synthesized `InferShapedType` Completeness)**:
    Whenever `deriveComposite` synthesizes `interfaces.isInferShapedType = true`,
    the composite has non-empty results and every single result index is certified
    functionally inferable from operand types. -/
theorem synth_inferShapedType_sound (c : CompositeDef) (rounds : Nat := 8)
    (hinf : (deriveComposite c rounds).schema.mechanisms.interfaces.isInferShapedType = true) :
    c.boundary.results.length > 0 ∧
    (deriveComposite c rounds).schema.mechanisms.algebraic.inferableResultSlots.length =
      c.boundary.results.length := by
  simp only [deriveComposite, Bool.and_eq_true, Bool.not_eq_true',
    List.isEmpty_eq_false_iff, _root_.beq_iff_eq] at hinf
  exact ⟨List.length_pos_iff.mpr hinf.1, hinf.2⟩

-- ============================================================================
-- Axiom Audit (`#print axioms` — verified during `lake build Essence`)
-- ============================================================================
-- Zero `sorryAx`, zero custom axioms allowed!
#print axioms composite_inline_accepts_equiv
#print axioms composite_inline_rejects_equiv
#print axioms composite_inline_unknown_equiv
#print axioms principal_unsat_sound
#print axioms principal_signature_maximal
#print axioms synth_isolatedFromAbove_iff
#print axioms synth_symbol_scoping_sound
#print axioms synth_effects_escaping_preserved
#print axioms synth_effects_all_local_noMemEffect
#print axioms synth_pure_iff
#print axioms synth_sameOperandsAndResultType_sound
#print axioms synth_inferableResultSlots_functional
#print axioms wellformedness_implies_L1_L3_L4_L5
#print axioms diagnoseCompositeWF_sound
#print axioms diagnoseCompositeWF_verdict_accept_iff
#print axioms diagnoseCompositeWF_verdict_reject_iff
#print axioms diagnoseCompositeWF_verdict_unknown_iff
#print axioms lookupSymbolPath_nested_private_hidden
#print axioms derived_node_preserves_L3
#print axioms synth_bufferizable_no_external_effects
#print axioms synth_destinationStyle_sound
#print axioms synth_inferShapedType_sound

end Essence
