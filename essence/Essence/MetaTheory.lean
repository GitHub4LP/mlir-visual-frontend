import Essence.Term
import Essence.IR
import Essence.Environment.Completion
import Essence.Effects.Visibility
import Essence.Unify
import Essence.Formation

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
  (canonicalize_extEquiv c.retainedVars (compositeInlinedFormula c) rounds).hide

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
  canonicalize_unsat_orig_no_accept c.retainedVars (compositeInlinedFormula c) rounds huns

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
  · simp only [List.mem_flatMap, List.mem_map] at h3
    rcases h3 with ⟨⟨_, _⟩, _, v, _, rfl⟩
    exact lookupPortDomain_sound ρ _ v hsat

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
    (canonicalize_diffEdges_sound c.retainedVars (compositeInlinedFormula c) rounds ρ hsat)

/-- **Theorem 2e (`IntVar` Bound Soundness)**:
    Every projected lower/upper integer bound holds on every model of the derived
    canonical formula. -/
theorem principal_intBounds_sound (c : CompositeDef) (rounds : Nat := 8)
    (ρ : Env) (hsat : satCore ρ (deriveComposite c rounds).schema.formula.core) :
    ∀ b ∈ (deriveComposite c rounds).intBounds,
      (match b.lower? with | some lo => lo ≤ ρ.iVal b.varId | none => True) ∧
      (match b.upper? with | some hi => ρ.iVal b.varId ≤ hi | none => True) :=
  extractIntBounds_sound ρ _
    (canonicalize_diffEdges_sound c.retainedVars (compositeInlinedFormula c) rounds ρ hsat)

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

/-- A missing inner signature stays pending across every surrounding table.
    The lookup and call-site judgments cannot rebind it at the use site. -/
theorem pending_symbol_no_fallback (u : SymbolUseSpec) (r : IRRegion) (scope : List String) (n : IRNode)
    (h : u.scope?.isSome) : u.atTable? r scope = some u ∧ resolveNodeSymUsePath? n u = none := by
  simp [SymbolUseSpec.atTable?, resolveNodeSymUsePath?, h]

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
  induction rows with
  | nil => simp [returnBindings, satCore]
  | cons row rows ih =>
    rw [returnBindings, List.flatMap_cons, satCore_append, List.forall_mem_cons]
    refine and_congr ?_ ih
    rw [← forwardingEq_iff]
    split <;> simp_all only [satCore, List.forall_mem_singleton, satConstraint, IntCmp.eval,
      IntExpr.eval, Int.ofNat_inj, true_and, false_and]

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

/-- Slot-only summaries cover every pair in a group. With a matching fixed
    partition the same law applies to the singleton groups at each position. -/
theorem synth_alias_escape (c : CompositeDef) (rounds : Nat) (n : IRNode)
    (hschema : n.schema = (deriveComposite c rounds).schema)
    (i j : Nat) (r o : PortSlot × List ValueId) (x y : ValueId)
    (hr : (if n.elements.isSome then c.boundary.elements else c.boundary).results[i]? = some r)
    (ho : (if n.elements.isSome then c.boundary.elements else c.boundary).operands[j]? = some o)
    (hpath : ∃ v ∈ o.2, Escapes (collectEscapeEdgesRegion c.body)
      (r.2 ++ c.body.returnRows.flatMap
        ((if n.elements.isSome then c.boundary.elements else c.boundary).resultSlice i)) v)
    (hx : x ∈ ((if n.elements.isSome then singles n.resultVals else n.resultVals)[i]?).getD [])
    (hy : y ∈ ((if n.elements.isSome then singles n.operandVals else n.operandVals)[j]?).getD [])
    (edges : List (ValueId × ValueId)) (seeds : List ValueId)
    (hctx : ∀ e ∈ instantiateAliases n, e ∈ edges)
    (hvis : x ∈ computeEscapingValues edges seeds) :
    y ∈ computeEscapingValues edges seeds := by
  have ha := (mem_boundaryAliases_iff _ _ c.body.returnRows i j).mpr ⟨r, o, hr, ho, hpath⟩
  rw [mem_computeEscapingValues_iff] at hvis ⊢
  apply Escapes.step (hctx (x, y) ?_) hvis
  have he : n.schema.mechanisms.effect.elements = c.elementBindings (collectEscapeEdgesRegion c.body) := by
    rw [hschema]; rfl
  cases e : n.elements with
  | none =>
    simp only [e, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at ha hx hy
    simp only [instantiateAliases, e, hschema]
    exact List.mem_flatMap.mpr ⟨_, ha, List.mem_flatMap.mpr ⟨x, hx, List.mem_map.mpr ⟨y, hy, rfl⟩⟩⟩
  | some a =>
    simp only [e, Option.isSome_some, ↓reduceIte] at ha hx hy
    simp only [instantiateAliases, e]
    rw [IRNode.elements, he, CompositeDef.elementBindings] at e
    dsimp only at e
    split at e
    · contradiction
    simp only [Option.filter_eq_some_iff] at e
    cases e.1
    exact List.mem_flatMap.mpr ⟨_, ha, List.mem_flatMap.mpr ⟨x, hx, List.mem_map.mpr ⟨y, hy, rfl⟩⟩⟩

/-- New bindings use existing CFG edges. Every incoming value has a path
    to the same provider before the parameter gets its own binding. -/
theorem closeForwarding_sound (cfg known : List (ValueId × ValueId)) (fuel : Nat) :
    let out := closeForwarding cfg known fuel
    known ⊆ out ∧ ∀ e ∈ out, e ∈ known ∨ e ∈ cfg ∧
      ∃ prior : List (ValueId × ValueId), prior ⊆ out ∧ prior.lookup e.1 = none ∧
        ∀ w, (e.1, w) ∈ cfg → Escapes prior [w] (forwardingOrigin prior e.2) := by
  induction fuel generalizing known with
  | zero => exact ⟨fun _ h => h, fun _ h => .inl h⟩
  | succ fuel ih =>
    simp only [closeForwarding]
    split
    · exact ⟨fun _ h => h, fun _ h => .inl h⟩
    · refine ⟨fun _ h => (ih _).1 (List.mem_append_right _ h), ?_⟩
      rintro ⟨p, v⟩ he
      rcases (ih _).2 _ he with added | old
      · rcases List.mem_append.mp added with new | orig
        · obtain ⟨mem, ok⟩ := List.mem_filter.mp new
          simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, List.all_eq_true] at ok
          refine .inr ⟨mem, known, fun _ h => (ih _).1 (List.mem_append_right _ h), ok.1, ?_⟩
          intro w hw
          have same : forwardingOrigin known v = forwardingOrigin known w := by
            simpa using ok.2 (p, w) hw
          rw [show (p, v).2 = v from rfl, same]
          exact forwardingOrigin_path _ _
        · exact .inl orig
      · exact .inr old

/-- Exact bindings can never bypass the more general escape analysis. -/
theorem CompositeDef.forwarding_subset (c : CompositeDef) :
    c.forwardingEdges ⊆ collectEscapeEdgesRegion c.body := by
  have atNode (n : IRNode) : n.instantiateForwarding ⊆ instantiateAliases n := by
    intro p hp
    simp only [IRNode.instantiateForwarding] at hp
    split at hp
    · contradiction
    rename_i valid
    simp only [aliasSlotsValid, OpSchema.validElements, Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true,
      List.all_eq_true, List.contains_iff_mem] at valid
    simp only [instantiateAliases]
    cases e : n.elements with
    | some a =>
      simp only [e] at hp; dsimp only
      have ha := (Option.filter_eq_some_iff.mp e).1
      obtain ⟨⟨⟨ok, _⟩, _⟩, _⟩ := valid
      rw [ha] at ok
      simp only [Option.all_some, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at ok
      obtain ⟨a, h, he⟩ := List.mem_flatMap.mp hp
      exact List.mem_flatMap.mpr ⟨a, ok.2 _ h, he⟩
    | none =>
      simp only [e] at hp; dsimp only
      obtain ⟨a, ha, h⟩ := List.mem_filterMap.mp hp
      split at h <;> try contradiction
      cases h
      refine List.mem_flatMap.mpr ⟨a, (valid.2 a ha).1.1, ?_⟩
      simp_all only [Option.getD_some, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
        List.append_nil, List.mem_singleton]
  have nodes (ns : List IRNode) : ns.flatMap IRNode.instantiateForwarding ⊆ collectEscapeEdgesNodes ns := by
    induction ns with
    | nil => exact List.nil_subset _
    | cons n ns ih =>
      rw [List.flatMap_cons, collectEscapeEdgesNodes]
      intro p hp
      rw [List.mem_append, List.mem_append, List.mem_append]
      exact (List.mem_append.mp hp).imp (fun h => .inl (.inl (atNode n h))) (fun h => ih h)
  have blocks (bs : List IRBlock) : (bs.flatMap fun b => b.nodes.flatMap IRNode.instantiateForwarding)
      ⊆ collectEscapeEdgesBlocks bs := by
    induction bs with
    | nil => exact List.nil_subset _
    | cons b bs ih =>
      cases b
      rw [List.flatMap_cons, collectEscapeEdgesBlocks]
      intro p hp
      exact List.mem_append.mpr ((List.mem_append.mp hp).imp (fun h => nodes _ h) (fun h => ih h))
  intro p hp
  simp only [CompositeDef.forwardingEdges] at hp
  split at hp
  · contradiction
  rw [collectEscapeEdgesRegion]
  rcases (closeForwarding_sound _ _ _).2 _ hp with h | ⟨h, _⟩
  · exact List.mem_append_right _ (blocks _ (List.mem_filter.mp h).1)
  · apply List.mem_append_left
    unfold IRRegion.explicitForwarding at h
    split at h
    · contradiction
    · exact (List.mem_filter.mp h).1

theorem CompositeDef.escaping_origin (c : CompositeDef) (seeds : List ValueId) {v : ValueId}
    (h : Escapes (collectEscapeEdgesRegion c.body) seeds v) :
    Escapes (collectEscapeEdgesRegion c.body) seeds (forwardingOrigin c.forwardingEdges v) := by
  generalize hw : forwardingOrigin c.forwardingEdges v = w
  have p := forwardingOrigin_path c.forwardingEdges v
  rw [hw] at p
  clear hw
  induction p with
  | seed hv => simp at hv; subst hv; exact h
  | step he _ ih => exact .step (c.forwarding_subset he) ih

private theorem forwarding_path (b : CompositeBoundary) (p : EffectProjection)
    (es edges : List (ValueId × ValueId)) (i j : Nat)
    (hb : p.boundary = { b with results := b.results.map (Prod.map id (List.map (forwardingOrigin es))) })
    (rows : List (List ValueId)) (h : ⟨i, j⟩ ∈ p.forwarding (boundaryAliases b edges rows)) :
    ∃ r o v w, b.results[i]? = some (r, [v]) ∧ b.operands[j]? = some (o, [w]) ∧
      Escapes es [v] w ∧ ∀ row ∈ p.rows, p.boundary.resultSlice i row = [w] := by
  obtain ⟨ha, he⟩ := List.mem_filter.mp h
  obtain ⟨⟨r, rs⟩, ⟨o, os⟩, hr, ho, _⟩ := (mem_boundaryAliases_iff _ _ rows i j).mp ha
  have res := congrArg (fun x : CompositeBoundary => x.results[i]?) hb
  have ops := congrArg (fun x : CompositeBoundary => x.operands[j]?) hb
  simp only [List.getElem?_map, hr, ho, Option.map_some, Prod.map, id_eq] at res ops
  simp only [res, ops] at he
  match rs, os with
  | [v], [w] =>
    simp only [List.map_cons, List.map_nil, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at he
    obtain ⟨⟨⟨_, rfl⟩, _⟩, all⟩ := he
    exact ⟨_, _, _, _, hr, ho, forwardingOrigin_path _ _, all⟩
  | [], _ | _ :: _ :: _, _ | [_], [] | [_], _ :: _ :: _ => simp at he

/-- Both singleton slots and individual elements trace real direct bindings. -/
theorem synth_forwarding (c : CompositeDef) (rounds i j : Nat)
    (h : ⟨i, j⟩ ∈ (deriveComposite c rounds).schema.mechanisms.effect.forwarding) :
    ∃ r o v w, c.boundary.results[i]? = some (r, [v]) ∧ c.boundary.operands[j]? = some (o, [w]) ∧
      Escapes c.forwardingEdges [v] w ∧ ∀ row ∈ c.effectProjection.rows,
        c.effectProjection.boundary.resultSlice i row = [w] :=
  forwarding_path c.boundary c.effectProjection _ (collectEscapeEdgesRegion c.body) i j rfl c.body.returnRows h

theorem synth_element_forwarding (c : CompositeDef) (rounds i j : Nat) (e : ElementBindings)
    (he : (deriveComposite c rounds).schema.mechanisms.effect.elements = some e)
    (h : ⟨i, j⟩ ∈ e.forwarding) :
    ∃ r o v w, c.boundary.elements.results[i]? = some (r, [v]) ∧
      c.boundary.elements.operands[j]? = some (o, [w]) ∧ Escapes c.forwardingEdges [v] w ∧
      ∀ row ∈ c.effectProjection.rows, c.effectProjection.boundary.elements.resultSlice i row = [w] := by
  change c.elementBindings (collectEscapeEdgesRegion c.body) = some e at he
  unfold CompositeDef.elementBindings at he
  dsimp only at he
  split at he
  · contradiction
  cases he
  exact forwarding_path c.boundary.elements { c.effectProjection with boundary := c.effectProjection.boundary.elements }
    c.forwardingEdges (collectEscapeEdgesRegion c.body) i j
    (c.boundary.elements_mapResults (forwardingOrigin c.forwardingEdges)) c.body.returnRows h

/-- **Theorem 3c (Family 4 — Conservative Effect & Escape Soundness)**:
    1. Unknown effects in the body are never falsely eliminated to `known`;
    2. Every non-local or escaping effect survives projection onto the boundary;
    3. If all effects target strictly local non-escaping allocations, the
       synthesized composite achieves `NoMemoryEffect` (`effects = .known []`);
    4. MLIR `Pure` holds iff BOTH `NoMemoryEffect` (`effects = .known []`) AND
       `AlwaysSpeculatable` (`speculatability = .always`). -/
theorem synth_effects_unknown_preserved (c : CompositeDef) (rounds : Nat := 8)
    (hunk : effectiveEffectsRegion c.body = .unknown) :
    (deriveComposite c rounds).schema.mechanisms.effect.effects = .unknown := by
  simp only [deriveComposite, CompositeDef.effectSummary, hunk, eliminateLocalEffects, exportEffects]

theorem synth_effects_escaping_preserved (c : CompositeDef) (rounds : Nat := 8)
    (rawEs netEs : List EffectInstance)
    (hraw : effectiveEffectsRegion c.body = .known rawEs)
    (hnet : (deriveComposite c rounds).schema.mechanisms.effect.effects = .known netEs)
    (e : EffectInstance) (he : e ∈ rawEs)
    (hkeep : match effectOrigin c.effectProjection.edges rawEs e with
             | .val v => !(deriveComposite c rounds).localAllocs.contains v ∨
                          (deriveComposite c rounds).escapingVals.contains v
             | .through vs _ => vs.any (deriveComposite c rounds).escapingVals.contains = true
             | _      => True) :
    c.effectProjection.publish e ∈ netEs := by
  let d := deriveComposite c rounds
  have h : exportEffects c.effectProjection (eliminateLocalEffects (.known rawEs) d.localAllocs
      d.escapingVals c.effectProjection.edges) = .known netEs := by rw [← hraw]; exact hnet
  cases hlocal : eliminateLocalEffects (.known rawEs) d.localAllocs d.escapingVals c.effectProjection.edges with
  | unknown => rw [hlocal] at h; contradiction
  | known es =>
    rw [hlocal] at h
    have he' := eliminateLocalEffects_preserves_escaping rawEs d.localAllocs d.escapingVals e he hkeep es hlocal
    rw [← EffectSet.known.inj h]
    exact List.mem_map.mpr ⟨e, he', rfl⟩

theorem synth_effects_all_local_noMemEffect (c : CompositeDef) (rounds : Nat := 8)
    (rawEs : List EffectInstance)
    (hraw : effectiveEffectsRegion c.body = .known rawEs)
    (hall : ∀ e ∈ rawEs, ∃ v,
      effectOrigin c.effectProjection.edges rawEs e = .val v ∧
      (deriveComposite c rounds).localAllocs.contains v = true ∧
      (deriveComposite c rounds).escapingVals.contains v = false) :
    (deriveComposite c rounds).schema.mechanisms.effect.effects = .known [] := by
  let d := deriveComposite c rounds
  change exportEffects c.effectProjection (eliminateLocalEffects (effectiveEffectsRegion c.body)
    d.localAllocs d.escapingVals c.effectProjection.edges) = .known []
  rw [hraw, eliminateLocalEffects_all_local_pure rawEs _ _ hall]
  rfl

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
  rcases hwf with ⟨⟨⟨⟨⟨_, hl1⟩, hl3⟩, hpl⟩, hl4⟩, hl5⟩
  exact ⟨hl1, hl3, hpl, hl4, hl5⟩

theorem checkCompositeWF_uniqueSSA (c : CompositeDef) (h : checkCompositeWF c = true) :
    c.unambiguousInputs = true ∧ (regionAllDefined c.body).Nodup := by
  simp only [checkCompositeWF, CompositeDef.uniqueBinders, CompositeDef.uniqueSSA, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1.1.1

theorem checkCompositeWF_uniqueOwners (c : CompositeDef) (h : checkCompositeWF c = true) :
    (regionAllDefined c.body .owners).Nodup := by
  simp only [checkCompositeWF, CompositeDef.uniqueBinders, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1.1.2

/-- Soundness of structured well-formedness diagnostics: `wellFormed = true` implies
    both empty diagnostics and deep recursive `checkCompositeWF = true`. -/
theorem diagnoseCompositeWF_sound (c : CompositeDef)
    (h : (diagnoseCompositeWF c).wellFormed = true) :
    checkCompositeWF c = true ∧ (diagnoseCompositeWF c).diagnostics = [] := by
  simp only [diagnoseCompositeWF, diagnoseDefinitionWF, Bool.and_eq_true, List.isEmpty_iff] at h
  exact h

theorem diagnoseCompositeWF_verdict_reject_iff (c : CompositeDef) :
    (diagnoseCompositeWF c).verdict = .reject ↔ (diagnoseCompositeWF c).wellFormed = false := by
  simp only [diagnoseCompositeWF, diagnoseDefinitionWF]
  cases h : checkCompositeWF c <;> simp <;> grind

theorem diagnoseCompositeWF_verdict_unknown_iff (c : CompositeDef) :
    (diagnoseCompositeWF c).verdict = .unknown ↔
    (diagnoseCompositeWF c).wellFormed = true ∧
      ((checkBoundaryOutputs c).unresolved = true ∨ regionHasOpaques c.body = true ∨ c.hasPendingSymbols = true ∨
        c.environmentVerdict ≠ .accept ∨ c.delegation.formula.opaques.isEmpty = false) := by
  simp only [diagnoseCompositeWF, diagnoseDefinitionWF, CompositeDef.environmentVerdict, UseEnvironment.check]
  cases h : checkCompositeWF c <;> simp <;> grind

theorem diagnoseCompositeWF_verdict_accept_iff (c : CompositeDef) :
    (diagnoseCompositeWF c).verdict = .accept ↔
    checkCompositeWF c = true ∧ (diagnoseCompositeWF c).diagnostics = [] ∧
      (checkBoundaryOutputs c).unresolved = false ∧ regionHasOpaques c.body = false ∧ c.hasPendingSymbols = false ∧
      c.environmentVerdict = .accept ∧ c.delegation.formula.opaques.isEmpty = true := by
  simp only [diagnoseCompositeWF, diagnoseDefinitionWF, CompositeDef.environmentVerdict, UseEnvironment.check, ← List.isEmpty_iff]
  cases h : checkCompositeWF c <;> simp <;> grind

/-- Retaining the owner or checking the body directly gives the same answer
    at the original site. Only the retained owner binds demands at export. -/
theorem CompositeDef.environment_at_site (c : CompositeDef) :
    c.environmentVerdict =
      (c.boundary.environment.enter { owners := c.boundary.enclosingOp?.toList }).check
        c.body.environmentUses := by
  simp only [environmentVerdict, environmentUses, CompositeBoundary.site, CompositeBoundary.requirements]
  split
  · exact UseEnvironment.check_bind _ _ _
  · rfl

#print axioms CompositeDef.environment_at_site

theorem diagnoseCompositeWF_environment (c : CompositeDef) (h : (diagnoseCompositeWF c).verdict = .accept) :
    ∀ q ∈ c.environmentUses, q.resolve c.boundary.site = .accept := by
  obtain ⟨_, _, _, _, _, env, _⟩ := (diagnoseCompositeWF_verdict_accept_iff c).mp h
  exact (UseEnvironment.check_accept_iff _ _).mp env

/-- A table cannot discharge a lookup already owned by a child. If all
    structural checks pass, this pending dependency forces an unknown verdict. -/
theorem pending_symbol_wf_unknown (c : CompositeDef) (u : SymbolUseSpec)
    (hu : u ∈ collectUnresolvedSymUsesBlocks [] c.body.blocks) (hp : u.scope?.isSome)
    (hw : (diagnoseCompositeWF c).wellFormed = true) :
    (diagnoseCompositeWF c).verdict = .unknown := by
  apply (diagnoseCompositeWF_verdict_unknown_iff c).mpr
  refine ⟨hw, Or.inr (Or.inr (Or.inl (List.any_eq_true.mpr ⟨u, ?_, hp⟩)))⟩
  rw [collectUnresolvedSymUsesRegion]
  split
  · exact List.mem_filterMap.mpr ⟨u, hu, by simp [SymbolUseSpec.atTable?, hp]⟩
  · exact hu

/-- One witness realizes all exported property and range links together.
    This statement concerns the original bindings, even after elimination. -/
theorem synth_delegated_bindings (c : CompositeDef) (rounds : Nat) (𝒪 : ExtOracle) (ext : Env)
    (h : (deriveComposite c rounds).schema.formula.ExistsAccepts c.extVars 𝒪 ext) :
    ∃ ρ, Env.agreeOnExt c.extVars ext ρ ∧ (compositeInlinedFormula c).Accepts 𝒪 ρ ∧
      (∀ x y, x ∈ c.extVars.tVars → .termEq x y ∈ c.delegation.formula.core →
        ext.tVal x = ρ.tVal y) ∧
      (∀ x y, x ∈ c.extVars.rVars → .rangeEq x y ∈ c.delegation.formula.core →
        ext.rVal x = ρ.rVal y) := by
  obtain ⟨ρ, ha, hs⟩ := (composite_inline_accepts_equiv c rounds 𝒪 ext).mp h
  have links : satCore ρ c.delegation.formula.core := by
    intro q hq
    exact hs.1 q (by simp [compositeInlinedFormula, CompositeDef.bindingFormula, Formula.append, hq])
  refine ⟨ρ, ha, hs, ?_, ?_⟩
  · intro x y hx he
    exact (ha.1 x hx).trans (links _ he)
  · intro x y hx he
    exact (ha.2.2 x hx).trans (links _ he)

theorem diagnoseCompositeWF_bad_binding (c : CompositeDef) (h : c.delegation.errors ≠ []) :
    (diagnoseCompositeWF c).verdict = .reject := by
  simp [diagnoseCompositeWF, diagnoseDefinitionWF, h]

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

/-- The legacy bufferization flag certifies empty external effects only. -/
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
#print axioms pending_symbol_no_fallback
#print axioms pending_symbol_wf_unknown
#print axioms synth_symbol_scoping_sound
#print axioms mem_computeEscapingValues_iff
#print axioms forwardingEq_iff
#print axioms returnBindings_iff
#print axioms mem_boundaryAliases_iff
#print axioms synth_alias_escape
#print axioms forwardingOrigin_path
#print axioms closeForwarding_sound
#print axioms CompositeDef.forwarding_subset
#print axioms CompositeDef.escaping_origin
#print axioms synth_element_forwarding
#print axioms synth_forwarding
#print axioms synth_effects_unknown_preserved
#print axioms synth_effects_escaping_preserved
#print axioms synth_effects_all_local_noMemEffect
#print axioms synth_pure_iff
#print axioms synth_sameOperandsAndResultType_sound
#print axioms synth_inferableResultSlot_at
#print axioms synth_inferableResultSlots_functional
#print axioms wellformedness_implies_L1_L3_L4_L5
#print axioms checkCompositeWF_uniqueSSA
#print axioms checkCompositeWF_uniqueOwners
#print axioms synth_delegated_bindings
#print axioms diagnoseCompositeWF_bad_binding
#print axioms diagnoseCompositeWF_sound
#print axioms diagnoseCompositeWF_verdict_accept_iff
#print axioms diagnoseCompositeWF_environment
#print axioms diagnoseCompositeWF_verdict_reject_iff
#print axioms diagnoseCompositeWF_verdict_unknown_iff
#print axioms lookupSymbolPath_nested_private_hidden
#print axioms derived_node_preserves_L3
#print axioms synth_interface_declarations_unknown
#print axioms synth_bufferizable_no_external_effects
#print axioms synth_destinationStyle_sound
#print axioms synth_inferShapedType_sound

end Essence
