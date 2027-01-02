module

public import Essence.Unify.Canonical
import all Essence.Unify.Projection

/-! The normalized relation on visible variables and its principal projections. -/

public section

namespace Essence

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

end Essence
