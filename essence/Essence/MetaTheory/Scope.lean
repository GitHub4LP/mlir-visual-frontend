module

public import Essence.Unify.Canonical
public import Essence.Environment.Completion
import Essence.MetaTheory.Principal
import all Essence.Environment
import all Essence.IR.Delegation
import all Essence.IR.Verify

/-! Scope, structural checks and formation at a use site. -/

public section

namespace Essence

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

end Essence
