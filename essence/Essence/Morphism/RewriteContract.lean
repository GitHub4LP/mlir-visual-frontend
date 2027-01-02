module

public import Essence.Morphism.Transform
public import Essence.Morphism.Template
import Essence.MetaTheory.Scope
import Essence.MetaTheory.Effects

/-! Check local replacement, exposed results, erasure and isolation. -/

public section

namespace Essence

/-- A match predicate on bound SSA values or a property of a matched source node. -/
inductive RewriteGuard where
  | sameType (lhs rhs : ValueId)
  | wider (lhs rhs : ValueId)
  | staticShape (v : ValueId)
  | absent (node : Nat) (field : String)
  | attrIn (node : Nat) (field : String) (choices : List Term)
  deriving Repr

/-- A local graph-to-graph rewrite rule `lhs ⟹ rhs` sharing the same external boundary. -/
structure GraphRewrite where
  name           : String
  lhs            : CompositeDef
  rhs            : CompositeDef
  rounds         : Nat := 8
  propTransforms : List PropTransform := []
  /-- Preserve the shared producer context on both sides and splice only the root. -/
  rootOnly       : Bool := false
  guards         : List RewriteGuard := []
  benefit        : Nat := 1
  deriving Repr

/-- Structured result of checking a `GraphRewrite` in the Lean 4 kernel. -/
structure GraphRewriteReport where
  valid       : Bool
  verdict     : Verdict := .accept
  lhsWF       : Bool
  rhsWF       : Bool
  lhsUnsat    : Bool
  rhsUnsat    : Bool
  refinement  : RefinementReport
  sitePremises : List EnvironmentUse := []
  protectedTypes : List (DialectName × CtorName) := []
  deriving Repr

def DerivedComposite.protectedResults (c : DerivedComposite) :=
  c.schema.originTypes.filter fun head => c.schema.results.any fun s =>
    match s.elemVar? with
    | none => true
    | some v => !termCSubsumes (lookupPortDomain c.schema.formula.core v) (.outside [head])

/-- A template has no destination identities yet. A possible protected
    export needs a producer check at the actual replacement site. -/
def graphPairVerdict (lhs rhs : DerivedComposite) : Verdict :=
  Verdict.and (Verdict.and (Verdict.and lhs.wfVerdict rhs.wfVerdict)
    (if lhs.protectedResults.isEmpty then .accept else .unknown))
    (Verdict.ofBool (!lhs.unsat && !rhs.unsat))

theorem graphPairVerdict_reject_iff (lhs rhs : CompositeDef) (rounds : Nat) :
    let l := deriveComposite lhs rounds
    let r := deriveComposite rhs rounds
    graphPairVerdict l r = .reject ↔
      (l.wellFormed && r.wellFormed && !l.unsat && !r.unsat) = false := by
  have wf (c : CompositeDef) : (deriveComposite c rounds).wfVerdict = .reject ↔
      (deriveComposite c rounds).wellFormed = false := diagnoseCompositeWF_verdict_reject_iff c
  simp only [graphPairVerdict, Verdict.and_reject_iff, wf]
  split <;> grind [Verdict.ofBool]

/-- A concrete redirect may defer alias checking to the actual host. Other
    structural obligations are never discharged by type evidence. -/
def GraphRewriteReport.canSpecialize (r : GraphRewriteReport) (redirect : Bool := false) : Bool :=
  !r.valid && r.lhsWF && r.rhsWF && !r.lhsUnsat && !r.rhsUnsat &&
    (r.refinement.structureRefines || (redirect && r.refinement.structureExceptAliases))

/-- Reuse both derivations when an expansion requires mutual refinement. -/
@[expose] def checkDerivedRewrite (dL dR : DerivedComposite) : GraphRewriteReport :=
  let ref   := checkSchemaRefinement dL.schema dR.schema
  let ok    := dL.wellFormed && dR.wellFormed && !dL.unsat && !dR.unsat && ref.refines
  { valid      := ok
    verdict    := Verdict.and (graphPairVerdict dL dR) ref.verdict
    lhsWF      := dL.wellFormed
    rhsWF      := dR.wellFormed
    lhsUnsat   := dL.unsat
    rhsUnsat   := dR.unsat
    refinement := ref
    protectedTypes := dL.protectedResults }

/-- Certified checker for a `Graph₁ ⟹ Graph₂` rewrite rule:
    both sides must be deeply well-formed (L1/Placement/L3/L4/L5) without a detected contradiction,
    and `derive(rhs)` must refine `derive(lhs)` across all 7 mechanism families,
    port domains, and cross-port relational equalities.
    Acceptance requires definite WF on both sides and a definite refinement. -/
@[expose] def checkGraphRewrite (rw : GraphRewrite) : GraphRewriteReport :=
  let a := deriveComposite rw.lhs rw.rounds
  let b := deriveComposite rw.rhs rw.rounds
  let rep := checkDerivedRewrite a b
  { rep with sitePremises := if rep.valid then [] else
      match rw.lhs.template? a, rw.rhs.template? b with
      | some x, some y => sitePremises x y
      | _, _ => [] }

/-- A placement premise cannot rescue a contradiction on either side. -/
theorem checkGraphRewrite_site_viable (rw : GraphRewrite)
    (h : (checkGraphRewrite rw).sitePremises ≠ []) :
    let r := checkGraphRewrite rw
    (r.lhsWF ∧ r.lhsUnsat = false) ∧ (r.rhsWF ∧ r.rhsUnsat = false) := by
  simp only [checkGraphRewrite] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i _ _ left right
  exact ⟨CompositeDef.template?_viable left, CompositeDef.template?_viable right⟩

#print axioms checkGraphRewrite_site_viable

theorem checkGraphRewrite_verdict_reject_iff (rw : GraphRewrite) :
    let r := checkGraphRewrite rw
    r.verdict = .reject ↔
      (r.lhsWF && r.rhsWF && !r.lhsUnsat && !r.rhsUnsat) = false ∨ r.refinement.verdict = .reject := by
  simp only [checkGraphRewrite, checkDerivedRewrite, Verdict.and_reject_iff, graphPairVerdict_reject_iff]

private theorem graphPairVerdict_accept_ok (lhs rhs : CompositeDef) (rounds : Nat)
    (h : graphPairVerdict (deriveComposite lhs rounds) (deriveComposite rhs rounds) = .accept) :
    let a := deriveComposite lhs rounds
    let b := deriveComposite rhs rounds
    (a.wellFormed && b.wellFormed && !a.unsat && !b.unsat) = true := by
  have hn := mt (graphPairVerdict_reject_iff lhs rhs rounds).mpr (by rw [h]; decide)
  simpa [and_assoc] using hn

theorem checkGraphRewrite_verdict_accept_sound (rw : GraphRewrite)
    (hacc : (checkGraphRewrite rw).verdict = .accept) :
    (checkGraphRewrite rw).valid = true ∧
    let dst := (deriveComposite rw.rhs rw.rounds).schema
    ((deriveComposite rw.lhs rw.rounds).schema.contractOn dst.mechanisms.symbol.symbolUses).Entails
      dst.contract := by
  simp only [checkGraphRewrite, checkDerivedRewrite, Verdict.and_accept_iff] at hacc ⊢
  obtain ⟨pair, ref⟩ := hacc
  obtain ⟨ok, transfer⟩ := checkSchemaRefinement_verdict_accept_sound _ _ ref
  refine ⟨?_, transfer⟩
  rw [Bool.and_eq_true]
  exact ⟨graphPairVerdict_accept_ok rw.lhs rw.rhs rw.rounds pair, ok⟩

/-- Even when opaque predicates remain undecided, a valid generic rule
    transfers the entire modeled core at the same observed boundary. -/
theorem checkGraphRewrite_core_sound (rw : GraphRewrite) (h : (checkGraphRewrite rw).valid = true) :
    let dst := (deriveComposite rw.rhs rw.rounds).schema
    ((deriveComposite rw.lhs rw.rounds).schema.contractOn dst.mechanisms.symbol.symbolUses).CoreEntails
      dst.contract := by
  simp only [checkGraphRewrite, checkDerivedRewrite, Bool.and_eq_true] at h
  exact checkSchemaRefinement_core_sound _ _ h.2

/-- **Theorem 6a (Graph-to-Graph Rewrite Soundness)**:
    If `checkGraphRewrite rw` succeeds (`derive(rhs)` refines `derive(lhs)`), then:
    1. Both `lhs` and `rhs` satisfy all deep recursive structural laws (L1, Placement, L3, L4, L5);
    2. `Pure` is preserved or strengthened (`lhs` pure → `rhs` pure);
    3. `IsolatedFromAbove` is preserved or strengthened (`lhs` isolated → `rhs` isolated);
    4. Every cross-port type equality required by `derive(rhs)` is already guaranteed in every
       model of `derive(lhs)`. -/
theorem checkGraphRewrite_sound (rw : GraphRewrite)
    (hok : (checkGraphRewrite rw).valid = true) :
    let dL := deriveComposite rw.lhs rw.rounds
    let dR := deriveComposite rw.rhs rw.rounds
    let allPairs := dL.schema.operands.zip dR.schema.operands ++ dL.schema.results.zip dR.schema.results
    let mappedVars := allPairs.filterMap fun (us, ds) =>
      match us.elemVar?, ds.elemVar? with
      | some uv, some dv => some (us.name, uv, dv)
      | _, _ => none
    (checkCompositeWF rw.lhs = true ∧ checkCompositeWF rw.rhs = true) ∧
    (dL.schema.mechanisms.isPure = true → dR.schema.mechanisms.isPure = true) ∧
    (dL.schema.mechanisms.placement.isolatedFromAbove = true →
      dR.schema.mechanisms.placement.isolatedFromAbove = true) ∧
    (∀ n₁ uv₁ dv₁ n₂ uv₂ dv₂,
      (n₁, uv₁, dv₁) ∈ mappedVars → (n₂, uv₂, dv₂) ∈ mappedVars →
      coreImpliesTermEq dR.schema.formula.core dv₁ dv₂ = true →
      ∀ ρ, satCore ρ dL.schema.formula.core → ρ.tVal uv₁ = ρ.tVal uv₂) := by
  dsimp only
  unfold checkGraphRewrite checkDerivedRewrite at hok
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hok
  rcases hok with ⟨⟨⟨⟨hlhsWF, hrhsWF⟩, _⟩, _⟩, href⟩
  refine ⟨⟨(diagnoseCompositeWF_sound _ hlhsWF).1, (diagnoseCompositeWF_sound _ hrhsWF).1⟩, ?_, ?_, ?_⟩
  · exact checkSchemaRefinement_pure_sound _ _ href
  · exact checkSchemaRefinement_iso_sound _ _ href
  · exact checkSchemaRefinement_crossPortEq_sound _ _ href

/-- **Theorem 6b (Bidirectional Op ↔ Graph Equivalence via Mutual Refinement)**:
    If `lhs ⟹ rhs` and `rhs ⟹ lhs` both pass `checkGraphRewrite`, then `lhs` and `rhs`
    have identical `Pure` and `IsolatedFromAbove` status. -/
theorem checkGraphRewrite_mutual_equiv (name : String) (g₁ g₂ : CompositeDef) (rounds : Nat := 8)
    (hfwd : (checkGraphRewrite { name := name, lhs := g₁, rhs := g₂, rounds := rounds }).valid = true)
    (hbwd : (checkGraphRewrite { name := name, lhs := g₂, rhs := g₁, rounds := rounds }).valid = true) :
    let s₁ := (deriveComposite g₁ rounds).schema
    let s₂ := (deriveComposite g₂ rounds).schema
    (s₁.mechanisms.isPure = s₂.mechanisms.isPure) ∧
    (s₁.mechanisms.placement.isolatedFromAbove = s₂.mechanisms.placement.isolatedFromAbove) := by
  have h1 := checkGraphRewrite_sound _ hfwd
  have h2 := checkGraphRewrite_sound _ hbwd
  dsimp only at h1 h2 ⊢
  constructor
  · cases hp1 : (deriveComposite g₁ rounds).schema.mechanisms.isPure <;>
    cases hp2 : (deriveComposite g₂ rounds).schema.mechanisms.isPure
    · rfl
    · have := h2.2.1 hp2; rw [hp1] at this; cases this
    · have := h1.2.1 hp1; rw [hp2] at this; cases this
    · rfl
  · cases hi1 : (deriveComposite g₁ rounds).schema.mechanisms.placement.isolatedFromAbove <;>
    cases hi2 : (deriveComposite g₂ rounds).schema.mechanisms.placement.isolatedFromAbove
    · rfl
    · have := h2.2.2.1 hi2; rw [hi1] at this; cases this
    · have := h1.2.2.1 hi1; rw [hi2] at this; cases this
    · rfl

/-- Check whether an unused subgraph `sub` is legally eliminable by Dead Code Elimination
    (`sub ⟹ ∅`): it must be unused externally AND synthesized `Pure`
    (`NoMemoryEffect ∧ AlwaysSpeculatable`). -/
def checkDCEEliminable (sub : CompositeDef) (usedExternally : Bool) (rounds : Nat := 8) : Bool :=
  !usedExternally && (deriveComposite sub rounds).schema.mechanisms.effect.isPure

/-- **Theorem 7a (DCE Soundness)**:
    A subgraph certified by `checkDCEEliminable` has zero external uses, zero observable
    memory effects (`NoMemoryEffect`), and is `AlwaysSpeculatable` (cannot trap/UB). -/
theorem dce_pure_subgraph_sound (sub : CompositeDef) (usedExternally : Bool) (rounds : Nat := 8)
    (hok : checkDCEEliminable sub usedExternally rounds = true) :
    usedExternally = false ∧
    (deriveComposite sub rounds).schema.mechanisms.effect.effects = .known [] ∧
    (deriveComposite sub rounds).schema.mechanisms.effect.speculatability = .always := by
  unfold checkDCEEliminable at hok
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hok
  rcases hok with ⟨hunused, hpure⟩
  have ⟨hnoMem, hspec⟩ := (synth_pure_iff sub rounds).mp hpure
  exact ⟨hunused, hnoMem, hspec⟩

/-- **Theorem 7b (Counterexample: `NoMemoryEffect` Alone Does Not Imply `Pure` / Hoistability)**:
    An op with `NoMemoryEffect` (`.known []`) but `conditional` speculatability (such as
    `arith.divsi`, which may trap on division by zero) is NEVER `Pure`. -/
theorem nomem_conditional_not_pure (eff : EffectMech)
    (hspec : eff.speculatability = .conditional) :
    eff.isPure = false := by
  simp [EffectMech.isPure, hspec]

/-- **Theorem 7c (`IsolatedFromAbove` Guarantees Zero External SSA Captures)**:
    The mathematical prerequisite for MLIR's multi-threaded `OpPassManager`:
    a composite op synthesized as `IsolatedFromAbove` has zero free captures from
    any enclosing region, so local rewrites inside sibling isolated regions cannot
    interfere via SSA value dependencies. -/
theorem isolatedFromAbove_zero_external_captures (c : CompositeDef) (rounds : Nat := 8)
    (hiso : (deriveComposite c rounds).schema.mechanisms.placement.isolatedFromAbove = true) :
    collectFreeCapturesRegion (c.boundary.operands.foldl (fun acc (_, vs) => acc ++ vs) []) c.body = [] :=
  (synth_isolatedFromAbove_iff c rounds).mp hiso

end Essence
