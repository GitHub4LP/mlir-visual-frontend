import Essence.Term
import Essence.IR
import Essence.Unify
import Essence.MetaTheory
import Essence.Query
import Essence.Interface
import Essence.Affine

/-!
# MLIR Essence — Unified `Graph ⇄ Graph` Morphism Algebra (`Morphism.lean`)

Generalizes the v1 `Op ↔ Graph` isomorphism (`OpDef = ⟨OpSchema, Option CompositeDef⟩`)
to a single unified **`Graph₁ ──(τ)──▶ Graph₂`** algebra governed by derived `OpSchema`s:

1. **Identity-Boundary Graph Rewrites (`τ = id`, `Graph₁ ⟹ Graph₂`)**:
   - Local pattern rewriting / canonicalization / fusion / fission certified by
     `checkGraphRewrite` (`checkCompositeWF` + `checkSchemaRefinement (derive RHS) (derive LHS)`).
   - Special cases:
     - **Op ↔ Graph** (composition & inlining): mutual refinement (`Schema_L ≡ Schema_R`).
     - **DCE (Dead Code Elimination)**: `Pure` unused subgraph `⟹ ∅` (`dce_pure_subgraph_sound`),
       plus counterexample theorem proving `NoMemoryEffect` alone (e.g. `arith.divsi`) is insufficient.
     - **Parallel / Independent Region Passes**: `IsolatedFromAbove` guarantees zero external SSA
       captures (`isolatedFromAbove_zero_external_captures`).

2. **Multi-Level Dialect & Type Conversion (`Graph₁ ⟹_τ Graph₂`)**:
   - `TypeConverter` functor supporting `1:1`, `1:N`, and `0:1` type/port expansions,
     with proved category/functor laws (`compose_id_left`, `compose_id_right`, `compose_assoc`).
   - `ConversionTarget` (`legal` / `dynamicallyLegal` / `illegal`) recursive legality predicate.
   - `UnrealizedConversionCast` bridge & pairwise cancellation theorem
     (`full_conversion_eliminates_all_casts`, `full_conversion_target_legal_and_cast_free`).

All metatheorems depend solely on standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

namespace Essence

-- ============================================================================
-- 1. Unified `Graph ⟹ Graph` Local Rewrite (`τ = id`)
-- ============================================================================

/-- Declarative L2/L7 property transformation attached to a `GraphRewrite` or `GraphMorphism`:
    - `copy srcNodeIdx srcProp dstNodeIdx dstProp`: copies the matched host node's property
      `srcProp` onto RHS body node `dstNodeIdx`'s property `dstProp`;
    - `mapTable srcNodeIdx srcProp dstNodeIdx dstProp table`: maps the matched host node's
      property `srcProp` through an explicit `(fromVal ↦ toVal)` lookup table (rejecting
      the match cleanly if the host property value is not in `table`);
    - `composeAffine outerNodeIdx outerProp innerNodeIdx innerProp dstNodeIdx dstProp`:
      composes two matched L7 `AffineMapTerm` properties `f ∘ g` (`Essence/Affine.lean`)
      when `f.numDims == g.results.length && f.numSyms == g.numSyms` and writes
      `Term.affine (f.compose g)` onto RHS body node `dstNodeIdx`'s `dstProp`. -/
inductive PropTransform where
  | copy (srcNodeIdx : Nat) (srcProp : String) (dstNodeIdx : Nat) (dstProp : String)
  | mapTable (srcNodeIdx : Nat) (srcProp : String) (dstNodeIdx : Nat) (dstProp : String)
             (table : List (Term × Term))
  | composeAffine (outerNodeIdx : Nat) (outerProp : String)
                  (innerNodeIdx : Nat) (innerProp : String)
                  (dstNodeIdx : Nat) (dstProp : String)
  deriving Repr

/-- Look up the bound `Term` of property `propName` on node `n`. -/
def getNodeProp (n : IRNode) (propName : String) : Option Term :=
  (n.propTerms.find? (fun kv => kv.1 == propName)).bind Prod.snd

/-- Set or replace property `propName` with `some val` in `n.propTerms` (deduplicating keys). -/
def setNodeProp (n : IRNode) (propName : String) (val : Term) : IRNode :=
  { n with propTerms := (propName, some val) :: n.propTerms.filter (fun kv => kv.1 != propName) }

/-- Apply a single declarative `PropTransform` from `matchedNodes` onto `rhsNodes`. -/
def applyOnePropTransform (matchedNodes : List IRNode) (pt : PropTransform)
    (rhsNodes : List IRNode) : Option (List IRNode) :=
  match pt with
  | .copy srcIdx srcProp dstIdx dstProp =>
      match matchedNodes[srcIdx]?.bind (fun sn => getNodeProp sn srcProp), rhsNodes[dstIdx]? with
      | some v, some dn => some (rhsNodes.set dstIdx (setNodeProp dn dstProp v))
      | _, _ => none
  | .mapTable srcIdx srcProp dstIdx dstProp table =>
      match matchedNodes[srcIdx]?.bind (fun sn => getNodeProp sn srcProp), rhsNodes[dstIdx]? with
      | some v, some dn =>
          match table.find? (fun kv => kv.1 == v) with
          | some (_, v') => some (rhsNodes.set dstIdx (setNodeProp dn dstProp v'))
          | none => none
      | _, _ => none
  | .composeAffine outerIdx outerProp innerIdx innerProp dstIdx dstProp =>
      match matchedNodes[outerIdx]?.bind (fun sn => getNodeProp sn outerProp),
            matchedNodes[innerIdx]?.bind (fun sn => getNodeProp sn innerProp),
            rhsNodes[dstIdx]? with
      | some (.affine f), some (.affine g), some dn =>
          if f.numDims == g.results.length && f.numSyms == g.numSyms then
            some (rhsNodes.set dstIdx (setNodeProp dn dstProp (.affine (f.compose g))))
          else none
      | _, _, _ => none

/-- Sequentially apply all declarative `PropTransform`s from `matchedNodes` onto `rhsNodes`. -/
def applyPropTransforms (matchedNodes : List IRNode) :
    List PropTransform → List IRNode → Option (List IRNode)
  | [], rhsNodes => some rhsNodes
  | pt :: rest, rhsNodes =>
      match applyOnePropTransform matchedNodes pt rhsNodes with
      | some rhs' => applyPropTransforms matchedNodes rest rhs'
      | none => none

/-- Wildcard any LHS pattern node property explicitly bound by `propTransforms`, so real MLIR
    rules (e.g. `arith.cmpi slt`, `affine.apply #map`) can match arbitrary host property values
    before applying `.copy` / `.mapTable` / `.composeAffine`. -/
def wildcardTransformedProps (pNodes : List IRNode) (pts : List PropTransform) : List IRNode :=
  if pts.isEmpty then pNodes
  else
    let boundFor (idx : Nat) : List String :=
      pts.foldl (fun acc pt =>
        match pt with
        | .copy s sp _ _ => if s == idx then sp :: acc else acc
        | .mapTable s sp _ _ _ => if s == idx then sp :: acc else acc
        | .composeAffine o op i ip _ _ =>
            let a1 := if o == idx then op :: acc else acc
            if i == idx then ip :: a1 else a1) []
    (pNodes.zipIdx).map fun (pn, idx) =>
      let bprops := boundFor idx
      if bprops.isEmpty then pn
      else
        { pn with
          propTerms := pn.propTerms.map fun (k, v?) =>
            if bprops.contains k then (k, none) else (k, v?) }

/-- **Theorem 19 (`applyPropTransforms` Soundness)**:
    1. `.copy s sp d dp` preserves node list length and copies `matchedNodes[s].sp` verbatim
       into `out[d].dp`;
    2. `.mapTable s sp d dp tbl` preserves node list length and sets `out[d].dp = v'` only when
       `(matchedNodes[s].sp, v') ∈ tbl`;
    3. Sequential `applyPropTransforms` preserves RHS node list length. -/
theorem applyPropTransforms_sound (matchedNodes : List IRNode) :
    (∀ rhsNodes s sp d dp out,
      applyOnePropTransform matchedNodes (.copy s sp d dp) rhsNodes = some out →
      out.length = rhsNodes.length ∧
      ∃ sn v dn, matchedNodes[s]? = some sn ∧ getNodeProp sn sp = some v ∧
        rhsNodes[d]? = some dn ∧ out[d]? = some (setNodeProp dn dp v) ∧
        getNodeProp (setNodeProp dn dp v) dp = some v) ∧
    (∀ rhsNodes s sp d dp tbl out,
      applyOnePropTransform matchedNodes (.mapTable s sp d dp tbl) rhsNodes = some out →
      out.length = rhsNodes.length ∧
      ∃ sn v dn v', matchedNodes[s]? = some sn ∧ getNodeProp sn sp = some v ∧
        (v, v') ∈ tbl ∧ rhsNodes[d]? = some dn ∧ out[d]? = some (setNodeProp dn dp v') ∧
        getNodeProp (setNodeProp dn dp v') dp = some v') ∧
    (∀ pts rhsNodes out,
      applyPropTransforms matchedNodes pts rhsNodes = some out →
      out.length = rhsNodes.length) := by
  have hcopy : ∀ rhsNodes s sp d dp out,
      applyOnePropTransform matchedNodes (.copy s sp d dp) rhsNodes = some out →
      out.length = rhsNodes.length ∧
      ∃ sn v dn, matchedNodes[s]? = some sn ∧ getNodeProp sn sp = some v ∧
        rhsNodes[d]? = some dn ∧ out[d]? = some (setNodeProp dn dp v) ∧
        getNodeProp (setNodeProp dn dp v) dp = some v := by
    intro rhsNodes s sp d dp out h
    unfold applyOnePropTransform at h
    cases hs : matchedNodes[s]? with
    | none => simp [hs] at h
    | some sn =>
        cases hp : getNodeProp sn sp with
        | none => simp [hs, hp] at h
        | some v =>
            cases hd : rhsNodes[d]? with
            | none => simp [hs, hp, hd] at h
            | some dn =>
                simp only [hs, hp, hd, Option.bind_some, Option.some.injEq] at h
                subst h
                have hdlt : d < rhsNodes.length := (List.getElem?_eq_some_iff.mp hd).1
                refine ⟨List.length_set, sn, v, dn, rfl, hp, rfl, ?_, by simp [getNodeProp, setNodeProp]⟩
                simp [List.getElem?_set_self hdlt]
  have hmap : ∀ rhsNodes s sp d dp tbl out,
      applyOnePropTransform matchedNodes (.mapTable s sp d dp tbl) rhsNodes = some out →
      out.length = rhsNodes.length ∧
      ∃ sn v dn v', matchedNodes[s]? = some sn ∧ getNodeProp sn sp = some v ∧
        (v, v') ∈ tbl ∧ rhsNodes[d]? = some dn ∧ out[d]? = some (setNodeProp dn dp v') ∧
        getNodeProp (setNodeProp dn dp v') dp = some v' := by
    intro rhsNodes s sp d dp tbl out h
    unfold applyOnePropTransform at h
    cases hs : matchedNodes[s]? with
    | none => simp [hs] at h
    | some sn =>
        cases hp : getNodeProp sn sp with
        | none => simp [hs, hp] at h
        | some v =>
            cases hd : rhsNodes[d]? with
            | none => simp [hs, hp, hd] at h
            | some dn =>
                simp only [hs, hp, hd, Option.bind_some] at h
                cases hfind : tbl.find? (fun kv => kv.1 == v) with
                | none => rw [hfind] at h; cases h
                | some kv =>
                    rw [hfind] at h
                    simp only [Option.some.injEq] at h
                    subst h
                    have hmem := List.mem_of_find?_eq_some hfind
                    have hkey : kv.1 = v :=
                      beq_iff_eq.mp (List.find?_some (p := fun (x : Term × Term) => x.1 == v) hfind)
                    have hpair : (v, kv.2) ∈ tbl := by
                      rcases kv with ⟨k, v'⟩
                      simp only at hkey
                      subst hkey
                      exact hmem
                    have hdlt : d < rhsNodes.length := (List.getElem?_eq_some_iff.mp hd).1
                    refine ⟨List.length_set, sn, v, dn, kv.2, rfl, hp, hpair, rfl, ?_, by simp [getNodeProp, setNodeProp]⟩
                    simp [List.getElem?_set_self hdlt]
  refine ⟨hcopy, hmap, ?_⟩
  intro pts
  induction pts with
  | nil =>
      intro rhsNodes out h
      simp only [applyPropTransforms, Option.some.injEq] at h
      subst h; rfl
  | cons pt rest ih =>
      intro rhsNodes out h
      simp only [applyPropTransforms] at h
      cases h1 : applyOnePropTransform matchedNodes pt rhsNodes with
      | none => rw [h1] at h; cases h
      | some rhs' =>
          rw [h1] at h
          have hlen1 : rhs'.length = rhsNodes.length := by
            cases pt with
            | copy s sp d dp => exact (hcopy rhsNodes s sp d dp rhs' h1).1
            | mapTable s sp d dp tbl => exact (hmap rhsNodes s sp d dp tbl rhs' h1).1
            | composeAffine o op i ip d dp =>
                unfold applyOnePropTransform at h1
                cases ho : matchedNodes[o]?.bind (fun sn => getNodeProp sn op) with
                | none => simp [ho] at h1
                | some vo =>
                    cases vo with
                    | affine f =>
                        cases hi : matchedNodes[i]?.bind (fun sn => getNodeProp sn ip) with
                        | none => simp [ho, hi] at h1
                        | some vi =>
                            cases vi with
                            | affine g =>
                                cases hd : rhsNodes[d]? with
                                | none => simp [ho, hi, hd] at h1
                                | some dn =>
                                    simp only [ho, hi, hd] at h1
                                    split at h1
                                    · simp only [Option.some.injEq] at h1; subst h1; exact List.length_set
                                    · cases h1
                            | atom _ | ctor _ _ _ | list _ | dict _ | intSet _ => simp [ho, hi] at h1
                    | atom _ | ctor _ _ _ | list _ | dict _ | intSet _ => simp [ho] at h1
          rw [ih rhs' out h, hlen1]

/-- **Theorem 21 (`PropTransform.composeAffine` L7 Semantic Soundness)**:
    Whenever `.composeAffine oIdx oProp iIdx iProp dIdx dProp` succeeds on `matchedNodes`
    producing `out`, BOTH matched properties are `Term.affine` maps `f, g` with compatible
    dimensions/symbols (`f.numDims = g.results.length ∧ f.numSyms = g.numSyms`), `out[dIdx]`
    carries `Term.affine (f.compose g)`, output rank is preserved, AND evaluating the composed
    map at ANY `(dims, syms)` equals `evalAffineMap f (evalAffineMap g dims syms) syms`! -/
theorem applyPropTransform_composeAffine_sound (matchedNodes rhsNodes out : List IRNode)
    (oIdx : Nat) (oProp : String) (iIdx : Nat) (iProp : String)
    (dIdx : Nat) (dProp : String)
    (h : applyOnePropTransform matchedNodes (.composeAffine oIdx oProp iIdx iProp dIdx dProp) rhsNodes = some out) :
    out.length = rhsNodes.length ∧
    ∃ snO snI dn f g,
      matchedNodes[oIdx]? = some snO ∧ getNodeProp snO oProp = some (.affine f) ∧
      matchedNodes[iIdx]? = some snI ∧ getNodeProp snI iProp = some (.affine g) ∧
      f.numDims = g.results.length ∧ f.numSyms = g.numSyms ∧
      rhsNodes[dIdx]? = some dn ∧
      out[dIdx]? = some (setNodeProp dn dProp (.affine (f.compose g))) ∧
      getNodeProp (setNodeProp dn dProp (.affine (f.compose g))) dProp = some (.affine (f.compose g)) ∧
      (f.compose g).results.length = f.results.length ∧
      ∀ dims syms, evalAffineMap (f.compose g) dims syms = evalAffineMap f (evalAffineMap g dims syms) syms := by
  unfold applyOnePropTransform at h
  cases ho : matchedNodes[oIdx]? with
  | none => simp [ho] at h
  | some snO =>
      cases hpo : getNodeProp snO oProp with
      | none => simp [ho, hpo] at h
      | some vo =>
          cases vo with
          | affine f =>
              cases hi : matchedNodes[iIdx]? with
              | none => simp [ho, hpo, hi] at h
              | some snI =>
                  cases hpi : getNodeProp snI iProp with
                  | none => simp [ho, hpo, hi, hpi] at h
                  | some vi =>
                      cases vi with
                      | affine g =>
                          cases hd : rhsNodes[dIdx]? with
                          | none => simp [ho, hpo, hi, hpi, hd] at h
                          | some dn =>
                              simp only [ho, hpo, hi, hpi, hd, Option.bind_some] at h
                              split at h
                              · rename_i hcompat
                                simp only [Bool.and_eq_true, beq_iff_eq] at hcompat
                                simp only [Option.some.injEq] at h
                                subst h
                                have hdlt : dIdx < rhsNodes.length := (List.getElem?_eq_some_iff.mp hd).1
                                refine ⟨List.length_set, snO, snI, dn, f, g, rfl, hpo, rfl, hpi,
                                  hcompat.1, hcompat.2, rfl, ?_, by simp [getNodeProp, setNodeProp],
                                  affineMap_compose_results_len f g,
                                  fun dims syms => affineMap_compose_eval f g dims syms⟩
                                simp [List.getElem?_set_self hdlt]
                              · cases h
                      | atom _ | ctor _ _ _ | list _ | dict _ | intSet _ => simp [ho, hpo, hi, hpi] at h
          | atom _ | ctor _ _ _ | list _ | dict _ | intSet _ => simp [ho, hpo] at h

/-- A local graph-to-graph rewrite rule `lhs ⟹ rhs` sharing the same external boundary. -/
structure GraphRewrite where
  name           : String
  lhs            : CompositeDef
  rhs            : CompositeDef
  rounds         : Nat := 8
  propTransforms : List PropTransform := []
  deriving Repr

/-- Structured result of checking a `GraphRewrite` in the Lean 4 kernel. -/
structure GraphRewriteReport where
  valid       : Bool
  lhsWF       : Bool
  rhsWF       : Bool
  lhsUnsat    : Bool
  rhsUnsat    : Bool
  refinement  : RefinementReport
  deriving Repr

/-- Certified checker for a `Graph₁ ⟹ Graph₂` rewrite rule:
    both sides must be deeply well-formed (L1/Placement/L3/L4/L5) and satisfiable,
    and `derive(rhs)` must refine `derive(lhs)` across all 6 mechanism families,
    port domains, and cross-port relational equalities. -/
def checkGraphRewrite (rw : GraphRewrite) : GraphRewriteReport :=
  let lhsWF := checkCompositeWF rw.lhs
  let rhsWF := checkCompositeWF rw.rhs
  let dL    := deriveComposite rw.lhs rw.rounds
  let dR    := deriveComposite rw.rhs rw.rounds
  let ref   := checkSchemaRefinement dL.schema dR.schema
  let ok    := lhsWF && rhsWF && !dL.unsat && !dR.unsat && ref.refines
  { valid      := ok
    lhsWF      := lhsWF
    rhsWF      := rhsWF
    lhsUnsat   := dL.unsat
    rhsUnsat   := dR.unsat
    refinement := ref }

/-- **Theorem 6a (Graph-to-Graph Rewrite Soundness)**:
    If `checkGraphRewrite rw` succeeds (`derive(rhs)` refines `derive(lhs)`), then:
    1. Both `lhs` and `rhs` satisfy all deep recursive structural laws (L1, Placement, L3, L4, L5);
    2. `Pure` is preserved or strengthened (`lhs` pure → `rhs` pure);
    3. `IsolatedFromAbove` is preserved or strengthened (`lhs` isolated → `rhs` isolated);
    4. Every cross-port type equality required by `derive(rhs)` is already guaranteed in every
       model of `derive(lhs)` (so substituting `rhs` for `lhs` in any valid outer context
       cannot introduce an unsatisfied type constraint!). -/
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
  unfold checkGraphRewrite at hok
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hok
  rcases hok with ⟨⟨⟨⟨hlhsWF, hrhsWF⟩, _⟩, _⟩, href⟩
  refine ⟨⟨hlhsWF, hrhsWF⟩, ?_, ?_, ?_⟩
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

-- ============================================================================
-- 2. Special Cases of `Graph ⟹ Graph`: DCE, Speculatability, & Parallel Isolation
-- ============================================================================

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

-- ============================================================================
-- 3. Multi-Level Dialect & Type Conversion (`Graph₁ ⟹_τ Graph₂`)
-- ============================================================================

/-- MLIR `TypeConverter` functor: maps each source type to `0`, `1`, or `N` target types
    (`0:1` elimination, `1:1` direct lowering, `1:N` struct/complex decomposition). -/
structure TypeConverter where
  convertType : Term → List Term

/-- Identity `TypeConverter` (`τ = id`, corresponding to same-type `Graph ⟹ Graph` rewrites). -/
def TypeConverter.id : TypeConverter where
  convertType t := [t]

/-- Convert a list of port types by flattening `convertType` across each port. -/
def TypeConverter.convertTypes (tc : TypeConverter) (ts : List Term) : List Term :=
  ts.flatMap tc.convertType

/-- Sequential composition of two `TypeConverter`s (`tc₂ ∘ tc₁`), modeling multi-stage
    lowering pipelines `Dialect A → Dialect B → Dialect C`. -/
def TypeConverter.compose (tc₂ tc₁ : TypeConverter) : TypeConverter where
  convertType t := (tc₁.convertType t).flatMap tc₂.convertType

-- ---- Functor / Category Laws for `TypeConverter` ----

theorem TypeConverter.convertTypes_id (ts : List Term) :
    TypeConverter.id.convertTypes ts = ts := by
  induction ts with
  | nil => rfl
  | cons hd tl ih =>
      simp [TypeConverter.convertTypes, TypeConverter.id, List.flatMap_cons]

theorem TypeConverter.compose_id_left (tc : TypeConverter) :
    (TypeConverter.id.compose tc).convertType = tc.convertType := by
  funext t
  simp only [TypeConverter.compose, TypeConverter.id]
  exact TypeConverter.convertTypes_id (tc.convertType t)

theorem TypeConverter.compose_id_right (tc : TypeConverter) :
    (tc.compose TypeConverter.id).convertType = tc.convertType := by
  funext t
  simp [TypeConverter.compose, TypeConverter.id]

theorem TypeConverter.compose_assoc (tc₃ tc₂ tc₁ : TypeConverter) :
    ((tc₃.compose tc₂).compose tc₁).convertType = (tc₃.compose (tc₂.compose tc₁)).convertType := by
  funext t
  simp [TypeConverter.compose, List.flatMap_assoc]

theorem TypeConverter.convertTypes_compose (tc₂ tc₁ : TypeConverter) (ts : List Term) :
    (tc₂.compose tc₁).convertTypes ts = tc₂.convertTypes (tc₁.convertTypes ts) := by
  simp [TypeConverter.convertTypes, TypeConverter.compose, List.flatMap_assoc]

-- ---- `ConversionTarget`: Legal / DynamicallyLegal / Illegal ----

/-- MLIR `ConversionTarget` legality classification for an operation. -/
inductive ConversionLegality where
  | legal
  | dynamicallyLegal (pred : IRNode → Bool)
  | illegal

/-- A `ConversionTarget` classifies every `OpName` as legal, dynamically legal, or illegal. -/
structure ConversionTarget where
  legality : OpName → ConversionLegality

/-- Evaluate whether a single `IRNode` is legal under `tgt`. -/
def ConversionTarget.isNodeLegal (tgt : ConversionTarget) (n : IRNode) : Bool :=
  match tgt.legality n.schema.fullName with
  | .legal               => true
  | .dynamicallyLegal p  => p n
  | .illegal             => false

mutual
/-- Recursively check that every op in a region (and all nested regions) is legal under `tgt`. -/
def ConversionTarget.isRegionFullyLegal (tgt : ConversionTarget) (r : IRRegion) : Bool :=
  ConversionTarget.isBlocksFullyLegal tgt r.blocks
termination_by sizeOf r

def ConversionTarget.isBlocksFullyLegal (tgt : ConversionTarget) : List IRBlock → Bool
  | [] => true
  | ⟨_, _, nodes⟩ :: bs =>
      ConversionTarget.isNodesFullyLegal tgt nodes &&
      ConversionTarget.isBlocksFullyLegal tgt bs
termination_by bs => sizeOf bs

def ConversionTarget.isNodesFullyLegal (tgt : ConversionTarget) : List IRNode → Bool
  | [] => true
  | n :: ns =>
      have := n.sizeOf_regions_lt
      tgt.isNodeLegal n &&
      ConversionTarget.isRegionsFullyLegal tgt n.regions &&
      ConversionTarget.isNodesFullyLegal tgt ns
termination_by ns => sizeOf ns

def ConversionTarget.isRegionsFullyLegal (tgt : ConversionTarget) : List IRRegion → Bool
  | [] => true
  | r :: rs =>
      ConversionTarget.isRegionFullyLegal tgt r &&
      ConversionTarget.isRegionsFullyLegal tgt rs
termination_by rs => sizeOf rs
end

-- ---- `UnrealizedConversionCast` Materialization & Pairwise Cancellation ----

/-- Recognize MLIR's `builtin.unrealized_conversion_cast` bridge op. -/
def isUnrealizedCastNode (n : IRNode) : Bool :=
  n.schema.dialect == "builtin" && n.schema.name == "unrealized_conversion_cast"

/-- A single materialized cast bridge along an SSA edge:
    maps `fromTypes` to `toTypes`. -/
structure CastBridge where
  fromTypes : List Term
  toTypes   : List Term
  deriving DecidableEq, Repr

/-- An SSA edge between a producer and consumer carrying source type `srcType`,
    together with the optional `UnrealizedConversionCast` bridges inserted at its
    producer end (`prodCast?`) and consumer end (`consCast?`) during local conversion. -/
structure ConvertedEdge where
  srcType   : Term
  prodCast? : Option CastBridge
  consCast? : Option CastBridge
  deriving DecidableEq, Repr

/-- During a local conversion pass under `TypeConverter τ`:
    - Converting the producer emits a target-to-source materialization `cast(τ(t) → t)`;
    - Converting the consumer emits a source-to-target materialization `cast(t → τ(t))`. -/
def materializeConvertedEdge (tc : TypeConverter) (srcType : Term)
    (prodConverted consConverted : Bool) : ConvertedEdge :=
  let tgtTypes := tc.convertType srcType
  { srcType   := srcType
    prodCast? := if prodConverted then some { fromTypes := tgtTypes, toTypes := [srcType] } else none
    consCast? := if consConverted then some { fromTypes := [srcType], toTypes := tgtTypes } else none }

/-- Cancel an inverse pair `cast(A → B)` followed immediately by `cast(B → A)` on an edge. -/
def cancelEdgeCastPair (e : ConvertedEdge) : ConvertedEdge :=
  match e.prodCast?, e.consCast? with
  | some p, some c =>
      if p.toTypes == c.fromTypes && p.fromTypes == c.toTypes then
        { e with prodCast? := none, consCast? := none }
      else e
  | _, _ => e

/-- Count remaining `UnrealizedConversionCast` ops across a list of converted edges. -/
def residualCastCount (edges : List ConvertedEdge) : Nat :=
  edges.foldl (fun acc e =>
    acc + (if e.prodCast?.isSome then 1 else 0) + (if e.consCast?.isSome then 1 else 0)) 0

/-- **Theorem 8a (Full-Conversion Cast Cancellation)**:
    When both endpoints of an SSA edge are converted under the same `TypeConverter τ`,
    the producer's target-to-source cast `cast(τ(t) → t)` and the consumer's
    source-to-target cast `cast(t → τ(t))` ALWAYS cancel completely! -/
theorem cancelEdgeCastPair_full_coverage (tc : TypeConverter) (srcType : Term) :
    let e := cancelEdgeCastPair (materializeConvertedEdge tc srcType true true)
    e.prodCast? = none ∧ e.consCast? = none := by
  simp [materializeConvertedEdge, cancelEdgeCastPair]

/-- Helper: folding `residualCastCount` over edges with zero casts preserves the accumulator. -/
private theorem residualCastCount_fold_zero (edges : List ConvertedEdge)
    (hzero : ∀ e ∈ edges, e.prodCast? = none ∧ e.consCast? = none) (init : Nat) :
    edges.foldl (fun acc e =>
      acc + (if e.prodCast?.isSome then 1 else 0) + (if e.consCast?.isSome then 1 else 0)) init = init := by
  induction edges generalizing init with
  | nil => rfl
  | cons hd tl ih =>
      have ⟨hp, hc⟩ := hzero hd (by simp)
      simp only [List.foldl_cons, hp, hc, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact ih (fun e he => hzero e (by simp [he])) init

/-- **Theorem 8b (Global Cast-Free Full Conversion Theorem)**:
    In a full Dialect/Type Conversion where every SSA edge's producer and consumer are
    converted under the same `TypeConverter τ`, canceling inverse cast pairs leaves
    strictly ZERO residual `builtin.unrealized_conversion_cast` operations! -/
theorem full_conversion_eliminates_all_casts (tc : TypeConverter) (edgeTypes : List Term) :
    let converted := edgeTypes.map fun t =>
      cancelEdgeCastPair (materializeConvertedEdge tc t true true)
    residualCastCount converted = 0 := by
  unfold residualCastCount
  apply residualCastCount_fold_zero
  intro e he
  simp only [List.mem_map] at he
  rcases he with ⟨t, _, rfl⟩
  exact cancelEdgeCastPair_full_coverage tc t

/-- **Theorem 8c (Partial Conversion Preserves Unconverted Boundary Casts)**:
    When only the producer is converted (`prodConverted = true`, `consConverted = false`,
    i.e., partial dialect conversion), `cancelEdgeCastPair` preserves the boundary cast
    `cast(τ(t) → t)` intact so mixed-dialect IR stays type-sound. -/
theorem partial_conversion_preserves_boundary_cast (tc : TypeConverter) (srcType : Term) :
    let e := cancelEdgeCastPair (materializeConvertedEdge tc srcType true false)
    e.prodCast? = some { fromTypes := tc.convertType srcType, toTypes := [srcType] } ∧
    e.consCast? = none := by
  simp [materializeConvertedEdge, cancelEdgeCastPair]

-- ============================================================================
-- 4. Unified `GraphMorphism` (`Graph₁ ⟹_τ Graph₂`, Subsuming `GraphRewrite`)
-- ============================================================================

/-- Boundary port-arity & type-conversion descriptor induced by a `TypeConverter τ`:
    - `operandArities[i]` = number of target ports produced for LHS operand `i` (`0`, `1`, or `N`);
    - `resultArities[j]`  = number of target ports produced for LHS result `j`;
    - `changesTypes`      = `true` for `1:1` cross-type dialect conversions (e.g., `tensor → memref`)
                            that materialize `builtin.unrealized_conversion_cast` bridges;
    - `operandCastMask` / `resultCastMask` = optional per-LHS-port flags selecting which `1:1` ports
                            need cast materialization (ports with `false` are wired directly);
    - `targetOpDomains` / `targetResDomains` = optional target `TermConstraint` domains certified
                            against `derive(rhs)` via `portDomainRefines`;
    - `allowedAddedEffects` = explicitly licensed `EffectKind`s that RHS may add beyond LHS
                            (e.g., `[.alloc]` for `tensor.empty → memref.alloc`, `[.read]` for
                             `tensor.extract → memref.load`); default `[]` forbids any added effects;
    - `allowWeakerSpec`   = whether RHS may weaken `Speculatability` (default `false`). -/
structure BoundaryMorphism where
  operandArities      : List Nat
  resultArities       : List Nat
  changesTypes        : Bool := false
  operandCastMask     : List Bool := []
  resultCastMask      : List Bool := []
  targetOpDomains     : List TermConstraint := []
  targetResDomains    : List TermConstraint := []
  allowedAddedEffects : List EffectKind := []
  allowWeakerSpec     : Bool := false
  deriving BEq, Repr

/-- Canonical identity boundary morphism (`1:1` same-type on every operand and result port). -/
def BoundaryMorphism.identity (opCount resCount : Nat) : BoundaryMorphism :=
  { operandArities := List.replicate opCount 1
    resultArities  := List.replicate resCount 1 }

/-- Check whether `m` is the exact `1:1` same-type identity boundary mapping. -/
def BoundaryMorphism.isIdentity (m : BoundaryMorphism) (opCount resCount : Nat) : Bool :=
  !m.changesTypes &&
  m.targetOpDomains.isEmpty &&
  m.targetResDomains.isEmpty &&
  m.allowedAddedEffects.isEmpty &&
  !m.allowWeakerSpec &&
  m.operandArities == List.replicate opCount 1 &&
  m.resultArities == List.replicate resCount 1

/-- A unified `Graph₁ ⟹_τ Graph₂` morphism unifying:
    - `Op ↔ Graph` (mutual refinement with identity boundary),
    - `Graph ⟹ Graph` (local rewrite/canonicalization with identity boundary),
    - `Graph ⟹_τ Graph` (multi-level Dialect/Type Conversion with `1:1`, `1:N`, or `0:1` expansion). -/
structure GraphMorphism where
  name           : String
  lhs            : CompositeDef
  rhs            : CompositeDef
  boundary       : BoundaryMorphism
  rounds         : Nat := 8
  propTransforms : List PropTransform := []
  deriving Repr

/-- Structured verification report for a `GraphMorphism`. -/
structure GraphMorphismReport where
  valid       : Bool
  isIdentity  : Bool
  lhsWF       : Bool
  rhsWF       : Bool
  lhsUnsat    : Bool
  rhsUnsat    : Bool
  violations  : List RefinementViolation
  deriving Repr

private def listNatSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listNatSum xs

/-- Effect subsumption allowing explicitly licensed `EffectKind`s (e.g., `[.alloc]` or `[.read]`
    for bufferization morphisms). When `allowed = []`, reduces identically to `effectSetSubsumes`. -/
def effectSetSubsumesWithAllowed (actual claimed : EffectSet) (allowed : List EffectKind) : Bool :=
  if allowed.isEmpty then effectSetSubsumes actual claimed
  else
    match actual, claimed with
    | _, .unknown => true
    | .unknown, .known _ => false
    | .known a, .known c => a.all fun e => c.contains e || allowed.contains e.kind

/-- Certify that every declared target port domain in `doms` contains the corresponding
    RHS port domain derived in `core`, using `portDomainRefines` (0 `sorryAx`). -/
def checkTargetDomains (core : List Constraint) (slots : List PortSlot)
    (doms : List TermConstraint) (kind : String) : List RefinementViolation :=
  if doms.isEmpty then []
  else if doms.length != slots.length then
    [{ dimension := "target_domains",
       message := s!"{kind} target domain count ({doms.length}) mismatches RHS {kind} slots ({slots.length})" }]
  else
    (slots.zip doms).filterMap fun (slot, tgtDom) =>
      match slot.elemVar? with
      | some dv =>
          let rDom := lookupPortDomain core dv
          if portDomainRefines core [] rDom tgtDom then none
          else some { dimension := "target_domains",
                      message := s!"RHS {kind} '{slot.name}' domain is not contained in declared target domain" }
      | none =>
          if tgtDom == .any then none
          else some { dimension := "target_domains",
                      message := s!"RHS variadic {kind} '{slot.name}' cannot certify non-any single target domain" }

/-- Certified checker for a general `GraphMorphism`:
    - When `boundary` is `1:1` same-type identity (`τ = id`), reduces identically to `checkGraphRewrite`
      (full 6-family + port-domain + cross-port relational refinement).
    - For general `1:1` cross-type, `1:N`, or `0:1` boundaries, enforces deep WF, satisfiability,
      boundary arity conservation (`sum operandArities = rhs.operands.length`,
      `sum resultArities = rhs.results.length`), `IsolatedFromAbove`, effect accounting
      (only explicitly licensed `allowedAddedEffects`), speculatability, and certified
      `targetOpDomains`/`targetResDomains` via `portDomainRefines`. -/
def checkGraphMorphism (gm : GraphMorphism) : GraphMorphismReport :=
  let dL := deriveComposite gm.lhs gm.rounds
  let dR := deriveComposite gm.rhs gm.rounds
  if gm.boundary.isIdentity dL.schema.operands.length dL.schema.results.length then
    let rep := checkGraphRewrite { name := gm.name, lhs := gm.lhs, rhs := gm.rhs, rounds := gm.rounds }
    { valid      := rep.valid
      isIdentity := true
      lhsWF      := rep.lhsWF
      rhsWF      := rep.rhsWF
      lhsUnsat   := rep.lhsUnsat
      rhsUnsat   := rep.rhsUnsat
      violations := rep.refinement.violations }
  else
    let lhsWF := checkCompositeWF gm.lhs
    let rhsWF := checkCompositeWF gm.rhs
    let opLenOk  := gm.boundary.operandArities.length == dL.schema.operands.length
    let opSumOk  := listNatSum gm.boundary.operandArities == dR.schema.operands.length
    let resLenOk := gm.boundary.resultArities.length == dL.schema.results.length
    let resSumOk := listNatSum gm.boundary.resultArities == dR.schema.results.length
    let isoOk    := !(dL.schema.mechanisms.placement.isolatedFromAbove && !dR.schema.mechanisms.placement.isolatedFromAbove)
    let effOk    := effectSetSubsumesWithAllowed dR.schema.mechanisms.effect.effects
                      dL.schema.mechanisms.effect.effects gm.boundary.allowedAddedEffects
    let specOk   := gm.boundary.allowWeakerSpec ||
                      specLe dL.schema.mechanisms.effect.speculatability dR.schema.mechanisms.effect.speculatability
    let opDomViols  := checkTargetDomains dR.schema.formula.core dR.schema.operands gm.boundary.targetOpDomains "operand"
    let resDomViols := checkTargetDomains dR.schema.formula.core dR.schema.results gm.boundary.targetResDomains "result"
    let viols : List RefinementViolation :=
      (if opLenOk then [] else [{ dimension := "boundary", message := "operandArities length mismatch with LHS" }]) ++
      (if opSumOk then [] else [{ dimension := "boundary", message := "sum(operandArities) mismatch with RHS operands" }]) ++
      (if resLenOk then [] else [{ dimension := "boundary", message := "resultArities length mismatch with LHS" }]) ++
      (if resSumOk then [] else [{ dimension := "boundary", message := "sum(resultArities) mismatch with RHS results" }]) ++
      (if isoOk then [] else [{ dimension := "placement", message := "RHS loses IsolatedFromAbove" }]) ++
      (if effOk then [] else [{ dimension := "effect", message := "RHS introduces unlicensed memory effects beyond LHS" }]) ++
      (if specOk then [] else [{ dimension := "speculatability", message := "RHS weakens speculatability" }]) ++
      opDomViols ++ resDomViols
    let ok := lhsWF && rhsWF && !dL.unsat && !dR.unsat && viols.isEmpty
    { valid      := ok
      isIdentity := false
      lhsWF      := lhsWF
      rhsWF      := rhsWF
      lhsUnsat   := dL.unsat
      rhsUnsat   := dR.unsat
      violations := viols }

/-- **Theorem 9a (Identity Boundary Reduction)**:
    When a `GraphMorphism` uses the `1:1` identity boundary (`τ = id`), `checkGraphMorphism`
    reduces identically to `checkGraphRewrite`. -/
theorem graphMorphism_id_reduces_to_rewrite (rw : GraphRewrite) :
    let dL := deriveComposite rw.lhs rw.rounds
    let gm : GraphMorphism :=
      { name     := rw.name
        lhs      := rw.lhs
        rhs      := rw.rhs
        boundary := BoundaryMorphism.identity dL.schema.operands.length dL.schema.results.length
        rounds   := rw.rounds }
    (checkGraphMorphism gm).valid = (checkGraphRewrite rw).valid := by
  dsimp only
  simp [checkGraphMorphism, BoundaryMorphism.isIdentity, BoundaryMorphism.identity, checkGraphRewrite]

/-- **Theorem 9b (Unified `GraphMorphism` Soundness across `1:1`, `1:N`, and `0:1`)**:
    Whenever `checkGraphMorphism gm` succeeds, both `lhs` and `rhs` are deeply well-formed,
    `IsolatedFromAbove` is preserved or strengthened, and whenever no extra effects or
    speculatability weakening are licensed, `Pure` is preserved or strengthened. -/
theorem checkGraphMorphism_sound (gm : GraphMorphism)
    (hok : (checkGraphMorphism gm).valid = true) :
    let dL := deriveComposite gm.lhs gm.rounds
    let dR := deriveComposite gm.rhs gm.rounds
    (checkCompositeWF gm.lhs = true ∧ checkCompositeWF gm.rhs = true) ∧
    (gm.boundary.allowedAddedEffects = [] → gm.boundary.allowWeakerSpec = false →
      dL.schema.mechanisms.isPure = true → dR.schema.mechanisms.isPure = true) ∧
    (dL.schema.mechanisms.placement.isolatedFromAbove = true →
      dR.schema.mechanisms.placement.isolatedFromAbove = true) := by
  dsimp only
  unfold checkGraphMorphism at hok
  cases hid : gm.boundary.isIdentity (deriveComposite gm.lhs gm.rounds).schema.operands.length
      (deriveComposite gm.lhs gm.rounds).schema.results.length with
  | true =>
      simp only [hid, ↓reduceIte] at hok
      have hs := checkGraphRewrite_sound
        { name := gm.name, lhs := gm.lhs, rhs := gm.rhs, rounds := gm.rounds } hok
      exact ⟨hs.1, fun _ _ hp => hs.2.1 hp, hs.2.2.1⟩
  | false =>
      simp only [hid, Bool.false_eq_true, ↓reduceIte] at hok
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff, List.append_eq_nil_iff] at hok
      rcases hok with ⟨⟨⟨⟨hlhsWF, hrhsWF⟩, _⟩, _⟩, hviols⟩
      have hiso := hviols.1.1.1.1.2
      have heff := hviols.1.1.1.2
      have hspec := hviols.1.1.2
      refine ⟨⟨hlhsWF, hrhsWF⟩, ?_, ?_⟩
      · intro hnoEff hnoSpec hup
        have heffT : effectSetSubsumes (deriveComposite gm.rhs gm.rounds).schema.mechanisms.effect.effects
            (deriveComposite gm.lhs gm.rounds).schema.mechanisms.effect.effects = true := by
          rw [hnoEff] at heff
          simp only [effectSetSubsumesWithAllowed, List.isEmpty_nil, ↓reduceIte] at heff
          cases hc : effectSetSubsumes _ _ <;> simp [hc] at heff ⊢
        have hspecT : specLe (deriveComposite gm.lhs gm.rounds).schema.mechanisms.effect.speculatability
            (deriveComposite gm.rhs gm.rounds).schema.mechanisms.effect.speculatability = true := by
          rw [hnoSpec, Bool.false_or] at hspec
          cases hc : specLe _ _ <;> simp [hc] at hspec ⊢
        simp only [Mechanisms.isPure, EffectMech.isPure, Bool.and_eq_true, _root_.beq_iff_eq] at hup ⊢
        rcases hup with ⟨hemp, hsp⟩
        constructor
        · cases hue : (deriveComposite gm.lhs gm.rounds).schema.mechanisms.effect.effects with
          | unknown => simp [hue, EffectSet.isEmpty] at hemp
          | known ues =>
              cases ues with
              | cons _ _ => simp [hue, EffectSet.isEmpty] at hemp
              | nil =>
                  cases hde : (deriveComposite gm.rhs gm.rounds).schema.mechanisms.effect.effects with
                  | unknown => simp [hue, hde, effectSetSubsumes] at heffT
                  | known des =>
                      cases des with
                      | nil => rfl
                      | cons _ _ => simp [hue, hde, effectSetSubsumes] at heffT
        · rw [hsp] at hspecT
          cases hds : (deriveComposite gm.rhs gm.rounds).schema.mechanisms.effect.speculatability <;>
            simp [hds, specLe] at hspecT ⊢
      · intro hli
        cases hri : (deriveComposite gm.rhs gm.rounds).schema.mechanisms.placement.isolatedFromAbove
        · simp [hli, hri] at hiso
        · rfl

/-- **Theorem 9c (Effect-Accounting Soundness for Dialect Conversions)**:
    Whenever `checkGraphMorphism gm` succeeds and both sides have known `EffectSet`s,
    EVERY effect `e` present in `derive(rhs)` is EITHER already present in `derive(lhs)`
    OR explicitly licensed in `gm.boundary.allowedAddedEffects`. No unlicensed side effect
    (e.g., an undeclared `MemWrite` or `MemFree`) can sneak past certification! -/
theorem checkGraphMorphism_effects_sound (gm : GraphMorphism)
    (hok : (checkGraphMorphism gm).valid = true)
    (lEffs rEffs : List EffectInstance)
    (hL : (deriveComposite gm.lhs gm.rounds).schema.mechanisms.effect.effects = .known lEffs)
    (hR : (deriveComposite gm.rhs gm.rounds).schema.mechanisms.effect.effects = .known rEffs) :
    ∀ e ∈ rEffs, e ∈ lEffs ∨ e.kind ∈ gm.boundary.allowedAddedEffects := by
  unfold checkGraphMorphism at hok
  cases hid : gm.boundary.isIdentity (deriveComposite gm.lhs gm.rounds).schema.operands.length
      (deriveComposite gm.lhs gm.rounds).schema.results.length with
  | true =>
      simp only [hid, ↓reduceIte] at hok
      unfold checkGraphRewrite at hok
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hok
      have href := hok.2
      have heffT := checkSchemaRefinement_effects_sound _ _ href
      rw [hR, hL] at heffT
      simp only [effectSetSubsumes, List.all_eq_true, List.contains_iff_mem] at heffT
      intro e he
      exact Or.inl (heffT e he)
  | false =>
      simp only [hid, Bool.false_eq_true, ↓reduceIte] at hok
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff, List.append_eq_nil_iff] at hok
      have heff := hok.2.1.1.1.2
      have heffT : effectSetSubsumesWithAllowed (deriveComposite gm.rhs gm.rounds).schema.mechanisms.effect.effects
          (deriveComposite gm.lhs gm.rounds).schema.mechanisms.effect.effects gm.boundary.allowedAddedEffects = true := by
        cases hc : effectSetSubsumesWithAllowed _ _ _ <;> simp [hc] at heff ⊢
      rw [hR, hL] at heffT
      unfold effectSetSubsumesWithAllowed at heffT
      split at heffT
      · simp only [effectSetSubsumes, List.all_eq_true, List.contains_iff_mem] at heffT
        intro e he
        exact Or.inl (heffT e he)
      · simp only [List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at heffT
        exact heffT

private theorem checkTargetDomains_nil_sound (core : List Constraint) (slots : List PortSlot)
    (doms : List TermConstraint) (kind : String)
    (hnil : checkTargetDomains core slots doms kind = []) :
    ∀ slot tgtDom dv,
      (slot, tgtDom) ∈ slots.zip doms →
      slot.elemVar? = some dv →
      ∀ ρ, satCore ρ core →
        ∃ ρ', ρ'.tVal = ρ.tVal ∧ ρ'.rVal = ρ.rVal ∧ satTermC ρ' (ρ.tVal dv) tgtDom := by
  intro slot tgtDom dv hmem hdv ρ hsat
  unfold checkTargetDomains at hnil
  by_cases hemp : doms.isEmpty
  · have hdnil : doms = [] := List.isEmpty_iff.mp hemp
    subst hdnil
    simp at hmem
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hnil
    by_cases hlen : (doms.length != slots.length) = true
    · simp only [hlen, ↓reduceIte] at hnil
      cases hnil
    · simp only [hlen, Bool.false_eq_true, ↓reduceIte] at hnil
      have href : portDomainRefines core [] (lookupPortDomain core dv) tgtDom = true := by
        cases hr : portDomainRefines core [] (lookupPortDomain core dv) tgtDom with
        | true => rfl
        | false =>
            exfalso
            have hv : { dimension := "target_domains",
                        message := s!"RHS {kind} '{slot.name}' domain is not contained in declared target domain" : RefinementViolation } ∈
                (slots.zip doms).filterMap (fun (slot, tgtDom) =>
                  match slot.elemVar? with
                  | some dv =>
                      let rDom := lookupPortDomain core dv
                      if portDomainRefines core [] rDom tgtDom then none
                      else some { dimension := "target_domains",
                                  message := s!"RHS {kind} '{slot.name}' domain is not contained in declared target domain" }
                  | none =>
                      if tgtDom == .any then none
                      else some { dimension := "target_domains",
                                  message := s!"RHS variadic {kind} '{slot.name}' cannot certify non-any single target domain" }) := by
              rw [List.mem_filterMap]
              refine ⟨(slot, tgtDom), hmem, ?_⟩
              simp [hdv, hr]
            rw [hnil] at hv
            cases hv
      unfold portDomainRefines at href
      obtain ⟨σ, hw⟩ := Option.isSome_iff_exists.mp href
      have hdom := lookupPortDomain_sound ρ core dv hsat
      obtain ⟨ρ', ht, hr', hsat', _⟩ := portDomainRefines_sound core [] (lookupPortDomain core dv) tgtDom σ hw ρ hsat (ρ.tVal dv) hdom
      exact ⟨ρ', ht, hr', hsat'⟩

/-- **Theorem 9d (Certified Target-Domain Soundness for `TypeConverter` Morphisms)**:
    Whenever `checkGraphMorphism gm` succeeds, EVERY RHS operand port constrained by
    `gm.boundary.targetOpDomains` and EVERY RHS result port constrained by
    `gm.boundary.targetResDomains` is semantically contained in its declared target
    domain under EVERY model `ρ` of `derive(rhs)`! -/
theorem checkGraphMorphism_targetDomains_sound (gm : GraphMorphism)
    (hok : (checkGraphMorphism gm).valid = true) :
    let dR := deriveComposite gm.rhs gm.rounds
    (∀ slot tgtDom dv,
      (slot, tgtDom) ∈ dR.schema.operands.zip gm.boundary.targetOpDomains →
      slot.elemVar? = some dv →
      ∀ ρ, satCore ρ dR.schema.formula.core →
        ∃ ρ', ρ'.tVal = ρ.tVal ∧ ρ'.rVal = ρ.rVal ∧ satTermC ρ' (ρ.tVal dv) tgtDom) ∧
    (∀ slot tgtDom dv,
      (slot, tgtDom) ∈ dR.schema.results.zip gm.boundary.targetResDomains →
      slot.elemVar? = some dv →
      ∀ ρ, satCore ρ dR.schema.formula.core →
        ∃ ρ', ρ'.tVal = ρ.tVal ∧ ρ'.rVal = ρ.rVal ∧ satTermC ρ' (ρ.tVal dv) tgtDom) := by
  dsimp only
  unfold checkGraphMorphism at hok
  cases hid : gm.boundary.isIdentity (deriveComposite gm.lhs gm.rounds).schema.operands.length
      (deriveComposite gm.lhs gm.rounds).schema.results.length with
  | true =>
      unfold BoundaryMorphism.isIdentity at hid
      simp only [Bool.and_eq_true, List.isEmpty_iff] at hid
      have h1 : gm.boundary.targetOpDomains = [] := hid.1.1.1.1.1.2
      have h2 : gm.boundary.targetResDomains = [] := hid.1.1.1.1.2
      rw [h1, h2]
      constructor <;> (intro _ _ _ hm; simp at hm)
  | false =>
      simp only [hid, Bool.false_eq_true, ↓reduceIte] at hok
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff, List.append_eq_nil_iff] at hok
      exact ⟨checkTargetDomains_nil_sound _ _ _ _ hok.2.1.2,
             checkTargetDomains_nil_sound _ _ _ _ hok.2.2⟩

-- ============================================================================
-- 5. Kernel-Certified In-Context Graph Rewrite Execution (`applyGraphRewrite`)
-- ============================================================================

/-- Hygienic value lookup: map boundary values via `vmap`, and prefix all internal values. -/
private def mapHygienicVal (vmap : List (ValueId × ValueId)) (pfx : String) (v : ValueId) : ValueId :=
  match vmap.find? (fun kv => kv.1 == v) with
  | some (_, mapped) => mapped
  | none             => "%" ++ pfx ++ "_" ++ (if v.startsWith "%" then v.drop 1 else v)

mutual
/-- Recursively alpha-rename an `IRRegion` hygienically using `vmap` and prefix `pfx`. -/
def remapRegionHygienic (vmap : List (ValueId × ValueId)) (pfx : String) (r : IRRegion) : IRRegion :=
  { r with
    id     := pfx ++ "_" ++ r.id
    blocks := remapBlocksHygienic vmap pfx r.blocks }
termination_by sizeOf r

def remapBlocksHygienic (vmap : List (ValueId × ValueId)) (pfx : String) : List IRBlock → List IRBlock
  | [] => []
  | ⟨bid, args, nodes⟩ :: bs =>
      let b' : IRBlock :=
        { id    := pfx ++ "_" ++ bid
          args  := args.map (mapHygienicVal vmap pfx)
          nodes := remapNodesHygienic vmap pfx nodes }
      b' :: remapBlocksHygienic vmap pfx bs
termination_by bs => sizeOf bs

def remapNodesHygienic (vmap : List (ValueId × ValueId)) (pfx : String) : List IRNode → List IRNode
  | [] => []
  | n :: ns =>
      have := n.sizeOf_regions_lt
      let n' : IRNode :=
        { n with
          id          := pfx ++ "_" ++ n.id
          operandVals := n.operandVals.map (·.map (mapHygienicVal vmap pfx))
          resultVals  := n.resultVals.map (·.map (mapHygienicVal vmap pfx))
          successors  := n.successors.map (fun (b, vs) => (pfx ++ "_" ++ b, vs.map (mapHygienicVal vmap pfx)))
          regions     := remapRegionsHygienic vmap pfx n.regions }
      n' :: remapNodesHygienic vmap pfx ns
termination_by ns => sizeOf ns

def remapRegionsHygienic (vmap : List (ValueId × ValueId)) (pfx : String) : List IRRegion → List IRRegion
  | [] => []
  | r :: rs => remapRegionHygienic vmap pfx r :: remapRegionsHygienic vmap pfx rs
termination_by rs => sizeOf rs
end

/-- Replace block `idx` in a list of blocks using function `f`. -/
private def updateBlockAt (idx : Nat) (f : IRBlock → IRBlock) : List IRBlock → List IRBlock
  | [] => []
  | b :: bs =>
      match idx with
      | 0     => f b :: bs
      | k + 1 => b :: updateBlockAt k f bs

/-- Structured result of applying a certified `GraphRewrite` inside a host `CompositeDef`. -/
structure ApplyRewriteReport where
  applied       : Bool
  rewrittenHost : Option CompositeDef
  rewriteReport : GraphRewriteReport
  wfReport      : Option WFReport
  error?        : Option String := none
  deriving Repr

/-- **Pure Lean 4 Certified In-Context Subgraph Replacement (`applyGraphRewrite`)**:
    1. Certifies `lhs ⟹ rhs` via `checkGraphRewrite`;
    2. Hygienically alpha-renames `rhs`'s non-return body nodes in pure Lean 4;
    3. Splices them into `host.body.blocks[blockIdx].nodes[startIdx..endIdx]`;
    4. Re-verifies global deep structural WF (`diagnoseCompositeWF`) of the rewritten host. -/
def applyGraphRewrite (host : CompositeDef) (rw : GraphRewrite)
    (blockIdx startIdx endIdx : Nat)
    (operandVals resultVals : List ValueId) : ApplyRewriteReport :=
  let rwRep := checkGraphRewrite rw
  if !rwRep.valid then
    { applied := false, rewrittenHost := none, rewriteReport := rwRep, wfReport := none,
      error? := some s!"rewrite '{rw.name}' rejected by checkGraphRewrite" }
  else
    match rw.rhs.body.blocks with
    | [rhsBlk] =>
        if blockIdx ≥ host.body.blocks.length then
          { applied := false, rewrittenHost := none, rewriteReport := rwRep, wfReport := none,
            error? := some s!"blockIdx {blockIdx} out of bounds" }
        else
          let rhsOpFlat  := rw.rhs.boundary.operands.foldl (fun acc (_, vs) => acc ++ vs) []
          let rhsResFlat := rw.rhs.boundary.results.foldl (fun acc (_, vs) => acc ++ vs) []
          if rhsOpFlat.length != operandVals.length || rhsResFlat.length != resultVals.length then
            { applied := false, rewrittenHost := none, rewriteReport := rwRep, wfReport := none,
              error? := some "boundary operand/result binding length mismatch" }
          else
            let vmap := rhsOpFlat.zip operandVals ++ rhsResFlat.zip resultVals
            let pfx  := "rw_" ++ rw.name
            let bodyNodes := rhsBlk.nodes.filter (fun nd => !nd.schema.mechanisms.placement.returnLike)
            let spliced := remapNodesHygienic vmap pfx bodyNodes
            let newBlocks := updateBlockAt blockIdx (fun b =>
              { b with nodes := b.nodes.take startIdx ++ spliced ++ b.nodes.drop endIdx }) host.body.blocks
            let newHost : CompositeDef :=
              { host with body := { host.body with blocks := newBlocks } }
            let wfRep := diagnoseCompositeWF newHost
            if wfRep.wellFormed then
              { applied := true, rewrittenHost := some newHost, rewriteReport := rwRep,
                wfReport := some wfRep, error? := none }
            else
              { applied := false, rewrittenHost := none, rewriteReport := rwRep,
                wfReport := some wfRep, error? := some "rewritten host failed global deep WF check" }
    | _ =>
        { applied := false, rewrittenHost := none, rewriteReport := rwRep, wfReport := none,
          error? := some "only single-block RHS patterns can be spliced into a block window" }

/-- **Theorem 9c (`applyGraphRewrite` Global Soundness)**:
    Whenever `applyGraphRewrite` succeeds and returns `some newHost`, BOTH:
    1. The rewrite rule `rw` is certified valid (`checkGraphRewrite rw`).valid = true
       (hence preserves/strengthens `Pure`, `IsolatedFromAbove`, and cross-port equalities);
    2. The resulting rewritten host `newHost` satisfies ALL deep recursive structural laws
       (`checkCompositeWF newHost = true`, i.e., L1, Placement, L3, L4, L5). -/
theorem applyGraphRewrite_sound (host : CompositeDef) (rw : GraphRewrite)
    (blockIdx startIdx endIdx : Nat) (operandVals resultVals : List ValueId)
    (newHost : CompositeDef)
    (hok : (applyGraphRewrite host rw blockIdx startIdx endIdx operandVals resultVals).applied = true)
    (hres : (applyGraphRewrite host rw blockIdx startIdx endIdx operandVals resultVals).rewrittenHost = some newHost) :
    (checkGraphRewrite rw).valid = true ∧ checkCompositeWF newHost = true := by
  unfold applyGraphRewrite at hok hres
  cases hrw : (checkGraphRewrite rw).valid with
  | false => simp [hrw] at hok
  | true =>
      simp only [hrw, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok hres
      cases hblks : rw.rhs.body.blocks with
      | nil => simp [hblks] at hok
      | cons rhsBlk rest =>
          cases rest with
          | cons _ _ => simp [hblks] at hok
          | nil =>
              simp only [hblks] at hok hres
              split at hok
              · simp at hok
              · split at hok
                · simp at hok
                · split at hok
                  · rename_i hlt hlen hwf
                    simp only [hlt, ↓reduceIte, hlen, hwf] at hres
                    cases hres
                    exact ⟨rfl, (diagnoseCompositeWF_sound _ hwf).1⟩
                  · simp at hok

-- ============================================================================
-- 6. Automatic Subgraph Pattern Matcher & Certified Greedy Rewrite Driver
-- ============================================================================

mutual
/-- Collect all SSA `ValueId`s referenced as operands or successor args in a region. -/
def collectUsedValsRegion (r : IRRegion) : List ValueId :=
  collectUsedValsBlocks r.blocks
termination_by sizeOf r

def collectUsedValsBlocks : List IRBlock → List ValueId
  | [] => []
  | ⟨_, _, nodes⟩ :: bs => collectUsedValsNodes nodes ++ collectUsedValsBlocks bs
termination_by bs => sizeOf bs

def collectUsedValsNodes : List IRNode → List ValueId
  | [] => []
  | n :: ns =>
      have := n.sizeOf_regions_lt
      let opVs := n.operandVals.foldl (fun acc g => acc ++ g) []
      let succVs := n.successors.foldl (fun acc (_, vs) => acc ++ vs) []
      opVs ++ succVs ++ collectUsedValsRegions n.regions ++ collectUsedValsNodes ns
termination_by ns => sizeOf ns

def collectUsedValsRegions : List IRRegion → List ValueId
  | [] => []
  | r :: rs => collectUsedValsRegion r ++ collectUsedValsRegions rs
termination_by rs => sizeOf rs
end

mutual
/-- Collect all SSA `ValueId`s defined anywhere in a region (block args + node results, recursively). -/
def collectAllDefsRegion (r : IRRegion) : List ValueId :=
  collectAllDefsBlocks r.blocks
termination_by sizeOf r

def collectAllDefsBlocks : List IRBlock → List ValueId
  | [] => []
  | ⟨_, args, nodes⟩ :: bs => args ++ collectAllDefsNodes nodes ++ collectAllDefsBlocks bs
termination_by bs => sizeOf bs

def collectAllDefsNodes : List IRNode → List ValueId
  | [] => []
  | n :: ns =>
      have := n.sizeOf_regions_lt
      nodeAllResults n ++ collectAllDefsRegions n.regions ++ collectAllDefsNodes ns
termination_by ns => sizeOf ns

def collectAllDefsRegions : List IRRegion → List ValueId
  | [] => []
  | r :: rs => collectAllDefsRegion r ++ collectAllDefsRegions rs
termination_by rs => sizeOf rs
end

/-- Effective recursive purity of an `IRNode` (including `RecursiveMemoryEffects` and
    `RecursivelySpeculatable` ops such as `scf.if` / `scf.for`). -/
def isNodeEffectivelyPure (n : IRNode) : Bool :=
  (effectiveEffectsNode n).isEmpty && effectiveSpecNode n == .always

theorem isNodeEffectivelyPure_iff (n : IRNode) :
    isNodeEffectivelyPure n = true ↔
      effectiveEffectsNode n = .known [] ∧ effectiveSpecNode n = .always := by
  unfold isNodeEffectivelyPure
  simp only [Bool.and_eq_true, _root_.beq_iff_eq]
  cases he : effectiveEffectsNode n with
  | unknown => simp [EffectSet.isEmpty]
  | known es =>
      cases es with
      | nil => simp [EffectSet.isEmpty]
      | cons _ _ => simp [EffectSet.isEmpty]

/-- Monotone extension relation on SSA pattern-binding environments. -/
def envExtends (env env' : List (ValueId × ValueId)) : Prop :=
  ∀ k v, env.find? (fun kv => kv.1 == k) = some (k, v) →
         env'.find? (fun kv => kv.1 == k) = some (k, v)

theorem envExtends_refl (env : List (ValueId × ValueId)) : envExtends env env :=
  fun _ _ h => h

theorem envExtends_trans {e₁ e₂ e₃ : List (ValueId × ValueId)}
    (h₁ : envExtends e₁ e₂) (h₂ : envExtends e₂ e₃) : envExtends e₁ e₃ :=
  fun k v h => h₂ k v (h₁ k v h)

/-- Bind a single pattern SSA value to a host SSA value, enforcing DAG sharing consistency. -/
def bindValPair (env : List (ValueId × ValueId)) (pv hv : ValueId) :
    Option (List (ValueId × ValueId)) :=
  match env.find? (fun kv => kv.1 == pv) with
  | some (_, existing) => if existing == hv then some env else none
  | none               => some ((pv, hv) :: env)

theorem bindValPair_extends (env env' : List (ValueId × ValueId)) (pv hv : ValueId)
    (h : bindValPair env pv hv = some env') : envExtends env env' := by
  unfold bindValPair at h
  cases hf : env.find? (fun kv => kv.1 == pv) with
  | some p =>
      rcases p with ⟨fst, existing⟩
      simp only [hf] at h
      split at h
      · injection h with heq; subst heq; exact envExtends_refl _
      · cases h
  | none =>
      simp only [hf] at h
      injection h with heq; subst heq
      intro k v hk
      simp only [List.find?]
      by_cases hpk : (pv == k) = true
      · have hpk' : pv = k := _root_.beq_iff_eq.mp hpk
        subst hpk'
        rw [hf] at hk; cases hk
      · simp [hpk, hk]

def bindValList (env : List (ValueId × ValueId)) :
    List ValueId → List ValueId → Option (List (ValueId × ValueId))
  | [], [] => some env
  | p :: ps, h :: hs =>
      match bindValPair env p h with
      | none => none
      | some env' => bindValList env' ps hs
  | _, _ => none

theorem bindValList_extends (env env' : List (ValueId × ValueId)) :
    ∀ (ps hs : List ValueId), bindValList env ps hs = some env' → envExtends env env'
  | [], [], h => by simp [bindValList] at h; subst h; exact envExtends_refl _
  | p :: ps, h :: hs, hres => by
      simp only [bindValList] at hres
      cases hp : bindValPair env p h with
      | none => rw [hp] at hres; cases hres
      | some env₁ =>
          rw [hp] at hres
          exact envExtends_trans (bindValPair_extends _ _ _ _ hp) (bindValList_extends _ _ ps hs hres)
  | [], _ :: _, h | _ :: _, [], h => by simp [bindValList] at h

def bindValGroups (env : List (ValueId × ValueId)) :
    List (List ValueId) → List (List ValueId) → Option (List (ValueId × ValueId))
  | [], [] => some env
  | pg :: pgs, hg :: hgs =>
      match bindValList env pg hg with
      | none => none
      | some env' => bindValGroups env' pgs hgs
  | _, _ => none

theorem bindValGroups_extends (env env' : List (ValueId × ValueId)) :
    ∀ (pgs hgs : List (List ValueId)), bindValGroups env pgs hgs = some env' → envExtends env env'
  | [], [], h => by simp [bindValGroups] at h; subst h; exact envExtends_refl _
  | pg :: pgs, hg :: hgs, hres => by
      simp only [bindValGroups] at hres
      cases hp : bindValList env pg hg with
      | none => rw [hp] at hres; cases hres
      | some env₁ =>
          rw [hp] at hres
          exact envExtends_trans (bindValList_extends _ _ pg hg hp) (bindValGroups_extends _ _ pgs hgs hres)
  | [], _ :: _, h | _ :: _, [], h => by simp [bindValGroups] at h

def bindSuccessors (env : List (ValueId × ValueId)) :
    List (BlockId × List ValueId) → List (BlockId × List ValueId) → Option (List (ValueId × ValueId))
  | [], [] => some env
  | (_, pa) :: ps, (_, ha) :: hs =>
      match bindValList env pa ha with
      | none => none
      | some env' => bindSuccessors env' ps hs
  | _, _ => none

theorem bindSuccessors_extends (env env' : List (ValueId × ValueId)) :
    ∀ (ps hs : List (BlockId × List ValueId)),
      bindSuccessors env ps hs = some env' → envExtends env env'
  | [], [], h => by simp [bindSuccessors] at h; subst h; exact envExtends_refl _
  | (_, pa) :: ps, (_, ha) :: hs, hres => by
      simp only [bindSuccessors] at hres
      cases hp : bindValList env pa ha with
      | none => rw [hp] at hres; cases hres
      | some env₁ =>
          rw [hp] at hres
          exact envExtends_trans (bindValList_extends _ _ pa ha hp) (bindSuccessors_extends _ _ ps hs hres)
  | [], _ :: _, h | _ :: _, [], h => by simp [bindSuccessors] at h

private def matchPropTerms (pProps hProps : List (String × Option Term)) : Bool :=
  pProps.all fun (k, v?) =>
    match v? with
    | none => true
    | some pv =>
        match hProps.find? (fun kv => kv.1 == k) with
        | some (_, some hv) => pv == hv
        | _ => false

mutual
/-- Recursively match a single pattern node (including arbitrary nested regions,
    block arguments, successors, and region-body nodes!) against a host node,
    extending the SSA binding environment `env`. -/
def matchSingleNode (env : List (ValueId × ValueId)) (pn hn : IRNode) :
    Option (List (ValueId × ValueId)) :=
  if pn.schema.fullName != hn.schema.fullName then none
  else if !matchPropTerms pn.propTerms hn.propTerms then none
  else if pn.regions.length != hn.regions.length then none
  else if pn.successors.length != hn.successors.length then none
  else
    have := pn.sizeOf_regions_lt
    match bindValGroups env pn.operandVals hn.operandVals with
    | none => none
    | some env₁ =>
        match bindValGroups env₁ pn.resultVals hn.resultVals with
        | none => none
        | some env₂ =>
            match bindSuccessors env₂ pn.successors hn.successors with
            | none => none
            | some env₃ => matchRegions env₃ pn.regions hn.regions
termination_by sizeOf pn

def matchRegions (env : List (ValueId × ValueId)) :
    List IRRegion → List IRRegion → Option (List (ValueId × ValueId))
  | [], [] => some env
  | pr :: prs, hr :: hrs =>
      match matchRegion env pr hr with
      | none => none
      | some env' => matchRegions env' prs hrs
  | _, _ => none
termination_by prs _ => sizeOf prs

def matchRegion (env : List (ValueId × ValueId)) (pr hr : IRRegion) :
    Option (List (ValueId × ValueId)) :=
  if pr.kind != hr.kind then none
  else
    have := pr.sizeOf_blocks_lt
    matchBlocks env pr.blocks hr.blocks
termination_by sizeOf pr

def matchBlocks (env : List (ValueId × ValueId)) :
    List IRBlock → List IRBlock → Option (List (ValueId × ValueId))
  | [], [] => some env
  | pb :: pbs, hb :: hbs =>
      match matchBlock env pb hb with
      | none => none
      | some env' => matchBlocks env' pbs hbs
  | _, _ => none
termination_by pbs _ => sizeOf pbs

def matchBlock (env : List (ValueId × ValueId)) (pb hb : IRBlock) :
    Option (List (ValueId × ValueId)) :=
  have := pb.sizeOf_nodes_lt
  match bindValList env pb.args hb.args with
  | none => none
  | some env₁ => matchBlockNodes env₁ pb.nodes hb.nodes
termination_by sizeOf pb

def matchBlockNodes (env : List (ValueId × ValueId)) :
    List IRNode → List IRNode → Option (List (ValueId × ValueId))
  | [], [] => some env
  | pn :: pns, hn :: hns =>
      match matchSingleNode env pn hn with
      | none => none
      | some env' => matchBlockNodes env' pns hns
  | _, _ => none
termination_by pns _ => sizeOf pns
end

mutual
theorem matchSingleNode_extends (env env' : List (ValueId × ValueId)) (pn hn : IRNode)
    (h : matchSingleNode env pn hn = some env') :
    pn.schema.fullName = hn.schema.fullName ∧
    pn.regions.length = hn.regions.length ∧
    envExtends env env' := by
  unfold matchSingleNode at h
  have := pn.sizeOf_regions_lt
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · rename_i hfn _ hreg _
          simp only [bne_iff_ne, Classical.not_not] at hfn hreg
          cases h1 : bindValGroups env pn.operandVals hn.operandVals with
          | none => simp [h1] at h
          | some e1 =>
              simp only [h1] at h
              cases h2 : bindValGroups e1 pn.resultVals hn.resultVals with
              | none => simp [h2] at h
              | some e2 =>
                  simp only [h2] at h
                  cases h3 : bindSuccessors e2 pn.successors hn.successors with
                  | none => simp [h3] at h
                  | some e3 =>
                      simp only [h3] at h
                      refine ⟨hfn, hreg, ?_⟩
                      exact envExtends_trans (bindValGroups_extends _ _ _ _ h1)
                        (envExtends_trans (bindValGroups_extends _ _ _ _ h2)
                          (envExtends_trans (bindSuccessors_extends _ _ _ _ h3)
                            (matchRegions_extends e3 env' pn.regions hn.regions h)))
termination_by sizeOf pn

theorem matchRegions_extends (env env' : List (ValueId × ValueId)) :
    ∀ (prs hrs : List IRRegion), matchRegions env prs hrs = some env' → envExtends env env'
  | [], [], h => by simp [matchRegions] at h; subst h; exact envExtends_refl _
  | pr :: prs, hr :: hrs, h => by
      simp only [matchRegions] at h
      cases h1 : matchRegion env pr hr with
      | none => rw [h1] at h; cases h
      | some e1 =>
          rw [h1] at h
          exact envExtends_trans (matchRegion_extends env e1 pr hr h1)
            (matchRegions_extends e1 env' prs hrs h)
  | [], _ :: _, h | _ :: _, [], h => by simp [matchRegions] at h
termination_by prs _ => sizeOf prs

theorem matchRegion_extends (env env' : List (ValueId × ValueId)) (pr hr : IRRegion)
    (h : matchRegion env pr hr = some env') : envExtends env env' := by
  unfold matchRegion at h
  have := pr.sizeOf_blocks_lt
  split at h
  · cases h
  · exact matchBlocks_extends env env' pr.blocks hr.blocks h
termination_by sizeOf pr

theorem matchBlocks_extends (env env' : List (ValueId × ValueId)) :
    ∀ (pbs hbs : List IRBlock), matchBlocks env pbs hbs = some env' → envExtends env env'
  | [], [], h => by simp [matchBlocks] at h; subst h; exact envExtends_refl _
  | pb :: pbs, hb :: hbs, h => by
      simp only [matchBlocks] at h
      cases h1 : matchBlock env pb hb with
      | none => rw [h1] at h; cases h
      | some e1 =>
          rw [h1] at h
          exact envExtends_trans (matchBlock_extends env e1 pb hb h1)
            (matchBlocks_extends e1 env' pbs hbs h)
  | [], _ :: _, h | _ :: _, [], h => by simp [matchBlocks] at h
termination_by pbs _ => sizeOf pbs

theorem matchBlock_extends (env env' : List (ValueId × ValueId)) (pb hb : IRBlock)
    (h : matchBlock env pb hb = some env') : envExtends env env' := by
  unfold matchBlock at h
  have := pb.sizeOf_nodes_lt
  cases h1 : bindValList env pb.args hb.args with
  | none => rw [h1] at h; cases h
  | some e1 =>
      rw [h1] at h
      exact envExtends_trans (bindValList_extends _ _ _ _ h1)
        (matchBlockNodes_extends e1 env' pb.nodes hb.nodes h)
termination_by sizeOf pb

theorem matchBlockNodes_extends (env env' : List (ValueId × ValueId)) :
    ∀ (pns hns : List IRNode), matchBlockNodes env pns hns = some env' → envExtends env env'
  | [], [], h => by simp [matchBlockNodes] at h; subst h; exact envExtends_refl _
  | pn :: pns, hn :: hns, h => by
      simp only [matchBlockNodes] at h
      cases h1 : matchSingleNode env pn hn with
      | none => rw [h1] at h; cases h
      | some e1 =>
          rw [h1] at h
          exact envExtends_trans (matchSingleNode_extends env e1 pn hn h1).2.2
            (matchBlockNodes_extends e1 env' pns hns h)
  | [], _ :: _, h | _ :: _, [], h => by simp [matchBlockNodes] at h
termination_by pns _ => sizeOf pns
end

/-- Match pattern body nodes as a (possibly non-contiguous) DAG subsequence starting
    at exact `startIdx`, only skipping intervening effectively-`Pure` ops to preserve
    effect ordering across both flat and nested-region operations. -/
def matchNodeSubseq (env : List (ValueId × ValueId)) :
    List IRNode → List (IRNode × Nat) → Bool → Option (List (ValueId × ValueId) × List Nat)
  | [], _, _ => some (env, [])
  | _ :: _, [], _ => none
  | pn :: pns, (hn, hidx) :: rest, mustStartHere =>
      match matchSingleNode env pn hn with
      | some env' =>
          match matchNodeSubseq env' pns rest false with
          | some (finalEnv, idxs) => some (finalEnv, hidx :: idxs)
          | none =>
              if mustStartHere || !isNodeEffectivelyPure hn then none
              else matchNodeSubseq env (pn :: pns) rest false
      | none =>
          if mustStartHere || !isNodeEffectivelyPure hn then none
          else matchNodeSubseq env (pn :: pns) rest false

/-- **Theorem 12 (Non-Contiguous DAG Effect-Ordering Safety)**:
    Whenever `matchNodeSubseq` succeeds on a host node sequence with unique indices,
    EVERY intervening node skipped before a later matched node is guaranteed
    effectively `Pure` (`NoMemoryEffect ∧ AlwaysSpeculatable`, recursively across regions). -/
theorem matchNodeSubseq_only_skips_pure
    (indexed : List (IRNode × Nat))
    (hnodup : (indexed.map Prod.snd).Nodup) :
    ∀ (env : List (ValueId × ValueId)) (pns : List IRNode) (mustStart : Bool)
      (env' : List (ValueId × ValueId)) (idxs : List Nat),
      matchNodeSubseq env pns indexed mustStart = some (env', idxs) →
      ∀ (pre suf : List (IRNode × Nat)) (hn : IRNode) (hidx : Nat),
        indexed = pre ++ (hn, hidx) :: suf →
        hidx ∉ idxs →
        (∃ x ∈ suf, x.2 ∈ idxs) →
        isNodeEffectivelyPure hn = true := by
  induction indexed with
  | nil =>
      intro _ _ _ _ _ _ pre _ _ _ heq
      cases pre <;> simp at heq
  | cons hd tl ih =>
      rcases hd with ⟨h0, i0⟩
      simp only [List.map_cons, List.nodup_cons] at hnodup
      rcases hnodup with ⟨hi0_not_mem, htl_nodup⟩
      intro env pns mustStart env' idxs hm pre suf hn hidx heq hnot hex
      cases pns with
      | nil =>
          simp only [matchNodeSubseq, Option.some.injEq, Prod.mk.injEq] at hm
          rcases hm with ⟨_, rfl⟩
          rcases hex with ⟨x, _, hxin⟩
          cases hxin
      | cons pn pns' =>
          simp only [matchNodeSubseq] at hm
          cases h1 : matchSingleNode env pn h0 with
          | none =>
              simp only [h1] at hm
              split at hm
              · cases hm
              · rename_i hok
                simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hok
                cases pre with
                | nil =>
                    simp only [List.nil_append, List.cons.injEq, Prod.mk.injEq] at heq
                    rcases heq with ⟨⟨rfl, rfl⟩, _⟩
                    exact hok.2
                | cons p0 pre' =>
                    simp only [List.cons_append, List.cons.injEq] at heq
                    exact ih htl_nodup env (pn :: pns') false env' idxs hm pre' suf hn hidx heq.2 hnot hex
          | some e1 =>
              simp only [h1] at hm
              cases h2 : matchNodeSubseq e1 pns' tl false with
              | some pair =>
                  rcases pair with ⟨fenv, ridxs⟩
                  simp only [h2, Option.some.injEq, Prod.mk.injEq] at hm
                  rcases hm with ⟨rfl, rfl⟩
                  cases pre with
                  | nil =>
                      simp only [List.nil_append, List.cons.injEq, Prod.mk.injEq] at heq
                      rcases heq with ⟨⟨rfl, rfl⟩, _⟩
                      exact absurd (List.mem_cons_self ..) hnot
                  | cons p0 pre' =>
                      simp only [List.cons_append, List.cons.injEq] at heq
                      have hnot' : hidx ∉ ridxs := fun hmem => hnot (List.mem_cons_of_mem i0 hmem)
                      rcases hex with ⟨x, hxsuf, hxin⟩
                      have hxsuf_tl : x ∈ tl := by
                        rw [heq.2]; exact List.mem_append_right pre' (List.mem_cons_of_mem _ hxsuf)
                      have hne : x.2 ≠ i0 := by
                        intro heqi
                        exact hi0_not_mem (heqi ▸ List.mem_map_of_mem (f := Prod.snd) hxsuf_tl)
                      have hxin' : x.2 ∈ ridxs := by
                        cases List.mem_cons.mp hxin with
                        | inl h => exact absurd h hne
                        | inr h => exact h
                      exact ih htl_nodup e1 pns' false fenv ridxs h2 pre' suf hn hidx heq.2 hnot' ⟨x, hxsuf, hxin'⟩
              | none =>
                  simp only [h2] at hm
                  split at hm
                  · cases hm
                  · rename_i hok
                    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hok
                    cases pre with
                    | nil =>
                        simp only [List.nil_append, List.cons.injEq, Prod.mk.injEq] at heq
                        rcases heq with ⟨⟨rfl, rfl⟩, _⟩
                        exact hok.2
                    | cons p0 pre' =>
                        simp only [List.cons_append, List.cons.injEq] at heq
                        exact ih htl_nodup env (pn :: pns') false env' idxs hm pre' suf hn hidx heq.2 hnot hex

/-- Remove all nodes at `matchedIdxs` and splice `replacement` at `matchedIdxs.getLast!`. -/
private def replaceMatchedIndices (blkNodes : List IRNode) (matchedIdxs : List Nat)
    (replacement : List IRNode) : List IRNode :=
  match matchedIdxs.getLast? with
  | none => blkNodes
  | some lastIdx =>
      (blkNodes.zipIdx).foldl (fun acc (n, i) =>
        if i == lastIdx then acc ++ replacement
        else if matchedIdxs.contains i then acc
        else acc ++ [n]) []

/-- Match single-block `lhs` pattern as a (contiguous or non-contiguous) DAG subgraph
    starting at `startIdx` of `blkNodes`, verifying that:
    1. Only `Pure` intervening ops are skipped (effect-order safety);
    2. Internal pattern results do not escape the matched subgraph;
    3. No intervening node before the insertion point `lastIdx` uses any boundary result `hRes`. -/
def matchPatternAt (lhs : CompositeDef) (blkNodes : List IRNode) (startIdx : Nat)
    (outerUsedVals : List ValueId) (propTransforms : List PropTransform := []) :
    Option (List ValueId × List ValueId × List Nat) :=
  match lhs.body.blocks with
  | [lhsBlk] =>
      let rawPNodes := lhsBlk.nodes.filter (fun n => !n.schema.mechanisms.placement.returnLike)
      let pNodes := wildcardTransformedProps rawPNodes propTransforms
      if pNodes.isEmpty || startIdx ≥ blkNodes.length then none
      else
        let indexedTail := (blkNodes.zipIdx).drop startIdx
        match matchNodeSubseq [] pNodes indexedTail true with
        | none => none
        | some (env, matchedIdxs) =>
            let lhsOpFlat  := lhs.boundary.operands.foldl (fun acc (_, vs) => acc ++ vs) []
            let lhsResFlat := lhs.boundary.results.foldl (fun acc (_, vs) => acc ++ vs) []
            let lookup (pv : ValueId) : Option ValueId :=
              (env.find? (fun kv => kv.1 == pv)).map Prod.snd
            match lhsOpFlat.mapM lookup, lhsResFlat.mapM lookup, matchedIdxs.getLast? with
            | some hOps, some hRes, some lastIdx =>
                let indexed := blkNodes.zipIdx
                let matchedNodes := (indexed.filter (fun (_, i) => matchedIdxs.contains i)).map Prod.fst
                let outsideNodes := (indexed.filter (fun (_, i) => !matchedIdxs.contains i)).map Prod.fst
                let beforeInsert := (indexed.filter (fun (_, i) => i < lastIdx && !matchedIdxs.contains i)).map Prod.fst
                let matchedDefs  := collectAllDefsNodes matchedNodes
                let internalDefs := matchedDefs.filter (fun v => !hRes.contains v)
                let outsideUses  := collectUsedValsNodes outsideNodes ++ outerUsedVals
                let beforeUses   := collectUsedValsNodes beforeInsert
                if internalDefs.any (fun v => outsideUses.contains v) then none
                else if hRes.any (fun v => beforeUses.contains v) then none
                else some (hOps, hRes, matchedIdxs)
            | _, _, _ => none
  | _ => none

/-- Try to splice `rhs` body nodes for a matched DAG subgraph (`matchedIdxs`) inside `blkNodes`,
    applying any declarative `propTransforms` from the matched host nodes onto the spliced RHS. -/
private def spliceMatchedRHS (rhs : CompositeDef) (pfx : String)
    (blkNodes : List IRNode) (matchedIdxs : List Nat)
    (hOps hRes : List ValueId) (propTransforms : List PropTransform := []) : Option (List IRNode) :=
  match rhs.body.blocks with
  | [rhsBlk] =>
      let rhsOpFlat  := rhs.boundary.operands.foldl (fun acc (_, vs) => acc ++ vs) []
      let rhsResFlat := rhs.boundary.results.foldl (fun acc (_, vs) => acc ++ vs) []
      if rhsOpFlat.length != hOps.length || rhsResFlat.length != hRes.length then none
      else
        let vmap := rhsOpFlat.zip hOps ++ rhsResFlat.zip hRes
        let bodyNodes := rhsBlk.nodes.filter (fun nd => !nd.schema.mechanisms.placement.returnLike)
        let spliced := remapNodesHygienic vmap pfx bodyNodes
        let matchedNodes := matchedIdxs.filterMap (fun i => blkNodes[i]?)
        match applyPropTransforms matchedNodes propTransforms spliced with
        | some finalSpliced => some (replaceMatchedIndices blkNodes matchedIdxs finalSpliced)
        | none => none
  | _ => none

/-- Scan all positions in a block for the first matching rule (contiguous or non-contiguous DAG). -/
private def findRuleMatchInBlock (rules : List GraphRewrite) (stepTag : String)
    (blkNodes : List IRNode) (outerUsedVals : List ValueId) :
    Option (String × List IRNode) :=
  let rec tryRules : List GraphRewrite → Option (String × List IRNode)
    | [] => none
    | rw :: rest =>
        let rec tryPos (idx : Nat) : Nat → Option (String × List IRNode)
          | 0 => none
          | fuel + 1 =>
              match matchPatternAt rw.lhs blkNodes idx outerUsedVals rw.propTransforms with
              | some (hOps, hRes, matchedIdxs) =>
                  match spliceMatchedRHS rw.rhs (stepTag ++ "_" ++ rw.name) blkNodes matchedIdxs hOps hRes rw.propTransforms with
                  | some newNodes => some (rw.name, newNodes)
                  | none => tryPos (idx + 1) fuel
              | none => tryPos (idx + 1) fuel
        match tryPos 0 blkNodes.length with
        | some hit => some hit
        | none => tryRules rest
  tryRules rules

/-- Eliminate the first dead `Pure` non-terminator op in a block whose results are never used. -/
private def tryDeadPureElimInBlock (blkNodes : List IRNode) (outerUsedVals : List ValueId) :
    Option (List IRNode) :=
  let rec go (prefixNodes : List IRNode) : List IRNode → Option (List IRNode)
    | [] => none
    | n :: rest =>
        let resVs := nodeAllResults n
        let otherUses := collectUsedValsNodes prefixNodes ++ collectUsedValsNodes rest ++ outerUsedVals
        let isDeadPure :=
          isNodeEffectivelyPure n &&
          !n.schema.mechanisms.placement.isTerminator &&
          resVs.all (fun v => !otherUses.contains v)
        if isDeadPure then some (prefixNodes ++ rest)
        else go (prefixNodes ++ [n]) rest
  go [] blkNodes

mutual
/-- Recursively search a region (including nested regions like `scf.if`/`scf.for`)
    for the first certified rewrite or dead-pure-op elimination. -/
private def rewriteOnceInRegion (rules : List GraphRewrite) (enableDCE : Bool)
    (stepTag : String) (outerUsed : List ValueId) (r : IRRegion) :
    Option (String × IRRegion) :=
  match rewriteOnceInBlocks rules enableDCE stepTag outerUsed r.blocks [] with
  | some (rname, newBlocks) => some (rname, { r with blocks := newBlocks })
  | none => none
termination_by sizeOf r

private def rewriteOnceInBlocks (rules : List GraphRewrite) (enableDCE : Bool)
    (stepTag : String) (outerUsed : List ValueId) :
    List IRBlock → List IRBlock → Option (String × List IRBlock)
  | [], _ => none
  | b :: bs, prev =>
      have := b.sizeOf_nodes_lt
      let otherBlkUses := collectUsedValsBlocks prev ++ collectUsedValsBlocks bs ++ outerUsed
      match findRuleMatchInBlock rules stepTag b.nodes otherBlkUses with
      | some (rname, newNodes) =>
          some (rname, prev ++ ({ b with nodes := newNodes } :: bs))
      | none =>
          match rewriteOnceInNodes rules enableDCE stepTag otherBlkUses b.nodes [] with
          | some (rname, newNodes) =>
              some (rname, prev ++ ({ b with nodes := newNodes } :: bs))
          | none =>
              if enableDCE then
                match tryDeadPureElimInBlock b.nodes otherBlkUses with
                | some newNodes => some ("dce", prev ++ ({ b with nodes := newNodes } :: bs))
                | none => rewriteOnceInBlocks rules enableDCE stepTag outerUsed bs (prev ++ [b])
              else
                rewriteOnceInBlocks rules enableDCE stepTag outerUsed bs (prev ++ [b])
termination_by bs => sizeOf bs

private def rewriteOnceInNodes (rules : List GraphRewrite) (enableDCE : Bool)
    (stepTag : String) (outerUsed : List ValueId) :
    List IRNode → List IRNode → Option (String × List IRNode)
  | [], _ => none
  | n :: ns, prev =>
      have := n.sizeOf_regions_lt
      let sibUses := collectUsedValsNodes prev ++ collectUsedValsNodes ns ++ outerUsed
      match rewriteOnceInRegions rules enableDCE stepTag sibUses n.regions [] with
      | some (rname, newRegs) =>
          some (rname, prev ++ ({ n with regions := newRegs } :: ns))
      | none => rewriteOnceInNodes rules enableDCE stepTag outerUsed ns (prev ++ [n])
termination_by ns => sizeOf ns

private def rewriteOnceInRegions (rules : List GraphRewrite) (enableDCE : Bool)
    (stepTag : String) (outerUsed : List ValueId) :
    List IRRegion → List IRRegion → Option (String × List IRRegion)
  | [], _ => none
  | r :: rs, prev =>
      match rewriteOnceInRegion rules enableDCE stepTag outerUsed r with
      | some (rname, newR) => some (rname, prev ++ (newR :: rs))
      | none => rewriteOnceInRegions rules enableDCE stepTag outerUsed rs (prev ++ [r])
termination_by rs => sizeOf rs
end

/-- Structured report returned by the Lean 4 Greedy Pattern Rewrite Driver. -/
structure GreedyRewriteReport where
  converged     : Bool
  stepsApplied  : Nat
  appliedRules  : List String
  rejectedRules : List String
  host          : CompositeDef
  wfReport      : WFReport
  deriving Repr

private def greedyRewriteLoop (certified : List GraphRewrite) (enableDCE : Bool)
    (boundaryRes : List ValueId) (rejected : List String) :
    Nat → Nat → CompositeDef → WFReport → List String → GreedyRewriteReport
  | 0, step, cur, curWF, applied =>
      { converged := false, stepsApplied := step, appliedRules := applied,
        rejectedRules := rejected, host := cur, wfReport := curWF }
  | fuel' + 1, step, cur, curWF, applied =>
      match rewriteOnceInRegion certified enableDCE s!"g{step}" boundaryRes cur.body with
      | none =>
          { converged := true, stepsApplied := step, appliedRules := applied,
            rejectedRules := rejected, host := cur, wfReport := curWF }
      | some (rname, newBody) =>
          let cand : CompositeDef := { cur with body := newBody }
          let candWF := diagnoseCompositeWF cand
          if candWF.wellFormed then
            greedyRewriteLoop certified enableDCE boundaryRes rejected fuel' (step + 1) cand candWF (applied ++ [rname])
          else
            { converged := true, stepsApplied := step, appliedRules := applied,
              rejectedRules := rejected, host := cur, wfReport := curWF }

/-- **Pure Lean 4 Certified Greedy Fixed-Point Rewrite Driver (`runGreedyRewrites`)**:
    1. Pre-certifies every rule via `checkGraphRewrite` (rejecting any unsound rule);
    2. Iteratively matches & rewrites subgraphs across arbitrary nested regions (plus optional
       certified `Pure` DCE) up to `maxSteps` until fixed-point convergence;
    3. Re-verifies global deep structural WF (`diagnoseCompositeWF`) on every committed step. -/
def runGreedyRewrites (host : CompositeDef) (rules : List GraphRewrite)
    (enableDCE : Bool := true) (maxSteps : Nat := 16) : GreedyRewriteReport :=
  let certified := rules.filter (fun rw => (checkGraphRewrite rw).valid)
  let rejected  := (rules.filter (fun rw => !(checkGraphRewrite rw).valid)).map (·.name)
  let initWF := diagnoseCompositeWF host
  if !initWF.wellFormed then
    { converged := false, stepsApplied := 0, appliedRules := [], rejectedRules := rejected,
      host := host, wfReport := initWF }
  else
    let boundaryRes := host.boundary.results.foldl (fun acc (_, vs) => acc ++ vs) []
    greedyRewriteLoop certified enableDCE boundaryRes rejected maxSteps 0 host initWF []

private theorem greedyRewriteLoop_sound
    (certified : List GraphRewrite) (enableDCE : Bool) (boundaryRes : List ValueId)
    (rejected : List String) (fuel step : Nat) (cur : CompositeDef) (curWF : WFReport)
    (applied : List String) (hwf : checkCompositeWF cur = true) :
    checkCompositeWF (greedyRewriteLoop certified enableDCE boundaryRes rejected fuel step cur curWF applied).host = true ∧
    (greedyRewriteLoop certified enableDCE boundaryRes rejected fuel step cur curWF applied).rejectedRules = rejected := by
  induction fuel generalizing step cur curWF applied with
  | zero => exact ⟨hwf, rfl⟩
  | succ f' ih =>
      unfold greedyRewriteLoop
      cases hm : rewriteOnceInRegion certified enableDCE s!"g{step}" boundaryRes cur.body with
      | none => exact ⟨hwf, rfl⟩
      | some hit =>
          rcases hit with ⟨rname, newBody⟩
          dsimp only
          split
          · rename_i hcandWF
            exact ih (step + 1) { cur with body := newBody }
              (diagnoseCompositeWF { cur with body := newBody }) (applied ++ [rname])
              (diagnoseCompositeWF_sound _ hcandWF).1
          · exact ⟨hwf, rfl⟩

/-- **Theorem 10 (`runGreedyRewrites` Global Soundness)**:
    For ANY well-formed host composite, arbitrary list of candidate rewrite rules
    (even containing unsound rules!), and any step budget `maxSteps`, the output
    of `runGreedyRewrites` ALWAYS preserves global deep recursive well-formedness
    (`checkCompositeWF rep.host = true`), and every rejected rule fails `checkGraphRewrite`. -/
theorem runGreedyRewrites_sound (host : CompositeDef) (rules : List GraphRewrite)
    (enableDCE : Bool) (maxSteps : Nat)
    (hwf : checkCompositeWF host = true) :
    checkCompositeWF (runGreedyRewrites host rules enableDCE maxSteps).host = true ∧
    ∀ rname ∈ (runGreedyRewrites host rules enableDCE maxSteps).rejectedRules,
      ∃ rw ∈ rules, rw.name = rname ∧ (checkGraphRewrite rw).valid = false := by
  unfold runGreedyRewrites
  dsimp only
  split
  · constructor
    · exact hwf
    · intro rname hr
      simp only [List.mem_map, List.mem_filter, Bool.not_eq_true'] at hr
      rcases hr with ⟨rw, ⟨hmem, hbad⟩, rfl⟩
      exact ⟨rw, hmem, rfl, hbad⟩
  · have hloop := greedyRewriteLoop_sound
      (rules.filter (fun rw => (checkGraphRewrite rw).valid)) enableDCE
      (host.boundary.results.foldl (fun acc (_, vs) => acc ++ vs) [])
      ((rules.filter (fun rw => !(checkGraphRewrite rw).valid)).map (·.name))
      maxSteps 0 host (diagnoseCompositeWF host) [] hwf
    refine ⟨hloop.1, ?_⟩
    intro rname hr
    rw [hloop.2] at hr
    simp only [List.mem_map, List.mem_filter, Bool.not_eq_true'] at hr
    rcases hr with ⟨rw, ⟨hmem, hbad⟩, rfl⟩
    exact ⟨rw, hmem, rfl, hbad⟩

-- ============================================================================
-- 7. Executable Dialect & Type Conversion Driver (`runDialectConversion`)
--    with Pure Lean 4 Value-Domain Inference, `DynamicallyLegal`, & Full/Partial Modes
-- ============================================================================

mutual
/-- Collect every SSA `ValueId` occurring anywhere in a region (block args, operands,
    results, successor args, and nested regions). -/
def collectAllValsInRegion (r : IRRegion) : List ValueId :=
  collectAllValsInBlocks r.blocks
termination_by sizeOf r

def collectAllValsInBlocks : List IRBlock → List ValueId
  | [] => []
  | ⟨_, args, nodes⟩ :: bs => args ++ collectAllValsInNodes nodes ++ collectAllValsInBlocks bs
termination_by bs => sizeOf bs

def collectAllValsInNodes : List IRNode → List ValueId
  | [] => []
  | n :: ns =>
      have := n.sizeOf_regions_lt
      nodeAllOperands n ++ nodeAllResults n ++
      (n.successors.foldl (fun acc (_, vs) => acc ++ vs) []) ++
      collectAllValsInRegions n.regions ++ collectAllValsInNodes ns
termination_by ns => sizeOf ns

def collectAllValsInRegions : List IRRegion → List ValueId
  | [] => []
  | r :: rs => collectAllValsInRegion r ++ collectAllValsInRegions rs
termination_by rs => sizeOf rs
end

/-- Collect every SSA `ValueId` occurring in a host `CompositeDef` (boundary + body). -/
def collectAllValsInHost (c : CompositeDef) : List ValueId :=
  let bOps := c.boundary.operands.foldl (fun acc (_, vs) => acc ++ vs) []
  let bRes := c.boundary.results.foldl (fun acc (_, vs) => acc ++ vs) []
  bOps ++ bRes ++ collectAllValsInRegion c.body

/-- External variables preserving EVERY SSA value's `valTVar` in `c`, so `canonicalize`
    computes principal inferred type domains for every internal & boundary SSA value
    across arbitrary nested `RegionBranch` (`scf.if`/`scf.for`) and CFG edges. -/
def hostAllValExtVars (c : CompositeDef) : ExtVars :=
  let base := c.extVars
  { base with tVars := (collectAllValsInHost c).map valTVar ++ base.tVars }

/-- Run `canonicalize` once on `c` preserving all SSA value variables. -/
def inferHostValueDomainCore (c : CompositeDef) (rounds : Nat := 8) : List Constraint :=
  (canonicalize (hostAllValExtVars c) (compositeInlinedFormula c) rounds).formula.core

/-- Pure Lean 4 principal SSA value-domain inference over an entire nested-region host IR. -/
def inferHostValueDomains (c : CompositeDef) (rounds : Nat := 8) : ValueId → TermConstraint :=
  let core := inferHostValueDomainCore c rounds
  fun v => lookupPortDomain core (valTVar v)

/-- **Theorem 13 (`inferHostValueDomains` Soundness)**:
    For EVERY model `ρ` of `(compositeInlinedFormula c).core` and EVERY SSA value `v`
    occurring in `c`, there exists an environment `ρ'` agreeing with `ρ` on `valTVar v`
    such that `ρ.tVal (valTVar v)` satisfies `inferHostValueDomains c rounds v`! -/
theorem inferHostValueDomains_sound (c : CompositeDef) (rounds : Nat)
    (ρ : Env) (hsat : satCore ρ (compositeInlinedFormula c).core)
    (v : ValueId) (hv : v ∈ collectAllValsInHost c) :
    ∃ ρ', ρ'.tVal (valTVar v) = ρ.tVal (valTVar v) ∧
      satTermC ρ' (ρ.tVal (valTVar v)) (inferHostValueDomains c rounds v) := by
  let ext := hostAllValExtVars c
  let Φ := compositeInlinedFormula c
  let 𝒪 : ExtOracle := fun _ _ _ _ => some true
  have hop : evalOpaques 𝒪 ρ Φ.opaques = some true := by
    induction Φ.opaques with
    | nil => rfl
    | cons _ _ ih => simp [evalOpaques, OpaquePred.eval, 𝒪, ih]
  have hacc : Φ.ExistsAccepts ext 𝒪 ρ :=
    ⟨ρ, Env.agreeOnExt_refl ext ρ, hsat, hop⟩
  have heq := (canonicalize_extEquiv ext Φ rounds).1 𝒪 ρ
  obtain ⟨ρ', hagree, hsat', _⟩ := heq.mp hacc
  have hmem : valTVar v ∈ ext.tVars :=
    List.mem_append_left _ (List.mem_map_of_mem (f := valTVar) hv)
  have htv : ρ'.tVal (valTVar v) = ρ.tVal (valTVar v) := (hagree.1 (valTVar v) hmem).symm
  refine ⟨ρ', htv, ?_⟩
  simp only [inferHostValueDomains, inferHostValueDomainCore]
  rw [← htv]
  exact lookupPortDomain_sound ρ' (canonicalize ext Φ rounds).formula.core (valTVar v) hsat'

/-- All boundary SSA values attached to `n`: operands, results, and entry block args
    of immediately owned regions (e.g. `scf.if` results, `scf.for`/`linalg.generic` block args). -/
def nodeBoundaryVals (n : IRNode) : List ValueId :=
  let regEntryArgs := n.regions.foldl (fun acc r =>
    match r.blocks.head? with
    | some b => acc ++ b.args
    | none   => acc) []
  nodeAllOperands n ++ nodeAllResults n ++ regEntryArgs

/-- Declarative, JSON-serializable MLIR `DynamicallyLegal` predicate evaluated in pure Lean 4
    against an `IRNode` and the kernel-inferred SSA value domain map `valDom`. -/
inductive DynamicLegalityPred where
  /-- Legal iff NO boundary SSA port value of the node has inferred domain subsumed by `forbidden`
      (e.g., `forbidPortDomain (.base "builtin" "tensor")` makes `scf.if` legal on `i32`
       and dynamically illegal on `tensor<...>`). -/
  | forbidPortDomain (forbidden : TermConstraint)
  /-- Legal iff EVERY boundary SSA port value of the node has inferred domain subsumed by `allowed`. -/
  | requirePortDomain (allowed : TermConstraint)
  /-- Legal iff the node is recursively `Pure` (`NoMemoryEffect ∧ AlwaysSpeculatable`). -/
  | requirePure
  /-- Conjunction of dynamic legality predicates. -/
  | allOf (preds : List DynamicLegalityPred)
  deriving Repr

/-- Target an explicit `opName` (e.g., `"scf.if"`) or an entire `dialect` (e.g., `"scf"`)
    with a declarative `DynamicLegalityPred`. -/
structure DynamicLegalityRule where
  opName?  : Option OpName      := none
  dialect? : Option DialectName := none
  pred     : DynamicLegalityPred
  deriving Repr

/-- MLIR Dialect Conversion mode:
    - `partialConv`: unlisted ops default to `.legal` (MLIR `applyPartialConversion`).
    - `fullConv`: closed-world target — unlisted ops default to `.illegal`
      (MLIR `applyFullConversion`), so any un-authorized op or residual cast fails legality. -/
inductive ConversionMode where
  | partialConv
  | fullConv
  deriving DecidableEq, Repr

mutual
/-- Evaluate a declarative `DynamicLegalityPred` against `(valDom, n)` in pure Lean 4. -/
def evalDynamicPred (valDom : ValueId → TermConstraint) (n : IRNode) : DynamicLegalityPred → Bool
  | .forbidPortDomain forbidden =>
      (nodeBoundaryVals n).all fun v => !termCSubsumes (valDom v) forbidden
  | .requirePortDomain allowed =>
      (nodeBoundaryVals n).all fun v => termCSubsumes (valDom v) allowed
  | .requirePure =>
      isNodeEffectivelyPure n
  | .allOf preds =>
      evalDynamicPredList valDom n preds
termination_by p => sizeOf p

def evalDynamicPredList (valDom : ValueId → TermConstraint) (n : IRNode) : List DynamicLegalityPred → Bool
  | [] => true
  | p :: ps => evalDynamicPred valDom n p && evalDynamicPredList valDom n ps
termination_by ps => sizeOf ps
end

/-- **Theorem 14 (`evalDynamicPred` Soundness)**:
    1. `forbidPortDomain` legal → NO boundary SSA port of `n` has inferred domain subsumed by `forbidden`.
    2. `requirePortDomain` legal → EVERY boundary SSA port of `n` semantically satisfies `allowed`
       under every model `(ρ, t)` of its inferred domain `valDom v`.
    3. `requirePure` legal → `n` is recursively `Pure` (`NoMemoryEffect ∧ AlwaysSpeculatable`)
       across all nested regions. -/
theorem evalDynamicPred_sound (valDom : ValueId → TermConstraint) (n : IRNode) :
    (∀ forbidden, evalDynamicPred valDom n (.forbidPortDomain forbidden) = true →
      ∀ v ∈ nodeBoundaryVals n, termCSubsumes (valDom v) forbidden = false) ∧
    (∀ allowed, evalDynamicPred valDom n (.requirePortDomain allowed) = true →
      ∀ v ∈ nodeBoundaryVals n, ∀ ρ t, satTermC ρ t (valDom v) → satTermC ρ t allowed) ∧
    (evalDynamicPred valDom n .requirePure = true →
      effectiveEffectsNode n = .known [] ∧
      effectiveSpecNode n = .always) := by
  refine ⟨?_, ?_, ?_⟩
  · intro forbidden h v hv
    simp only [evalDynamicPred, List.all_eq_true, Bool.not_eq_true'] at h
    exact h v hv
  · intro allowed h v hv ρ t hsat
    simp only [evalDynamicPred, List.all_eq_true] at h
    exact termCSubsumes_sound ρ t (valDom v) allowed (h v hv) hsat
  · intro h
    simp only [evalDynamicPred] at h
    exact (isNodeEffectivelyPure_iff n).mp h

/-- Declarative type-domain conversion rule (`sourceDomain ↦ targetDomain` for `1:1`, or
    `sourceDomain ↦ targetDomains` for `1:N` type unpacking such as `complex<f32> ↦ [f32, f32]`),
    used by universal structural signature conversion (function boundary, module-level
    `Callable`/`Call` co-conversion, `RegionBranchOpInterface` region/block-arg ops like
    `scf.for`/`scf.if`, and multi-block CFG `BranchOpInterface` block args). -/
structure TypeConversionRule where
  sourceDomain  : TermConstraint
  targetDomain  : TermConstraint
  targetDomains : List TermConstraint := []
  deriving Repr

/-- Effective target domain list (`1:1` `[r.targetDomain]` when `targetDomains` is empty,
    or `1:N` `r.targetDomains` when non-empty). -/
def TypeConversionRule.effectiveTargets (r : TypeConversionRule) : List TermConstraint :=
  if r.targetDomains.isEmpty then [r.targetDomain] else r.targetDomains

theorem TypeConversionRule.effectiveTargets_ne_nil (r : TypeConversionRule) :
    r.effectiveTargets ≠ [] := by
  unfold TypeConversionRule.effectiveTargets
  cases h : r.targetDomains with
  | nil => simp
  | cons hd tl => simp

/-- Match the first `TypeConversionRule` whose `sourceDomain` subsumes a non-trivial inferred
    value domain `dom`, returning its `1:N` `effectiveTargets`. Returns `none` on `.any`. -/
def matchTypeConversionMany (rules : List TypeConversionRule) (dom : TermConstraint) :
    Option (List TermConstraint) :=
  if dom == .any then none
  else
    match rules.find? (fun r => termCSubsumes dom r.sourceDomain) with
    | some r => some r.effectiveTargets
    | none   => none

theorem matchTypeConversionMany_sound (rules : List TypeConversionRule) (dom : TermConstraint)
    (tgtDoms : List TermConstraint) (h : matchTypeConversionMany rules dom = some tgtDoms) :
    tgtDoms ≠ [] ∧
    ∃ r ∈ rules, r.effectiveTargets = tgtDoms ∧
      ∀ ρ t, satTermC ρ t dom → satTermC ρ t r.sourceDomain := by
  unfold matchTypeConversionMany at h
  split at h
  · cases h
  · cases hfind : rules.find? (fun r => termCSubsumes dom r.sourceDomain) with
    | none => rw [hfind] at h; cases h
    | some r =>
        rw [hfind] at h
        simp only [Option.some.injEq] at h
        have hmem := List.mem_of_find?_eq_some hfind
        have hsub := List.find?_some (p := fun (r : TypeConversionRule) => termCSubsumes dom r.sourceDomain) hfind
        exact ⟨h ▸ r.effectiveTargets_ne_nil, r, hmem, h,
          fun ρ t hsat => termCSubsumes_sound ρ t dom r.sourceDomain hsub hsat⟩

/-- Match the first `TypeConversionRule` whose `sourceDomain` subsumes a non-trivial inferred
    value domain `dom`. Returns `none` on unconstrained `.any` to preserve polymorphism. -/
def matchTypeConversion (rules : List TypeConversionRule) (dom : TermConstraint) :
    Option TermConstraint :=
  if dom == .any then none
  else
    match rules.find? (fun r => termCSubsumes dom r.sourceDomain) with
    | some r => some r.targetDomain
    | none   => none

/-- **Theorem 16 (`matchTypeConversion` Soundness)**:
    Whenever `matchTypeConversion rules dom = some tgtDom`, there exists a declared rule
    `r ∈ rules` with `r.targetDomain = tgtDom` such that EVERY model `(ρ, t)` satisfying
    the inferred domain `dom` semantically satisfies `r.sourceDomain`. -/
theorem matchTypeConversion_sound (rules : List TypeConversionRule) (dom tgtDom : TermConstraint)
    (h : matchTypeConversion rules dom = some tgtDom) :
    ∃ r ∈ rules, r.targetDomain = tgtDom ∧
      ∀ ρ t, satTermC ρ t dom → satTermC ρ t r.sourceDomain := by
  unfold matchTypeConversion at h
  split at h
  · cases h
  · cases hfind : rules.find? (fun r => termCSubsumes dom r.sourceDomain) with
    | none => rw [hfind] at h; cases h
    | some r =>
        rw [hfind] at h
        simp only [Option.some.injEq] at h
        have hmem := List.mem_of_find?_eq_some hfind
        have hsub := List.find?_some (p := fun (r : TypeConversionRule) => termCSubsumes dom r.sourceDomain) hfind
        exact ⟨r, hmem, h, fun ρ t hsat => termCSubsumes_sound ρ t dom r.sourceDomain hsub hsat⟩

/-- Declarative JSON-serializable `ConversionTarget` specification supporting
    static Legal/Illegal ops & dialects, `DynamicallyLegal` rules, Full/Partial mode,
    universal structural type conversions, function signature conversion, and atomic rollback. -/
structure ConversionTargetSpec where
  legalDialects    : List DialectName         := []
  illegalDialects  : List DialectName         := []
  legalOps         : List OpName              := []
  illegalOps       : List OpName              := []
  dynamicRules     : List DynamicLegalityRule := []
  mode             : ConversionMode           := .partialConv
  typeConversions  : List TypeConversionRule  := []
  convertSignature : Bool                     := false
  atomic           : Bool                     := false
  deriving Repr

/-- Compile a declarative `ConversionTargetSpec` into a `ConversionTarget` backed by
    kernel-inferred value domains `valDom`.
    Precedence:
      1. `illegalOps` / `legalOps` / op-level `dynamicRules`
      2. `illegalDialects` / `legalDialects` / dialect-level `dynamicRules`
      3. `mode`: `.partialConv => .legal`, `.fullConv => .illegal`. -/
def ConversionTargetSpec.toConversionTargetWithDoms (spec : ConversionTargetSpec)
    (valDom : ValueId → TermConstraint) : ConversionTarget :=
  { legality := fun fullName =>
      if spec.illegalOps.contains fullName then .illegal
      else if spec.legalOps.contains fullName then .legal
      else
        match spec.dynamicRules.find? (fun r => r.opName? == some fullName) with
        | some rule => .dynamicallyLegal (fun n => evalDynamicPred valDom n rule.pred)
        | none =>
            let dialect := (fullName.splitOn ".").headD ""
            if spec.illegalDialects.contains dialect then .illegal
            else if spec.legalDialects.contains dialect then .legal
            else
              match spec.dynamicRules.find? (fun r => r.opName?.isNone && r.dialect? == some dialect) with
              | some rule => .dynamicallyLegal (fun n => evalDynamicPred valDom n rule.pred)
              | none =>
                  match spec.mode with
                  | .partialConv => .legal
                  | .fullConv    => .illegal }

/-- Backwards-compatible static compilation (with unconstrained `valDom := fun _ => .any`). -/
def ConversionTargetSpec.toConversionTarget (spec : ConversionTargetSpec) : ConversionTarget :=
  spec.toConversionTargetWithDoms (fun _ => .any)

/-- **Theorem 15 (`fullConv` Closed-World Legality Soundness)**:
    Under `mode = .fullConv` (MLIR `applyFullConversion`), if a node `n` is accepted as legal,
    it MUST be explicitly authorized by `legalOps`, `legalDialects`, or a matching
    `DynamicLegalityRule` whose predicate holds on `(valDom, n)`. Unlisted ops (including
    residual `builtin.unrealized_conversion_cast`) can NEVER silently pass! -/
theorem fullConv_closed_world_sound (spec : ConversionTargetSpec)
    (valDom : ValueId → TermConstraint) (n : IRNode)
    (hfull : spec.mode = .fullConv)
    (hleg : (spec.toConversionTargetWithDoms valDom).isNodeLegal n = true) :
    let fullName := n.schema.fullName
    let dialect  := (fullName.splitOn ".").headD ""
    fullName ∈ spec.legalOps ∨
    dialect ∈ spec.legalDialects ∨
    ∃ rule ∈ spec.dynamicRules,
      (rule.opName? = some fullName ∨ (rule.opName? = none ∧ rule.dialect? = some dialect)) ∧
      evalDynamicPred valDom n rule.pred = true := by
  dsimp only
  unfold ConversionTarget.isNodeLegal ConversionTargetSpec.toConversionTargetWithDoms at hleg
  dsimp only at hleg
  by_cases hio : spec.illegalOps.contains n.schema.fullName = true
  · rw [hio] at hleg; simp at hleg
  · simp only [hio] at hleg
    by_cases hlo : spec.legalOps.contains n.schema.fullName = true
    · exact Or.inl (List.contains_iff_mem.mp hlo)
    · simp only [hlo] at hleg
      cases hop : spec.dynamicRules.find? (fun r => r.opName? == some n.schema.fullName) with
      | some rule =>
          rw [hop] at hleg
          dsimp only at hleg
          have hmem := List.mem_of_find?_eq_some hop
          have hpred := _root_.beq_iff_eq.mp (List.find?_some (p := fun (r : DynamicLegalityRule) => r.opName? == some n.schema.fullName) hop)
          exact Or.inr (Or.inr ⟨rule, hmem, Or.inl hpred, hleg⟩)
      | none =>
          rw [hop] at hleg
          dsimp only at hleg
          by_cases hid : spec.illegalDialects.contains ((n.schema.fullName.splitOn ".").headD "") = true
          · rw [hid] at hleg; simp at hleg
          · simp only [hid] at hleg
            by_cases hld : spec.legalDialects.contains ((n.schema.fullName.splitOn ".").headD "") = true
            · exact Or.inr (Or.inl (List.contains_iff_mem.mp hld))
            · simp only [hld] at hleg
              cases hdp : spec.dynamicRules.find? (fun r => r.opName?.isNone && r.dialect? == some ((n.schema.fullName.splitOn ".").headD "")) with
              | some rule =>
                  rw [hdp] at hleg
                  dsimp only at hleg
                  have hmem := List.mem_of_find?_eq_some hdp
                  have hpred := List.find?_some (p := fun (r : DynamicLegalityRule) => r.opName?.isNone && r.dialect? == some ((n.schema.fullName.splitOn ".").headD "")) hdp
                  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, _root_.beq_iff_eq] at hpred
                  exact Or.inr (Or.inr ⟨rule, hmem, Or.inr hpred, hleg⟩)
              | none =>
                  rw [hdp, hfull] at hleg
                  simp at hleg

mutual
/-- Collect all illegal op names in a region (recursively across nested regions). -/
def collectIllegalOpsRegion (tgt : ConversionTarget) (r : IRRegion) : List OpName :=
  collectIllegalOpsBlocks tgt r.blocks
termination_by sizeOf r

def collectIllegalOpsBlocks (tgt : ConversionTarget) : List IRBlock → List OpName
  | [] => []
  | ⟨_, _, nodes⟩ :: bs => collectIllegalOpsNodes tgt nodes ++ collectIllegalOpsBlocks tgt bs
termination_by bs => sizeOf bs

def collectIllegalOpsNodes (tgt : ConversionTarget) : List IRNode → List OpName
  | [] => []
  | n :: ns =>
      have := n.sizeOf_regions_lt
      let selfIllegal := if tgt.isNodeLegal n then [] else [n.schema.fullName]
      selfIllegal ++ collectIllegalOpsRegions tgt n.regions ++ collectIllegalOpsNodes tgt ns
termination_by ns => sizeOf ns

def collectIllegalOpsRegions (tgt : ConversionTarget) : List IRRegion → List OpName
  | [] => []
  | r :: rs => collectIllegalOpsRegion tgt r ++ collectIllegalOpsRegions tgt rs
termination_by rs => sizeOf rs
end

mutual
/-- Count remaining `builtin.unrealized_conversion_cast` nodes across nested regions. -/
def countUnrealizedCastsRegion (r : IRRegion) : Nat :=
  countUnrealizedCastsBlocks r.blocks
termination_by sizeOf r

def countUnrealizedCastsBlocks : List IRBlock → Nat
  | [] => 0
  | ⟨_, _, nodes⟩ :: bs => countUnrealizedCastsNodes nodes + countUnrealizedCastsBlocks bs
termination_by bs => sizeOf bs

def countUnrealizedCastsNodes : List IRNode → Nat
  | [] => 0
  | n :: ns =>
      have := n.sizeOf_regions_lt
      (if isUnrealizedCastNode n then 1 else 0) +
      countUnrealizedCastsRegions n.regions + countUnrealizedCastsNodes ns
termination_by ns => sizeOf ns

def countUnrealizedCastsRegions : List IRRegion → Nat
  | [] => 0
  | r :: rs => countUnrealizedCastsRegion r + countUnrealizedCastsRegions rs
termination_by rs => sizeOf rs
end

mutual
/-- Substitute SSA value uses across a region (`v → repl` for `(v, repl) ∈ subst`). -/
def substValsRegion (subst : List (ValueId × ValueId)) (r : IRRegion) : IRRegion :=
  { r with blocks := substValsBlocks subst r.blocks }
termination_by sizeOf r

def substValsBlocks (subst : List (ValueId × ValueId)) : List IRBlock → List IRBlock
  | [] => []
  | ⟨bid, args, nodes⟩ :: bs =>
      { id := bid, args := args, nodes := substValsNodes subst nodes } :: substValsBlocks subst bs
termination_by bs => sizeOf bs

def substValsNodes (subst : List (ValueId × ValueId)) : List IRNode → List IRNode
  | [] => []
  | n :: ns =>
      have := n.sizeOf_regions_lt
      let rep (v : ValueId) : ValueId :=
        match subst.find? (fun kv => kv.1 == v) with
        | some (_, v') => v'
        | none => v
      let n' : IRNode :=
        { n with
          operandVals := n.operandVals.map (·.map rep)
          successors  := n.successors.map (fun (b, vs) => (b, vs.map rep))
          regions     := substValsRegions subst n.regions }
      n' :: substValsNodes subst ns
termination_by ns => sizeOf ns

def substValsRegions (subst : List (ValueId × ValueId)) : List IRRegion → List IRRegion
  | [] => []
  | r :: rs => substValsRegion subst r :: substValsRegions subst rs
termination_by rs => sizeOf rs
end

mutual
/-- Cancel one nested consumer `builtin.unrealized_conversion_cast` inside `r` that consumes
    `midVals` and produces `c2Res` of length `srcVals.length`, substituting `c2Res ↦ srcVals`
    in the remainder of that nested block and returning `(newRegion, subst)`. -/
private def cancelNestedCastInRegion (srcVals midVals : List ValueId) (r : IRRegion) :
    Option (IRRegion × List (ValueId × ValueId)) :=
  match cancelNestedCastInBlocks srcVals midVals r.blocks [] with
  | some (newBlks, subst) => some ({ r with blocks := newBlks }, subst)
  | none => none
termination_by sizeOf r

private def cancelNestedCastInBlocks (srcVals midVals : List ValueId) :
    List IRBlock → List IRBlock → Option (List IRBlock × List (ValueId × ValueId))
  | [], _ => none
  | b :: bs, prev =>
      have := b.sizeOf_nodes_lt
      match cancelNestedCastInBlockNodes srcVals midVals b.nodes [] with
      | some (newNodes, subst) => some (prev ++ ({ b with nodes := newNodes } :: bs), subst)
      | none => cancelNestedCastInBlocks srcVals midVals bs (prev ++ [b])
termination_by bs => sizeOf bs

private def cancelNestedCastInBlockNodes (srcVals midVals : List ValueId) :
    List IRNode → List IRNode → Option (List IRNode × List (ValueId × ValueId))
  | [], _ => none
  | n :: ns, prev =>
      have := n.sizeOf_regions_lt
      let nOps := nodeAllOperands n
      let nRes := nodeAllResults n
      if isUnrealizedCastNode n && nOps == midVals && srcVals.length == nRes.length then
        let subst := nRes.zip srcVals
        some (prev ++ substValsNodes subst ns, subst)
      else
        match cancelNestedCastInRegions srcVals midVals n.regions [] with
        | some (newRegs, subst) => some (prev ++ ({ n with regions := newRegs } :: ns), subst)
        | none => cancelNestedCastInBlockNodes srcVals midVals ns (prev ++ [n])
termination_by ns => sizeOf ns

private def cancelNestedCastInRegions (srcVals midVals : List ValueId) :
    List IRRegion → List IRRegion → Option (List IRRegion × List (ValueId × ValueId))
  | [], _ => none
  | r :: rs, prev =>
      match cancelNestedCastInRegion srcVals midVals r with
      | some (newR, subst) => some (prev ++ (newR :: rs), subst)
      | none => cancelNestedCastInRegions srcVals midVals rs (prev ++ [r])
termination_by rs => sizeOf rs
end

/-- Cancel one inverse pair (or fan-out / cross-region consumer) of
    `builtin.unrealized_conversion_cast` nodes in a block, returning `(newNodes, subst)`:
    - Same-block sole consumer: drops BOTH `c1` and `c2`, substitutes `c2Res ↦ srcVals` in `after2`.
    - Same-block fan-out / partial consumer: drops `c2` (keeping `c1`), substitutes `c2Res ↦ srcVals`.
    - Nested-region consumer inside `after1`: drops inner `c2`, substitutes `c2Res ↦ srcVals`,
      and also drops `c1` if `midVals` now has zero remaining uses. -/
private def cancelOneCastPairInBlock (blkNodes : List IRNode) (outerUsed : List ValueId) :
    Option (List IRNode × List (ValueId × ValueId)) :=
  let rec findC1 (before1 : List IRNode) : List IRNode → Option (List IRNode × List (ValueId × ValueId))
    | [] => none
    | c1 :: after1 =>
        if !isUnrealizedCastNode c1 then
          findC1 (before1 ++ [c1]) after1
        else
          let srcVals := nodeAllOperands c1
          let midVals := nodeAllResults c1
          if midVals.isEmpty then
            findC1 (before1 ++ [c1]) after1
          else
            let rec findC2 (between : List IRNode) : List IRNode → Option (List IRNode × List (ValueId × ValueId))
              | [] => none
              | c2 :: after2 =>
                  let c2Ops := nodeAllOperands c2
                  let c2Res := nodeAllResults c2
                  if isUnrealizedCastNode c2 && c2Ops == midVals && srcVals.length == c2Res.length then
                    let otherUses :=
                      collectUsedValsNodes before1 ++ collectUsedValsNodes between ++
                      collectUsedValsNodes after2 ++ outerUsed
                    let subst := c2Res.zip srcVals
                    let newAfter2 := substValsNodes subst after2
                    if midVals.all (fun v => !otherUses.contains v) then
                      some (before1 ++ between ++ newAfter2, subst)
                    else
                      some (before1 ++ [c1] ++ between ++ newAfter2, subst)
                  else
                    findC2 (between ++ [c2]) after2
            match findC2 [] after1 with
            | some updated => some updated
            | none =>
                match cancelNestedCastInBlockNodes srcVals midVals after1 [] with
                | some (newAfter1, subst) =>
                    let remUses := collectUsedValsNodes before1 ++ collectUsedValsNodes newAfter1 ++ outerUsed
                    if midVals.all (fun v => !remUses.contains v) then
                      some (before1 ++ newAfter1, subst)
                    else
                      some (before1 ++ [c1] ++ newAfter1, subst)
                | none => findC1 (before1 ++ [c1]) after1
  findC1 [] blkNodes

mutual
/-- Recursively cancel one inverse `builtin.unrealized_conversion_cast` pair in a region,
    returning `(newRegion, subst)` so boundary results stay synchronized. -/
private def cancelOneCastPairInRegion (outerUsed : List ValueId) (r : IRRegion) :
    Option (IRRegion × List (ValueId × ValueId)) :=
  match cancelOneCastPairInBlocks outerUsed r.blocks [] with
  | some (newBlocks, subst) => some ({ r with blocks := newBlocks }, subst)
  | none => none
termination_by sizeOf r

private def cancelOneCastPairInBlocks (outerUsed : List ValueId) :
    List IRBlock → List IRBlock → Option (List IRBlock × List (ValueId × ValueId))
  | [], _ => none
  | b :: bs, prev =>
      have := b.sizeOf_nodes_lt
      let otherUses := collectUsedValsBlocks prev ++ collectUsedValsBlocks bs ++ outerUsed
      match cancelOneCastPairInBlock b.nodes otherUses with
      | some (newNodes, subst) => some (prev ++ ({ b with nodes := newNodes } :: bs), subst)
      | none =>
          match cancelOneCastPairInNodes otherUses b.nodes [] with
          | some (newNodes, subst) => some (prev ++ ({ b with nodes := newNodes } :: bs), subst)
          | none => cancelOneCastPairInBlocks outerUsed bs (prev ++ [b])
termination_by bs => sizeOf bs

private def cancelOneCastPairInNodes (outerUsed : List ValueId) :
    List IRNode → List IRNode → Option (List IRNode × List (ValueId × ValueId))
  | [], _ => none
  | n :: ns, prev =>
      have := n.sizeOf_regions_lt
      let sibUses := collectUsedValsNodes prev ++ collectUsedValsNodes ns ++ outerUsed
      match cancelOneCastPairInRegions sibUses n.regions [] with
      | some (newRegs, subst) => some (prev ++ ({ n with regions := newRegs } :: ns), subst)
      | none => cancelOneCastPairInNodes outerUsed ns (prev ++ [n])
termination_by ns => sizeOf ns

private def cancelOneCastPairInRegions (outerUsed : List ValueId) :
    List IRRegion → List IRRegion → Option (List IRRegion × List (ValueId × ValueId))
  | [], _ => none
  | r :: rs, prev =>
      match cancelOneCastPairInRegion outerUsed r with
      | some (newR, subst) => some (prev ++ (newR :: rs), subst)
      | none => cancelOneCastPairInRegions outerUsed rs (prev ++ [r])
termination_by rs => sizeOf rs
end

mutual
/-- Strip dangling internal `TermVar`/`IntVar` references from a `TermConstraint` before
    attaching it to a materialized `builtin.unrealized_conversion_cast` bridge, preserving
    all ground/head/constructor type structure (`tensor`, `memref`, `int`, `float`, `index`, ...). -/
private def sanitizeCastDomain : TermConstraint → TermConstraint
  | .any => .any
  | .eqConst t => .eqConst t
  | .base d n => .base d n
  | .param d n ps => .param d n (sanitizeCastDomainList ps)
  | .listOf e _ => .listOf (sanitizeCastDomain e) none
  | .intVal (.const k) => .intVal (.const k)
  | .intVal _ => .any
  | .var _ inner => sanitizeCastDomain inner
  | .allOf cs => .allOf (sanitizeCastDomainList cs)
  | .anyOf cs => .anyOf (sanitizeCastDomainList cs)
termination_by tc => sizeOf tc

private def sanitizeCastDomainList : List TermConstraint → List TermConstraint
  | [] => []
  | c :: cs => sanitizeCastDomain c :: sanitizeCastDomainList cs
termination_by cs => sizeOf cs
end

/-- Build a `builtin.unrealized_conversion_cast` node converting `inVals` to `outVals`,
    optionally specializing its input/output port domains so `inferHostValueDomains`
    preserves exact source/target types regardless of op conversion order. -/
private def mkCastNode (castSchema : OpSchema) (nid : NodeId)
    (inVals outVals : List ValueId)
    (inDoms outDoms : List TermConstraint := []) : IRNode :=
  let inRVar := (castSchema.operands.head?.map (·.rangeVar)).getD "inputs"
  let outRVar := (castSchema.results.head?.map (·.rangeVar)).getD "outputs"
  let mkDomCs (rVar pfx : String) (doms : List TermConstraint) : List Constraint :=
    (doms.zipIdx).foldl (fun acc (d, i) =>
      let sd := sanitizeCastDomain d
      if sd == .any then acc
      else
        let tv := s!"{pfx}_{i}"
        acc ++ [.rangeAt rVar (.const (Int.ofNat i)) tv, .termSat tv sd]) []
  let extraCore := mkDomCs inRVar "cast_in" inDoms ++ mkDomCs outRVar "cast_out" outDoms
  let specializedSchema : OpSchema :=
    if extraCore.isEmpty then castSchema
    else
      { castSchema with
        formula := { castSchema.formula with core := castSchema.formula.core ++ extraCore } }
  { id          := nid
    schema      := specializedSchema
    operandVals := [inVals]
    resultVals  := [outVals] }

/-- Partition a flat list of values according to a list of consecutive arities. -/
private def splitByArities : List Nat → List α → List (List α)
  | [], _ => []
  | k :: ks, vs => vs.take k :: splitByArities ks (vs.drop k)

/-- Extract flat per-port domains from a derived `OpSchema`'s slots. -/
private def flatSlotDomains (core : List Constraint) (slots : List PortSlot) : List TermConstraint :=
  slots.map fun s =>
    match s.elemVar? with
    | some ev => lookupPortDomain core ev
    | none    => .any

/-- A pre-certified `GraphMorphism` paired with its derived LHS/RHS port domains. -/
private structure CertifiedMorphism where
  gm       : GraphMorphism
  lhsOpDom : List TermConstraint
  lhsResDom : List TermConstraint
  rhsOpDom : List TermConstraint
  rhsResDom : List TermConstraint

private def pickDom (primary fallback : TermConstraint) : TermConstraint :=
  if primary != .any then primary else fallback

/-- Splice a certified `GraphMorphism` (`1:1` same-type, `1:1` cross-type, `1:N`, or `0:1`)
    at a matched DAG subgraph, materializing domain-specialized `builtin.unrealized_conversion_cast`
    bridges only on boundary ports whose type or arity changes under `gm.boundary`. -/
private def spliceMatchedMorphism (cm : CertifiedMorphism) (valDom : ValueId → TermConstraint)
    (castSchema : OpSchema) (pfx : String) (blkNodes : List IRNode) (matchedIdxs : List Nat)
    (hOps hRes : List ValueId) : Option (List IRNode) :=
  let gm := cm.gm
  match gm.rhs.body.blocks with
  | [rhsBlk] =>
      let rhsOpFlat  := gm.rhs.boundary.operands.foldl (fun acc (_, vs) => acc ++ vs) []
      let rhsResFlat := gm.rhs.boundary.results.foldl (fun acc (_, vs) => acc ++ vs) []
      if gm.boundary.isIdentity hOps.length hRes.length &&
         rhsOpFlat.length == hOps.length && rhsResFlat.length == hRes.length then
        -- 1:1 same-type direct boundary conversion (no casts needed)
        let vmap := rhsOpFlat.zip hOps ++ rhsResFlat.zip hRes
        let bodyNodes := rhsBlk.nodes.filter (fun nd => !nd.schema.mechanisms.placement.returnLike)
        let spliced := remapNodesHygienic vmap pfx bodyNodes
        let matchedNodes := matchedIdxs.filterMap (fun i => blkNodes[i]?)
        match applyPropTransforms matchedNodes gm.propTransforms spliced with
        | some finalSpliced => some (replaceMatchedIndices blkNodes matchedIdxs finalSpliced)
        | none => none
      else
        -- General 1:1 cross-type / 1:N / 0:1 boundary conversion: materialize casts per mask/arity
        let srcCastRes := (List.range rhsOpFlat.length).map (fun i => s!"%{pfx}_sc_{i}")
        let tgtCastIn  := (List.range rhsResFlat.length).map (fun i => s!"%{pfx}_tc_{i}")
        let rhsOpGroups  := splitByArities gm.boundary.operandArities rhsOpFlat
        let castOpGroups := splitByArities gm.boundary.operandArities srcCastRes
        let rhsOpDomFlat := (List.range rhsOpFlat.length).map fun k =>
          pickDom (cm.rhsOpDom[k]?.getD .any) (gm.boundary.targetOpDomains[k]?.getD .any)
        let rhsOpDomGroups := splitByArities gm.boundary.operandArities rhsOpDomFlat
        let opBuilt := (hOps.zipIdx).foldl (fun (casts, vm) (hv, i) =>
          let rGrp := rhsOpGroups[i]?.getD []
          let cGrp := castOpGroups[i]?.getD []
          let shouldCast := (rGrp.length != 1) || (gm.boundary.operandCastMask[i]?.getD true)
          if !shouldCast then
            match rGrp with
            | [rOp] => (casts, vm ++ [(rOp, hv)])
            | _     => (casts, vm)
          else if cGrp.isEmpty then
            (casts, vm)
          else
            let inDom := pickDom (cm.lhsOpDom[i]?.getD .any) (valDom hv)
            let outDoms := rhsOpDomGroups[i]?.getD []
            (casts ++ [mkCastNode castSchema s!"{pfx}_src_cast_{i}" [hv] cGrp [inDom] outDoms],
             vm ++ rGrp.zip cGrp)) ([], [])

        let rhsResGroups  := splitByArities gm.boundary.resultArities rhsResFlat
        let castResGroups := splitByArities gm.boundary.resultArities tgtCastIn
        let rhsResDomFlat := (List.range rhsResFlat.length).map fun k =>
          pickDom (cm.rhsResDom[k]?.getD .any) (gm.boundary.targetResDomains[k]?.getD .any)
        let rhsResDomGroups := splitByArities gm.boundary.resultArities rhsResDomFlat
        let resBuilt := (hRes.zipIdx).foldl (fun (casts, vm) (hv, j) =>
          let rGrp := rhsResGroups[j]?.getD []
          let cGrp := castResGroups[j]?.getD []
          let shouldCast := (rGrp.length != 1) || (gm.boundary.resultCastMask[j]?.getD true)
          if !shouldCast then
            match rGrp with
            | [rRes] => (casts, vm ++ [(rRes, hv)])
            | _      => (casts, vm)
          else if cGrp.isEmpty then
            (casts, vm)
          else
            let outDom := pickDom (cm.lhsResDom[j]?.getD .any) (valDom hv)
            let inDoms := rhsResDomGroups[j]?.getD []
            (casts ++ [mkCastNode castSchema s!"{pfx}_tgt_cast_{j}" cGrp [hv] inDoms [outDom]],
             vm ++ rGrp.zip cGrp)) ([], [])

        let vmap := opBuilt.2 ++ resBuilt.2
        let bodyNodes := rhsBlk.nodes.filter (fun nd => !nd.schema.mechanisms.placement.returnLike)
        let spliced := remapNodesHygienic vmap pfx bodyNodes
        let matchedNodes := matchedIdxs.filterMap (fun i => blkNodes[i]?)
        match applyPropTransforms matchedNodes gm.propTransforms spliced with
        | some finalSpliced => some (replaceMatchedIndices blkNodes matchedIdxs (opBuilt.1 ++ finalSpliced ++ resBuilt.1))
        | none => none
  | _ => none

/-- Find the first illegal DAG subgraph in a block matching any certified `GraphMorphism`. -/
private def findMorphismMatchInBlock (tgt : ConversionTarget) (valDom : ValueId → TermConstraint)
    (morphisms : List CertifiedMorphism) (castSchema : OpSchema) (stepTag : String)
    (blkNodes : List IRNode) (outerUsed : List ValueId) :
    Option (String × List IRNode) :=
  let rec tryMorphs : List CertifiedMorphism → Option (String × List IRNode)
    | [] => none
    | cm :: rest =>
        let gm := cm.gm
        let rec tryPos (idx : Nat) : Nat → Option (String × List IRNode)
          | 0 => none
          | fuel + 1 =>
              match matchPatternAt gm.lhs blkNodes idx outerUsed gm.propTransforms with
              | some (hOps, hRes, matchedIdxs) =>
                  let matchedNodes := (blkNodes.zipIdx.filter (fun (_, i) => matchedIdxs.contains i)).map Prod.fst
                  if matchedNodes.any (fun n => !tgt.isNodeLegal n) then
                    match spliceMatchedMorphism cm valDom castSchema (stepTag ++ "_" ++ gm.name) blkNodes matchedIdxs hOps hRes with
                    | some newNodes => some (gm.name, newNodes)
                    | none => tryPos (idx + 1) fuel
                  else
                    tryPos (idx + 1) fuel
              | none => tryPos (idx + 1) fuel
        match tryPos 0 blkNodes.length with
        | some hit => some hit
        | none => tryMorphs rest
  tryMorphs morphisms

mutual
/-- Recursively apply one certified `GraphMorphism` to an illegal subgraph in a region. -/
private def convertOnceInRegion (tgt : ConversionTarget) (valDom : ValueId → TermConstraint)
    (morphisms : List CertifiedMorphism) (castSchema : OpSchema) (stepTag : String)
    (outerUsed : List ValueId) (r : IRRegion) : Option (String × IRRegion) :=
  match convertOnceInBlocks tgt valDom morphisms castSchema stepTag outerUsed r.blocks [] with
  | some (mname, newBlocks) => some (mname, { r with blocks := newBlocks })
  | none => none
termination_by sizeOf r

private def convertOnceInBlocks (tgt : ConversionTarget) (valDom : ValueId → TermConstraint)
    (morphisms : List CertifiedMorphism) (castSchema : OpSchema) (stepTag : String)
    (outerUsed : List ValueId) :
    List IRBlock → List IRBlock → Option (String × List IRBlock)
  | [], _ => none
  | b :: bs, prev =>
      have := b.sizeOf_nodes_lt
      let otherUses := collectUsedValsBlocks prev ++ collectUsedValsBlocks bs ++ outerUsed
      match findMorphismMatchInBlock tgt valDom morphisms castSchema stepTag b.nodes otherUses with
      | some (mname, newNodes) => some (mname, prev ++ ({ b with nodes := newNodes } :: bs))
      | none =>
          match convertOnceInNodes tgt valDom morphisms castSchema stepTag otherUses b.nodes [] with
          | some (mname, newNodes) => some (mname, prev ++ ({ b with nodes := newNodes } :: bs))
          | none => convertOnceInBlocks tgt valDom morphisms castSchema stepTag outerUsed bs (prev ++ [b])
termination_by bs => sizeOf bs

private def convertOnceInNodes (tgt : ConversionTarget) (valDom : ValueId → TermConstraint)
    (morphisms : List CertifiedMorphism) (castSchema : OpSchema) (stepTag : String)
    (outerUsed : List ValueId) :
    List IRNode → List IRNode → Option (String × List IRNode)
  | [], _ => none
  | n :: ns, prev =>
      have := n.sizeOf_regions_lt
      let sibUses := collectUsedValsNodes prev ++ collectUsedValsNodes ns ++ outerUsed
      match convertOnceInRegions tgt valDom morphisms castSchema stepTag sibUses n.regions [] with
      | some (mname, newRegs) => some (mname, prev ++ ({ n with regions := newRegs } :: ns))
      | none => convertOnceInNodes tgt valDom morphisms castSchema stepTag outerUsed ns (prev ++ [n])
termination_by ns => sizeOf ns

private def convertOnceInRegions (tgt : ConversionTarget) (valDom : ValueId → TermConstraint)
    (morphisms : List CertifiedMorphism) (castSchema : OpSchema) (stepTag : String)
    (outerUsed : List ValueId) :
    List IRRegion → List IRRegion → Option (String × List IRRegion)
  | [], _ => none
  | r :: rs, prev =>
      match convertOnceInRegion tgt valDom morphisms castSchema stepTag outerUsed r with
      | some (mname, newR) => some (mname, prev ++ (newR :: rs))
      | none => convertOnceInRegions tgt valDom morphisms castSchema stepTag outerUsed rs (prev ++ [r])
termination_by rs => sizeOf rs
end

/-- Substitute SSA value IDs in `CompositeBoundary.results` after inverse cast cancellation. -/
private def substBoundaryResults (subst : List (ValueId × ValueId)) (b : CompositeBoundary) :
    CompositeBoundary :=
  let rep (v : ValueId) : ValueId :=
    match subst.find? (fun kv => kv.1 == v) with
    | some (_, v') => v'
    | none => v
  { b with results := b.results.map (fun (s, vs) => (s, vs.map rep)) }

/-- Helper: expand a single boundary slot `(s, [v])` into `N` single slots when `v` is
    unpacked `1:N` into `vsNew`, or keep `(s, [v])` unchanged if `N == 1`. -/
private def expandBoundarySlot (s : PortSlot) (vsNew : List ValueId) : List (PortSlot × List ValueId) :=
  match vsNew with
  | [v1] => [(s, [v1])]
  | _ =>
      (vsNew.zipIdx).map fun (vn, k) =>
        ({ s with
           name := s!"{s.name}_{k}"
           rangeVar := s!"{s.rangeVar}_{k}"
           elemVar? := s.elemVar?.map (fun ev => s!"{ev}_{k}") }, [vn])

/-- Rewrite a grouped value list (`operandVals` or `resultVals`) supporting both `1:1` and `1:N`
    type expansion via `matchTypeConversionMany` (e.g. `func.return` variadic operands). -/
def convertValGroupsManyByRules (typeRules : List TypeConversionRule)
    (valDom : ValueId → TermConstraint) (castSchema : OpSchema)
    (pfx tag : String) (isInput : Bool) (groups : List (List ValueId)) :
    List (List ValueId) × List IRNode × List (ValueId × ValueId) × List (ValueId × List ValueId) :=
  let rec go (idx : Nat) :
      List (List ValueId) →
      List (List ValueId) × List IRNode × List (ValueId × ValueId) × List (ValueId × List ValueId)
    | [] => ([], [], [], [])
    | grp :: grps =>
        let (newGrp, grpCasts, grpConv, grpRepl, nextIdx) :=
          grp.foldl (fun (accVs, accCs, accCv, accR, k) v =>
            let vd := valDom v
            match matchTypeConversionMany typeRules vd with
            | some tgtDoms =>
                let vsNew :=
                  if tgtDoms.length == 1 then [s!"%{pfx}_{tag}_{k}"]
                  else (List.range tgtDoms.length).map (fun j => s!"%{pfx}_{tag}_{k}_{j}")
                let castNode :=
                  if isInput then
                    mkCastNode castSchema s!"{pfx}_{tag}_cast_{k}" [v] vsNew [vd] tgtDoms
                  else
                    mkCastNode castSchema s!"{pfx}_{tag}_cast_{k}" vsNew [v] tgtDoms [vd]
                let cvPairs := vsNew.map (fun vn => (vn, v))
                (accVs ++ vsNew, accCs ++ [castNode], accCv ++ cvPairs, accR ++ [(v, vsNew)], k + 1)
            | none => (accVs ++ [v], accCs, accCv, accR, k + 1)) ([], [], [], [], idx)
        let (restGrps, restCs, restCv, restR) := go nextIdx grps
        (newGrp :: restGrps, grpCasts ++ restCs, grpConv ++ restCv, grpRepl ++ restR)
  go 0 groups

/-- **Universal Function / Composite Boundary Signature Conversion** (`convertCompositeBoundary`):
    Converts entry block arguments (`b0.args` + `boundary.operands`) and `ReturnLike` terminator
    operands (`boundary.results`) matching `typeRules` — supporting both `1:1` (`tensor ↦ memref`)
    and `1:N` (`complex<f32> ↦ (f32, f32)`) type unpacking — materializing domain-specialized
    entry (`N:1`) and exit (`1:N`) casts so downstream `castCancelLoop` eliminates all casts
    once body ops convert. -/
def convertCompositeBoundary (typeRules : List TypeConversionRule)
    (valDom : ValueId → TermConstraint) (castSchema : OpSchema) (c : CompositeDef) :
    CompositeDef × List (ValueId × ValueId) :=
  if typeRules.isEmpty then (c, [])
  else
    match c.body.blocks with
    | [] => (c, [])
    | b0 :: restBlks =>
        -- 1. Convert entry block args & boundary.operands (supports 1:1 and 1:N)
        let (newArgs, inCasts, argRepl, inConv) :=
          (b0.args.zipIdx).foldl (fun (accA, accC, accR, accCv) (v, i) =>
            let vd := valDom v
            match matchTypeConversionMany typeRules vd with
            | some tgtDoms =>
                let vsNew :=
                  if tgtDoms.length == 1 then [s!"%sig_arg_{i}"]
                  else (List.range tgtDoms.length).map (fun j => s!"%sig_arg_{i}_{j}")
                let cNode := mkCastNode castSchema s!"sig_in_cast_{i}" vsNew [v] tgtDoms [vd]
                let cvPairs := vsNew.map (fun vn => (vn, v))
                (accA ++ vsNew, accC ++ [cNode], accR ++ [(v, vsNew)], accCv ++ cvPairs)
            | none => (accA ++ [v], accC, accR, accCv)) ([], [], [], [])
        let newBoundOps :=
          c.boundary.operands.foldl (fun acc (s, vs) =>
            match vs with
            | [v] =>
                match argRepl.find? (fun kv => kv.1 == v) with
                | some (_, vsNew) => acc ++ expandBoundarySlot s vsNew
                | none => acc ++ [(s, [v])]
            | _ =>
                let vs' := vs.foldl (fun a v =>
                  match argRepl.find? (fun kv => kv.1 == v) with
                  | some (_, vsNew) => a ++ vsNew
                  | none => a ++ [v]) []
                acc ++ [(s, vs')]) []
        let b0' : IRBlock := { b0 with args := newArgs, nodes := inCasts ++ b0.nodes }
        let blksAfterIn := b0' :: restBlks

        -- 2. Convert ReturnLike terminators across top-level blocks & update boundary.results
        let (blksAfterOut, outConv, firstRepl?) :=
          (blksAfterIn.zipIdx).foldl (fun (accB, accCv, firstR) (blk, bi) =>
            match blk.nodes.reverse with
            | [] => (accB ++ [blk], accCv, firstR)
            | last :: revInit =>
                if last.schema.mechanisms.placement.returnLike then
                  let tag := if bi == 0 then "sig_res" else s!"sig_res_{bi}"
                  let (newOpVals, outCasts, rCv, rRepl) :=
                    convertValGroupsManyByRules typeRules valDom castSchema tag "v" true last.operandVals
                  let newLast := { last with operandVals := newOpVals }
                  let newBlk := { blk with nodes := revInit.reverse ++ outCasts ++ [newLast] }
                  let nextFirst := match firstR with | some _ => firstR | none => some rRepl
                  (accB ++ [newBlk], accCv ++ rCv, nextFirst)
                else
                  (accB ++ [blk], accCv, firstR)) ([], [], none)

        let newBoundRes :=
          match firstRepl? with
          | none => c.boundary.results
          | some retRepl =>
              c.boundary.results.foldl (fun acc (s, vs) =>
                match vs with
                | [v] =>
                    match retRepl.find? (fun kv => kv.1 == v) with
                    | some (_, vsNew) => acc ++ expandBoundarySlot s vsNew
                    | none => acc ++ [(s, [v])]
                | _ =>
                    let vs' := vs.foldl (fun a v =>
                      match retRepl.find? (fun kv => kv.1 == v) with
                      | some (_, vsNew) => a ++ vsNew
                      | none => a ++ [v]) []
                    acc ++ [(s, vs')]) []

        let convAll := inConv ++ outConv
        if convAll.isEmpty then (c, [])
        else
          let newComp : CompositeDef :=
            { c with
              boundary := { c.boundary with operands := newBoundOps, results := newBoundRes }
              body     := { c.body with blocks := blksAfterOut } }
          (newComp, convAll)

/-- **Universal Structural Region-Op Signature Conversion** (`convertRegionOpSignature`):
    Converts ANY dynamically illegal structured region-bearing op (`RegionBranchOpInterface` /
    `LoopLikeOpInterface` such as `scf.for` with `iter_args`, `scf.if`, `scf.while`, `affine.for`)
    with ARBITRARY nested body ops — supporting both `1:1` (`tensor ↦ memref`) and `1:N`
    (`complex<f32> ↦ (f32, f32)`) type unpacking:
    - Converts matching operands (inserts pre-casts `src -> tgt₁, …, tgtₙ`);
    - Converts matching results (inserts post-casts `tgt₁, …, tgtₙ -> src`);
    - Converts matching nested region block arguments (prepends `tgt₁, …, tgtₙ -> src` casts);
    - Converts matching `RegionBranchTerminator` (`scf.yield`) operands (inserts `src -> tgt₁, …, tgtₙ` casts). -/
def convertRegionOpSignature (typeRules : List TypeConversionRule)
    (valDom : ValueId → TermConstraint) (castSchema : OpSchema) (pfx : String) (n : IRNode) :
    Option (List IRNode × List (ValueId × ValueId)) :=
  if n.regions.isEmpty ||
     (n.schema.mechanisms.flow.regionBranches.isEmpty && !n.schema.mechanisms.interfaces.isLoopLike) then
    none
  else
    let (newOpVals, preCasts, inConv, _) :=
      convertValGroupsManyByRules typeRules valDom castSchema pfx "rin" true n.operandVals
    let (newResVals, postCasts, outConv, _) :=
      convertValGroupsManyByRules typeRules valDom castSchema pfx "rout" false n.resultVals
    let (newRegs, regConv) :=
      (n.regions.zipIdx).foldl (fun (accR, accCv) (reg, ri) =>
        let (newBlks, blksCv) :=
          (reg.blocks.zipIdx).foldl (fun (accB, accBCv) (blk, bi) =>
            -- Block args (supports 1:1 and 1:N unpacking)
            let (newArgs, baCasts, baCv) :=
              (blk.args.zipIdx).foldl (fun (aA, aC, aCv) (a, ai) =>
                let ad := valDom a
                match matchTypeConversionMany typeRules ad with
                | some tgtDoms =>
                    let vsNew :=
                      if tgtDoms.length == 1 then [s!"%{pfx}_rba_{ri}_{bi}_{ai}"]
                      else (List.range tgtDoms.length).map (fun j => s!"%{pfx}_rba_{ri}_{bi}_{ai}_{j}")
                    let cNode := mkCastNode castSchema s!"{pfx}_rba_cast_{ri}_{bi}_{ai}" vsNew [a] tgtDoms [ad]
                    let cvPairs := vsNew.map (fun vn => (vn, a))
                    (aA ++ vsNew, aC ++ [cNode], aCv ++ cvPairs)
                | none => (aA ++ [a], aC, aCv)) ([], [], [])
            -- RegionBranchTerminator (e.g. scf.yield; supports 1:1 and 1:N unpacking)
            let (bodyNodes, yCv) :=
              match blk.nodes.reverse with
              | [] => (baCasts, [])
              | last :: revInit =>
                  if last.schema.mechanisms.flow.isRegionBranchTerminator then
                    let (newYOps, yCasts, yConv, _) :=
                      convertValGroupsManyByRules typeRules valDom castSchema s!"{pfx}_r{ri}_b{bi}" "ry" true last.operandVals
                    let newLast := { last with operandVals := newYOps }
                    (baCasts ++ revInit.reverse ++ yCasts ++ [newLast], yConv)
                  else
                    (baCasts ++ blk.nodes, [])
            (accB ++ [{ blk with args := newArgs, nodes := bodyNodes }], accBCv ++ baCv ++ yCv)) ([], [])
        (accR ++ [{ reg with blocks := newBlks }], accCv ++ blksCv)) ([], [])
    let allConv := inConv ++ outConv ++ regConv
    if allConv.isEmpty then none
    else
      let newN : IRNode := { n with operandVals := newOpVals, resultVals := newResVals, regions := newRegs }
      some (preCasts ++ [newN] ++ postCasts, allConv)

mutual
/-- Top-down structural conversion of one dynamically illegal region-bearing op (`scf.for`, `scf.if`, ...). -/
private def convertRegionOpOnceInRegion (tgt : ConversionTarget) (typeRules : List TypeConversionRule)
    (valDom : ValueId → TermConstraint) (castSchema : OpSchema) (stepTag : String) (r : IRRegion) :
    Option (IRRegion × List (ValueId × ValueId)) :=
  match convertRegionOpOnceInBlocks tgt typeRules valDom castSchema stepTag r.blocks [] with
  | some (newBlks, cv) => some ({ r with blocks := newBlks }, cv)
  | none => none
termination_by sizeOf r

private def convertRegionOpOnceInBlocks (tgt : ConversionTarget) (typeRules : List TypeConversionRule)
    (valDom : ValueId → TermConstraint) (castSchema : OpSchema) (stepTag : String) :
    List IRBlock → List IRBlock → Option (List IRBlock × List (ValueId × ValueId))
  | [], _ => none
  | b :: bs, prev =>
      have := b.sizeOf_nodes_lt
      match convertRegionOpOnceInNodes tgt typeRules valDom castSchema stepTag b.nodes [] with
      | some (newNodes, cv) => some (prev ++ ({ b with nodes := newNodes } :: bs), cv)
      | none => convertRegionOpOnceInBlocks tgt typeRules valDom castSchema stepTag bs (prev ++ [b])
termination_by bs => sizeOf bs

private def convertRegionOpOnceInNodes (tgt : ConversionTarget) (typeRules : List TypeConversionRule)
    (valDom : ValueId → TermConstraint) (castSchema : OpSchema) (stepTag : String) :
    List IRNode → List IRNode → Option (List IRNode × List (ValueId × ValueId))
  | [], _ => none
  | n :: ns, prev =>
      have := n.sizeOf_regions_lt
      let trySelf :=
        if !tgt.isNodeLegal n then
          convertRegionOpSignature typeRules valDom castSchema (stepTag ++ "_rsig") n
        else none
      match trySelf with
      | some (replNodes, cv) => some (prev ++ replNodes ++ ns, cv)
      | none =>
          match convertRegionOpOnceInRegions tgt typeRules valDom castSchema stepTag n.regions [] with
          | some (newRegs, cv) => some (prev ++ ({ n with regions := newRegs } :: ns), cv)
          | none => convertRegionOpOnceInNodes tgt typeRules valDom castSchema stepTag ns (prev ++ [n])
termination_by ns => sizeOf ns

private def convertRegionOpOnceInRegions (tgt : ConversionTarget) (typeRules : List TypeConversionRule)
    (valDom : ValueId → TermConstraint) (castSchema : OpSchema) (stepTag : String) :
    List IRRegion → List IRRegion → Option (List IRRegion × List (ValueId × ValueId))
  | [], _ => none
  | r :: rs, prev =>
      match convertRegionOpOnceInRegion tgt typeRules valDom castSchema stepTag r with
      | some (newR, cv) => some (prev ++ (newR :: rs), cv)
      | none => convertRegionOpOnceInRegions tgt typeRules valDom castSchema stepTag rs (prev ++ [r])
termination_by rs => sizeOf rs
end

/-- Helper: replace an element at index `idx` in a list. -/
private def setAtIdx (xs : List α) (idx : Nat) (v : α) : List α :=
  (xs.zipIdx).map (fun (x, i) => if i == idx then v else x)

/-- Helper: convert one block (if it is the target block `tbi`) and rewrite its terminator
    if it branches to `tgtBid`, supporting both `1:1` and `1:N` unpacking. -/
private def convertOneCfgBlockStep (valDom : ValueId → TermConstraint) (castSchema : OpSchema)
    (pfx : String) (tbi : Nat) (tgtBid : BlockId) (convArgs : List (Nat × List TermConstraint))
    (blk : IRBlock) (bi : Nat) : IRBlock × List (ValueId × ValueId) :=
  -- 1. If this is the target block, convert its block args (1:1 or 1:N) and prepend casts
  let (blk1, baCv) :=
    if bi == tbi then
      let (newArgs, baCasts, cv) :=
        (blk.args.zipIdx).foldl (fun (aA, aC, aCv) (a, ai) =>
          match convArgs.find? (fun p => p.1 == ai) with
          | some (_, tgtDoms) =>
              let vsNew :=
                if tgtDoms.length == 1 then [s!"%{pfx}_cba_{bi}_{ai}"]
                else (List.range tgtDoms.length).map (fun j => s!"%{pfx}_cba_{bi}_{ai}_{j}")
              let cNode := mkCastNode castSchema s!"{pfx}_cba_cast_{bi}_{ai}" vsNew [a] tgtDoms [valDom a]
              let cvPairs := vsNew.map (fun vn => (vn, a))
              (aA ++ vsNew, aC ++ [cNode], aCv ++ cvPairs)
          | none => (aA ++ [a], aC, aCv)) ([], [], [])
      ({ blk with args := newArgs, nodes := baCasts ++ blk.nodes }, cv)
    else (blk, [])
  -- 2. Rewrite predecessor terminator successors targeting `tgtBid` (1:1 or 1:N)
  let (blk2, predCv) :=
    match blk1.nodes.reverse with
    | [] => (blk1, [])
    | termOp :: revInit =>
        if termOp.successors.any (fun s => s.1 == tgtBid) then
          let nSucc := termOp.successors.length
          let opPrefixLen := termOp.operandVals.length - nSucc
          let (newSuccs, newOpVals, preCasts, sCv) :=
            (termOp.successors.zipIdx).foldl (fun (aS, aOps, aCs, aCv) ((dstId, sArgs), si) =>
              if dstId != tgtBid then
                (aS ++ [(dstId, sArgs)], aOps, aCs, aCv)
              else
                let (newSArgs, castsHere, cvHere) :=
                  (sArgs.zipIdx).foldl (fun (bA, bC, bCv) (sv, ai) =>
                    match convArgs.find? (fun p => p.1 == ai) with
                    | some (_, tgtDoms) =>
                        let svsNew :=
                          if tgtDoms.length == 1 then [s!"%{pfx}_csu_{bi}_{si}_{ai}"]
                          else (List.range tgtDoms.length).map (fun j => s!"%{pfx}_csu_{bi}_{si}_{ai}_{j}")
                        let cNode := mkCastNode castSchema s!"{pfx}_csu_cast_{bi}_{si}_{ai}" [sv] svsNew [valDom sv] tgtDoms
                        let cvPairs := svsNew.map (fun vn => (vn, sv))
                        (bA ++ svsNew, bC ++ [cNode], bCv ++ cvPairs)
                    | none => (bA ++ [sv], bC, bCv)) ([], [], [])
                let aOps' :=
                  if opPrefixLen + si < aOps.length then
                    setAtIdx aOps (opPrefixLen + si) newSArgs
                  else aOps
                (aS ++ [(dstId, newSArgs)], aOps', aCs ++ castsHere, aCv ++ cvHere))
              ([], termOp.operandVals, [], [])
          let newTerm := { termOp with operandVals := newOpVals, successors := newSuccs }
          ({ blk1 with nodes := revInit.reverse ++ preCasts ++ [newTerm] }, sCv)
        else (blk1, [])
  (blk2, baCv ++ predCv)

/-- Convert one non-entry CFG block's arguments matching `typeRules` in `r.blocks`
    — supporting both `1:1` and `1:N` type unpacking — and insert matching `src -> tgt₁, …, tgtₙ`
    casts on every predecessor `BranchOpInterface` terminator (`cf.br`, `cf.cond_br`, etc.)
    targeting that block. -/
def convertOneCfgBlockInList (typeRules : List TypeConversionRule)
    (valDom : ValueId → TermConstraint) (castSchema : OpSchema) (pfx : String)
    (blks : List IRBlock) : Option (List IRBlock × List (ValueId × ValueId)) :=
  match blks with
  | [] | [_] => none
  | _entry :: rest =>
      let targetBlk? : Option (Nat × IRBlock × List (Nat × List TermConstraint)) :=
        (rest.zipIdx).findSome? fun (b, idx0) =>
          let bi := idx0 + 1
          let convArgs :=
            (b.args.zipIdx).filterMap fun (a, ai) =>
              (matchTypeConversionMany typeRules (valDom a)).map (fun tds => (ai, tds))
          if convArgs.isEmpty then none else some (bi, b, convArgs)
      match targetBlk? with
      | none => none
      | some (tbi, tblk, convArgs) =>
          let tgtBid := tblk.id
          let (newBlks, allConv) :=
            (blks.zipIdx).foldl (fun (accB, accCv) (blk, bi) =>
              let (blk2, cv) := convertOneCfgBlockStep valDom castSchema pfx tbi tgtBid convArgs blk bi
              (accB ++ [blk2], accCv ++ cv)) ([], [])
          some (newBlks, allConv)

mutual
/-- Recursively convert one non-entry CFG block's arguments (`cf.br`/`cf.cond_br`) in a region. -/
private def convertCfgOnceInRegion (typeRules : List TypeConversionRule)
    (valDom : ValueId → TermConstraint) (castSchema : OpSchema) (stepTag : String) (r : IRRegion) :
    Option (IRRegion × List (ValueId × ValueId)) :=
  match convertOneCfgBlockInList typeRules valDom castSchema (stepTag ++ "_cfg") r.blocks with
  | some (newBlks, cv) => some ({ r with blocks := newBlks }, cv)
  | none =>
      match convertCfgOnceInBlocks typeRules valDom castSchema stepTag r.blocks [] with
      | some (newBlks, cv) => some ({ r with blocks := newBlks }, cv)
      | none => none
termination_by sizeOf r

private def convertCfgOnceInBlocks (typeRules : List TypeConversionRule)
    (valDom : ValueId → TermConstraint) (castSchema : OpSchema) (stepTag : String) :
    List IRBlock → List IRBlock → Option (List IRBlock × List (ValueId × ValueId))
  | [], _ => none
  | b :: bs, prev =>
      have := b.sizeOf_nodes_lt
      match convertCfgOnceInNodes typeRules valDom castSchema stepTag b.nodes [] with
      | some (newNodes, cv) => some (prev ++ ({ b with nodes := newNodes } :: bs), cv)
      | none => convertCfgOnceInBlocks typeRules valDom castSchema stepTag bs (prev ++ [b])
termination_by bs => sizeOf bs

private def convertCfgOnceInNodes (typeRules : List TypeConversionRule)
    (valDom : ValueId → TermConstraint) (castSchema : OpSchema) (stepTag : String) :
    List IRNode → List IRNode → Option (List IRNode × List (ValueId × ValueId))
  | [], _ => none
  | n :: ns, prev =>
      have := n.sizeOf_regions_lt
      match convertCfgOnceInRegions typeRules valDom castSchema stepTag n.regions [] with
      | some (newRegs, cv) => some (prev ++ ({ n with regions := newRegs } :: ns), cv)
      | none => convertCfgOnceInNodes typeRules valDom castSchema stepTag ns (prev ++ [n])
termination_by ns => sizeOf ns

private def convertCfgOnceInRegions (typeRules : List TypeConversionRule)
    (valDom : ValueId → TermConstraint) (castSchema : OpSchema) (stepTag : String) :
    List IRRegion → List IRRegion → Option (List IRRegion × List (ValueId × ValueId))
  | [], _ => none
  | r :: rs, prev =>
      match convertCfgOnceInRegion typeRules valDom castSchema stepTag r with
      | some (newR, cv) => some (prev ++ (newR :: rs), cv)
      | none => convertCfgOnceInRegions typeRules valDom castSchema stepTag rs (prev ++ [r])
termination_by rs => sizeOf rs
end

/-- Structured report returned by the Lean 4 Executable Dialect Conversion Driver. -/
structure DialectConversionReport where
  converted           : Bool
  fullyLegal          : Bool
  castFree            : Bool
  rolledBack          : Bool                    := false
  stepsApplied        : Nat
  castsCancelled      : Nat
  appliedMorphisms    : List String
  rejectedMorphisms   : List String
  remainingIllegalOps : List OpName
  convertedValues     : List (ValueId × ValueId) := []
  host                : CompositeDef
  wfReport            : WFReport
  deriving Repr

/-- Compute the active `(ConversionTarget, valDom)` for `cur`, invoking `inferHostValueDomains`
    whenever `targetSpec.dynamicRules` or `targetSpec.typeConversions` is non-empty. -/
def targetForHost (targetSpec : ConversionTargetSpec) (cur : CompositeDef) :
    ConversionTarget × (ValueId → TermConstraint) :=
  if targetSpec.dynamicRules.isEmpty && targetSpec.typeConversions.isEmpty then
    (targetSpec.toConversionTarget, fun _ => .any)
  else
    let valDom := inferHostValueDomains cur 8
    (targetSpec.toConversionTargetWithDoms valDom, valDom)

private def dialectConvStepOnce (targetSpec : ConversionTargetSpec)
    (certified : List CertifiedMorphism) (castSchema : OpSchema) (step : Nat)
    (cur : CompositeDef) : Option (String × IRRegion × List (ValueId × ValueId)) :=
  let (tgt, valDom) := targetForHost targetSpec cur
  let boundaryRes := cur.boundary.results.foldl (fun acc (_, vs) => acc ++ vs) []
  let stepTag := s!"c{step}"
  match convertOnceInRegion tgt valDom certified castSchema stepTag boundaryRes cur.body with
  | some (mname, newBody) => some (mname, newBody, [])
  | none =>
      if targetSpec.typeConversions.isEmpty then none
      else
        match convertRegionOpOnceInRegion tgt targetSpec.typeConversions valDom castSchema stepTag cur.body with
        | some (newBody, cv) => some ("structural:region_sig", newBody, cv)
        | none =>
            match convertCfgOnceInRegion targetSpec.typeConversions valDom castSchema stepTag cur.body with
            | some (newBody, cv) => some ("structural:cfg_block_args", newBody, cv)
            | none => none

private def dialectConvLoop (targetSpec : ConversionTargetSpec) (certified : List CertifiedMorphism)
    (castSchema : OpSchema) :
    Nat → Nat → CompositeDef → WFReport → List String → List (ValueId × ValueId) →
    CompositeDef × WFReport × Nat × List String × List (ValueId × ValueId)
  | 0, step, cur, curWF, applied, convVals => (cur, curWF, step, applied, convVals)
  | fuel' + 1, step, cur, curWF, applied, convVals =>
      match dialectConvStepOnce targetSpec certified castSchema step cur with
      | none => (cur, curWF, step, applied, convVals)
      | some (mname, newBody, newCv) =>
          let cand : CompositeDef := { cur with body := newBody }
          let candWF := diagnoseCompositeWF cand
          if candWF.wellFormed then
            dialectConvLoop targetSpec certified castSchema fuel' (step + 1) cand candWF
              (applied ++ [mname]) (convVals ++ newCv)
          else
            (cur, curWF, step, applied, convVals)

private def castCancelLoop :
    Nat → Nat → CompositeDef → WFReport → CompositeDef × WFReport × Nat
  | 0, cancelled, cur, curWF => (cur, curWF, cancelled)
  | fuel' + 1, cancelled, cur, curWF =>
      let boundaryRes := cur.boundary.results.foldl (fun acc (_, vs) => acc ++ vs) []
      match cancelOneCastPairInRegion boundaryRes cur.body with
      | none => (cur, curWF, cancelled)
      | some (newBody, subst) =>
          let cand : CompositeDef :=
            { cur with
              boundary := substBoundaryResults subst cur.boundary
              body     := newBody }
          let candWF := diagnoseCompositeWF cand
          if candWF.wellFormed then
            castCancelLoop fuel' (cancelled + 1) cand candWF
          else
            (cur, curWF, cancelled)

private theorem dialectConvLoop_wf_eq (targetSpec : ConversionTargetSpec)
    (certified : List CertifiedMorphism) (castSchema : OpSchema)
    (fuel step : Nat) (cur : CompositeDef) (curWF : WFReport)
    (applied : List String) (convVals : List (ValueId × ValueId))
    (heq : curWF = diagnoseCompositeWF cur) :
    let r := dialectConvLoop targetSpec certified castSchema fuel step cur curWF applied convVals
    r.2.1 = diagnoseCompositeWF r.1 := by
  induction fuel generalizing step cur curWF applied convVals with
  | zero => exact heq
  | succ f' ih =>
      unfold dialectConvLoop
      dsimp only
      cases dialectConvStepOnce targetSpec certified castSchema step cur with
      | none => exact heq
      | some hit =>
          rcases hit with ⟨mname, newBody, newCv⟩
          dsimp only
          split
          · exact ih (step + 1) { cur with body := newBody } (diagnoseCompositeWF { cur with body := newBody })
              (applied ++ [mname]) (convVals ++ newCv) rfl
          · exact heq

private theorem dialectConvLoop_wf_preserved (targetSpec : ConversionTargetSpec)
    (certified : List CertifiedMorphism) (castSchema : OpSchema)
    (fuel step : Nat) (cur : CompositeDef) (curWF : WFReport)
    (applied : List String) (convVals : List (ValueId × ValueId))
    (hwf : checkCompositeWF cur = true) :
    checkCompositeWF (dialectConvLoop targetSpec certified castSchema fuel step cur curWF applied convVals).1 = true := by
  induction fuel generalizing step cur curWF applied convVals with
  | zero => exact hwf
  | succ f' ih =>
      unfold dialectConvLoop
      dsimp only
      cases dialectConvStepOnce targetSpec certified castSchema step cur with
      | none => exact hwf
      | some hit =>
          rcases hit with ⟨mname, newBody, newCv⟩
          dsimp only
          split
          · rename_i hcand
            exact ih (step + 1) { cur with body := newBody } (diagnoseCompositeWF { cur with body := newBody })
              (applied ++ [mname]) (convVals ++ newCv) (diagnoseCompositeWF_sound _ hcand).1
          · exact hwf

private theorem castCancelLoop_wf_eq
    (fuel cancelled : Nat) (cur : CompositeDef) (curWF : WFReport)
    (heq : curWF = diagnoseCompositeWF cur) :
    let r := castCancelLoop fuel cancelled cur curWF
    r.2.1 = diagnoseCompositeWF r.1 := by
  induction fuel generalizing cancelled cur curWF with
  | zero => exact heq
  | succ f' ih =>
      unfold castCancelLoop
      dsimp only
      cases cancelOneCastPairInRegion (cur.boundary.results.foldl (fun acc (_, vs) => acc ++ vs) []) cur.body with
      | none => exact heq
      | some hit =>
          rcases hit with ⟨newBody, subst⟩
          dsimp only
          split
          · exact ih (cancelled + 1)
              { cur with boundary := substBoundaryResults subst cur.boundary, body := newBody }
              (diagnoseCompositeWF { cur with boundary := substBoundaryResults subst cur.boundary, body := newBody })
              rfl
          · exact heq

private theorem castCancelLoop_wf_preserved
    (fuel cancelled : Nat) (cur : CompositeDef) (curWF : WFReport)
    (hwf : checkCompositeWF cur = true) :
    checkCompositeWF (castCancelLoop fuel cancelled cur curWF).1 = true := by
  induction fuel generalizing cancelled cur curWF with
  | zero => exact hwf
  | succ f' ih =>
      unfold castCancelLoop
      dsimp only
      cases cancelOneCastPairInRegion (cur.boundary.results.foldl (fun acc (_, vs) => acc ++ vs) []) cur.body with
      | none => exact hwf
      | some hit =>
          rcases hit with ⟨newBody, subst⟩
          dsimp only
          split
          · rename_i hcand
            exact ih (cancelled + 1)
              { cur with boundary := substBoundaryResults subst cur.boundary, body := newBody }
              (diagnoseCompositeWF { cur with boundary := substBoundaryResults subst cur.boundary, body := newBody })
              (diagnoseCompositeWF_sound _ hcand).1
          · exact hwf

private def certifyMorphisms (morphisms : List GraphMorphism) : List CertifiedMorphism :=
  morphisms.filterMap fun gm =>
    if (checkGraphMorphism gm).valid then
      let dL := deriveComposite gm.lhs gm.rounds
      let dR := deriveComposite gm.rhs gm.rounds
      some { gm        := gm
             lhsOpDom  := flatSlotDomains dL.schema.formula.core dL.schema.operands
             lhsResDom := flatSlotDomains dL.schema.formula.core dL.schema.results
             rhsOpDom  := flatSlotDomains dR.schema.formula.core dR.schema.operands
             rhsResDom := flatSlotDomains dR.schema.formula.core dR.schema.results }
    else none

/-- Compute `(slotIdx, srcDom, tgtDom)` entries for every position in `doms` matching `typeRules`. -/
def computeConvertedSigMap (typeRules : List TypeConversionRule) (doms : List TermConstraint) :
    List (Nat × TermConstraint × TermConstraint) :=
  (doms.zipIdx).filterMap fun (d, i) =>
    (matchTypeConversion typeRules d).map (fun tgt => (i, d, tgt))

/-- Rewrite flat positions in grouped value lists (`operandVals` or `resultVals`) according to
    an index map `(flatIdx, srcDom, tgtDom)`, preserving every slot group's exact arity while
    materializing domain-specialized casts (`src -> tgt` if `isInput`, `tgt -> src` otherwise). -/
def rewriteValGroupsByIndexMap (convMap : List (Nat × TermConstraint × TermConstraint))
    (valDom : ValueId → TermConstraint) (castSchema : OpSchema)
    (pfx tag : String) (isInput : Bool) (groups : List (List ValueId)) :
    List (List ValueId) × List IRNode × List (ValueId × ValueId) :=
  let rec go (idx : Nat) :
      List (List ValueId) → List (List ValueId) × List IRNode × List (ValueId × ValueId)
    | [] => ([], [], [])
    | grp :: grps =>
        let (newGrp, grpCasts, grpConv, nextIdx) :=
          grp.foldl (fun (accVs, accCs, accCv, k) v =>
            match convMap.find? (fun e => e.1 == k) with
            | some (_, srcDom, tgtDom) =>
                let vd := pickDom (valDom v) srcDom
                let vNew := s!"%{pfx}_{tag}_{k}"
                let cNode :=
                  if isInput then
                    mkCastNode castSchema s!"{pfx}_{tag}_cast_{k}" [v] [vNew] [vd] [tgtDom]
                  else
                    mkCastNode castSchema s!"{pfx}_{tag}_cast_{k}" [vNew] [v] [tgtDom] [vd]
                (accVs ++ [vNew], accCs ++ [cNode], accCv ++ [(vNew, v)], k + 1)
            | none => (accVs ++ [v], accCs, accCv, k + 1)) ([], [], [], idx)
        let (restGrps, restCs, restCv) := go nextIdx grps
        (newGrp :: restGrps, grpCasts ++ restCs, grpConv ++ restCv)
  go 0 groups

private theorem rewriteValGroup_foldl_len
    (convMap : List (Nat × TermConstraint × TermConstraint))
    (valDom : ValueId → TermConstraint) (castSchema : OpSchema)
    (pfx tag : String) (isInput : Bool) :
    ∀ (grp : List ValueId) (accVs : List ValueId) (accCs : List IRNode)
      (accCv : List (ValueId × ValueId)) (idx : Nat),
      (grp.foldl (fun (st : List ValueId × List IRNode × List (ValueId × ValueId) × Nat) v =>
        let (aV, aC, aCv, k) := st
        match convMap.find? (fun e => e.1 == k) with
        | some (_, srcDom, tgtDom) =>
            let vd := pickDom (valDom v) srcDom
            let vNew := s!"%{pfx}_{tag}_{k}"
            let cNode :=
              if isInput then
                mkCastNode castSchema s!"{pfx}_{tag}_cast_{k}" [v] [vNew] [vd] [tgtDom]
              else
                mkCastNode castSchema s!"{pfx}_{tag}_cast_{k}" [vNew] [v] [tgtDom] [vd]
            (aV ++ [vNew], aC ++ [cNode], aCv ++ [(vNew, v)], k + 1)
        | none => (aV ++ [v], aC, aCv, k + 1)) (accVs, accCs, accCv, idx)).1.length =
      accVs.length + grp.length
  | [], accVs, _, _, _ => by simp
  | v :: vs, accVs, accCs, accCv, idx => by
      simp only [List.foldl_cons]
      cases hfind : convMap.find? (fun e => e.1 == idx) with
      | none =>
          dsimp only
          rw [rewriteValGroup_foldl_len convMap valDom castSchema pfx tag isInput vs]
          simp [List.length_append]
          omega
      | some e =>
          rcases e with ⟨_, srcDom, tgtDom⟩
          dsimp only
          rw [rewriteValGroup_foldl_len convMap valDom castSchema pfx tag isInput vs]
          simp [List.length_append]
          omega

/-- **Theorem 20 (`convertModuleCallables` Co-Conversion Soundness & Arity Preservation)**:
    1. Every entry `(idx, srcDom, tgtDom) ∈ computeConvertedSigMap typeRules doms` satisfies
       `idx < doms.length`, `doms[idx]? = some srcDom`, and `∃ r ∈ typeRules` with
       `r.targetDomain = tgtDom` whose `sourceDomain` semantically subsumes `srcDom`;
    2. `rewriteValGroupsByIndexMap` preserves EVERY operand/result segment group's exact arity
       (`(res.1).map List.length = groups.map List.length`), ensuring L5 call-site arity coherence. -/
theorem convertModuleCallables_sound (typeRules : List TypeConversionRule)
    (doms : List TermConstraint) :
    (∀ idx srcDom tgtDom,
      (idx, srcDom, tgtDom) ∈ computeConvertedSigMap typeRules doms →
      idx < doms.length ∧ doms[idx]? = some srcDom ∧
      ∃ r ∈ typeRules, r.targetDomain = tgtDom ∧
        ∀ ρ t, satTermC ρ t srcDom → satTermC ρ t r.sourceDomain) ∧
    (∀ convMap valDom castSchema pfx tag isInput groups,
      (rewriteValGroupsByIndexMap convMap valDom castSchema pfx tag isInput groups).1.map List.length =
      groups.map List.length) := by
  constructor
  · intro idx srcDom tgtDom hmem
    unfold computeConvertedSigMap at hmem
    rw [List.mem_filterMap] at hmem
    rcases hmem with ⟨⟨d, i⟩, hzip, hmap⟩
    dsimp only at hmap
    cases hm : matchTypeConversion typeRules d with
    | none => rw [hm] at hmap; cases hmap
    | some td =>
        rw [hm] at hmap
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hmap
        rcases hmap with ⟨rfl, rfl, rfl⟩
        have hlt : i < doms.length := by
          have := List.mem_zipIdx hzip
          omega
        have hget : doms[i]? = some d := by
          have hpair := List.mem_zipIdx hzip
          rw [List.getElem?_eq_getElem hlt]
          congr 1
          simpa using hpair.2.2.symm
        exact ⟨hlt, hget, matchTypeConversion_sound typeRules d td hm⟩
  · intro convMap valDom castSchema pfx tag isInput groups
    unfold rewriteValGroupsByIndexMap
    suffices ∀ (idx : Nat) (gs : List (List ValueId)),
        (rewriteValGroupsByIndexMap.go convMap valDom castSchema pfx tag isInput idx gs).1.map List.length =
        gs.map List.length from this 0 groups
    intro idx gs
    induction gs generalizing idx with
    | nil => rfl
    | cons grp grps ih =>
        simp only [rewriteValGroupsByIndexMap.go, List.map_cons, List.cons.injEq]
        refine ⟨?_, ih _⟩
        have hlen := rewriteValGroup_foldl_len convMap valDom castSchema pfx tag isInput grp [] [] [] idx
        simpa using hlen

/-- Compute `(slotIdx, srcDom, tgtDoms)` entries for every position in `doms` matching
    `typeRules` (supporting both `1:1` and `1:N` type unpacking). -/
def computeConvertedSigMapMany (typeRules : List TypeConversionRule) (doms : List TermConstraint) :
    List (Nat × TermConstraint × List TermConstraint) :=
  (doms.zipIdx).filterMap fun (d, i) =>
    (matchTypeConversionMany typeRules d).map (fun tgts => (i, d, tgts))

/-- Rewrite flat positions in grouped value lists (`operandVals` or `resultVals`) according to
    a `1:N` index map `(flatIdx, srcDom, tgtDoms)`, preserving the exact number of slot groups
    while expanding each matched `1:N` value into `N` fresh values via a single `1:N` (or `N:1`)
    domain-specialized `builtin.unrealized_conversion_cast`. -/
def rewriteValGroupsManyByIndexMap (convMap : List (Nat × TermConstraint × List TermConstraint))
    (valDom : ValueId → TermConstraint) (castSchema : OpSchema)
    (pfx tag : String) (isInput : Bool) (groups : List (List ValueId)) :
    List (List ValueId) × List IRNode × List (ValueId × ValueId) :=
  let rec go (idx : Nat) :
      List (List ValueId) → List (List ValueId) × List IRNode × List (ValueId × ValueId)
    | [] => ([], [], [])
    | grp :: grps =>
        let (newGrp, grpCasts, grpConv, nextIdx) :=
          grp.foldl (fun (accVs, accCs, accCv, k) v =>
            match convMap.find? (fun e => e.1 == k) with
            | some (_, srcDom, tgtDoms) =>
                let vd := pickDom (valDom v) srcDom
                let vsNew :=
                  if tgtDoms.length == 1 then [s!"%{pfx}_{tag}_{k}"]
                  else (List.range tgtDoms.length).map (fun j => s!"%{pfx}_{tag}_{k}_{j}")
                let cNode :=
                  if isInput then
                    mkCastNode castSchema s!"{pfx}_{tag}_cast_{k}" [v] vsNew [vd] tgtDoms
                  else
                    mkCastNode castSchema s!"{pfx}_{tag}_cast_{k}" vsNew [v] tgtDoms [vd]
                let cvPairs := vsNew.map (fun vn => (vn, v))
                (accVs ++ vsNew, accCs ++ [cNode], accCv ++ cvPairs, k + 1)
            | none => (accVs ++ [v], accCs, accCv, k + 1)) ([], [], [], idx)
        let (restGrps, restCs, restCv) := go nextIdx grps
        (newGrp :: restGrps, grpCasts ++ restCs, grpConv ++ restCv)
  go 0 groups

/-- **Theorem 22 (`1:N` Module Callable & Call-Site Co-Conversion Soundness)**:
    1. Every entry `(idx, srcDom, tgtDoms) ∈ computeConvertedSigMapMany typeRules doms`
       has `idx < doms.length`, `doms[idx]? = some srcDom`, `tgtDoms ≠ []`, and `∃ r ∈ typeRules`
       with `r.effectiveTargets = tgtDoms` whose `sourceDomain` semantically subsumes `srcDom`;
    2. `rewriteValGroupsManyByIndexMap` preserves the exact number of operand/result slot groups
       (`(res.1).length = groups.length`), ensuring L3 segment-count coherence under arbitrary `1:N`
       type unpacking. -/
theorem convertModuleCallablesMany_sound (typeRules : List TypeConversionRule)
    (doms : List TermConstraint) :
    (∀ idx srcDom tgtDoms,
      (idx, srcDom, tgtDoms) ∈ computeConvertedSigMapMany typeRules doms →
      idx < doms.length ∧ doms[idx]? = some srcDom ∧ tgtDoms ≠ [] ∧
      ∃ r ∈ typeRules, r.effectiveTargets = tgtDoms ∧
        ∀ ρ t, satTermC ρ t srcDom → satTermC ρ t r.sourceDomain) ∧
    (∀ convMap valDom castSchema pfx tag isInput groups,
      (rewriteValGroupsManyByIndexMap convMap valDom castSchema pfx tag isInput groups).1.length =
      groups.length) := by
  constructor
  · intro idx srcDom tgtDoms hmem
    unfold computeConvertedSigMapMany at hmem
    rw [List.mem_filterMap] at hmem
    rcases hmem with ⟨⟨d, i⟩, hzip, hmap⟩
    dsimp only at hmap
    cases hm : matchTypeConversionMany typeRules d with
    | none => rw [hm] at hmap; cases hmap
    | some tds =>
        rw [hm] at hmap
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hmap
        rcases hmap with ⟨rfl, rfl, rfl⟩
        have hlt : i < doms.length := by
          have := List.mem_zipIdx hzip
          omega
        have hget : doms[i]? = some d := by
          have hpair := List.mem_zipIdx hzip
          rw [List.getElem?_eq_getElem hlt]
          congr 1
          simpa using hpair.2.2.symm
        obtain ⟨hne, hrule⟩ := matchTypeConversionMany_sound typeRules d tds hm
        exact ⟨hlt, hget, hne, hrule⟩
  · intro convMap valDom castSchema pfx tag isInput groups
    unfold rewriteValGroupsManyByIndexMap
    suffices ∀ (idx : Nat) (gs : List (List ValueId)),
        (rewriteValGroupsManyByIndexMap.go convMap valDom castSchema pfx tag isInput idx gs).1.length =
        gs.length from this 0 groups
    intro idx gs
    induction gs generalizing idx with
    | nil => rfl
    | cons grp grps ih =>
        simp only [rewriteValGroupsManyByIndexMap.go, List.length_cons]
        rw [ih]

private def valDomWithFallback (valDom : ValueId → TermConstraint) (v : ValueId)
    (sigFallback? : Option Term) : TermConstraint :=
  let vd := valDom v
  if vd != .any then vd
  else match sigFallback? with
    | some t => .eqConst t
    | none   => .any

private abbrev ModuleSigEntry :=
  String × List (Nat × TermConstraint × List TermConstraint) × List (Nat × TermConstraint × List TermConstraint)

private def expandSigTypes (convMap : List (Nat × TermConstraint × List TermConstraint))
    (origTys : List Term) : List Term :=
  (origTys.zipIdx).foldl (fun acc (t, i) =>
    match convMap.find? (fun e => e.1 == i) with
    | some (_, _, tgtDoms) =>
        acc ++ tgtDoms.map (fun td =>
          match td with
          | .eqConst tc => tc
          | .base d nm => .ctor d nm []
          | .param d nm _ => .ctor d nm []
          | _ => t)
    | none => acc ++ [t]) []

private def updateCallableFnTypeProp (n : IRNode) (fnSig? : Option FunctionSig)
    (inMap outMap : List (Nat × TermConstraint × List TermConstraint)) : IRNode :=
  match fnSig? with
  | none => n
  | some sig =>
      let newIns  := expandSigTypes inMap sig.inputs
      let newOuts := expandSigTypes outMap sig.outputs
      setNodeProp n "function_type" (.ctor "builtin" "fn" [.list newIns, .list newOuts])

private def convertCallableNode (typeRules : List TypeConversionRule)
    (valDom : ValueId → TermConstraint) (castSchema : OpSchema)
    (fnIdx : Nat) (n : IRNode) :
    IRNode × Option ModuleSigEntry × List (ValueId × ValueId) :=
  match n.schema.mechanisms.symbol.callable?, n.schema.mechanisms.symbol.symbolDef? with
  | some cal, some _ =>
      let symName? : Option String :=
        match getNodeProp n "sym_name" with
        | some (.atom (.str s)) => some s
        | _ => none
      let fnSig? : Option FunctionSig :=
        (getNodeProp n "function_type").bind decodeFunctionSig?
      match n.regions[cal.regionIdx]? with
      | some r =>
          match r.blocks with
          | [] =>
              -- External bodyless declaration (e.g. `func.func private @ext(...)`): record converted sig
              match symName?, fnSig? with
              | some sname, some sig =>
                  let inMap  := computeConvertedSigMapMany typeRules (sig.inputs.map .eqConst)
                  let outMap := computeConvertedSigMapMany typeRules (sig.outputs.map .eqConst)
                  if inMap.isEmpty && outMap.isEmpty then (n, none, [])
                  else (updateCallableFnTypeProp n fnSig? inMap outMap, some (sname, inMap, outMap), [])
              | _, _ => (n, none, [])
          | b0 :: restBlks =>
              let inDoms := (b0.args.zipIdx).map fun (v, i) =>
                valDomWithFallback valDom v (fnSig?.bind fun s => s.inputs[i]?)
              let inMap := computeConvertedSigMapMany typeRules inDoms
              let (newArgs, inCasts, inCv) :=
                (b0.args.zipIdx).foldl (fun (aA, aC, aCv) (v, i) =>
                  match inMap.find? (fun e => e.1 == i) with
                  | some (_, srcDom, tgtDoms) =>
                      let vsNew :=
                        if tgtDoms.length == 1 then [s!"%mod_fn{fnIdx}_arg_{i}"]
                        else (List.range tgtDoms.length).map (fun j => s!"%mod_fn{fnIdx}_arg_{i}_{j}")
                      let cNode := mkCastNode castSchema s!"mod_fn{fnIdx}_incast_{i}" vsNew [v] tgtDoms [srcDom]
                      let cvPairs := vsNew.map (fun vn => (vn, v))
                      (aA ++ vsNew, aC ++ [cNode], aCv ++ cvPairs)
                  | none => (aA ++ [v], aC, aCv)) ([], [], [])
              let b0' : IRBlock := { b0 with args := newArgs, nodes := inCasts ++ b0.nodes }
              let blksAfterIn := b0' :: restBlks
              let firstRetFlat : List ValueId :=
                (blksAfterIn.findSome? fun blk =>
                  match blk.nodes.reverse with
                  | last :: _ =>
                      if last.schema.mechanisms.placement.returnLike then
                        some (last.operandVals.foldl (fun a g => a ++ g) [])
                      else none
                  | [] => none).getD []
              let outDoms := (firstRetFlat.zipIdx).map fun (v, j) =>
                valDomWithFallback valDom v (fnSig?.bind fun s => s.outputs[j]?)
              let outMap := computeConvertedSigMapMany typeRules outDoms
              if inMap.isEmpty && outMap.isEmpty then (n, none, [])
              else
                let (blksAfterOut, outCv) :=
                  (blksAfterIn.zipIdx).foldl (fun (accB, accCv) (blk, bi) =>
                    match blk.nodes.reverse with
                    | [] => (accB ++ [blk], accCv)
                    | last :: revInit =>
                        if last.schema.mechanisms.placement.returnLike then
                          let (newOps, outCasts, rCv) :=
                            rewriteValGroupsManyByIndexMap outMap valDom castSchema
                              s!"mod_fn{fnIdx}_r{bi}" "ret" true last.operandVals
                          let newLast := { last with operandVals := newOps }
                          (accB ++ [{ blk with nodes := revInit.reverse ++ outCasts ++ [newLast] }], accCv ++ rCv)
                        else
                          (accB ++ [blk], accCv)) ([], [])
                let newReg : IRRegion := { r with blocks := blksAfterOut }
                let newN0 : IRNode := { n with regions := setAtIdx n.regions cal.regionIdx newReg }
                let newN : IRNode := updateCallableFnTypeProp newN0 fnSig? inMap outMap
                let sigEntry := symName?.map fun sname => (sname, inMap, outMap)
                (newN, sigEntry, inCv ++ outCv)
      | none => (n, none, [])
  | _, _ => (n, none, [])

private def lookupNodeCalleeSig (sigMap : List ModuleSigEntry) (n : IRNode) : Option ModuleSigEntry :=
  n.schema.mechanisms.symbol.symbolUses.findSome? fun u =>
    match getNodeProp n u.propVar with
    | some (.atom (.symRef [calleeName])) => sigMap.find? (fun e => e.1 == calleeName)
    | _ => none

mutual
private def rewriteCallSitesInRegion (sigMap : List ModuleSigEntry)
    (valDom : ValueId → TermConstraint) (castSchema : OpSchema) (pfx : String)
    (r : IRRegion) : IRRegion × List (ValueId × ValueId) :=
  let (newBlks, cv) := rewriteCallSitesInBlocks sigMap valDom castSchema pfx 0 r.blocks
  ({ r with blocks := newBlks }, cv)
termination_by sizeOf r

private def rewriteCallSitesInBlocks (sigMap : List ModuleSigEntry)
    (valDom : ValueId → TermConstraint) (castSchema : OpSchema) (pfx : String) (bi : Nat) :
    List IRBlock → List IRBlock × List (ValueId × ValueId)
  | [] => ([], [])
  | b :: bs =>
      have := b.sizeOf_nodes_lt
      let (newNodes, cv1) := rewriteCallSitesInNodes sigMap valDom castSchema s!"{pfx}_b{bi}" 0 b.nodes
      let (restBlks, cv2) := rewriteCallSitesInBlocks sigMap valDom castSchema pfx (bi + 1) bs
      ({ b with nodes := newNodes } :: restBlks, cv1 ++ cv2)
termination_by bs => sizeOf bs

private def rewriteCallSitesInNodes (sigMap : List ModuleSigEntry)
    (valDom : ValueId → TermConstraint) (castSchema : OpSchema) (pfx : String) (ni : Nat) :
    List IRNode → List IRNode × List (ValueId × ValueId)
  | [] => ([], [])
  | n :: ns =>
      have := n.sizeOf_regions_lt
      let (newRegs, rCv) := rewriteCallSitesInRegions sigMap valDom castSchema s!"{pfx}_n{ni}" 0 n.regions
      let n1 : IRNode := { n with regions := newRegs }
      let (emitted, callCv) :=
        match lookupNodeCalleeSig sigMap n1 with
        | some (_, inMap, outMap) =>
            let cPfx := s!"{pfx}_c{ni}"
            let (newOps, preCasts, opCv) :=
              rewriteValGroupsManyByIndexMap inMap valDom castSchema cPfx "arg" true n1.operandVals
            let (newRes, postCasts, resCv) :=
              rewriteValGroupsManyByIndexMap outMap valDom castSchema cPfx "res" false n1.resultVals
            let n2 : IRNode := { n1 with operandVals := newOps, resultVals := newRes }
            (preCasts ++ [n2] ++ postCasts, opCv ++ resCv)
        | none => ([n1], [])
      let (restNodes, restCv) := rewriteCallSitesInNodes sigMap valDom castSchema pfx (ni + 1) ns
      (emitted ++ restNodes, rCv ++ callCv ++ restCv)
termination_by ns => sizeOf ns

private def rewriteCallSitesInRegions (sigMap : List ModuleSigEntry)
    (valDom : ValueId → TermConstraint) (castSchema : OpSchema) (pfx : String) (ri : Nat) :
    List IRRegion → List IRRegion × List (ValueId × ValueId)
  | [] => ([], [])
  | r :: rs =>
      let (newR, cv1) := rewriteCallSitesInRegion sigMap valDom castSchema s!"{pfx}_r{ri}" r
      let (restRs, cv2) := rewriteCallSitesInRegions sigMap valDom castSchema pfx (ri + 1) rs
      (newR :: restRs, cv1 ++ cv2)
termination_by rs => sizeOf rs
end

/-- **Module-Level Cross-Function Signature & Call-Site Co-Conversion** (`convertModuleCallables`):
    For a `SymbolTable` module (`builtin.module`), converts all `Callable` definitions
    (`func.func` entry args & `ReturnLike` returns) matching `typeRules` AND synchronously
    rewrites every call site (`func.call` referencing any converted symbol in the module),
    inserting matching domain-specialized casts so `castCancelLoop` eliminates all casts
    across caller/callee boundaries! -/
def convertModuleCallables (typeRules : List TypeConversionRule)
    (valDom : ValueId → TermConstraint) (castSchema : OpSchema) (c : CompositeDef) :
    CompositeDef × List (ValueId × ValueId) :=
  if typeRules.isEmpty || !c.boundary.isSymbolTable then (c, [])
  else
    let (blksAfterFns, sigMap, fnCv) :=
      (c.body.blocks.zipIdx).foldl (fun (accB, accSigs, accCv) (blk, bi) =>
        let (newNodes, bSigs, bCv) :=
          (blk.nodes.zipIdx).foldl (fun (aN, aS, aC) (nd, ni) =>
            let (nd', sig?, cv) := convertCallableNode typeRules valDom castSchema (bi * 1024 + ni) nd
            let aS' := match sig? with | some s => aS ++ [s] | none => aS
            (aN ++ [nd'], aS', aC ++ cv)) ([], [], [])
        (accB ++ [{ blk with nodes := newNodes }], accSigs ++ bSigs, accCv ++ bCv)) ([], [], [])
    if sigMap.isEmpty then (c, [])
    else
      let regAfterFns : IRRegion := { c.body with blocks := blksAfterFns }
      let (finalBody, callCv) := rewriteCallSitesInRegion sigMap valDom castSchema "mod" regAfterFns
      ({ c with body := finalBody }, fnCv ++ callCv)

private def runBoundaryOrModuleSig (host : CompositeDef) (targetSpec : ConversionTargetSpec)
    (initValDom : ValueId → TermConstraint) (castSchema : OpSchema) :
    CompositeDef × List (ValueId × ValueId) × String :=
  if host.boundary.isSymbolTable then
    let r := convertModuleCallables targetSpec.typeConversions initValDom castSchema host
    (r.1, r.2, "structural:module_sig")
  else
    let r := convertCompositeBoundary targetSpec.typeConversions initValDom castSchema host
    (r.1, r.2, "structural:func_sig")

private def initConversionState (host : CompositeDef) (targetSpec : ConversionTargetSpec)
    (castSchema : OpSchema) (initWF : WFReport) :
    CompositeDef × WFReport × List String × List (ValueId × ValueId) :=
  if targetSpec.convertSignature && !targetSpec.typeConversions.isEmpty then
    let initValDom := (targetForHost targetSpec host).2
    let sigRes := runBoundaryOrModuleSig host targetSpec initValDom castSchema
    if sigRes.2.1.isEmpty then (host, initWF, [], [])
    else
      let sigWF := diagnoseCompositeWF sigRes.1
      if sigWF.wellFormed then (sigRes.1, sigWF, [sigRes.2.2], sigRes.2.1)
      else (host, initWF, [], [])
  else (host, initWF, [], [])

private theorem initConversionState_wf_eq (host : CompositeDef) (targetSpec : ConversionTargetSpec)
    (castSchema : OpSchema) (initWF : WFReport) (heq : initWF = diagnoseCompositeWF host) :
    let s := initConversionState host targetSpec castSchema initWF
    s.2.1 = diagnoseCompositeWF s.1 := by
  unfold initConversionState
  split
  · dsimp only; split
    · exact heq
    · split
      · rfl
      · exact heq
  · exact heq

private theorem initConversionState_wf_preserved (host : CompositeDef) (targetSpec : ConversionTargetSpec)
    (castSchema : OpSchema) (initWF : WFReport) (hwf : checkCompositeWF host = true) :
    checkCompositeWF (initConversionState host targetSpec castSchema initWF).1 = true := by
  unfold initConversionState
  split
  · dsimp only; split
    · exact hwf
    · split
      · rename_i hsig; exact (diagnoseCompositeWF_sound _ hsig).1
      · exact hwf
  · exact hwf

/-- **Pure Lean 4 Executable Dialect & Type Conversion Driver (`runDialectConversion`)**:
    1. Pre-certifies all `GraphMorphism` patterns via `checkGraphMorphism`;
    2. Optionally performs universal function/composite boundary signature conversion
       (`convertSignature = true` + `typeConversions`);
    3. Iteratively infers SSA value domains (for `DynamicallyLegal` rules & `typeConversions`)
       and converts illegal ops via certified `GraphMorphism`s, universal structural region-op
       signature conversion (`scf.for`/`scf.if`/`scf.while`), and multi-block CFG block-arg
       conversion (`cf.br`/`cf.cond_br`), materializing domain-specialized casts;
    4. Iteratively cancels inverse `builtin.unrealized_conversion_cast` pairs (same-block,
       fan-out, and cross-region) while synchronizing `boundary.results`;
    5. Re-verifies global deep WF (`diagnoseCompositeWF`) and full target legality, with
       optional atomic rollback (`atomic = true`) preserving the original `host` on failure. -/
def runDialectConversion (host : CompositeDef) (targetSpec : ConversionTargetSpec)
    (morphisms : List GraphMorphism) (castSchema : OpSchema)
    (maxSteps : Nat := 16) : DialectConversionReport :=
  let certified := certifyMorphisms morphisms
  let rejected  := (morphisms.filter (fun gm => !(checkGraphMorphism gm).valid)).map (·.name)
  let initWF    := diagnoseCompositeWF host
  if !initWF.wellFormed then
    let initTgt := (targetForHost targetSpec host).1
    { converted := false, fullyLegal := initTgt.isRegionFullyLegal host.body,
      castFree := countUnrealizedCastsRegion host.body == 0,
      rolledBack := targetSpec.atomic,
      stepsApplied := 0, castsCancelled := 0, appliedMorphisms := [],
      rejectedMorphisms := rejected,
      remainingIllegalOps := collectIllegalOpsRegion initTgt host.body,
      convertedValues := [],
      host := host, wfReport := initWF }
  else
    let startSt := initConversionState host targetSpec castSchema initWF
    let convRes := dialectConvLoop targetSpec certified castSchema maxSteps 0
      startSt.1 startSt.2.1 startSt.2.2.1 startSt.2.2.2
    let cancelRes := castCancelLoop maxSteps 0 convRes.1 convRes.2.1
    let finalHost := cancelRes.1
    let finalWF   := cancelRes.2.1
    let finalTgt  := (targetForHost targetSpec finalHost).1
    let legal := finalTgt.isRegionFullyLegal finalHost.body
    let cfree := countUnrealizedCastsRegion finalHost.body == 0
    let rem   := collectIllegalOpsRegion finalTgt finalHost.body
    let ok    := finalWF.wellFormed && legal
    if targetSpec.atomic && !ok then
      { converted           := false
        fullyLegal          := legal
        castFree            := cfree
        rolledBack          := true
        stepsApplied        := convRes.2.2.1
        castsCancelled      := cancelRes.2.2
        appliedMorphisms    := convRes.2.2.2.1
        rejectedMorphisms   := rejected
        remainingIllegalOps := rem
        convertedValues     := []
        host                := host
        wfReport            := initWF }
    else
      { converted           := ok
        fullyLegal          := legal
        castFree            := cfree
        rolledBack          := false
        stepsApplied        := convRes.2.2.1
        castsCancelled      := cancelRes.2.2
        appliedMorphisms    := convRes.2.2.2.1
        rejectedMorphisms   := rejected
        remainingIllegalOps := rem
        convertedValues     := convRes.2.2.2.2
        host                := finalHost
        wfReport            := finalWF }

/-- **Theorem 11 (`runDialectConversion` Global Soundness — Static, Dynamic, Structural, Partial & Full)**:
    Whenever `runDialectConversion` reports `converted = true`, the resulting IR:
    1. Satisfies ALL deep recursive structural laws (`checkCompositeWF rep.host = true`);
    2. Is 100% legal under the target dialect specification (including all `DynamicallyLegal`
       value-domain predicates and `partialConv`/`fullConv` closed-world mode!). -/
theorem runDialectConversion_sound (host : CompositeDef) (targetSpec : ConversionTargetSpec)
    (morphisms : List GraphMorphism) (castSchema : OpSchema) (maxSteps : Nat)
    (hok : (runDialectConversion host targetSpec morphisms castSchema maxSteps).converted = true) :
    let rep := runDialectConversion host targetSpec morphisms castSchema maxSteps
    checkCompositeWF rep.host = true ∧
    (targetForHost targetSpec rep.host).1.isRegionFullyLegal rep.host.body = true := by
  dsimp only
  unfold runDialectConversion at hok ⊢
  dsimp only at hok ⊢
  split at hok
  · simp at hok
  · rename_i hinit
    split
    · exact absurd ‹_› hinit
    · let s := initConversionState host targetSpec castSchema (diagnoseCompositeWF host)
      have h0 : s.2.1 = diagnoseCompositeWF s.1 :=
        initConversionState_wf_eq host targetSpec castSchema (diagnoseCompositeWF host) rfl
      let c := dialectConvLoop targetSpec (certifyMorphisms morphisms) castSchema
        maxSteps 0 s.1 s.2.1 s.2.2.1 s.2.2.2
      have h1 : c.2.1 = diagnoseCompositeWF c.1 :=
        dialectConvLoop_wf_eq targetSpec (certifyMorphisms morphisms) castSchema
          maxSteps 0 s.1 s.2.1 s.2.2.1 s.2.2.2 h0
      have h2 := castCancelLoop_wf_eq maxSteps 0 c.1 c.2.1 h1
      split at hok
      · simp at hok
      · rename_i hnoRb
        split
        · exact absurd ‹_› hnoRb
        · simp only [Bool.and_eq_true] at hok
          rcases hok with ⟨hwfB, hleg⟩
          change (castCancelLoop maxSteps 0 c.1 c.2.1).2.1.wellFormed = true at hwfB
          rw [h2] at hwfB
          exact ⟨(diagnoseCompositeWF_sound _ hwfB).1, hleg⟩

/-- **Theorem 17 (`runDialectConversion` Transactional Atomicity Soundness)**:
    Whenever `targetSpec.atomic = true`, `runDialectConversion` is strictly all-or-nothing:
    EITHER conversion succeeds completely (`converted = true ∧ rolledBack = false`, deeply WF
    and 100% target-legal), OR it rolls back cleanly (`converted = false ∧ rolledBack = true ∧
    rep.host = host`), guaranteeing zero partial mutation of `host`! -/
theorem runDialectConversion_transactional_sound (host : CompositeDef)
    (targetSpec : ConversionTargetSpec) (morphisms : List GraphMorphism)
    (castSchema : OpSchema) (maxSteps : Nat)
    (hatomic : targetSpec.atomic = true) :
    let rep := runDialectConversion host targetSpec morphisms castSchema maxSteps
    (rep.converted = true ∧ rep.rolledBack = false ∧
      checkCompositeWF rep.host = true ∧
      (targetForHost targetSpec rep.host).1.isRegionFullyLegal rep.host.body = true) ∨
    (rep.converted = false ∧ rep.rolledBack = true ∧ rep.host = host) := by
  dsimp only
  unfold runDialectConversion
  dsimp only
  split
  · exact Or.inr ⟨rfl, hatomic, rfl⟩
  · let s := initConversionState host targetSpec castSchema (diagnoseCompositeWF host)
    have h0 : s.2.1 = diagnoseCompositeWF s.1 :=
      initConversionState_wf_eq host targetSpec castSchema (diagnoseCompositeWF host) rfl
    let c := dialectConvLoop targetSpec (certifyMorphisms morphisms) castSchema
      maxSteps 0 s.1 s.2.1 s.2.2.1 s.2.2.2
    have h1 : c.2.1 = diagnoseCompositeWF c.1 :=
      dialectConvLoop_wf_eq targetSpec (certifyMorphisms morphisms) castSchema
        maxSteps 0 s.1 s.2.1 s.2.2.1 s.2.2.2 h0
    have h2 := castCancelLoop_wf_eq maxSteps 0 c.1 c.2.1 h1
    split
    · exact Or.inr ⟨rfl, rfl, rfl⟩
    · rename_i hnoRb
      have hok : (castCancelLoop maxSteps 0 c.1 c.2.1).2.1.wellFormed = true ∧
          (targetForHost targetSpec (castCancelLoop maxSteps 0 c.1 c.2.1).1).1.isRegionFullyLegal
            (castCancelLoop maxSteps 0 c.1 c.2.1).1.body = true := by
        cases hwfB : (castCancelLoop maxSteps 0 c.1 c.2.1).2.1.wellFormed <;>
        cases hleg : (targetForHost targetSpec (castCancelLoop maxSteps 0 c.1 c.2.1).1).1.isRegionFullyLegal
          (castCancelLoop maxSteps 0 c.1 c.2.1).1.body <;>
        simp_all [c, s]
      refine Or.inl ⟨?_, rfl, ?_, hok.2⟩
      · simp [c, s, hok.1, hok.2]
      · have hwf' := hok.1
        rw [h2] at hwf'
        exact (diagnoseCompositeWF_sound _ hwf').1

/-- **Theorem 18 (`runDialectConversion` Unconditional WF Preservation)**:
    For ANY well-formed host IR (`checkCompositeWF host = true`), regardless of whether
    conversion succeeds, partially converts, or rolls back, the returned `rep.host` ALWAYS
    satisfies global deep structural well-formedness (`checkCompositeWF rep.host = true`). -/
theorem runDialectConversion_wf_preserved (host : CompositeDef)
    (targetSpec : ConversionTargetSpec) (morphisms : List GraphMorphism)
    (castSchema : OpSchema) (maxSteps : Nat)
    (hwf : checkCompositeWF host = true) :
    checkCompositeWF (runDialectConversion host targetSpec morphisms castSchema maxSteps).host = true := by
  unfold runDialectConversion
  dsimp only
  split
  · exact hwf
  · let s := initConversionState host targetSpec castSchema (diagnoseCompositeWF host)
    have h0 : checkCompositeWF s.1 = true :=
      initConversionState_wf_preserved host targetSpec castSchema (diagnoseCompositeWF host) hwf
    let c := dialectConvLoop targetSpec (certifyMorphisms morphisms) castSchema
      maxSteps 0 s.1 s.2.1 s.2.2.1 s.2.2.2
    have h1 : checkCompositeWF c.1 = true :=
      dialectConvLoop_wf_preserved targetSpec (certifyMorphisms morphisms) castSchema
        maxSteps 0 s.1 s.2.1 s.2.2.1 s.2.2.2 h0
    split
    · exact hwf
    · exact castCancelLoop_wf_preserved maxSteps 0 c.1 c.2.1 h1

private theorem foldl_cfg_step_len
    (step : IRBlock → Nat → IRBlock × List (ValueId × ValueId)) :
    ∀ (xs : List (IRBlock × Nat)) (accB : List IRBlock) (accCv : List (ValueId × ValueId)),
      (xs.foldl (fun (aB, aCv) (blk, bi) =>
        let (blk2, cv) := step blk bi
        (aB ++ [blk2], aCv ++ cv)) (accB, accCv)).1.length =
      accB.length + xs.length
  | [], accB, _ => by simp
  | (blk, bi) :: xs, accB, accCv => by
      simp only [List.foldl_cons]
      rw [foldl_cfg_step_len step xs]
      simp
      omega

/-- **Theorem 23 (`convertValGroupsManyByRules` Segment-Group Preservation)**:
    `1:1` and `1:N` type unpacking in `convertValGroupsManyByRules` (used by `convertCompositeBoundary`,
    `convertRegionOpSignature` for `scf.for`/`scf.if`/`scf.yield`, and `func.return`) ALWAYS
    preserves the exact number of operand/result segment groups (`groups.length`). -/
theorem convertValGroupsManyByRules_groups_len (typeRules : List TypeConversionRule)
    (valDom : ValueId → TermConstraint) (castSchema : OpSchema)
    (pfx tag : String) (isInput : Bool) (groups : List (List ValueId)) :
    (convertValGroupsManyByRules typeRules valDom castSchema pfx tag isInput groups).1.length =
    groups.length := by
  unfold convertValGroupsManyByRules
  suffices ∀ (idx : Nat) (gs : List (List ValueId)),
      (convertValGroupsManyByRules.go typeRules valDom castSchema pfx tag isInput idx gs).1.length =
      gs.length from this 0 groups
  intro idx gs
  induction gs generalizing idx with
  | nil => simp [convertValGroupsManyByRules.go]
  | cons g grps ih =>
      simp only [convertValGroupsManyByRules.go, List.length_cons]
      exact congrArg Nat.succ (ih _)

/-- **Theorem 24 (`convertOneCfgBlockInList` `1:1`/`1:N` CFG Block-Count Preservation)**:
    Whenever `convertOneCfgBlockInList` unpacks a non-entry CFG block's arguments (`1:1` or `1:N`)
    and rewrites all predecessor `BranchOpInterface` terminators (`cf.br`/`cf.cond_br`), the
    resulting CFG block list preserves the exact block count (`newBlks.length = blks.length`). -/
theorem convertOneCfgBlockInList_preserves_blocks_len (typeRules : List TypeConversionRule)
    (valDom : ValueId → TermConstraint) (castSchema : OpSchema) (pfx : String)
    (blks newBlks : List IRBlock) (conv : List (ValueId × ValueId))
    (h : convertOneCfgBlockInList typeRules valDom castSchema pfx blks = some (newBlks, conv)) :
    newBlks.length = blks.length := by
  cases blks with
  | nil => simp [convertOneCfgBlockInList] at h
  | cons b0 rest =>
      cases rest with
      | nil => simp [convertOneCfgBlockInList] at h
      | cons b1 rest' =>
          unfold convertOneCfgBlockInList at h
          dsimp only at h
          split at h
          · simp at h
          · rename_i tbi tblk convArgs _
            injection h with hpair
            have hblks : newBlks = (Prod.mk newBlks conv).1 := rfl
            rw [← hpair] at hblks
            rw [hblks]
            have hlen := foldl_cfg_step_len
              (convertOneCfgBlockStep valDom castSchema pfx tbi tblk.id convArgs)
              ((b0 :: b1 :: rest').zipIdx) [] []
            simpa [List.length_zipIdx] using hlen

-- Axiom audit for Morphism.lean (all must depend ONLY on [propext, Classical.choice, Quot.sound])
#print axioms checkGraphRewrite_sound
#print axioms checkGraphRewrite_mutual_equiv
#print axioms dce_pure_subgraph_sound
#print axioms nomem_conditional_not_pure
#print axioms isolatedFromAbove_zero_external_captures
#print axioms TypeConverter.convertTypes_id
#print axioms TypeConverter.compose_id_left
#print axioms TypeConverter.compose_id_right
#print axioms TypeConverter.compose_assoc
#print axioms TypeConverter.convertTypes_compose
#print axioms cancelEdgeCastPair_full_coverage
#print axioms full_conversion_eliminates_all_casts
#print axioms partial_conversion_preserves_boundary_cast
#print axioms graphMorphism_id_reduces_to_rewrite
#print axioms checkGraphMorphism_sound
#print axioms checkGraphMorphism_effects_sound
#print axioms checkGraphMorphism_targetDomains_sound
#print axioms applyGraphRewrite_sound
#print axioms runGreedyRewrites_sound
#print axioms runDialectConversion_sound
#print axioms isNodeEffectivelyPure_iff
#print axioms matchSingleNode_extends
#print axioms matchNodeSubseq_only_skips_pure
#print axioms inferHostValueDomains_sound
#print axioms evalDynamicPred_sound
#print axioms fullConv_closed_world_sound
#print axioms matchTypeConversion_sound
#print axioms runDialectConversion_transactional_sound
#print axioms runDialectConversion_wf_preserved
#print axioms applyPropTransforms_sound
#print axioms applyPropTransform_composeAffine_sound
#print axioms convertModuleCallables_sound
#print axioms convertModuleCallablesMany_sound
#print axioms convertValGroupsManyByRules_groups_len
#print axioms convertOneCfgBlockInList_preserves_blocks_len

end Essence
