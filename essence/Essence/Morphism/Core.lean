import Essence.Term
import Essence.IR
import Essence.Tau
import Essence.Unify
import Essence.MetaTheory
import Essence.Query
import Essence.Interface
import Essence.Affine

/-!
# MLIR Essence — `Graph ⇄ Graph` Morphism Core Algebra (`Morphism/Core.lean`)

Declarative `PropTransform` (`.copy`, `.mapTable`, L7 `.composeAffine`), `GraphRewrite`,
DCE & `IsolatedFromAbove` laws, `TypeConverter` functor laws, `ConversionTarget`,
`UnrealizedConversionCast` cancellation algebra, and `BoundaryMorphism` / `GraphMorphism`
certification theorems.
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
  verdict     : Verdict := .accept
  lhsWF       : Bool
  rhsWF       : Bool
  lhsUnsat    : Bool
  rhsUnsat    : Bool
  refinement  : RefinementReport
  deriving Repr

/-- Certified checker for a `Graph₁ ⟹ Graph₂` rewrite rule:
    both sides must be deeply well-formed (L1/Placement/L3/L4/L5) and satisfiable,
    and `derive(rhs)` must refine `derive(lhs)` across all 7 mechanism families,
    port domains, and cross-port relational equalities.
    Three-valued `verdict`:
    - `.reject` on any WF failure, unsatisfiability, or refinement violation;
    - `.unknown` when all modeled checks pass but `derive(rhs)` carries unmodeled
      `OpaquePred`s absent from `derive(lhs)`;
    - `.accept` when all checks pass with zero unaccounted opaque boundaries. -/
def checkGraphRewrite (rw : GraphRewrite) : GraphRewriteReport :=
  let lhsWF := checkCompositeWF rw.lhs
  let rhsWF := checkCompositeWF rw.rhs
  let dL    := deriveComposite rw.lhs rw.rounds
  let dR    := deriveComposite rw.rhs rw.rounds
  let ref   := checkSchemaRefinement dL.schema dR.schema
  let ok    := lhsWF && rhsWF && !dL.unsat && !dR.unsat && ref.refines
  let verd  := Verdict.and (Verdict.ofBool (lhsWF && rhsWF && !dL.unsat && !dR.unsat)) ref.verdict
  { valid      := ok
    verdict    := verd
    lhsWF      := lhsWF
    rhsWF      := rhsWF
    lhsUnsat   := dL.unsat
    rhsUnsat   := dR.unsat
    refinement := ref }

theorem checkGraphRewrite_verdict_accept_sound (rw : GraphRewrite)
    (hacc : (checkGraphRewrite rw).verdict = .accept) :
    (checkGraphRewrite rw).valid = true ∧
    ∀ o ∈ (deriveComposite rw.rhs rw.rounds).schema.formula.opaques,
      o ∈ (deriveComposite rw.lhs rw.rounds).schema.formula.opaques := by
  unfold checkGraphRewrite at hacc ⊢
  dsimp only at hacc ⊢
  rw [Verdict.and_accept_iff] at hacc
  rcases hacc with ⟨hpre, href⟩
  have hpreT : (checkCompositeWF rw.lhs && checkCompositeWF rw.rhs &&
      !(deriveComposite rw.lhs rw.rounds).unsat &&
      !(deriveComposite rw.rhs rw.rounds).unsat) = true := by
    cases hb : (checkCompositeWF rw.lhs && checkCompositeWF rw.rhs &&
        !(deriveComposite rw.lhs rw.rounds).unsat &&
        !(deriveComposite rw.rhs rw.rounds).unsat) <;> simp [hb, Verdict.ofBool] at hpre ⊢
  have ⟨hrefT, hopq⟩ := checkSchemaRefinement_verdict_accept_sound _ _ href
  exact ⟨by simp [hpreT, hrefT], hopq⟩

theorem checkGraphRewrite_verdict_reject_iff (rw : GraphRewrite) :
    (checkGraphRewrite rw).verdict = .reject ↔ (checkGraphRewrite rw).valid = false := by
  unfold checkGraphRewrite
  dsimp only
  rw [Verdict.and_reject_iff, checkSchemaRefinement_verdict_reject_iff]
  cases hb : (checkCompositeWF rw.lhs && checkCompositeWF rw.rhs &&
      !(deriveComposite rw.lhs rw.rounds).unsat &&
      !(deriveComposite rw.rhs rw.rounds).unsat) <;>
  cases hr : (checkSchemaRefinement (deriveComposite rw.lhs rw.rounds).schema
      (deriveComposite rw.rhs rw.rounds).schema).refines <;>
  simp [Verdict.ofBool]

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

/-- Convert a list of per-source-port arities on `side` into relational `Tau` links (`1:N`)
    and explicit `dropped` ports (`1:0`). -/
def BoundaryMorphism.sideLinksAndDrops (side : PortSide) :
    Nat → Nat → List Nat → List (PortRef × PortRef) × List PortRef
  | _, _, [] => ([], [])
  | srcIdx, tgtOff, ar :: rest =>
      let (restLinks, restDrops) := sideLinksAndDrops side (srcIdx + 1) (tgtOff + ar) rest
      if ar == 0 then
        (restLinks, ⟨side, srcIdx⟩ :: restDrops)
      else
        let hereLinks := (List.range ar).map fun j => (⟨side, srcIdx⟩, ⟨side, tgtOff + j⟩)
        (hereLinks ++ restLinks, restDrops)

/-- Project a `BoundaryMorphism` into a first-class relational `Tau src tgt` correspondence,
    unifying `BoundaryMorphism` with `Essence.Tau` (zero two-skins). -/
def BoundaryMorphism.toTau (m : BoundaryMorphism) (src tgt : CompositeBoundary) : Tau src tgt :=
  let (inLinks, inDrops)   := BoundaryMorphism.sideLinksAndDrops .input 0 0 m.operandArities
  let (outLinks, outDrops) := BoundaryMorphism.sideLinksAndDrops .output 0 0 m.resultArities
  { links      := inLinks ++ outLinks
    dropped    := inDrops ++ outDrops
    created    := []
    provenance := "BoundaryMorphism.toTau" }

private theorem BoundaryMorphism.sideLinksAndDrops_replicate_one (side : PortSide) :
    ∀ (n k : Nat),
      BoundaryMorphism.sideLinksAndDrops side k k (List.replicate n 1) =
        ((List.range n).map (fun i => (⟨side, k + i⟩, ⟨side, k + i⟩)), [])
  | 0, k => by simp [BoundaryMorphism.sideLinksAndDrops]
  | n + 1, k => by
      simp only [List.replicate_succ, BoundaryMorphism.sideLinksAndDrops,
        List.range_one, List.map_singleton, Nat.add_zero, List.singleton_append]
      rw [sideLinksAndDrops_replicate_one side n (k + 1)]
      rw [List.range_succ_eq_map]
      simp [List.map_map, Function.comp, Nat.add_comm]
      intro a _
      omega

/-- **Fusion Theorem (`BoundaryMorphism.toTau_identity`)**:
    Projecting `BoundaryMorphism.identity` onto `Tau` produces a correspondence
    relationally equivalent (in fact identical) to `Tau.id b`, and always accepted. -/
theorem BoundaryMorphism.toTau_identity_relEquiv (b : CompositeBoundary) :
    Tau.RelEquiv
      ((BoundaryMorphism.identity b.operands.length b.results.length).toTau b b)
      (Tau.id b) := by
  have hIn  := BoundaryMorphism.sideLinksAndDrops_replicate_one .input b.operands.length 0
  have hOut := BoundaryMorphism.sideLinksAndDrops_replicate_one .output b.results.length 0
  simp only [Nat.zero_add] at hIn hOut
  refine ⟨?_, ?_, ?_⟩
  · intro l
    simp only [BoundaryMorphism.toTau, BoundaryMorphism.identity, hIn, hOut, Tau.id,
      CompositeBoundary.ports, List.map_append, List.map_map]
    rfl
  · intro p
    simp [BoundaryMorphism.toTau, BoundaryMorphism.identity, hIn, hOut, Tau.id]
  · intro q
    simp [BoundaryMorphism.toTau, BoundaryMorphism.identity, hIn, hOut, Tau.id]

/-- Check whether `m` is the exact `1:1` same-type identity boundary mapping. -/
def BoundaryMorphism.isIdentity (m : BoundaryMorphism) (opCount resCount : Nat) : Bool :=
  !m.changesTypes &&
  m.targetOpDomains.isEmpty &&
  m.targetResDomains.isEmpty &&
  m.allowedAddedEffects.isEmpty &&
  !m.allowWeakerSpec &&
  m.operandArities == List.replicate opCount 1 &&
  m.resultArities == List.replicate resCount 1

/-- Declarative type-domain conversion rule (`sourceDomain ↦ targetDomain` for `1:1`, or
    `sourceDomain ↦ targetDomains` for `1:N` type unpacking such as `complex<f32> ↦ [f32, f32]`),
    forming the single first-class `TypeConverterSpec` (`τ`) shared across `GraphMorphism`,
    `checkGraphMorphism`, `ConversionTargetSpec`, structural signature conversion, and
    cast materialization. -/
structure TypeConversionRule where
  sourceDomain  : TermConstraint
  targetDomain  : TermConstraint
  targetDomains : List TermConstraint := []
  deriving BEq, Repr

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

/-- **First-Class Declarative `TypeConverterSpec` (`τ`)**:
    A single serializable, executable, and formally checkable type-conversion object shared
    across `GraphMorphism`, `checkGraphMorphism`, `ConversionTargetSpec`, structural
    signature conversion, and `UnrealizedConversionCast` materialization. -/
structure TypeConverterSpec where
  rules : List TypeConversionRule := []
  deriving BEq, Repr

/-- Identity `TypeConverterSpec` (`τ = id`, no rules). -/
def TypeConverterSpec.id : TypeConverterSpec := { rules := [] }

/-- Apply `τ` to a single source port domain `dom`, returning `(changed?, targetDomains)`:
    - If a rule in `τ.rules` matches `dom`, returns `(true, tgtDoms)`;
    - Otherwise keeps the port unchanged `(false, [dom])`. -/
def TypeConverterSpec.convertDomain (τ : TypeConverterSpec) (dom : TermConstraint) :
    Bool × List TermConstraint :=
  match matchTypeConversionMany τ.rules dom with
  | some tgtDoms => (true, tgtDoms)
  | none         => (false, [dom])

/-- Apply `τ` across a list of LHS operand or result port domains, inducing:
    - per-port arities (`operandArities` / `resultArities`),
    - per-port cast flags (`operandCastMask` / `resultCastMask`),
    - flattened target domains (`targetOpDomains` / `targetResDomains`),
    - whether any port changed type/arity (`anyChanged`). -/
def TypeConverterSpec.induceSide (τ : TypeConverterSpec) (srcDoms : List TermConstraint) :
    List Nat × List Bool × List TermConstraint × Bool :=
  srcDoms.foldl (fun (arities, mask, tgts, changed) d =>
    let (ch, tds) := τ.convertDomain d
    let domEntries := if ch then tds else [.any]
    (arities ++ [tds.length], mask ++ [ch], tgts ++ domEntries, changed || ch)) ([], [], [], false)

/-- Derive a complete `BoundaryMorphism` from a first-class `TypeConverterSpec` `τ`
    applied to the derived LHS operand/result port domains (`lhsOpDoms`, `lhsResDoms`). -/
def TypeConverterSpec.induceBoundary (τ : TypeConverterSpec)
    (lhsOpDoms lhsResDoms : List TermConstraint)
    (allowedAddedEffects : List EffectKind := []) (allowWeakerSpec : Bool := false) :
    BoundaryMorphism :=
  let (opAr, opMask, opTgts, opCh) := τ.induceSide lhsOpDoms
  let (resAr, resMask, resTgts, resCh) := τ.induceSide lhsResDoms
  let anyCh := opCh || resCh
  { operandArities      := opAr
    resultArities       := resAr
    changesTypes        := anyCh
    operandCastMask     := if anyCh then opMask else []
    resultCastMask      := if anyCh then resMask else []
    targetOpDomains     := if anyCh then opTgts else []
    targetResDomains    := if anyCh then resTgts else []
    allowedAddedEffects := allowedAddedEffects
    allowWeakerSpec     := allowWeakerSpec }

/-- Check that a manually specified `BoundaryMorphism` is consistent with a first-class
    `TypeConverterSpec` `τ` on every LHS operand/result port matched by `τ`. -/
def TypeConverterSpec.checkBoundaryConsistent (τ : TypeConverterSpec)
    (lhsOpDoms lhsResDoms : List TermConstraint) (b : BoundaryMorphism) :
    List RefinementViolation :=
  if τ.rules.isEmpty then []
  else
    let checkSide (kind : String) (srcDoms : List TermConstraint) (arities : List Nat) :
        List RefinementViolation :=
      (srcDoms.zip arities).zipIdx.filterMap fun ((d, ar), idx) =>
        match matchTypeConversionMany τ.rules d with
        | some tgtDoms =>
            if ar == tgtDoms.length then none
            else some { dimension := "type_converter",
                        message := s!"{kind} port {idx} arity ({ar}) disagrees with τ target arity ({tgtDoms.length})" }
        | none => none
    checkSide "operand" lhsOpDoms b.operandArities ++
    checkSide "result" lhsResDoms b.resultArities

/-- **Theorem (`TypeConverterSpec.induceBoundary` Soundness)**:
    Whenever `τ.rules = []` (`τ = id`) and no extra effects/spec-weakening are licensed,
    `τ.induceBoundary lhsOpDoms lhsResDoms` is identically `BoundaryMorphism.identity`. -/
theorem TypeConverterSpec.induceBoundary_id (lhsOpDoms lhsResDoms : List TermConstraint) :
    TypeConverterSpec.id.induceBoundary lhsOpDoms lhsResDoms =
      BoundaryMorphism.identity lhsOpDoms.length lhsResDoms.length := by
  have hstep : ∀ d, TypeConverterSpec.id.convertDomain d = (false, [d]) := by
    intro d; simp [TypeConverterSpec.convertDomain, TypeConverterSpec.id, matchTypeConversionMany]
  have hfold : ∀ (ds : List TermConstraint) (a : List Nat) (m : List Bool) (t : List TermConstraint),
      ds.foldl (fun (arities, mask, tgts, changed) d =>
        let (ch, tds) := TypeConverterSpec.id.convertDomain d
        let domEntries := if ch then tds else [.any]
        (arities ++ [tds.length], mask ++ [ch], tgts ++ domEntries, changed || ch)) (a, m, t, false) =
      (a ++ List.replicate ds.length 1, m ++ List.replicate ds.length false, t ++ List.replicate ds.length .any, false) := by
    intro ds
    induction ds with
    | nil => intro a m t; simp
    | cons d rest ih =>
        intro a m t
        rw [List.foldl_cons]
        have h1 :
            (let (ch, tds) := TypeConverterSpec.id.convertDomain d
             let domEntries := if ch then tds else [.any]
             (a ++ [tds.length], m ++ [ch], t ++ domEntries, false || ch)) =
            (a ++ [1], m ++ [false], t ++ [.any], false) := by
          rw [hstep d]; rfl
        change rest.foldl _ (let (ch, tds) := TypeConverterSpec.id.convertDomain d
             let domEntries := if ch then tds else [.any]
             (a ++ [tds.length], m ++ [ch], t ++ domEntries, false || ch)) = _
        rw [h1, ih]
        simp [List.replicate_succ, List.append_assoc]
  unfold TypeConverterSpec.induceBoundary TypeConverterSpec.induceSide BoundaryMorphism.identity
  rw [hfold lhsOpDoms [] [] [], hfold lhsResDoms [] [] []]
  simp

/-- A unified `Graph₁ ⟹_τ Graph₂` morphism unifying:
    - `Op ↔ Graph` (mutual refinement with identity boundary),
    - `Graph ⟹ Graph` (local rewrite/canonicalization with identity boundary),
    - `Graph ⟹_τ Graph` (multi-level Dialect/Type Conversion with `1:1`, `1:N`, or `0:1` expansion).
    When `typeConverter? = some τ` is attached, `τ` directly drives boundary derivation
    (if `boundary.operandArities`/`resultArities` are omitted) and consistency checking! -/
structure GraphMorphism where
  name           : String
  lhs            : CompositeDef
  rhs            : CompositeDef
  boundary       : BoundaryMorphism
  typeConverter? : Option TypeConverterSpec := none
  rounds         : Nat := 8
  propTransforms : List PropTransform := []
  deriving Repr

/-- Resolve the effective `BoundaryMorphism` for `gm`: if `gm.typeConverter? = some τ`
    and explicit arities were not manually provided, derive the boundary directly from `τ`
    applied to `dL`'s derived operand/result port domains. -/
def GraphMorphism.effectiveBoundary (gm : GraphMorphism) (dL : DerivedComposite) :
    BoundaryMorphism :=
  match gm.typeConverter? with
  | some τ =>
      if gm.boundary.operandArities.isEmpty && gm.boundary.resultArities.isEmpty && !τ.rules.isEmpty then
        let lhsOpDoms  := dL.schema.operands.map fun s => (s.elemVar?.map (lookupPortDomain dL.schema.formula.core)).getD .any
        let lhsResDoms := dL.schema.results.map  fun s => (s.elemVar?.map (lookupPortDomain dL.schema.formula.core)).getD .any
        τ.induceBoundary lhsOpDoms lhsResDoms gm.boundary.allowedAddedEffects gm.boundary.allowWeakerSpec
      else gm.boundary
  | none => gm.boundary

/-- Structured verification report for a `GraphMorphism`. -/
structure GraphMorphismReport where
  valid       : Bool
  verdict     : Verdict := .accept
  isIdentity  : Bool
  lhsWF       : Bool
  rhsWF       : Bool
  lhsUnsat    : Bool
  rhsUnsat    : Bool
  violations  : List RefinementViolation
  deriving Repr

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
      (full 7-family + port-domain + cross-port relational refinement).
    - For general `1:1` cross-type, `1:N`, or `0:1` boundaries, enforces deep WF, satisfiability,
      boundary arity conservation (`sum operandArities = rhs.operands.length`,
      `sum resultArities = rhs.results.length`), `IsolatedFromAbove`, effect accounting
      (only explicitly licensed `allowedAddedEffects`), speculatability, and certified
      `targetOpDomains`/`targetResDomains` via `portDomainRefines`. -/
def checkGraphMorphism (gm : GraphMorphism) : GraphMorphismReport :=
  let dL := deriveComposite gm.lhs gm.rounds
  let dR := deriveComposite gm.rhs gm.rounds
  let effB := gm.effectiveBoundary dL
  if effB.isIdentity dL.schema.operands.length dL.schema.results.length then
    let rep := checkGraphRewrite { name := gm.name, lhs := gm.lhs, rhs := gm.rhs, rounds := gm.rounds }
    { valid      := rep.valid
      verdict    := rep.verdict
      isIdentity := true
      lhsWF      := rep.lhsWF
      rhsWF      := rep.rhsWF
      lhsUnsat   := rep.lhsUnsat
      rhsUnsat   := rep.rhsUnsat
      violations := rep.refinement.violations }
  else
    let lhsWF := checkCompositeWF gm.lhs
    let rhsWF := checkCompositeWF gm.rhs
    let opLenOk  := effB.operandArities.length == dL.schema.operands.length
    let opSumOk  := effB.operandArities.sum == dR.schema.operands.length
    let resLenOk := effB.resultArities.length == dL.schema.results.length
    let resSumOk := effB.resultArities.sum == dR.schema.results.length
    let tauVerd  := (effB.toTau gm.lhs.boundary gm.rhs.boundary).verdict
    let tauOk    := tauVerd == .accept
    let isoOk    := !(dL.schema.mechanisms.placement.isolatedFromAbove && !dR.schema.mechanisms.placement.isolatedFromAbove)
    let effOk    := effectSetSubsumesWithAllowed dR.schema.mechanisms.effect.effects
                      dL.schema.mechanisms.effect.effects effB.allowedAddedEffects
    let specOk   := effB.allowWeakerSpec ||
                      specLe dL.schema.mechanisms.effect.speculatability dR.schema.mechanisms.effect.speculatability
    let opDomViols  := checkTargetDomains dR.schema.formula.core dR.schema.operands effB.targetOpDomains "operand"
    let resDomViols := checkTargetDomains dR.schema.formula.core dR.schema.results effB.targetResDomains "result"
    let tcViols :=
      match gm.typeConverter? with
      | some τ =>
          let lhsOpDoms  := dL.schema.operands.map fun s => (s.elemVar?.map (lookupPortDomain dL.schema.formula.core)).getD .any
          let lhsResDoms := dL.schema.results.map  fun s => (s.elemVar?.map (lookupPortDomain dL.schema.formula.core)).getD .any
          τ.checkBoundaryConsistent lhsOpDoms lhsResDoms effB
      | none => []
    let viols : List RefinementViolation :=
      (if opLenOk then [] else [{ dimension := "boundary", message := "operandArities length mismatch with LHS" }]) ++
      (if opSumOk then [] else [{ dimension := "boundary", message := "sum(operandArities) mismatch with RHS operands" }]) ++
      (if resLenOk then [] else [{ dimension := "boundary", message := "resultArities length mismatch with LHS" }]) ++
      (if resSumOk then [] else [{ dimension := "boundary", message := "sum(resultArities) mismatch with RHS results" }]) ++
      (if tauOk then [] else [{ dimension := "tau", message := "BoundaryMorphism does not induce an accepted relational Tau correspondence" }]) ++
      (if isoOk then [] else [{ dimension := "placement", message := "RHS loses IsolatedFromAbove" }]) ++
      (if effOk then [] else [{ dimension := "effect", message := "RHS introduces unlicensed memory effects beyond LHS" }]) ++
      (if specOk then [] else [{ dimension := "speculatability", message := "RHS weakens speculatability" }]) ++
      opDomViols ++ resDomViols ++ tcViols
    let ok := lhsWF && rhsWF && !dL.unsat && !dR.unsat && viols.isEmpty
    let unaccountedOpaques := dR.schema.formula.opaques.filter (fun o => !dL.schema.formula.opaques.contains o)
    let verd : Verdict :=
      if !ok then .reject
      else if !unaccountedOpaques.isEmpty then .unknown
      else .accept
    { valid      := ok
      verdict    := verd
      isIdentity := false
      lhsWF      := lhsWF
      rhsWF      := rhsWF
      lhsUnsat   := dL.unsat
      rhsUnsat   := dR.unsat
      violations := viols }

theorem checkGraphMorphism_verdict_reject_iff (gm : GraphMorphism) :
    (checkGraphMorphism gm).verdict = .reject ↔ (checkGraphMorphism gm).valid = false := by
  unfold checkGraphMorphism
  dsimp only
  split
  · exact checkGraphRewrite_verdict_reject_iff _
  · dsimp only
    cases hok : (checkCompositeWF gm.lhs && checkCompositeWF gm.rhs &&
        !(deriveComposite gm.lhs gm.rounds).unsat &&
        !(deriveComposite gm.rhs gm.rounds).unsat && _) <;>
    simp
    split <;> simp

theorem checkGraphMorphism_verdict_accept_valid (gm : GraphMorphism)
    (hacc : (checkGraphMorphism gm).verdict = .accept) :
    (checkGraphMorphism gm).valid = true := by
  cases hv : (checkGraphMorphism gm).valid with
  | true => rfl
  | false =>
      have hrej := (checkGraphMorphism_verdict_reject_iff gm).mpr hv
      rw [hacc] at hrej
      cases hrej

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
  simp [checkGraphMorphism, GraphMorphism.effectiveBoundary, BoundaryMorphism.isIdentity, BoundaryMorphism.identity, checkGraphRewrite]

/-- **Theorem 9b (Unified `GraphMorphism` Soundness across `1:1`, `1:N`, and `0:1`)**:
    Whenever `checkGraphMorphism gm` succeeds, both `lhs` and `rhs` are deeply well-formed,
    `IsolatedFromAbove` is preserved or strengthened, and whenever no extra effects or
    speculatability weakening are licensed, `Pure` is preserved or strengthened. -/
theorem checkGraphMorphism_sound (gm : GraphMorphism)
    (hok : (checkGraphMorphism gm).valid = true) :
    let dL := deriveComposite gm.lhs gm.rounds
    let dR := deriveComposite gm.rhs gm.rounds
    let effB := gm.effectiveBoundary dL
    (checkCompositeWF gm.lhs = true ∧ checkCompositeWF gm.rhs = true) ∧
    (effB.allowedAddedEffects = [] → effB.allowWeakerSpec = false →
      dL.schema.mechanisms.isPure = true → dR.schema.mechanisms.isPure = true) ∧
    (dL.schema.mechanisms.placement.isolatedFromAbove = true →
      dR.schema.mechanisms.placement.isolatedFromAbove = true) := by
  dsimp only
  unfold checkGraphMorphism at hok
  cases hid : (gm.effectiveBoundary (deriveComposite gm.lhs gm.rounds)).isIdentity
      (deriveComposite gm.lhs gm.rounds).schema.operands.length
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
      have hiso := hviols.1.1.1.1.1.2
      have heff := hviols.1.1.1.1.2
      have hspec := hviols.1.1.1.2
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
    OR explicitly licensed in `(gm.effectiveBoundary dL).allowedAddedEffects`. No unlicensed side effect
    (e.g., an undeclared `MemWrite` or `MemFree`) can sneak past certification! -/
theorem checkGraphMorphism_effects_sound (gm : GraphMorphism)
    (hok : (checkGraphMorphism gm).valid = true)
    (lEffs rEffs : List EffectInstance)
    (hL : (deriveComposite gm.lhs gm.rounds).schema.mechanisms.effect.effects = .known lEffs)
    (hR : (deriveComposite gm.rhs gm.rounds).schema.mechanisms.effect.effects = .known rEffs) :
    ∀ e ∈ rEffs, e ∈ lEffs ∨ e.kind ∈ (gm.effectiveBoundary (deriveComposite gm.lhs gm.rounds)).allowedAddedEffects := by
  unfold checkGraphMorphism at hok
  cases hid : (gm.effectiveBoundary (deriveComposite gm.lhs gm.rounds)).isIdentity
      (deriveComposite gm.lhs gm.rounds).schema.operands.length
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
      have heff := hok.2.1.1.1.1.2
      have heffT : effectSetSubsumesWithAllowed (deriveComposite gm.rhs gm.rounds).schema.mechanisms.effect.effects
          (deriveComposite gm.lhs gm.rounds).schema.mechanisms.effect.effects
          (gm.effectiveBoundary (deriveComposite gm.lhs gm.rounds)).allowedAddedEffects = true := by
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
    let dL := deriveComposite gm.lhs gm.rounds
    let dR := deriveComposite gm.rhs gm.rounds
    let effB := gm.effectiveBoundary dL
    (∀ slot tgtDom dv,
      (slot, tgtDom) ∈ dR.schema.operands.zip effB.targetOpDomains →
      slot.elemVar? = some dv →
      ∀ ρ, satCore ρ dR.schema.formula.core →
        ∃ ρ', ρ'.tVal = ρ.tVal ∧ ρ'.rVal = ρ.rVal ∧ satTermC ρ' (ρ.tVal dv) tgtDom) ∧
    (∀ slot tgtDom dv,
      (slot, tgtDom) ∈ dR.schema.results.zip effB.targetResDomains →
      slot.elemVar? = some dv →
      ∀ ρ, satCore ρ dR.schema.formula.core →
        ∃ ρ', ρ'.tVal = ρ.tVal ∧ ρ'.rVal = ρ.rVal ∧ satTermC ρ' (ρ.tVal dv) tgtDom) := by
  dsimp only
  unfold checkGraphMorphism at hok
  cases hid : (gm.effectiveBoundary (deriveComposite gm.lhs gm.rounds)).isIdentity
      (deriveComposite gm.lhs gm.rounds).schema.operands.length
      (deriveComposite gm.lhs gm.rounds).schema.results.length with
  | true =>
      unfold BoundaryMorphism.isIdentity at hid
      simp only [Bool.and_eq_true, List.isEmpty_iff] at hid
      have h1 : (gm.effectiveBoundary (deriveComposite gm.lhs gm.rounds)).targetOpDomains = [] := hid.1.1.1.1.1.2
      have h2 : (gm.effectiveBoundary (deriveComposite gm.lhs gm.rounds)).targetResDomains = [] := hid.1.1.1.1.2
      rw [h1, h2]
      constructor <;> (intro _ _ _ hm; simp at hm)
  | false =>
      simp only [hid, Bool.false_eq_true, ↓reduceIte] at hok
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff, List.append_eq_nil_iff] at hok
      exact ⟨checkTargetDomains_nil_sound _ _ _ _ hok.2.1.1.2,
             checkTargetDomains_nil_sound _ _ _ _ hok.2.1.2⟩

-- ============================================================================
-- 5. Outer-Context Refinement Composition (`C[LHS] ↦ C[RHS]`)
-- ============================================================================

/-- An arbitrary outer MLIR `CompositeDef` with a single contiguous node-list hole `[·]`
    inside one block: `preBlocks ++ [⟨bid, bargs, preNodes ++ [·] ++ postNodes⟩] ++ postBlocks`. -/
structure BlockContext where
  host       : CompositeDef
  preBlocks  : List IRBlock
  blockId    : BlockId
  blockArgs  : List ValueId
  preNodes   : List IRNode
  postNodes  : List IRNode
  postBlocks : List IRBlock
  deriving Repr

/-- Plug a node sequence `hole` into `BlockContext` to obtain `C[hole]`. -/
def BlockContext.plug (ctx : BlockContext) (hole : List IRNode) : CompositeDef :=
  let blk : IRBlock :=
    { id := ctx.blockId, args := ctx.blockArgs, nodes := ctx.preNodes ++ hole ++ ctx.postNodes }
  { ctx.host with
    body := { ctx.host.body with blocks := ctx.preBlocks ++ [blk] ++ ctx.postBlocks } }

/-- All SSA values defined at the top level of a node list. -/
def nodesTopLevelDefined (ns : List IRNode) : List ValueId :=
  ns.foldl (fun acc n => acc ++ nodeAllResults n) []

private theorem union_eq_known_nil_iff (a b : EffectSet) :
    EffectSet.union a b = .known [] ↔ a = .known [] ∧ b = .known [] := by
  cases a with
  | unknown => simp [EffectSet.union]
  | known xs =>
      cases b with
      | unknown => simp [EffectSet.union]
      | known ys =>
          simp only [EffectSet.union, EffectSet.known.injEq, List.append_eq_nil_iff]
          constructor
          · rintro ⟨rfl, hys⟩
            refine ⟨rfl, ?_⟩
            cases ys with
            | nil => rfl
            | cons y rest => simp at hys
          · rintro ⟨rfl, rfl⟩
            simp

private theorem effectiveEffectsNodes_append_nil_iff (xs ys : List IRNode) :
    effectiveEffectsNodes (xs ++ ys) = .known [] ↔
      effectiveEffectsNodes xs = .known [] ∧ effectiveEffectsNodes ys = .known [] := by
  induction xs with
  | nil =>
      simp [effectiveEffectsNodes, EffectSet.empty]
  | cons x rest ih =>
      simp only [List.cons_append, effectiveEffectsNodes, union_eq_known_nil_iff, ih]
      exact ⟨fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩, fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩⟩

private theorem effectiveEffectsBlocks_append_nil_iff (bs₁ bs₂ : List IRBlock) :
    effectiveEffectsBlocks (bs₁ ++ bs₂) = .known [] ↔
      effectiveEffectsBlocks bs₁ = .known [] ∧ effectiveEffectsBlocks bs₂ = .known [] := by
  induction bs₁ with
  | nil =>
      simp [effectiveEffectsBlocks, EffectSet.empty]
  | cons b rest ih =>
      cases b
      simp only [List.cons_append, effectiveEffectsBlocks, union_eq_known_nil_iff, ih]
      exact ⟨fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩, fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩⟩

private theorem effectiveSpecNodes_append_always_iff (xs ys : List IRNode) :
    effectiveSpecNodes (xs ++ ys) = .always ↔
      effectiveSpecNodes xs = .always ∧ effectiveSpecNodes ys = .always := by
  induction xs with
  | nil =>
      simp [effectiveSpecNodes]
  | cons x rest ih =>
      simp only [List.cons_append, effectiveSpecNodes, Speculatability.meet_eq_always_iff, ih]
      exact ⟨fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩, fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩⟩

private theorem effectiveSpecBlocks_append_always_iff (bs₁ bs₂ : List IRBlock) :
    effectiveSpecBlocks (bs₁ ++ bs₂) = .always ↔
      effectiveSpecBlocks bs₁ = .always ∧ effectiveSpecBlocks bs₂ = .always := by
  induction bs₁ with
  | nil =>
      simp [effectiveSpecBlocks]
  | cons b rest ih =>
      cases b
      simp only [List.cons_append, effectiveSpecBlocks, Speculatability.meet_eq_always_iff, ih]
      exact ⟨fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩, fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩⟩

/-- **Theorem 25 (Algebraic Outer-Context Purity Preservation)**:
    For ANY outer `BlockContext` (arbitrary surrounding blocks and sibling ops),
    ANY local replacement `lhsNodes ↦ rhsNodes` that preserves zero raw effects and
    `.always` speculatability, and ANY `rounds`:
    if `C[lhsNodes]` has zero raw effects and `.always` speculatability, then
    `deriveComposite C[rhsNodes]` is algebraically guaranteed `isPure = true` —
    purely from the compositional laws of `EffectSet` and `Speculatability.meet`,
    WITHOUT appealing to any runtime WF guard. -/
theorem context_plug_preserves_pure (ctx : BlockContext)
    (lhsNodes rhsNodes : List IRNode) (rounds : Nat := 8)
    (heff_local : effectiveEffectsNodes lhsNodes = .known [] → effectiveEffectsNodes rhsNodes = .known [])
    (hspec_local : effectiveSpecNodes lhsNodes = .always → effectiveSpecNodes rhsNodes = .always)
    (hraw_eff : effectiveEffectsRegion (ctx.plug lhsNodes).body = .known [])
    (hraw_spec : effectiveSpecRegion (ctx.plug lhsNodes).body = .always) :
    (deriveComposite (ctx.plug lhsNodes) rounds).schema.mechanisms.isPure = true ∧
    (deriveComposite (ctx.plug rhsNodes) rounds).schema.mechanisms.isPure = true := by
  have heff_r : effectiveEffectsRegion (ctx.plug rhsNodes).body = .known [] := by
    simp only [BlockContext.plug, effectiveEffectsRegion,
      effectiveEffectsBlocks_append_nil_iff, effectiveEffectsBlocks,
      union_eq_known_nil_iff, effectiveEffectsNodes_append_nil_iff, EffectSet.empty] at hraw_eff ⊢
    rcases hraw_eff with ⟨⟨hpreB, ⟨⟨hpreN, hlhsN⟩, hpostN⟩, _⟩, hpostB⟩
    exact ⟨⟨hpreB, ⟨⟨hpreN, heff_local hlhsN⟩, hpostN⟩, trivial⟩, hpostB⟩
  have hspec_r : effectiveSpecRegion (ctx.plug rhsNodes).body = .always := by
    simp only [BlockContext.plug, effectiveSpecRegion,
      effectiveSpecBlocks_append_always_iff, effectiveSpecBlocks,
      Speculatability.meet_eq_always_iff, effectiveSpecNodes_append_always_iff] at hraw_spec ⊢
    rcases hraw_spec with ⟨⟨hpreB, ⟨⟨hpreN, hlhsN⟩, hpostN⟩, _⟩, hpostB⟩
    exact ⟨⟨hpreB, ⟨⟨hpreN, hspec_local hlhsN⟩, hpostN⟩, trivial⟩, hpostB⟩
  constructor
  · simp [deriveComposite, Mechanisms.isPure, EffectMech.isPure, hraw_eff, hraw_spec,
      eliminateLocalEffects, EffectSet.isEmpty]
  · simp [deriveComposite, Mechanisms.isPure, EffectMech.isPure, heff_r, hspec_r,
      eliminateLocalEffects, EffectSet.isEmpty]

private theorem listUnion_eq_nil_iff (a b : List ValueId) :
    a ∪ b = [] ↔ a = [] ∧ b = [] := by
  constructor
  · intro h
    constructor
    · cases a with
      | nil => rfl
      | cons x xs =>
          have : x ∈ (x :: xs) ∪ b := List.mem_union_iff.mpr (Or.inl (by simp))
          rw [h] at this; cases this
    · cases b with
      | nil => rfl
      | cons y ys =>
          have : y ∈ a ∪ (y :: ys) := List.mem_union_iff.mpr (Or.inr (by simp))
          rw [h] at this; cases this
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem collectFreeCapturesNodes_append_nil_iff (inScope : List ValueId)
    (xs ys : List IRNode) :
    collectFreeCapturesNodes inScope (xs ++ ys) = [] ↔
      collectFreeCapturesNodes inScope xs = [] ∧ collectFreeCapturesNodes inScope ys = [] := by
  induction xs with
  | nil => simp [collectFreeCapturesNodes]
  | cons x rest ih =>
      simp only [List.cons_append, collectFreeCapturesNodes, listUnion_eq_nil_iff, ih]
      exact ⟨fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩, fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩⟩

private theorem collectFreeCapturesBlocks_append_nil_iff (inScope : List ValueId)
    (bs₁ bs₂ : List IRBlock) :
    collectFreeCapturesBlocks inScope (bs₁ ++ bs₂) = [] ↔
      collectFreeCapturesBlocks inScope bs₁ = [] ∧ collectFreeCapturesBlocks inScope bs₂ = [] := by
  induction bs₁ with
  | nil => simp [collectFreeCapturesBlocks]
  | cons b rest ih =>
      cases b
      simp only [List.cons_append, collectFreeCapturesBlocks, List.append_eq_nil_iff, ih]
      exact ⟨fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩, fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩⟩

private theorem filter_not_contains_nil_mono {xs s₁ s₂ : List ValueId}
    (hsub : ∀ v, v ∈ s₁ → v ∈ s₂)
    (h : xs.filter (fun v => !s₁.contains v) = []) :
    xs.filter (fun v => !s₂.contains v) = [] := by
  rw [List.filter_eq_nil_iff] at h ⊢
  intro v hv
  have h1 := h v hv
  simp only [Bool.not_eq_true'] at h1 ⊢
  cases hc : s₂.contains v with
  | true => simp
  | false =>
      have hmem1 : v ∈ s₁ := by
        cases hc1 : s₁.contains v with
        | true => exact List.contains_iff_mem.mp hc1
        | false => rw [hc1] at h1; simp at h1
      have hmem2 : v ∈ s₂ := hsub v hmem1
      have : s₂.contains v = true := List.contains_iff_mem.mpr hmem2
      rw [this] at hc
      cases hc

mutual
private theorem collectFreeCapturesRegion_nil_mono (s₁ s₂ : List ValueId) (r : IRRegion)
    (hsub : ∀ v, v ∈ s₁ → v ∈ s₂)
    (h : collectFreeCapturesRegion s₁ r = []) :
    collectFreeCapturesRegion s₂ r = [] := by
  unfold collectFreeCapturesRegion at h ⊢
  apply collectFreeCapturesBlocks_nil_mono (s₁ ++ regionTopLevelDefined r) (s₂ ++ regionTopLevelDefined r) r.blocks
  · intro v hv
    rcases List.mem_append.mp hv with hv1 | hv2
    · exact List.mem_append_left _ (hsub v hv1)
    · exact List.mem_append_right _ hv2
  · exact h
termination_by sizeOf r

private theorem collectFreeCapturesBlocks_nil_mono (s₁ s₂ : List ValueId) :
    ∀ (bs : List IRBlock),
      (∀ v, v ∈ s₁ → v ∈ s₂) →
      collectFreeCapturesBlocks s₁ bs = [] →
      collectFreeCapturesBlocks s₂ bs = []
  | [], _, _ => by simp [collectFreeCapturesBlocks]
  | ⟨bid, bargs, nodes⟩ :: bs, hsub, h => by
      simp only [collectFreeCapturesBlocks, List.append_eq_nil_iff] at h ⊢
      exact ⟨collectFreeCapturesNodes_nil_mono s₁ s₂ nodes hsub h.1,
             collectFreeCapturesBlocks_nil_mono s₁ s₂ bs hsub h.2⟩
termination_by bs => sizeOf bs

private theorem collectFreeCapturesNodes_nil_mono (s₁ s₂ : List ValueId) :
    ∀ (ns : List IRNode),
      (∀ v, v ∈ s₁ → v ∈ s₂) →
      collectFreeCapturesNodes s₁ ns = [] →
      collectFreeCapturesNodes s₂ ns = []
  | [], _, _ => by simp [collectFreeCapturesNodes]
  | n :: ns, hsub, h => by
      have := n.sizeOf_regions_lt
      simp only [collectFreeCapturesNodes, listUnion_eq_nil_iff] at h ⊢
      refine ⟨⟨filter_not_contains_nil_mono hsub h.1.1, ?_⟩,
              collectFreeCapturesNodes_nil_mono s₁ s₂ ns hsub h.2⟩
      cases hiso : n.schema.mechanisms.placement.isolatedFromAbove with
      | true =>
          simp only [hiso, ↓reduceIte] at h ⊢
          exact h.1.2
      | false =>
          simp only [hiso, Bool.false_eq_true, ↓reduceIte] at h ⊢
          exact collectFreeCapturesRegions_nil_mono s₁ s₂ n.regions hsub h.1.2
termination_by ns => sizeOf ns

private theorem collectFreeCapturesRegions_nil_mono (s₁ s₂ : List ValueId) :
    ∀ (rs : List IRRegion),
      (∀ v, v ∈ s₁ → v ∈ s₂) →
      collectFreeCapturesRegions s₁ rs = [] →
      collectFreeCapturesRegions s₂ rs = []
  | [], _, _ => by simp [collectFreeCapturesRegions]
  | r :: rs, hsub, h => by
      simp only [collectFreeCapturesRegions, listUnion_eq_nil_iff] at h ⊢
      exact ⟨collectFreeCapturesRegion_nil_mono s₁ s₂ r hsub h.1,
             collectFreeCapturesRegions_nil_mono s₁ s₂ rs hsub h.2⟩
termination_by rs => sizeOf rs
end

private theorem foldl_append_nodes_eq (acc : List ValueId) (ns : List IRNode) :
    ns.foldl (fun a n => a ++ nodeAllResults n) acc = acc ++ nodesTopLevelDefined ns := by
  unfold nodesTopLevelDefined
  induction ns generalizing acc with
  | nil => simp
  | cons n rest ih =>
      simp only [List.foldl_cons, List.nil_append]
      rw [ih (acc ++ nodeAllResults n), ih (nodeAllResults n), List.append_assoc]

private theorem foldl_append_blocks_eq (acc : List ValueId) (bs : List IRBlock) :
    bs.foldl (fun a b => a ++ b.args ++ b.nodes.foldl (fun a2 n => a2 ++ nodeAllResults n) []) acc =
      acc ++ bs.foldl (fun a b => a ++ b.args ++ b.nodes.foldl (fun a2 n => a2 ++ nodeAllResults n) []) [] := by
  induction bs generalizing acc with
  | nil => simp
  | cons b rest ih =>
      simp only [List.foldl_cons, List.nil_append]
      rw [ih (acc ++ b.args ++ b.nodes.foldl (fun a2 n => a2 ++ nodeAllResults n) []),
          ih (b.args ++ b.nodes.foldl (fun a2 n => a2 ++ nodeAllResults n) [])]
      simp [List.append_assoc]

private theorem regionTopLevelDefined_plug_subset (ctx : BlockContext)
    (lhsNodes rhsNodes : List IRNode)
    (hdef : ∀ v, v ∈ nodesTopLevelDefined lhsNodes → v ∈ nodesTopLevelDefined rhsNodes) :
    ∀ v, v ∈ regionTopLevelDefined (ctx.plug lhsNodes).body →
         v ∈ regionTopLevelDefined (ctx.plug rhsNodes).body := by
  intro v hv
  unfold BlockContext.plug regionTopLevelDefined at hv ⊢
  simp only [List.foldl_append, List.foldl_cons, List.foldl_nil] at hv ⊢
  rw [foldl_append_blocks_eq] at hv ⊢
  rw [foldl_append_nodes_eq, foldl_append_nodes_eq] at hv ⊢
  simp only [List.mem_append] at hv ⊢
  rcases hv with (((h1 | h2) | ((h3 | h4) | h5)) | h6)
  · exact Or.inl (Or.inl (Or.inl h1))
  · exact Or.inl (Or.inl (Or.inr h2))
  · exact Or.inl (Or.inr (Or.inl (Or.inl h3)))
  · exact Or.inl (Or.inr (Or.inl (Or.inr (hdef v h4))))
  · exact Or.inl (Or.inr (Or.inr h5))
  · exact Or.inr h6

/-- **Theorem 26 (Algebraic Outer-Context `IsolatedFromAbove` Preservation)**:
    For ANY outer `BlockContext` (arbitrary surrounding blocks and sibling ops),
    ANY local replacement `lhsNodes ↦ rhsNodes` that preserves all top-level defined
    SSA values of `lhsNodes` and introduces no free captures outside the plugged scope,
    and ANY `rounds`:
    if `deriveComposite C[lhsNodes]` is `IsolatedFromAbove`, then
    `deriveComposite C[rhsNodes]` is ALSO algebraically guaranteed `IsolatedFromAbove`! -/
theorem context_plug_preserves_isolatedFromAbove (ctx : BlockContext)
    (lhsNodes rhsNodes : List IRNode) (rounds : Nat := 8)
    (hdef : ∀ v, v ∈ nodesTopLevelDefined lhsNodes → v ∈ nodesTopLevelDefined rhsNodes)
    (hcap_rhs :
      let boundInputs := ctx.host.boundary.operands.foldl (fun acc (_, vs) => acc ++ vs) []
      collectFreeCapturesNodes (boundInputs ++ regionTopLevelDefined (ctx.plug rhsNodes).body) rhsNodes = [])
    (hiso : (deriveComposite (ctx.plug lhsNodes) rounds).schema.mechanisms.placement.isolatedFromAbove = true) :
    (deriveComposite (ctx.plug rhsNodes) rounds).schema.mechanisms.placement.isolatedFromAbove = true := by
  let boundInputs := ctx.host.boundary.operands.foldl (fun acc (_, vs) => acc ++ vs) []
  let scopeL := boundInputs ++ regionTopLevelDefined (ctx.plug lhsNodes).body
  let scopeR := boundInputs ++ regionTopLevelDefined (ctx.plug rhsNodes).body
  have hsub : ∀ v, v ∈ scopeL → v ∈ scopeR := by
    intro v hv
    rcases List.mem_append.mp hv with hv1 | hv2
    · exact List.mem_append_left _ hv1
    · exact List.mem_append_right _ (regionTopLevelDefined_plug_subset ctx lhsNodes rhsNodes hdef v hv2)
  have hlhs_nil : collectFreeCapturesRegion boundInputs (ctx.plug lhsNodes).body = [] := by
    simp only [deriveComposite, List.isEmpty_iff] at hiso
    exact hiso
  have hlhs_blks : collectFreeCapturesBlocks scopeL (ctx.plug lhsNodes).body.blocks = [] := by
    unfold collectFreeCapturesRegion at hlhs_nil
    exact hlhs_nil
  simp only [BlockContext.plug, collectFreeCapturesBlocks_append_nil_iff,
    collectFreeCapturesBlocks, List.append_eq_nil_iff,
    collectFreeCapturesNodes_append_nil_iff] at hlhs_blks
  rcases hlhs_blks with ⟨⟨hpreB, ⟨⟨hpreN, _⟩, hpostN⟩, _⟩, hpostB⟩
  have hrhs_blks : collectFreeCapturesBlocks scopeR (ctx.plug rhsNodes).body.blocks = [] := by
    simp only [BlockContext.plug, collectFreeCapturesBlocks_append_nil_iff,
      collectFreeCapturesBlocks, List.append_eq_nil_iff,
      collectFreeCapturesNodes_append_nil_iff]
    exact ⟨⟨collectFreeCapturesBlocks_nil_mono scopeL scopeR ctx.preBlocks hsub hpreB,
            ⟨⟨collectFreeCapturesNodes_nil_mono scopeL scopeR ctx.preNodes hsub hpreN,
              hcap_rhs⟩,
             collectFreeCapturesNodes_nil_mono scopeL scopeR ctx.postNodes hsub hpostN⟩,
            trivial⟩,
           collectFreeCapturesBlocks_nil_mono scopeL scopeR ctx.postBlocks hsub hpostB⟩
  simp only [deriveComposite, List.isEmpty_iff]
  unfold collectFreeCapturesRegion
  exact hrhs_blks

/-- **Theorem 27 (Unified Outer-Context Mechanism Refinement Composition)**:
    For ANY outer `BlockContext`, replacing `lhsNodes` with `rhsNodes` under local
    purity-refinement and capture-free boundary-definition preservation algebraically
    preserves BOTH `Pure` and `IsolatedFromAbove` in `deriveComposite`, independent
    of any runtime WF check. -/
theorem context_plug_refines_mechanisms (ctx : BlockContext)
    (lhsNodes rhsNodes : List IRNode) (rounds : Nat := 8)
    (heff_local : effectiveEffectsNodes lhsNodes = .known [] → effectiveEffectsNodes rhsNodes = .known [])
    (hspec_local : effectiveSpecNodes lhsNodes = .always → effectiveSpecNodes rhsNodes = .always)
    (hdef : ∀ v, v ∈ nodesTopLevelDefined lhsNodes → v ∈ nodesTopLevelDefined rhsNodes)
    (hcap_rhs :
      let boundInputs := ctx.host.boundary.operands.foldl (fun acc (_, vs) => acc ++ vs) []
      collectFreeCapturesNodes (boundInputs ++ regionTopLevelDefined (ctx.plug rhsNodes).body) rhsNodes = []) :
    ((effectiveEffectsRegion (ctx.plug lhsNodes).body = .known [] ∧
      effectiveSpecRegion (ctx.plug lhsNodes).body = .always) →
      (deriveComposite (ctx.plug rhsNodes) rounds).schema.mechanisms.isPure = true) ∧
    ((deriveComposite (ctx.plug lhsNodes) rounds).schema.mechanisms.placement.isolatedFromAbove = true →
      (deriveComposite (ctx.plug rhsNodes) rounds).schema.mechanisms.placement.isolatedFromAbove = true) := by
  refine ⟨fun ⟨heff, hspec⟩ => (context_plug_preserves_pure ctx lhsNodes rhsNodes rounds heff_local hspec_local heff hspec).2,
          fun hiso => context_plug_preserves_isolatedFromAbove ctx lhsNodes rhsNodes rounds hdef hcap_rhs hiso⟩

private theorem formula_append_accepts_iff (𝒪 : ExtOracle) (ρ : Env) (f₁ f₂ : Formula) :
    (Formula.append f₁ f₂).Accepts 𝒪 ρ ↔ f₁.Accepts 𝒪 ρ ∧ f₂.Accepts 𝒪 ρ := by
  simp only [Formula.Accepts, Formula.append, satCore, List.mem_append, evalOpaques_append_true]
  constructor
  · rintro ⟨hcore, ho1, ho2⟩
    exact ⟨⟨fun c hc => hcore c (Or.inl hc), ho1⟩, ⟨fun c hc => hcore c (Or.inr hc), ho2⟩⟩
  · rintro ⟨⟨hc1, ho1⟩, ⟨hc2, ho2⟩⟩
    refine ⟨fun c hc => ?_, ho1, ho2⟩
    rcases hc with h1 | h2
    · exact hc1 c h1
    · exact hc2 c h2

private theorem nodesFormula_append_accepts_iff (𝒪 : ExtOracle) (ρ : Env) (xs ys : List IRNode) :
    (nodesFormula (xs ++ ys)).Accepts 𝒪 ρ ↔
      (nodesFormula xs).Accepts 𝒪 ρ ∧ (nodesFormula ys).Accepts 𝒪 ρ := by
  induction xs with
  | nil =>
      simp [nodesFormula, Formula.empty, Formula.Accepts, satCore, evalOpaques]
  | cons x rest ih =>
      simp only [List.cons_append, nodesFormula, formula_append_accepts_iff, ih]
      exact ⟨fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩, fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩⟩

private theorem blocksFormula_append_accepts_iff (𝒪 : ExtOracle) (ρ : Env) (bs₁ bs₂ : List IRBlock) :
    (blocksFormula (bs₁ ++ bs₂)).Accepts 𝒪 ρ ↔
      (blocksFormula bs₁).Accepts 𝒪 ρ ∧ (blocksFormula bs₂).Accepts 𝒪 ρ := by
  induction bs₁ with
  | nil =>
      simp [blocksFormula, Formula.empty, Formula.Accepts, satCore, evalOpaques]
  | cons b rest ih =>
      cases b
      simp only [List.cons_append, blocksFormula, formula_append_accepts_iff, ih]
      exact ⟨fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩, fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩⟩

/-- **Theorem 28 (Semantic Formula-Layer Outer-Context Refinement Composition)**:
    Chaining directly with Theorem 1 (`composite_inline_accepts_equiv`), for ANY outer
    `BlockContext` `C[·]`, ANY `lhsNodes ↦ rhsNodes` whose local inlined formula is
    semantically implied by `lhsNodes`'s formula under oracle `𝒪` (`hlocal`), and ANY
    terminator/symbol-boundary-preserving splice:
    every external boundary assignment accepted by `deriveComposite C[lhsNodes]` is
    algebraically guaranteed to be accepted by `deriveComposite C[rhsNodes]` —
    purely from the compositional 3-valued semantics of `Formula` + `deriveComposite`,
    WITHOUT appealing to any runtime WF guard. -/
theorem context_plug_derive_accepts_mono (ctx : BlockContext)
    (lhsNodes rhsNodes : List IRNode) (rounds : Nat := 8)
    (𝒪 : ExtOracle) (ρ_ext : Env)
    (hlocal : ∀ ρ, (nodesFormula lhsNodes).Accepts 𝒪 ρ → (nodesFormula rhsNodes).Accepts 𝒪 ρ)
    (hterm :
      blockTerminator? ⟨ctx.blockId, ctx.blockArgs, ctx.preNodes ++ lhsNodes ++ ctx.postNodes⟩ =
      blockTerminator? ⟨ctx.blockId, ctx.blockArgs, ctx.preNodes ++ rhsNodes ++ ctx.postNodes⟩)
    (hsym_def :
      bindSymbolTableDefs ctx.host.boundary.isSymbolTable (ctx.plug lhsNodes).body =
      bindSymbolTableDefs ctx.host.boundary.isSymbolTable (ctx.plug rhsNodes).body)
    (hext : (ctx.plug lhsNodes).extVars = (ctx.plug rhsNodes).extVars)
    (hacc : (deriveComposite (ctx.plug lhsNodes) rounds).schema.formula.ExistsAccepts
              (ctx.plug lhsNodes).extVars 𝒪 ρ_ext) :
    (deriveComposite (ctx.plug rhsNodes) rounds).schema.formula.ExistsAccepts
      (ctx.plug rhsNodes).extVars 𝒪 ρ_ext := by
  -- Step 1: Via Theorem 1 (`composite_inline_accepts_equiv`), pass to exact inlined formula
  have hacc := (composite_inline_accepts_equiv (ctx.plug lhsNodes) rounds 𝒪 ρ_ext).mp hacc
  apply (composite_inline_accepts_equiv (ctx.plug rhsNodes) rounds 𝒪 ρ_ext).mpr
  rcases hacc with ⟨ρ, hagree, hinl⟩
  refine ⟨ρ, hext ▸ hagree, ?_⟩
  -- Step 2: Decompose `compositeInlinedFormula (ctx.plug lhsNodes)` into blocksFormula + succCs + boundary
  unfold compositeInlinedFormula at hinl ⊢
  rw [formula_append_accepts_iff] at hinl ⊢
  refine ⟨?_, ?_⟩
  · -- Region formula: `blocksFormula` + CFG successor bindings
    unfold regionFormula at hinl ⊢
    rw [formula_append_accepts_iff] at hinl ⊢
    rcases hinl.1 with ⟨hblks, hsucc⟩
    refine ⟨?_, ?_⟩
    · -- `blocksFormula` monotonicity over `preBlocks ++ [preNodes ++ hole ++ postNodes] ++ postBlocks`
      simp only [BlockContext.plug, blocksFormula_append_accepts_iff, blocksFormula,
        formula_append_accepts_iff, nodesFormula_append_accepts_iff] at hblks ⊢
      rcases hblks with ⟨⟨hpreB, ⟨⟨hpreN, hlhsN⟩, hpostN⟩, hemp⟩, hpostB⟩
      exact ⟨⟨hpreB, ⟨⟨hpreN, hlocal ρ hlhsN⟩, hpostN⟩, hemp⟩, hpostB⟩
    · -- CFG successor bindings are identical because block IDs, block args, and terminators are unchanged
      let blksL := (ctx.plug lhsNodes).body.blocks
      let blksR := (ctx.plug rhsNodes).body.blocks
      let stepL : List Constraint → IRBlock → List Constraint := fun acc b =>
        match blockTerminator? b with
        | none => acc
        | some termOp =>
            termOp.successors.foldl (fun a2 (dstId, argVals) =>
              match blksL.find? (fun b2 => b2.id == dstId) with
              | none => a2
              | some dstBlk =>
                  a2 ++ (argVals.zip dstBlk.args).map fun (vArg, vParam) =>
                    Constraint.termEq (valTVar vArg) (valTVar vParam)) acc
      let stepR : List Constraint → IRBlock → List Constraint := fun acc b =>
        match blockTerminator? b with
        | none => acc
        | some termOp =>
            termOp.successors.foldl (fun a2 (dstId, argVals) =>
              match blksR.find? (fun b2 => b2.id == dstId) with
              | none => a2
              | some dstBlk =>
                  a2 ++ (argVals.zip dstBlk.args).map fun (vArg, vParam) =>
                    Constraint.termEq (valTVar vArg) (valTVar vParam)) acc
      have hfind_args : ∀ dstId,
          (blksL.find? (fun b2 => b2.id == dstId)).map (·.args) =
          (blksR.find? (fun b2 => b2.id == dstId)).map (·.args) := by
        intro dstId
        simp only [blksL, blksR, BlockContext.plug, List.find?_append, List.find?_cons]
        cases ctx.preBlocks.find? (fun b2 => b2.id == dstId) with
        | some _ => rfl
        | none =>
            cases (ctx.blockId == dstId) <;> rfl
      have hstep_succ : ∀ (ss : List (BlockId × List ValueId)) (acc : List Constraint),
          ss.foldl (fun a2 (dstId, argVals) =>
            match blksL.find? (fun b2 => b2.id == dstId) with
            | none => a2
            | some dstBlk =>
                a2 ++ (argVals.zip dstBlk.args).map fun (vArg, vParam) =>
                  Constraint.termEq (valTVar vArg) (valTVar vParam)) acc =
          ss.foldl (fun a2 (dstId, argVals) =>
            match blksR.find? (fun b2 => b2.id == dstId) with
            | none => a2
            | some dstBlk =>
                a2 ++ (argVals.zip dstBlk.args).map fun (vArg, vParam) =>
                  Constraint.termEq (valTVar vArg) (valTVar vParam)) acc := by
        intro ss acc
        induction ss generalizing acc with
        | nil => rfl
        | cons s rest ih =>
            rcases s with ⟨dstId, argVals⟩
            simp only [List.foldl_cons]
            have hfa := hfind_args dstId
            cases hfL : blksL.find? (fun b2 => b2.id == dstId) <;>
              cases hfR : blksR.find? (fun b2 => b2.id == dstId)
            · exact ih acc
            · simp [hfL, hfR] at hfa
            · simp [hfL, hfR] at hfa
            · simp [hfL, hfR] at hfa
              dsimp only
              rw [hfa]
              exact ih _
      have hstep_blk : ∀ (acc : List Constraint) (b : IRBlock), stepL acc b = stepR acc b := by
        intro acc b
        simp only [stepL, stepR]
        cases blockTerminator? b with
        | none => rfl
        | some termOp => exact hstep_succ termOp.successors acc
      have hfold_list : ∀ (bs : List IRBlock) (acc : List Constraint),
          bs.foldl stepL acc = bs.foldl stepR acc := by
        intro bs acc
        induction bs generalizing acc with
        | nil => rfl
        | cons b rest ih =>
            simp only [List.foldl_cons, hstep_blk]
            exact ih _
      have hsucc_eq : blksL.foldl stepL [] = blksR.foldl stepR [] := by
        let midL : IRBlock := ⟨ctx.blockId, ctx.blockArgs, ctx.preNodes ++ lhsNodes ++ ctx.postNodes⟩
        let midR : IRBlock := ⟨ctx.blockId, ctx.blockArgs, ctx.preNodes ++ rhsNodes ++ ctx.postNodes⟩
        change (ctx.preBlocks ++ [midL] ++ ctx.postBlocks).foldl stepL [] =
               (ctx.preBlocks ++ [midR] ++ ctx.postBlocks).foldl stepR []
        simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
        rw [hfold_list ctx.preBlocks []]
        have hmid :
            stepL (ctx.preBlocks.foldl stepR []) midL =
            stepR (ctx.preBlocks.foldl stepR []) midR := by
          simp only [stepL, stepR, midL, midR, hterm]
          cases blockTerminator? midR with
          | none => rfl
          | some termOp => exact hstep_succ termOp.successors _
        rw [hmid]
        exact hfold_list ctx.postBlocks _
      change Formula.Accepts 𝒪 ρ ⟨blksR.foldl stepR [], []⟩
      rw [← hsucc_eq]
      exact hsucc
  · -- Boundary bindings + symbol-table bindings are identical
    change Formula.Accepts 𝒪 ρ ⟨boundaryBindings ctx.host.boundary ++ bindSymbolTableDefs ctx.host.boundary.isSymbolTable (ctx.plug rhsNodes).body, []⟩
    rw [← hsym_def]
    exact hinl.2

-- ============================================================================
-- 4d. Constructive Structural WF Preservation Under `BlockContext.plug`
--     (L3 Segments, Placement `HasParent`/`HasAncestor`, L4 Terminators/CFG)
--     — Proved algebraically WITHOUT appealing to any runtime WF guard.
-- ============================================================================

private theorem checkNodesSegments_L3_deep_append (xs ys : List IRNode) :
    checkNodesSegments_L3_deep (xs ++ ys) =
      (checkNodesSegments_L3_deep xs && checkNodesSegments_L3_deep ys) := by
  induction xs with
  | nil => simp [checkNodesSegments_L3_deep]
  | cons x rest ih =>
      simp only [List.cons_append, checkNodesSegments_L3_deep, ih, Bool.and_assoc]

private theorem checkBlocksSegments_L3_deep_append (bs₁ bs₂ : List IRBlock) :
    checkBlocksSegments_L3_deep (bs₁ ++ bs₂) =
      (checkBlocksSegments_L3_deep bs₁ && checkBlocksSegments_L3_deep bs₂) := by
  induction bs₁ with
  | nil => simp [checkBlocksSegments_L3_deep]
  | cons b rest ih =>
      cases b
      simp only [List.cons_append, checkBlocksSegments_L3_deep, ih, Bool.and_assoc]

/-- **Core Metatheorem (`context_plug_preserves_L3_deep`)**:
    Plugging locally L3-valid `rhsNodes` into ANY outer `BlockContext` `C[·]` whose
    `C[lhsNodes]` satisfies deep recursive L3 (`checkRegionSegments_L3_deep`)
    constructively preserves deep recursive L3 on `C[rhsNodes]`. -/
theorem context_plug_preserves_L3_deep (ctx : BlockContext)
    (lhsNodes rhsNodes : List IRNode)
    (hlhs : checkRegionSegments_L3_deep (ctx.plug lhsNodes).body = true)
    (hrhs : checkNodesSegments_L3_deep rhsNodes = true) :
    checkRegionSegments_L3_deep (ctx.plug rhsNodes).body = true := by
  simp only [BlockContext.plug, checkRegionSegments_L3_deep,
    checkBlocksSegments_L3_deep_append, checkBlocksSegments_L3_deep,
    checkNodesSegments_L3_deep_append, Bool.and_eq_true, Bool.and_true] at hlhs ⊢
  rcases hlhs with ⟨⟨hpreB, ⟨hpreN, _⟩, hpostN⟩, hpostB⟩
  exact ⟨⟨hpreB, ⟨hpreN, hrhs⟩, hpostN⟩, hpostB⟩

private theorem checkNodesPlacement_deep_append (parent? : Option OpName) (ancs : List OpName)
    (xs ys : List IRNode) :
    checkNodesPlacement_deep parent? ancs (xs ++ ys) =
      (checkNodesPlacement_deep parent? ancs xs && checkNodesPlacement_deep parent? ancs ys) := by
  induction xs with
  | nil => simp [checkNodesPlacement_deep]
  | cons x rest ih =>
      simp only [List.cons_append, checkNodesPlacement_deep, ih, Bool.and_assoc]

private theorem checkBlocksPlacement_deep_append (parent? : Option OpName) (ancs : List OpName)
    (bs₁ bs₂ : List IRBlock) :
    checkBlocksPlacement_deep parent? ancs (bs₁ ++ bs₂) =
      (checkBlocksPlacement_deep parent? ancs bs₁ && checkBlocksPlacement_deep parent? ancs bs₂) := by
  induction bs₁ with
  | nil => simp [checkBlocksPlacement_deep]
  | cons b rest ih =>
      cases b
      simp only [List.cons_append, checkBlocksPlacement_deep, ih, Bool.and_assoc]

/-- **Core Metatheorem (`context_plug_preserves_placement_deep`)**:
    Plugging locally placement-valid `rhsNodes` (`HasParent`/`HasAncestor`) into ANY outer
    `BlockContext` `C[·]` whose `C[lhsNodes]` satisfies deep Placement constructively
    preserves deep Placement on `C[rhsNodes]`. -/
theorem context_plug_preserves_placement_deep (ctx : BlockContext)
    (parent? : Option OpName) (ancs : List OpName)
    (lhsNodes rhsNodes : List IRNode)
    (hlhs : checkRegionPlacement_deep parent? ancs (ctx.plug lhsNodes).body = true)
    (hrhs : checkNodesPlacement_deep parent? ancs rhsNodes = true) :
    checkRegionPlacement_deep parent? ancs (ctx.plug rhsNodes).body = true := by
  simp only [BlockContext.plug, checkRegionPlacement_deep,
    checkBlocksPlacement_deep_append, checkBlocksPlacement_deep,
    checkNodesPlacement_deep_append, Bool.and_eq_true, Bool.and_true] at hlhs ⊢
  rcases hlhs with ⟨⟨hpreB, ⟨hpreN, _⟩, hpostN⟩, hpostB⟩
  exact ⟨⟨hpreB, ⟨hpreN, hrhs⟩, hpostN⟩, hpostB⟩

private theorem checkNodesTermChildren_L4_append (xs ys : List IRNode) :
    checkNodesTermChildren_L4 (xs ++ ys) =
      (checkNodesTermChildren_L4 xs && checkNodesTermChildren_L4 ys) := by
  induction xs with
  | nil => simp [checkNodesTermChildren_L4]
  | cons x rest ih =>
      simp only [List.cons_append, checkNodesTermChildren_L4, ih, Bool.and_assoc]

private theorem checkBlocksTermChildren_L4_append (bs₁ bs₂ : List IRBlock) :
    checkBlocksTermChildren_L4 (bs₁ ++ bs₂) =
      (checkBlocksTermChildren_L4 bs₁ && checkBlocksTermChildren_L4 bs₂) := by
  induction bs₁ with
  | nil => simp [checkBlocksTermChildren_L4]
  | cons b rest ih =>
      cases b
      simp only [List.cons_append, checkBlocksTermChildren_L4, ih, Bool.and_assoc]

/-- **Core Metatheorem (`context_plug_preserves_L4_deep`)**:
    Plugging `rhsNodes` with valid child-region terminators, preserved block terminator, and
    no mid-block terminators into ANY outer `BlockContext` `C[·]` constructively preserves
    deep recursive L4 (`checkRegionTerminators_L4_deep`) across the entire host region. -/
theorem context_plug_preserves_L4_deep (ctx : BlockContext) (noTermAllowed : Bool)
    (lhsNodes rhsNodes : List IRNode)
    (hlhs : checkRegionTerminators_L4_deep noTermAllowed (ctx.plug lhsNodes).body = true)
    (hrhs_child : checkNodesTermChildren_L4 rhsNodes = true)
    (hterm :
      blockTerminator? ⟨ctx.blockId, ctx.blockArgs, ctx.preNodes ++ lhsNodes ++ ctx.postNodes⟩ =
      blockTerminator? ⟨ctx.blockId, ctx.blockArgs, ctx.preNodes ++ rhsNodes ++ ctx.postNodes⟩)
    (hnoMid :
      checkNoMidBlockTerminators_L4 (ctx.preNodes ++ rhsNodes ++ ctx.postNodes) = true) :
    checkRegionTerminators_L4_deep noTermAllowed (ctx.plug rhsNodes).body = true := by
  unfold checkRegionTerminators_L4_deep at hlhs ⊢
  simp only [Bool.and_eq_true] at hlhs ⊢
  rcases hlhs with ⟨hL4_top, hL4_ch⟩
  refine ⟨?_, ?_⟩
  · -- Top-level L4: block list IDs, args, and every block's terminator are unchanged
    have hsucc_eq : ∀ (last : IRNode),
        checkBlockSuccessors_L4 (ctx.plug lhsNodes).body last =
        checkBlockSuccessors_L4 (ctx.plug rhsNodes).body last := by
      intro last
      unfold checkBlockSuccessors_L4
      congr 1
      funext pair
      rcases pair with ⟨targetBid, passArgs⟩
      simp only [BlockContext.plug, List.find?_append, List.find?_cons]
      cases ctx.preBlocks.find? (fun b => b.id == targetBid) with
      | some _ => rfl
      | none =>
          cases (ctx.blockId == targetBid) <;> rfl
    let rL := (ctx.plug lhsNodes).body
    let rR := (ctx.plug rhsNodes).body
    have hsucc_eq' : ∀ (last : IRNode),
        checkBlockSuccessors_L4 rL last = checkBlockSuccessors_L4 rR last := hsucc_eq
    change checkRegionTerminators_L4 noTermAllowed rL = true at hL4_top
    change checkRegionTerminators_L4 noTermAllowed rR = true
    unfold checkRegionTerminators_L4 at hL4_top ⊢
    cases hk : ctx.host.body.kind with
    | graphRegion =>
        have hkR : rR.kind = .graphRegion := hk
        rw [hkR]
    | ssaCFG =>
        have hkL : rL.kind = .ssaCFG := hk
        have hkR : rR.kind = .ssaCFG := hk
        rw [hkL] at hL4_top
        rw [hkR]
        have hblksL : rL.blocks =
            ctx.preBlocks ++ [⟨ctx.blockId, ctx.blockArgs, ctx.preNodes ++ lhsNodes ++ ctx.postNodes⟩] ++ ctx.postBlocks := rfl
        have hblksR : rR.blocks =
            ctx.preBlocks ++ [⟨ctx.blockId, ctx.blockArgs, ctx.preNodes ++ rhsNodes ++ ctx.postNodes⟩] ++ ctx.postBlocks := rfl
        rw [hblksL] at hL4_top
        rw [hblksR]
        simp only [List.all_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hL4_top ⊢
        rcases hL4_top with ⟨⟨hpreB, hmid⟩, hpostB⟩
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · rw [List.all_eq_true] at hpreB ⊢
          intro b hb
          have h := hpreB b hb
          cases hgl : b.nodes.getLast? with
          | none => simpa [hgl] using h
          | some last => simpa [hgl, hsucc_eq' last] using h
        · refine ⟨hnoMid, ?_⟩
          have hlast : (ctx.preNodes ++ rhsNodes ++ ctx.postNodes).getLast? =
                       (ctx.preNodes ++ lhsNodes ++ ctx.postNodes).getLast? := hterm.symm
          have hm2 := hmid.2
          rw [hlast]
          cases hgl : (ctx.preNodes ++ lhsNodes ++ ctx.postNodes).getLast? with
          | none => rw [hgl] at hm2; exact hm2
          | some last => rw [hgl] at hm2; simpa [hsucc_eq' last] using hm2
        · rw [List.all_eq_true] at hpostB ⊢
          intro b hb
          have h := hpostB b hb
          cases hgl : b.nodes.getLast? with
          | none => simpa [hgl] using h
          | some last => simpa [hgl, hsucc_eq' last] using h
  · -- Child regions L4
    simp only [BlockContext.plug, checkBlocksTermChildren_L4_append, checkBlocksTermChildren_L4,
      checkNodesTermChildren_L4_append, Bool.and_eq_true, Bool.and_true] at hL4_ch ⊢
    rcases hL4_ch with ⟨⟨hpreB, ⟨hpreN, _⟩, hpostN⟩, hpostB⟩
    exact ⟨⟨hpreB, ⟨hpreN, hrhs_child⟩, hpostN⟩, hpostB⟩

/-- **Combined Constructive Structural WF Theorem (`context_plug_preserves_L3_placement_L4`)**:
    In ANY outer `BlockContext` `C[·]`, substituting locally well-formed `rhsNodes` for
    `lhsNodes` constructively preserves deep L3 segments, Placement (`HasParent`/`HasAncestor`),
    and L4 terminators/CFG arities — with ZERO reliance on a runtime WF guard. -/
theorem context_plug_preserves_L3_placement_L4 (ctx : BlockContext)
    (parent? : Option OpName) (ancs : List OpName) (noTermAllowed : Bool)
    (lhsNodes rhsNodes : List IRNode)
    (hL3_lhs : checkRegionSegments_L3_deep (ctx.plug lhsNodes).body = true)
    (hPl_lhs : checkRegionPlacement_deep parent? ancs (ctx.plug lhsNodes).body = true)
    (hL4_lhs : checkRegionTerminators_L4_deep noTermAllowed (ctx.plug lhsNodes).body = true)
    (hL3_rhs : checkNodesSegments_L3_deep rhsNodes = true)
    (hPl_rhs : checkNodesPlacement_deep parent? ancs rhsNodes = true)
    (hL4_rhs : checkNodesTermChildren_L4 rhsNodes = true)
    (hterm :
      blockTerminator? ⟨ctx.blockId, ctx.blockArgs, ctx.preNodes ++ lhsNodes ++ ctx.postNodes⟩ =
      blockTerminator? ⟨ctx.blockId, ctx.blockArgs, ctx.preNodes ++ rhsNodes ++ ctx.postNodes⟩)
    (hnoMid :
      checkNoMidBlockTerminators_L4 (ctx.preNodes ++ rhsNodes ++ ctx.postNodes) = true) :
    checkRegionSegments_L3_deep (ctx.plug rhsNodes).body = true ∧
    checkRegionPlacement_deep parent? ancs (ctx.plug rhsNodes).body = true ∧
    checkRegionTerminators_L4_deep noTermAllowed (ctx.plug rhsNodes).body = true :=
  ⟨context_plug_preserves_L3_deep ctx lhsNodes rhsNodes hL3_lhs hL3_rhs,
   context_plug_preserves_placement_deep ctx parent? ancs lhsNodes rhsNodes hPl_lhs hPl_rhs,
   context_plug_preserves_L4_deep ctx noTermAllowed lhsNodes rhsNodes hL4_lhs hL4_rhs hterm hnoMid⟩

/-- Direct top-level SSA results defined by a node list (excluding nested regions). -/
def nodesDirectResults : List IRNode → List ValueId
  | [] => []
  | n :: ns => nodeAllResults n ++ nodesDirectResults ns

/-- Helper: membership equivalence on `s₁ ++ ext` and `s₂ ++ ext`. -/
private theorem contains_append_congr {α : Type} [BEq α] [LawfulBEq α]
    {a₁ a₂ b₁ b₂ : List α}
    (ha : ∀ v, a₁.contains v = a₂.contains v)
    (hb : ∀ v, b₁.contains v = b₂.contains v) :
    ∀ v, (a₁ ++ b₁).contains v = (a₂ ++ b₂).contains v := by
  intro v
  rw [Bool.eq_iff_iff]
  simp only [List.contains_iff_mem, List.mem_append]
  have hva : v ∈ a₁ ↔ v ∈ a₂ := by rw [← List.contains_iff_mem, ← List.contains_iff_mem, ha v]
  have hvb : v ∈ b₁ ↔ v ∈ b₂ := by rw [← List.contains_iff_mem, ← List.contains_iff_mem, hb v]
  rw [hva, hvb]

mutual
/-- **Scope-Membership Congruence for L1 (`checkRegionWF_L1_scope_congr`)**:
    `checkRegionWF_L1` depends on `outerInScope` strictly up to set membership (`contains`),
    eliminating any need for external congruence hypotheses. -/
theorem checkRegionWF_L1_scope_congr (s₁ s₂ : List ValueId) (r : IRRegion)
    (hs : ∀ v, s₁.contains v = s₂.contains v) :
    checkRegionWF_L1 s₁ r = checkRegionWF_L1 s₂ r := by
  cases r with
  | mk id kind blocks =>
      cases kind with
      | graphRegion =>
          simp only [checkRegionWF_L1]
          exact checkBlocksChildrenL1_scope_congr _ _ blocks
            (contains_append_congr hs (fun _ => rfl))
      | ssaCFG =>
          simp only [checkRegionWF_L1]
          congr 1
          exact checkBlocksDominanceL1_scope_congr s₁ s₂ ⟨id, .ssaCFG, blocks⟩
            (computeDominators ⟨id, .ssaCFG, blocks⟩) blocks hs
termination_by sizeOf r

private theorem checkBlocksChildrenL1_scope_congr (s₁ s₂ : List ValueId) (bs : List IRBlock)
    (hs : ∀ v, s₁.contains v = s₂.contains v) :
    checkBlocksChildrenL1 s₁ bs = checkBlocksChildrenL1 s₂ bs := by
  cases bs with
  | nil => simp [checkBlocksChildrenL1]
  | cons b rest =>
      cases b with
      | mk bid args nodes =>
          simp only [checkBlocksChildrenL1]
          rw [checkNodesChildrenL1_scope_congr s₁ s₂ nodes hs,
              checkBlocksChildrenL1_scope_congr s₁ s₂ rest hs]
termination_by sizeOf bs

private theorem checkNodesChildrenL1_scope_congr (s₁ s₂ : List ValueId) (ns : List IRNode)
    (hs : ∀ v, s₁.contains v = s₂.contains v) :
    checkNodesChildrenL1 s₁ ns = checkNodesChildrenL1 s₂ ns := by
  cases ns with
  | nil => simp [checkNodesChildrenL1]
  | cons n rest =>
      have := n.sizeOf_regions_lt
      simp only [checkNodesChildrenL1]
      have hdir : (nodeAllOperands n).all (fun v => s₁.contains v) =
                  (nodeAllOperands n).all (fun v => s₂.contains v) := by
        congr 1; funext v; exact hs v
      have hreg : checkRegionsWF_L1
          (if n.schema.mechanisms.placement.isolatedFromAbove then [] else s₁) n.regions =
          checkRegionsWF_L1
          (if n.schema.mechanisms.placement.isolatedFromAbove then [] else s₂) n.regions := by
        cases n.schema.mechanisms.placement.isolatedFromAbove
        · exact checkRegionsWF_L1_scope_congr s₁ s₂ n.regions hs
        · rfl
      have htail := checkNodesChildrenL1_scope_congr s₁ s₂ rest hs
      exact congr (congrArg (· && ·) (congr (congrArg (· && ·) hdir) hreg)) htail
termination_by sizeOf ns

private theorem checkBlocksDominanceL1_scope_congr (s₁ s₂ : List ValueId) (r : IRRegion)
    (doms : List (BlockId × List BlockId)) (bs : List IRBlock)
    (hs : ∀ v, s₁.contains v = s₂.contains v) :
    checkBlocksDominanceL1 s₁ r doms bs = checkBlocksDominanceL1 s₂ r doms bs := by
  cases bs with
  | nil => simp [checkBlocksDominanceL1]
  | cons b rest =>
      cases b with
      | mk bid args nodes =>
          simp only [checkBlocksDominanceL1]
          rw [checkNodesDominanceL1_scope_congr s₁ s₂ r doms bid 0 (s₁ ++ args) (s₂ ++ args) nodes
                (contains_append_congr hs (fun _ => rfl)),
              checkBlocksDominanceL1_scope_congr s₁ s₂ r doms rest hs]
termination_by sizeOf bs

private theorem checkNodesDominanceL1_scope_congr (o₁ o₂ : List ValueId) (r : IRRegion)
    (doms : List (BlockId × List BlockId)) (bid : BlockId) (idx : Nat)
    (s₁ s₂ : List ValueId) (ns : List IRNode)
    (hs : ∀ v, s₁.contains v = s₂.contains v) :
    checkNodesDominanceL1 o₁ r doms bid idx s₁ ns =
    checkNodesDominanceL1 o₂ r doms bid idx s₂ ns := by
  cases ns with
  | nil => simp [checkNodesDominanceL1]
  | cons n rest =>
      have := n.sizeOf_regions_lt
      simp only [checkNodesDominanceL1]
      have hops : (nodeAllOperands n).all (fun v =>
          if s₁.contains v then true
          else match findDefInRegion r v with
            | none => false
            | some (defBid, _) => defBid != bid && blockDominates doms defBid bid) =
          (nodeAllOperands n).all (fun v =>
          if s₂.contains v then true
          else match findDefInRegion r v with
            | none => false
            | some (defBid, _) => defBid != bid && blockDominates doms defBid bid) := by
        congr 1; funext v; rw [hs v]
      have hreg : checkRegionsWF_L1
          (if n.schema.mechanisms.placement.isolatedFromAbove then []
           else s₁ ++ r.blocks.foldl (fun acc b2 =>
             if b2.id != bid && blockDominates doms b2.id bid then
               acc ++ b2.args ++ b2.nodes.foldl (fun a2 m => a2 ++ nodeAllResults m) []
             else acc) []) n.regions =
          checkRegionsWF_L1
          (if n.schema.mechanisms.placement.isolatedFromAbove then []
           else s₂ ++ r.blocks.foldl (fun acc b2 =>
             if b2.id != bid && blockDominates doms b2.id bid then
               acc ++ b2.args ++ b2.nodes.foldl (fun a2 m => a2 ++ nodeAllResults m) []
             else acc) []) n.regions := by
        cases n.schema.mechanisms.placement.isolatedFromAbove
        · exact checkRegionsWF_L1_scope_congr _ _ n.regions (contains_append_congr hs (fun _ => rfl))
        · rfl
      have htail := checkNodesDominanceL1_scope_congr o₁ o₂ r doms bid (idx + 1)
        (s₁ ++ nodeAllResults n) (s₂ ++ nodeAllResults n) rest
        (contains_append_congr hs (fun _ => rfl))
      exact congr (congrArg (· && ·) (congr (congrArg (· && ·) hops) hreg)) htail
termination_by sizeOf ns

private theorem checkRegionsWF_L1_scope_congr (s₁ s₂ : List ValueId) (rs : List IRRegion)
    (hs : ∀ v, s₁.contains v = s₂.contains v) :
    checkRegionsWF_L1 s₁ rs = checkRegionsWF_L1 s₂ rs := by
  cases rs with
  | nil => simp [checkRegionsWF_L1]
  | cons r rest =>
      simp only [checkRegionsWF_L1]
      rw [checkRegionWF_L1_scope_congr s₁ s₂ r hs,
          checkRegionsWF_L1_scope_congr s₁ s₂ rest hs]
termination_by sizeOf rs
end

private theorem nodesDirectResults_append (xs ys : List IRNode) :
    nodesDirectResults (xs ++ ys) = nodesDirectResults xs ++ nodesDirectResults ys := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp [nodesDirectResults, ih, List.append_assoc]

private theorem foldl_nodeAllResults_eq_append (acc : List ValueId) (ns : List IRNode) :
    ns.foldl (fun a m => a ++ nodeAllResults m) acc = acc ++ nodesDirectResults ns := by
  induction ns generalizing acc with
  | nil => simp [nodesDirectResults]
  | cons n rest ih =>
      simp only [List.foldl_cons, nodesDirectResults, ih, List.append_assoc]

private theorem findDefInBlockNodes_map_fst (bid : BlockId) (v : ValueId) :
    ∀ (idx : Nat) (ns : List IRNode),
      (findDefInBlockNodes bid v idx ns).map Prod.fst =
      if (nodesDirectResults ns).contains v then some bid else none
  | _, [] => by simp [findDefInBlockNodes, nodesDirectResults]
  | idx, n :: rest => by
      simp only [findDefInBlockNodes, nodesDirectResults]
      cases h : (nodeAllResults n).contains v with
      | true =>
          have hv : (nodeAllResults n ++ nodesDirectResults rest).contains v = true := by
            rw [List.contains_iff_mem, List.mem_append]
            exact Or.inl (List.contains_iff_mem.mp h)
          simp only [↓reduceIte, hv, Option.map_some]
      | false =>
          have hv : (nodeAllResults n ++ nodesDirectResults rest).contains v =
                    (nodesDirectResults rest).contains v := by
            rw [Bool.eq_iff_iff]
            simp only [List.contains_iff_mem, List.mem_append]
            have hnot : v ∉ nodeAllResults n := by
              intro hm
              have hc : (nodeAllResults n).contains v = true := List.contains_iff_mem.mpr hm
              rw [h] at hc; cases hc
            simp [hnot]
          simp only [Bool.false_eq_true, ↓reduceIte, hv]
          exact findDefInBlockNodes_map_fst bid v (idx + 1) rest

private theorem plug_blockPreds_eq (ctx : BlockContext) (lhsNodes rhsNodes : List IRNode)
    (hterm :
      blockTerminator? ⟨ctx.blockId, ctx.blockArgs, ctx.preNodes ++ lhsNodes ++ ctx.postNodes⟩ =
      blockTerminator? ⟨ctx.blockId, ctx.blockArgs, ctx.preNodes ++ rhsNodes ++ ctx.postNodes⟩)
    (bid : BlockId) :
    blockPreds (ctx.plug lhsNodes).body bid = blockPreds (ctx.plug rhsNodes).body bid := by
  have hsucc :
      blockSuccIds ⟨ctx.blockId, ctx.blockArgs, ctx.preNodes ++ lhsNodes ++ ctx.postNodes⟩ =
      blockSuccIds ⟨ctx.blockId, ctx.blockArgs, ctx.preNodes ++ rhsNodes ++ ctx.postNodes⟩ := by
    unfold blockSuccIds; rw [hterm]
  unfold blockPreds
  simp only [BlockContext.plug, List.filter_append, List.filter_cons,
    List.map_append, hsucc]
  cases ((blockSuccIds ⟨ctx.blockId, ctx.blockArgs, ctx.preNodes ++ rhsNodes ++ ctx.postNodes⟩).contains bid) <;>
    simp

private theorem plug_entryBlockHasNoPreds_eq (ctx : BlockContext) (lhsNodes rhsNodes : List IRNode)
    (hterm :
      blockTerminator? ⟨ctx.blockId, ctx.blockArgs, ctx.preNodes ++ lhsNodes ++ ctx.postNodes⟩ =
      blockTerminator? ⟨ctx.blockId, ctx.blockArgs, ctx.preNodes ++ rhsNodes ++ ctx.postNodes⟩) :
    entryBlockHasNoPreds (ctx.plug lhsNodes).body =
    entryBlockHasNoPreds (ctx.plug rhsNodes).body := by
  let rL := (ctx.plug lhsNodes).body
  let rR := (ctx.plug rhsNodes).body
  have hpred : ∀ bid, blockPreds rL bid = blockPreds rR bid :=
    plug_blockPreds_eq ctx lhsNodes rhsNodes hterm
  change entryBlockHasNoPreds rL = entryBlockHasNoPreds rR
  unfold entryBlockHasNoPreds
  cases hpre : ctx.preBlocks with
  | nil =>
      have hL : rL.blocks = ⟨ctx.blockId, ctx.blockArgs, ctx.preNodes ++ lhsNodes ++ ctx.postNodes⟩ :: ctx.postBlocks := by
        simp [rL, BlockContext.plug, hpre]
      have hR : rR.blocks = ⟨ctx.blockId, ctx.blockArgs, ctx.preNodes ++ rhsNodes ++ ctx.postNodes⟩ :: ctx.postBlocks := by
        simp [rR, BlockContext.plug, hpre]
      rw [hL, hR]
      simp only []
      exact congrArg List.isEmpty (hpred ctx.blockId)
  | cons b0 rest =>
      have hL : rL.blocks = b0 :: (rest ++ [⟨ctx.blockId, ctx.blockArgs, ctx.preNodes ++ lhsNodes ++ ctx.postNodes⟩] ++ ctx.postBlocks) := by
        simp [rL, BlockContext.plug, hpre]
      have hR : rR.blocks = b0 :: (rest ++ [⟨ctx.blockId, ctx.blockArgs, ctx.preNodes ++ rhsNodes ++ ctx.postNodes⟩] ++ ctx.postBlocks) := by
        simp [rR, BlockContext.plug, hpre]
      rw [hL, hR]
      simp only []
      exact congrArg List.isEmpty (hpred b0.id)

private theorem plug_computeDominators_eq (ctx : BlockContext) (lhsNodes rhsNodes : List IRNode)
    (hterm :
      blockTerminator? ⟨ctx.blockId, ctx.blockArgs, ctx.preNodes ++ lhsNodes ++ ctx.postNodes⟩ =
      blockTerminator? ⟨ctx.blockId, ctx.blockArgs, ctx.preNodes ++ rhsNodes ++ ctx.postNodes⟩) :
    computeDominators (ctx.plug lhsNodes).body =
    computeDominators (ctx.plug rhsNodes).body := by
  let rL := (ctx.plug lhsNodes).body
  let rR := (ctx.plug rhsNodes).body
  have hpred : ∀ bid, blockPreds rL bid = blockPreds rR bid :=
    plug_blockPreds_eq ctx lhsNodes rhsNodes hterm
  have hblksL_eq : rL.blocks =
      ctx.preBlocks ++ [⟨ctx.blockId, ctx.blockArgs, ctx.preNodes ++ lhsNodes ++ ctx.postNodes⟩] ++ ctx.postBlocks := rfl
  have hblksR_eq : rR.blocks =
      ctx.preBlocks ++ [⟨ctx.blockId, ctx.blockArgs, ctx.preNodes ++ rhsNodes ++ ctx.postNodes⟩] ++ ctx.postBlocks := rfl
  have hstep : ∀ entryId doms, domStep rL entryId doms = domStep rR entryId doms := by
    intro entryId doms
    unfold domStep
    rw [hblksL_eq, hblksR_eq]
    simp only [hpred, List.map_append, List.map_cons, List.map_nil]
  have hiter : ∀ entryId k d, domIter rL entryId k d = domIter rR entryId k d := by
    intro entryId k
    induction k with
    | zero => intro d; rfl
    | succ k ih =>
        intro d
        simp only [domIter, hstep, ih]
  have hlen : rL.blocks.length = rR.blocks.length := by
    simp [rL, rR, BlockContext.plug]
  have hids : rL.blocks.map (·.id) = rR.blocks.map (·.id) := by
    simp [rL, rR, BlockContext.plug]
  have hinit : ∀ entryId,
      rL.blocks.map (fun b => (b.id, if b.id == entryId then [entryId] else rL.blocks.map (·.id))) =
      rR.blocks.map (fun b => (b.id, if b.id == entryId then [entryId] else rR.blocks.map (·.id))) := by
    intro entryId
    rw [hids, hblksL_eq, hblksR_eq]
    simp only [List.map_append, List.map_cons, List.map_nil]
  change computeDominators rL = computeDominators rR
  unfold computeDominators
  cases hpre : ctx.preBlocks with
  | nil =>
      have hblksL : rL.blocks = ⟨ctx.blockId, ctx.blockArgs, ctx.preNodes ++ lhsNodes ++ ctx.postNodes⟩ :: ctx.postBlocks := by
        simp [rL, BlockContext.plug, hpre]
      have hblksR : rR.blocks = ⟨ctx.blockId, ctx.blockArgs, ctx.preNodes ++ rhsNodes ++ ctx.postNodes⟩ :: ctx.postBlocks := by
        simp [rR, BlockContext.plug, hpre]
      rw [hblksL, hblksR]
      simp only []
      rw [← hblksL, ← hblksR, hlen, hinit ctx.blockId]
      exact hiter ctx.blockId _ _
  | cons b0 rest =>
      have hblksL : rL.blocks = b0 :: (rest ++ [⟨ctx.blockId, ctx.blockArgs, ctx.preNodes ++ lhsNodes ++ ctx.postNodes⟩] ++ ctx.postBlocks) := by
        simp [rL, BlockContext.plug, hpre]
      have hblksR : rR.blocks = b0 :: (rest ++ [⟨ctx.blockId, ctx.blockArgs, ctx.preNodes ++ rhsNodes ++ ctx.postNodes⟩] ++ ctx.postBlocks) := by
        simp [rR, BlockContext.plug, hpre]
      rw [hblksL, hblksR]
      simp only []
      rw [← hblksL, ← hblksR, hlen, hinit b0.id]
      exact hiter b0.id _ _

private theorem plug_findDefInRegion_map_fst (ctx : BlockContext) (lhsNodes rhsNodes : List IRNode)
    (hdefs : ∀ v, (nodesDirectResults lhsNodes).contains v = (nodesDirectResults rhsNodes).contains v)
    (v : ValueId) :
    (findDefInRegion (ctx.plug lhsNodes).body v).map Prod.fst =
    (findDefInRegion (ctx.plug rhsNodes).body v).map Prod.fst := by
  have hhole_defs :
      (nodesDirectResults (ctx.preNodes ++ lhsNodes ++ ctx.postNodes)).contains v =
      (nodesDirectResults (ctx.preNodes ++ rhsNodes ++ ctx.postNodes)).contains v := by
    simp only [nodesDirectResults_append]
    exact contains_append_congr (contains_append_congr (fun _ => rfl) hdefs) (fun _ => rfl) v
  let f : IRBlock → Option (BlockId × Option Nat) := fun b =>
    if b.args.contains v then some (b.id, none)
    else findDefInBlockNodes b.id v 0 b.nodes
  have hmap_append : ∀ (bs₁ bs₂ : List IRBlock),
      ((bs₁ ++ bs₂).findSome? f).map Prod.fst =
      ((bs₁.findSome? f).map Prod.fst).or ((bs₂.findSome? f).map Prod.fst) := by
    intro bs₁ bs₂
    rw [List.findSome?_append]
    cases bs₁.findSome? f <;> rfl
  let blkL : IRBlock := ⟨ctx.blockId, ctx.blockArgs, ctx.preNodes ++ lhsNodes ++ ctx.postNodes⟩
  let blkR : IRBlock := ⟨ctx.blockId, ctx.blockArgs, ctx.preNodes ++ rhsNodes ++ ctx.postNodes⟩
  change (((ctx.preBlocks ++ [blkL] ++ ctx.postBlocks).findSome? f).map Prod.fst) =
         (((ctx.preBlocks ++ [blkR] ++ ctx.postBlocks).findSome? f).map Prod.fst)
  rw [hmap_append, hmap_append, hmap_append, hmap_append]
  have hmid :
      (([blkL].findSome? f).map Prod.fst) = (([blkR].findSome? f).map Prod.fst) := by
    simp only [List.findSome?_cons, List.findSome?_nil, f, blkL, blkR]
    cases harg : ctx.blockArgs.contains v with
    | true => simp
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have h1 := findDefInBlockNodes_map_fst ctx.blockId v 0 (ctx.preNodes ++ lhsNodes ++ ctx.postNodes)
        have h2 := findDefInBlockNodes_map_fst ctx.blockId v 0 (ctx.preNodes ++ rhsNodes ++ ctx.postNodes)
        cases hf1 : findDefInBlockNodes ctx.blockId v 0 (ctx.preNodes ++ lhsNodes ++ ctx.postNodes) with
        | none =>
            rw [hf1] at h1
            have hfalse : (nodesDirectResults (ctx.preNodes ++ lhsNodes ++ ctx.postNodes)).contains v = false := by
              cases hc : (nodesDirectResults (ctx.preNodes ++ lhsNodes ++ ctx.postNodes)).contains v <;> simp_all
            rw [hhole_defs] at hfalse
            rw [hfalse] at h2
            cases hf2 : findDefInBlockNodes ctx.blockId v 0 (ctx.preNodes ++ rhsNodes ++ ctx.postNodes) with
            | none => rfl
            | some p => rw [hf2] at h2; simp at h2
        | some p1 =>
            rw [hf1] at h1
            have htrueL : (nodesDirectResults (ctx.preNodes ++ lhsNodes ++ ctx.postNodes)).contains v = true := by
              cases hc : (nodesDirectResults (ctx.preNodes ++ lhsNodes ++ ctx.postNodes)).contains v <;> simp_all
            have htrueR : (nodesDirectResults (ctx.preNodes ++ rhsNodes ++ ctx.postNodes)).contains v = true := by
              rw [← hhole_defs]; exact htrueL
            rw [htrueR] at h2
            cases hf2 : findDefInBlockNodes ctx.blockId v 0 (ctx.preNodes ++ rhsNodes ++ ctx.postNodes) with
            | none => rw [hf2] at h2; simp at h2
            | some p2 =>
                rw [hf2] at h2
                simp only [Option.map_some] at h1 h2 ⊢
                rw [htrueL] at h1
                simp_all
  rw [hmid]

private theorem foldl_domBlockDefs_append (doms : List (BlockId × List BlockId)) (bid : BlockId)
    (acc : List ValueId) (bs : List IRBlock) :
    bs.foldl (fun a b2 =>
      if b2.id != bid && blockDominates doms b2.id bid then
        a ++ b2.args ++ b2.nodes.foldl (fun a2 m => a2 ++ nodeAllResults m) []
      else a) acc =
    acc ++ bs.foldl (fun a b2 =>
      if b2.id != bid && blockDominates doms b2.id bid then
        a ++ b2.args ++ b2.nodes.foldl (fun a2 m => a2 ++ nodeAllResults m) []
      else a) [] := by
  induction bs generalizing acc with
  | nil => simp
  | cons b rest ih =>
      simp only [List.foldl_cons]
      split
      · rw [ih (acc := acc ++ b.args ++ b.nodes.foldl (fun a2 m => a2 ++ nodeAllResults m) []),
            ih (acc := [] ++ b.args ++ b.nodes.foldl (fun a2 m => a2 ++ nodeAllResults m) [])]
        simp only [List.nil_append, List.append_assoc]
      · rw [ih]

private theorem plug_domBlockDefs_contains_eq (ctx : BlockContext) (lhsNodes rhsNodes : List IRNode)
    (doms : List (BlockId × List BlockId)) (bid : BlockId)
    (hdefs : ∀ v, (nodesDirectResults lhsNodes).contains v = (nodesDirectResults rhsNodes).contains v) :
    ∀ v,
      ((ctx.plug lhsNodes).body.blocks.foldl (fun acc b2 =>
        if b2.id != bid && blockDominates doms b2.id bid then
          acc ++ b2.args ++ b2.nodes.foldl (fun a2 m => a2 ++ nodeAllResults m) []
        else acc) []).contains v =
      ((ctx.plug rhsNodes).body.blocks.foldl (fun acc b2 =>
        if b2.id != bid && blockDominates doms b2.id bid then
          acc ++ b2.args ++ b2.nodes.foldl (fun a2 m => a2 ++ nodeAllResults m) []
        else acc) []).contains v := by
  intro v
  let step : List ValueId → IRBlock → List ValueId := fun acc b2 =>
    if b2.id != bid && blockDominates doms b2.id bid then
      acc ++ b2.args ++ b2.nodes.foldl (fun a2 m => a2 ++ nodeAllResults m) []
    else acc
  let blkL : IRBlock := ⟨ctx.blockId, ctx.blockArgs, ctx.preNodes ++ lhsNodes ++ ctx.postNodes⟩
  let blkR : IRBlock := ⟨ctx.blockId, ctx.blockArgs, ctx.preNodes ++ rhsNodes ++ ctx.postNodes⟩
  change ((ctx.preBlocks ++ [blkL] ++ ctx.postBlocks).foldl step []).contains v =
         ((ctx.preBlocks ++ [blkR] ++ ctx.postBlocks).foldl step []).contains v
  simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
  rw [foldl_domBlockDefs_append doms bid (step (ctx.preBlocks.foldl step []) blkL) ctx.postBlocks,
      foldl_domBlockDefs_append doms bid (step (ctx.preBlocks.foldl step []) blkR) ctx.postBlocks]
  apply contains_append_congr _ (fun _ => rfl)
  intro w
  dsimp only [step, blkL, blkR]
  split
  · rw [foldl_nodeAllResults_eq_append, foldl_nodeAllResults_eq_append,
        List.nil_append, List.nil_append,
        nodesDirectResults_append, nodesDirectResults_append,
        nodesDirectResults_append, nodesDirectResults_append]
    exact contains_append_congr (fun _ => rfl)
      (contains_append_congr (contains_append_congr (fun _ => rfl) hdefs) (fun _ => rfl)) w
  · rfl

private theorem plug_regionTopLevelDefined_contains_eq (ctx : BlockContext) (lhsNodes rhsNodes : List IRNode)
    (hdefs : ∀ v, (nodesDirectResults lhsNodes).contains v = (nodesDirectResults rhsNodes).contains v) :
    ∀ v, (regionTopLevelDefined (ctx.plug lhsNodes).body).contains v =
         (regionTopLevelDefined (ctx.plug rhsNodes).body).contains v := by
  have hfold_app : ∀ (acc : List ValueId) (bs : List IRBlock),
      bs.foldl (fun a b => a ++ b.args ++ b.nodes.foldl (fun a2 m => a2 ++ nodeAllResults m) []) acc =
      acc ++ bs.foldl (fun a b => a ++ b.args ++ b.nodes.foldl (fun a2 m => a2 ++ nodeAllResults m) []) [] := by
    intro acc bs
    induction bs generalizing acc with
    | nil => simp
    | cons b rest ih =>
        simp only [List.foldl_cons]
        rw [ih (acc := acc ++ b.args ++ b.nodes.foldl (fun a2 m => a2 ++ nodeAllResults m) []),
            ih (acc := [] ++ b.args ++ b.nodes.foldl (fun a2 m => a2 ++ nodeAllResults m) [])]
        simp only [List.nil_append, List.append_assoc]
  intro v
  unfold regionTopLevelDefined
  let step : List ValueId → IRBlock → List ValueId :=
    fun a b => a ++ b.args ++ b.nodes.foldl (fun a2 m => a2 ++ nodeAllResults m) []
  let blkL : IRBlock := ⟨ctx.blockId, ctx.blockArgs, ctx.preNodes ++ lhsNodes ++ ctx.postNodes⟩
  let blkR : IRBlock := ⟨ctx.blockId, ctx.blockArgs, ctx.preNodes ++ rhsNodes ++ ctx.postNodes⟩
  change ((ctx.preBlocks ++ [blkL] ++ ctx.postBlocks).foldl step []).contains v =
         ((ctx.preBlocks ++ [blkR] ++ ctx.postBlocks).foldl step []).contains v
  simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
  rw [hfold_app (step (ctx.preBlocks.foldl step []) blkL) ctx.postBlocks,
      hfold_app (step (ctx.preBlocks.foldl step []) blkR) ctx.postBlocks]
  apply contains_append_congr _ (fun _ => rfl)
  intro w
  dsimp only [step, blkL, blkR]
  rw [foldl_nodeAllResults_eq_append, foldl_nodeAllResults_eq_append,
      List.nil_append, List.nil_append,
      nodesDirectResults_append, nodesDirectResults_append,
      nodesDirectResults_append, nodesDirectResults_append]
  exact contains_append_congr (fun _ => rfl)
    (contains_append_congr (contains_append_congr (fun _ => rfl) hdefs) (fun _ => rfl)) w

private theorem checkNodesDominanceL1_region_congr
    (outerInScope : List ValueId) (r₁ r₂ : IRRegion)
    (doms : List (BlockId × List BlockId)) (bid : BlockId)
    (hfind : ∀ v, (findDefInRegion r₁ v).map Prod.fst = (findDefInRegion r₂ v).map Prod.fst)
    (hdomDefs : ∀ v,
      (r₁.blocks.foldl (fun acc b2 =>
        if b2.id != bid && blockDominates doms b2.id bid then
          acc ++ b2.args ++ b2.nodes.foldl (fun a2 m => a2 ++ nodeAllResults m) []
        else acc) []).contains v =
      (r₂.blocks.foldl (fun acc b2 =>
        if b2.id != bid && blockDominates doms b2.id bid then
          acc ++ b2.args ++ b2.nodes.foldl (fun a2 m => a2 ++ nodeAllResults m) []
        else acc) []).contains v) :
    ∀ (ns : List IRNode) (idx₁ idx₂ : Nat) (s₁ s₂ : List ValueId),
      (∀ v, s₁.contains v = s₂.contains v) →
      checkNodesDominanceL1 outerInScope r₁ doms bid idx₁ s₁ ns =
      checkNodesDominanceL1 outerInScope r₂ doms bid idx₂ s₂ ns
  | [], _, _, _, _, _ => by simp [checkNodesDominanceL1]
  | n :: rest, idx₁, idx₂, s₁, s₂, hscope => by
      simp only [checkNodesDominanceL1]
      have hops : (nodeAllOperands n).all (fun v =>
          if s₁.contains v then true
          else match findDefInRegion r₁ v with
            | none => false
            | some (defBid, _) => defBid != bid && blockDominates doms defBid bid) =
          (nodeAllOperands n).all (fun v =>
          if s₂.contains v then true
          else match findDefInRegion r₂ v with
            | none => false
            | some (defBid, _) => defBid != bid && blockDominates doms defBid bid) := by
        congr 1; funext v
        rw [hscope v]
        cases s₂.contains v with
        | true => rfl
        | false =>
            have hf := hfind v
            cases h1 : findDefInRegion r₁ v with
            | none =>
                cases h2 : findDefInRegion r₂ v with
                | none => rfl
                | some p2 => simp [h1, h2] at hf
            | some p1 =>
                cases h2 : findDefInRegion r₂ v with
                | none => simp [h1, h2] at hf
                | some p2 =>
                    rcases p1 with ⟨b1, _⟩
                    rcases p2 with ⟨b2, _⟩
                    simp [h1, h2] at hf
                    simp [hf]
      have hregs : checkRegionsWF_L1
          (if n.schema.mechanisms.placement.isolatedFromAbove then []
           else s₁ ++ r₁.blocks.foldl (fun acc b2 =>
             if b2.id != bid && blockDominates doms b2.id bid then
               acc ++ b2.args ++ b2.nodes.foldl (fun a2 m => a2 ++ nodeAllResults m) []
             else acc) []) n.regions =
          checkRegionsWF_L1
          (if n.schema.mechanisms.placement.isolatedFromAbove then []
           else s₂ ++ r₂.blocks.foldl (fun acc b2 =>
             if b2.id != bid && blockDominates doms b2.id bid then
               acc ++ b2.args ++ b2.nodes.foldl (fun a2 m => a2 ++ nodeAllResults m) []
             else acc) []) n.regions := by
        cases n.schema.mechanisms.placement.isolatedFromAbove
        · exact checkRegionsWF_L1_scope_congr _ _ n.regions (contains_append_congr hscope hdomDefs)
        · rfl
      have htail := checkNodesDominanceL1_region_congr outerInScope r₁ r₂ doms bid hfind hdomDefs
        rest (idx₁ + 1) (idx₂ + 1) (s₁ ++ nodeAllResults n) (s₂ ++ nodeAllResults n)
        (contains_append_congr hscope (fun _ => rfl))
      exact congr (congrArg (· && ·) (congr (congrArg (· && ·) hops) hregs)) htail

private theorem checkBlocksDominanceL1_region_congr
    (outerInScope : List ValueId) (r₁ r₂ : IRRegion)
    (doms : List (BlockId × List BlockId))
    (hfind : ∀ v, (findDefInRegion r₁ v).map Prod.fst = (findDefInRegion r₂ v).map Prod.fst)
    (hdomDefs : ∀ bid v,
      (r₁.blocks.foldl (fun acc b2 =>
        if b2.id != bid && blockDominates doms b2.id bid then
          acc ++ b2.args ++ b2.nodes.foldl (fun a2 m => a2 ++ nodeAllResults m) []
        else acc) []).contains v =
      (r₂.blocks.foldl (fun acc b2 =>
        if b2.id != bid && blockDominates doms b2.id bid then
          acc ++ b2.args ++ b2.nodes.foldl (fun a2 m => a2 ++ nodeAllResults m) []
        else acc) []).contains v) :
    ∀ (bs : List IRBlock),
      checkBlocksDominanceL1 outerInScope r₁ doms bs =
      checkBlocksDominanceL1 outerInScope r₂ doms bs
  | [] => by simp [checkBlocksDominanceL1]
  | ⟨bid, args, nodes⟩ :: rest => by
      simp only [checkBlocksDominanceL1]
      rw [checkNodesDominanceL1_region_congr outerInScope r₁ r₂ doms bid hfind (hdomDefs bid)
            nodes 0 0 (outerInScope ++ args) (outerInScope ++ args) (fun _ => rfl),
          checkBlocksDominanceL1_region_congr outerInScope r₁ r₂ doms hfind hdomDefs rest]

private theorem checkBlocksDominanceL1_append
    (outerInScope : List ValueId) (r : IRRegion) (doms : List (BlockId × List BlockId))
    (bs₁ bs₂ : List IRBlock) :
    checkBlocksDominanceL1 outerInScope r doms (bs₁ ++ bs₂) =
      (checkBlocksDominanceL1 outerInScope r doms bs₁ &&
       checkBlocksDominanceL1 outerInScope r doms bs₂) := by
  induction bs₁ with
  | nil => simp [checkBlocksDominanceL1]
  | cons b rest ih =>
      cases b
      simp only [List.cons_append, checkBlocksDominanceL1, ih, Bool.and_assoc]

private theorem checkNodesDominanceL1_append
    (outerInScope : List ValueId) (r : IRRegion) (doms : List (BlockId × List BlockId))
    (bid : BlockId) :
    ∀ (xs ys : List IRNode) (idx : Nat) (s : List ValueId),
      checkNodesDominanceL1 outerInScope r doms bid idx s (xs ++ ys) =
        (checkNodesDominanceL1 outerInScope r doms bid idx s xs &&
         checkNodesDominanceL1 outerInScope r doms bid (idx + xs.length) (s ++ nodesDirectResults xs) ys)
  | [], ys, idx, s => by simp [checkNodesDominanceL1, nodesDirectResults]
  | x :: rest, ys, idx, s => by
      simp only [List.cons_append, checkNodesDominanceL1, nodesDirectResults, List.length_cons]
      have ih := checkNodesDominanceL1_append outerInScope r doms bid rest ys (idx + 1) (s ++ nodeAllResults x)
      have hidx : idx + 1 + rest.length = idx + (rest.length + 1) := by omega
      rw [ih, hidx, List.append_assoc]
      simp only [Bool.and_assoc]

private theorem checkBlocksChildrenL1_append (inScope : List ValueId) (bs₁ bs₂ : List IRBlock) :
    checkBlocksChildrenL1 inScope (bs₁ ++ bs₂) =
      (checkBlocksChildrenL1 inScope bs₁ && checkBlocksChildrenL1 inScope bs₂) := by
  induction bs₁ with
  | nil => simp [checkBlocksChildrenL1]
  | cons b rest ih =>
      cases b
      simp only [List.cons_append, checkBlocksChildrenL1, ih, Bool.and_assoc]

private theorem checkNodesChildrenL1_append (inScope : List ValueId) (xs ys : List IRNode) :
    checkNodesChildrenL1 inScope (xs ++ ys) =
      (checkNodesChildrenL1 inScope xs && checkNodesChildrenL1 inScope ys) := by
  induction xs with
  | nil => simp [checkNodesChildrenL1]
  | cons x rest ih =>
      simp only [List.cons_append, checkNodesChildrenL1, ih, Bool.and_assoc]

/-- **Constructive Multi-Block `ssaCFG` L1 Dominance Preservation (`context_plug_preserves_L1_ssaCFG`)**:
    In ANY arbitrary multi-block `ssaCFG` `BlockContext` `C[·]` (including cyclic CFGs with
    arbitrary `preBlocks`/`postBlocks`), substituting locally L1-valid `rhsNodes` that preserve
    the block terminator and direct SSA results constructively preserves `checkRegionWF_L1`
    on `C[rhsNodes]` — with ZERO reliance on a runtime WF guard or congruence hypothesis. -/
theorem context_plug_preserves_L1_ssaCFG (ctx : BlockContext)
    (outerInScope : List ValueId) (lhsNodes rhsNodes : List IRNode)
    (hkind : ctx.host.body.kind = .ssaCFG)
    (hlhs : checkRegionWF_L1 outerInScope (ctx.plug lhsNodes).body = true)
    (hrhs : checkNodesDominanceL1 outerInScope (ctx.plug rhsNodes).body
              (computeDominators (ctx.plug rhsNodes).body) ctx.blockId ctx.preNodes.length
              (outerInScope ++ ctx.blockArgs ++ nodesDirectResults ctx.preNodes) rhsNodes = true)
    (hdefs : ∀ v, (nodesDirectResults lhsNodes).contains v = (nodesDirectResults rhsNodes).contains v)
    (hterm :
      blockTerminator? ⟨ctx.blockId, ctx.blockArgs, ctx.preNodes ++ lhsNodes ++ ctx.postNodes⟩ =
      blockTerminator? ⟨ctx.blockId, ctx.blockArgs, ctx.preNodes ++ rhsNodes ++ ctx.postNodes⟩) :
    checkRegionWF_L1 outerInScope (ctx.plug rhsNodes).body = true := by
  let rL := (ctx.plug lhsNodes).body
  let rR := (ctx.plug rhsNodes).body
  have hdoms : computeDominators rL = computeDominators rR :=
    plug_computeDominators_eq ctx lhsNodes rhsNodes hterm
  have hfind : ∀ v, (findDefInRegion rL v).map Prod.fst = (findDefInRegion rR v).map Prod.fst :=
    plug_findDefInRegion_map_fst ctx lhsNodes rhsNodes hdefs
  have hdomDefs : ∀ bid v,
      (rL.blocks.foldl (fun acc b2 =>
        if b2.id != bid && blockDominates (computeDominators rR) b2.id bid then
          acc ++ b2.args ++ b2.nodes.foldl (fun a2 m => a2 ++ nodeAllResults m) []
        else acc) []).contains v =
      (rR.blocks.foldl (fun acc b2 =>
        if b2.id != bid && blockDominates (computeDominators rR) b2.id bid then
          acc ++ b2.args ++ b2.nodes.foldl (fun a2 m => a2 ++ nodeAllResults m) []
        else acc) []).contains v :=
    fun bid => plug_domBlockDefs_contains_eq ctx lhsNodes rhsNodes (computeDominators rR) bid hdefs
  change checkRegionWF_L1 outerInScope rL = true at hlhs
  change checkRegionWF_L1 outerInScope rR = true
  unfold checkRegionWF_L1 at hlhs ⊢
  have hkL : rL.kind = .ssaCFG := hkind
  have hkR : rR.kind = .ssaCFG := hkind
  rw [hkL] at hlhs; rw [hkR]
  simp only [Bool.and_eq_true] at hlhs ⊢
  rcases hlhs with ⟨hentryL, hdomL⟩
  refine ⟨?_, ?_⟩
  · rw [← plug_entryBlockHasNoPreds_eq ctx lhsNodes rhsNodes hterm]
    exact hentryL
  · rw [hdoms] at hdomL
    have hblksL : rL.blocks =
        ctx.preBlocks ++ [⟨ctx.blockId, ctx.blockArgs, ctx.preNodes ++ lhsNodes ++ ctx.postNodes⟩] ++ ctx.postBlocks := rfl
    have hblksR : rR.blocks =
        ctx.preBlocks ++ [⟨ctx.blockId, ctx.blockArgs, ctx.preNodes ++ rhsNodes ++ ctx.postNodes⟩] ++ ctx.postBlocks := rfl
    rw [hblksL] at hdomL; rw [hblksR]
    simp only [checkBlocksDominanceL1_append, checkBlocksDominanceL1, Bool.and_true,
      Bool.and_eq_true] at hdomL ⊢
    rcases hdomL with ⟨⟨hpreBL, hmidL⟩, hpostBL⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [← checkBlocksDominanceL1_region_congr outerInScope rL rR (computeDominators rR)
            hfind hdomDefs ctx.preBlocks]
      exact hpreBL
    · rw [checkNodesDominanceL1_append, checkNodesDominanceL1_append,
          Bool.and_eq_true, Bool.and_eq_true] at hmidL ⊢
      rcases hmidL with ⟨⟨hpreNL, _⟩, hpostNL⟩
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [← checkNodesDominanceL1_region_congr outerInScope rL rR (computeDominators rR)
              ctx.blockId hfind (hdomDefs ctx.blockId) ctx.preNodes 0 0
              (outerInScope ++ ctx.blockArgs) (outerInScope ++ ctx.blockArgs) (fun _ => rfl)]
        exact hpreNL
      · simpa [Nat.zero_add] using hrhs
      · have hscope_post : ∀ v,
            (outerInScope ++ ctx.blockArgs ++ nodesDirectResults (ctx.preNodes ++ lhsNodes)).contains v =
            (outerInScope ++ ctx.blockArgs ++ nodesDirectResults (ctx.preNodes ++ rhsNodes)).contains v := by
          intro v
          simp only [nodesDirectResults_append]
          exact contains_append_congr (fun _ => rfl) (contains_append_congr (fun _ => rfl) hdefs) v
        rw [← checkNodesDominanceL1_region_congr outerInScope rL rR (computeDominators rR)
              ctx.blockId hfind (hdomDefs ctx.blockId) ctx.postNodes
              (0 + (ctx.preNodes ++ lhsNodes).length) (0 + (ctx.preNodes ++ rhsNodes).length)
              (outerInScope ++ ctx.blockArgs ++ nodesDirectResults (ctx.preNodes ++ lhsNodes))
              (outerInScope ++ ctx.blockArgs ++ nodesDirectResults (ctx.preNodes ++ rhsNodes))
              hscope_post]
        exact hpostNL
    · rw [← checkBlocksDominanceL1_region_congr outerInScope rL rR (computeDominators rR)
            hfind hdomDefs ctx.postBlocks]
      exact hpostBL

/-- **Constructive Multi-Block `graphRegion` L1 Preservation (`context_plug_preserves_L1_graphRegion`)**:
    In ANY multi-block `graphRegion` `BlockContext` `C[·]`, substituting locally L1-valid
    `rhsNodes` preserving direct SSA results constructively preserves `checkRegionWF_L1`. -/
theorem context_plug_preserves_L1_graphRegion (ctx : BlockContext)
    (outerInScope : List ValueId) (lhsNodes rhsNodes : List IRNode)
    (hkind : ctx.host.body.kind = .graphRegion)
    (hlhs : checkRegionWF_L1 outerInScope (ctx.plug lhsNodes).body = true)
    (hrhs : checkNodesChildrenL1
              (outerInScope ++ regionTopLevelDefined (ctx.plug rhsNodes).body) rhsNodes = true)
    (hdefs : ∀ v, (nodesDirectResults lhsNodes).contains v = (nodesDirectResults rhsNodes).contains v) :
    checkRegionWF_L1 outerInScope (ctx.plug rhsNodes).body = true := by
  let rL := (ctx.plug lhsNodes).body
  let rR := (ctx.plug rhsNodes).body
  have hscope : ∀ v,
      (outerInScope ++ regionTopLevelDefined rL).contains v =
      (outerInScope ++ regionTopLevelDefined rR).contains v :=
    contains_append_congr (fun _ => rfl) (plug_regionTopLevelDefined_contains_eq ctx lhsNodes rhsNodes hdefs)
  change checkRegionWF_L1 outerInScope rL = true at hlhs
  change checkRegionWF_L1 outerInScope rR = true
  unfold checkRegionWF_L1 at hlhs ⊢
  have hkL : rL.kind = .graphRegion := hkind
  have hkR : rR.kind = .graphRegion := hkind
  rw [hkL] at hlhs; rw [hkR]
  have hblksL : rL.blocks =
      ctx.preBlocks ++ [⟨ctx.blockId, ctx.blockArgs, ctx.preNodes ++ lhsNodes ++ ctx.postNodes⟩] ++ ctx.postBlocks := rfl
  have hblksR : rR.blocks =
      ctx.preBlocks ++ [⟨ctx.blockId, ctx.blockArgs, ctx.preNodes ++ rhsNodes ++ ctx.postNodes⟩] ++ ctx.postBlocks := rfl
  rw [hblksL] at hlhs; rw [hblksR]
  simp only [checkBlocksChildrenL1_append, checkBlocksChildrenL1, checkNodesChildrenL1_append,
    Bool.and_true, Bool.and_eq_true] at hlhs ⊢
  rcases hlhs with ⟨⟨hpreBL, ⟨hpreNL, _⟩, hpostNL⟩, hpostBL⟩
  refine ⟨⟨?_, ⟨?_, hrhs⟩, ?_⟩, ?_⟩
  · rw [← checkBlocksChildrenL1_scope_congr _ _ ctx.preBlocks hscope]; exact hpreBL
  · rw [← checkNodesChildrenL1_scope_congr _ _ ctx.preNodes hscope]; exact hpreNL
  · rw [← checkNodesChildrenL1_scope_congr _ _ ctx.postNodes hscope]; exact hpostNL
  · rw [← checkBlocksChildrenL1_scope_congr _ _ ctx.postBlocks hscope]; exact hpostBL

/-- **Unified Constructive Multi-Block L1 Preservation (`context_plug_preserves_L1`)**:
    Works uniformly for BOTH `ssaCFG` and `graphRegion` regions of arbitrary block count. -/
theorem context_plug_preserves_L1 (ctx : BlockContext)
    (outerInScope : List ValueId) (lhsNodes rhsNodes : List IRNode)
    (hlhs : checkRegionWF_L1 outerInScope (ctx.plug lhsNodes).body = true)
    (hrhs_local :
      match ctx.host.body.kind with
      | .ssaCFG =>
          checkNodesDominanceL1 outerInScope (ctx.plug rhsNodes).body
            (computeDominators (ctx.plug rhsNodes).body) ctx.blockId ctx.preNodes.length
            (outerInScope ++ ctx.blockArgs ++ nodesDirectResults ctx.preNodes) rhsNodes = true
      | .graphRegion =>
          checkNodesChildrenL1
            (outerInScope ++ regionTopLevelDefined (ctx.plug rhsNodes).body) rhsNodes = true)
    (hdefs : ∀ v, (nodesDirectResults lhsNodes).contains v = (nodesDirectResults rhsNodes).contains v)
    (hterm :
      blockTerminator? ⟨ctx.blockId, ctx.blockArgs, ctx.preNodes ++ lhsNodes ++ ctx.postNodes⟩ =
      blockTerminator? ⟨ctx.blockId, ctx.blockArgs, ctx.preNodes ++ rhsNodes ++ ctx.postNodes⟩) :
    checkRegionWF_L1 outerInScope (ctx.plug rhsNodes).body = true := by
  cases hk : ctx.host.body.kind with
  | ssaCFG =>
      rw [hk] at hrhs_local
      exact context_plug_preserves_L1_ssaCFG ctx outerInScope lhsNodes rhsNodes hk hlhs hrhs_local hdefs hterm
  | graphRegion =>
      rw [hk] at hrhs_local
      exact context_plug_preserves_L1_graphRegion ctx outerInScope lhsNodes rhsNodes hk hlhs hrhs_local hdefs

/-- **Constructive Single-Block L1 Dominance Preservation (`context_plug_preserves_L1_singleBlock`)**:
    Direct specialization of `context_plug_preserves_L1_ssaCFG` retained for API compatibility. -/
theorem context_plug_preserves_L1_singleBlock (ctx : BlockContext)
    (outerInScope : List ValueId) (lhsNodes rhsNodes : List IRNode)
    (_hpre_empty : ctx.preBlocks = []) (_hpost_empty : ctx.postBlocks = [])
    (hkind : ctx.host.body.kind = .ssaCFG)
    (_hreg_congr : ∀ inS₁ inS₂, (∀ v, inS₁.contains v = inS₂.contains v) →
      ∀ reg, checkRegionWF_L1 inS₁ reg = checkRegionWF_L1 inS₂ reg)
    (hlhs : checkRegionWF_L1 outerInScope (ctx.plug lhsNodes).body = true)
    (hrhs : checkNodesDominanceL1 outerInScope (ctx.plug rhsNodes).body
              (computeDominators (ctx.plug rhsNodes).body) ctx.blockId ctx.preNodes.length
              (outerInScope ++ ctx.blockArgs ++ nodesDirectResults ctx.preNodes) rhsNodes = true)
    (hdefs : ∀ v, (nodesDirectResults lhsNodes).contains v = (nodesDirectResults rhsNodes).contains v)
    (hterm :
      blockTerminator? ⟨ctx.blockId, ctx.blockArgs, ctx.preNodes ++ lhsNodes ++ ctx.postNodes⟩ =
      blockTerminator? ⟨ctx.blockId, ctx.blockArgs, ctx.preNodes ++ rhsNodes ++ ctx.postNodes⟩) :
    checkRegionWF_L1 outerInScope (ctx.plug rhsNodes).body = true :=
  context_plug_preserves_L1_ssaCFG ctx outerInScope lhsNodes rhsNodes hkind hlhs hrhs hdefs hterm

private theorem checkNodesSymbols_L5_deep_append (xs ys : List IRNode) :
    checkNodesSymbols_L5_deep (xs ++ ys) =
      (checkNodesSymbols_L5_deep xs && checkNodesSymbols_L5_deep ys) := by
  induction xs with
  | nil => simp [checkNodesSymbols_L5_deep]
  | cons x rest ih =>
      simp only [List.cons_append, checkNodesSymbols_L5_deep, ih, Bool.and_assoc]

private theorem checkBlocksSymbols_L5_deep_append (bs₁ bs₂ : List IRBlock) :
    checkBlocksSymbols_L5_deep (bs₁ ++ bs₂) =
      (checkBlocksSymbols_L5_deep bs₁ && checkBlocksSymbols_L5_deep bs₂) := by
  induction bs₁ with
  | nil => simp [checkBlocksSymbols_L5_deep]
  | cons b rest ih =>
      cases b
      simp only [List.cons_append, checkBlocksSymbols_L5_deep, ih, Bool.and_assoc]

private theorem foldl_symEntries_append (acc : List SymbolEntry) (bs : List IRBlock) :
    bs.foldl (fun a b => a ++ b.nodes.filterMap extractNodeSymbolDef?) acc =
    acc ++ bs.foldl (fun a b => a ++ b.nodes.filterMap extractNodeSymbolDef?) [] := by
  induction bs generalizing acc with
  | nil => simp
  | cons b rest ih =>
      simp only [List.foldl_cons]
      rw [ih (acc := acc ++ b.nodes.filterMap extractNodeSymbolDef?),
          ih (acc := [] ++ b.nodes.filterMap extractNodeSymbolDef?),
          List.nil_append, List.append_assoc]

/-- **Constructive Deep L5 Symbol-Table Preservation (`context_plug_preserves_L5_deep`)**:
    In ANY `BlockContext` `C[·]`, substituting `rhsNodes` with valid nested symbol tables
    and the same top-level defined symbol names constructively preserves deep L5
    (`checkRegionSymbols_L5_deep`). -/
theorem context_plug_preserves_L5_deep (ctx : BlockContext) (isSymTab : Bool)
    (lhsNodes rhsNodes : List IRNode)
    (hlhs : checkRegionSymbols_L5_deep isSymTab (ctx.plug lhsNodes).body = true)
    (hrhs : checkNodesSymbols_L5_deep rhsNodes = true)
    (hsyms :
      (lhsNodes.filterMap extractNodeSymbolDef?).map (·.name) =
      (rhsNodes.filterMap extractNodeSymbolDef?).map (·.name)) :
    checkRegionSymbols_L5_deep isSymTab (ctx.plug rhsNodes).body = true := by
  unfold checkRegionSymbols_L5_deep at hlhs ⊢
  simp only [Bool.and_eq_true] at hlhs ⊢
  rcases hlhs with ⟨huniqL, hdeepL⟩
  refine ⟨?_, ?_⟩
  · have hnames :
        ((collectSymbolTableEntries (ctx.plug lhsNodes).body).map (·.name)) =
        ((collectSymbolTableEntries (ctx.plug rhsNodes).body).map (·.name)) := by
      unfold collectSymbolTableEntries
      simp only [BlockContext.plug, List.foldl_append, List.foldl_cons, List.foldl_nil]
      let preS := ctx.preBlocks.foldl (fun acc b => acc ++ b.nodes.filterMap extractNodeSymbolDef?) []
      have hL := foldl_symEntries_append (preS ++ (ctx.preNodes ++ lhsNodes ++ ctx.postNodes).filterMap extractNodeSymbolDef?) ctx.postBlocks
      have hR := foldl_symEntries_append (preS ++ (ctx.preNodes ++ rhsNodes ++ ctx.postNodes).filterMap extractNodeSymbolDef?) ctx.postBlocks
      change (ctx.postBlocks.foldl (fun a b => a ++ b.nodes.filterMap extractNodeSymbolDef?)
                (preS ++ (ctx.preNodes ++ lhsNodes ++ ctx.postNodes).filterMap extractNodeSymbolDef?)).map (·.name) =
             (ctx.postBlocks.foldl (fun a b => a ++ b.nodes.filterMap extractNodeSymbolDef?)
                (preS ++ (ctx.preNodes ++ rhsNodes ++ ctx.postNodes).filterMap extractNodeSymbolDef?)).map (·.name)
      rw [hL, hR]
      simp only [List.filterMap_append, List.map_append, hsyms]
    have huniq_eq :
        checkSymbolTableUnique_L5 (ctx.plug lhsNodes).body =
        checkSymbolTableUnique_L5 (ctx.plug rhsNodes).body := by
      unfold checkSymbolTableUnique_L5; rw [hnames]
    rw [← huniq_eq]; exact huniqL
  · simp only [BlockContext.plug, checkBlocksSymbols_L5_deep_append, checkBlocksSymbols_L5_deep,
      checkNodesSymbols_L5_deep_append, Bool.and_eq_true, Bool.and_true] at hdeepL ⊢
    rcases hdeepL with ⟨⟨hpreB, ⟨hpreN, _⟩, hpostN⟩, hpostB⟩
    exact ⟨⟨hpreB, ⟨hpreN, hrhs⟩, hpostN⟩, hpostB⟩

/-- **Full Constructive Outer-Context WF Preservation (`context_plug_preserves_checkCompositeWF`)**:
    In ANY arbitrary multi-block `ssaCFG` or `graphRegion` `BlockContext` `C[·]`, substituting
    locally well-formed `rhsNodes` for `lhsNodes` constructively preserves the ENTIRE deep
    `checkCompositeWF` predicate (L1 dominance/isolation + L3 segments + Placement +
    L4 terminators/CFG arities + L5 symbol tables) — with ZERO reliance on a runtime WF guard. -/
theorem context_plug_preserves_checkCompositeWF (ctx : BlockContext)
    (lhsNodes rhsNodes : List IRNode)
    (hlhs : checkCompositeWF (ctx.plug lhsNodes) = true)
    (hrhs_L1 :
      let boundInputs := ctx.host.boundary.operands.foldl (fun acc (_, vs) => acc ++ vs) []
      match ctx.host.body.kind with
      | .ssaCFG =>
          checkNodesDominanceL1 boundInputs (ctx.plug rhsNodes).body
            (computeDominators (ctx.plug rhsNodes).body) ctx.blockId ctx.preNodes.length
            (boundInputs ++ ctx.blockArgs ++ nodesDirectResults ctx.preNodes) rhsNodes = true
      | .graphRegion =>
          checkNodesChildrenL1
            (boundInputs ++ regionTopLevelDefined (ctx.plug rhsNodes).body) rhsNodes = true)
    (hrhs_L3 : checkNodesSegments_L3_deep rhsNodes = true)
    (hrhs_Pl :
      let initAnc := match ctx.host.boundary.enclosingOp? with | some p => [p] | none => []
      checkNodesPlacement_deep ctx.host.boundary.enclosingOp? initAnc rhsNodes = true)
    (hrhs_L4 : checkNodesTermChildren_L4 rhsNodes = true)
    (hrhs_L5 : checkNodesSymbols_L5_deep rhsNodes = true)
    (hdefs : ∀ v, (nodesDirectResults lhsNodes).contains v = (nodesDirectResults rhsNodes).contains v)
    (hterm :
      blockTerminator? ⟨ctx.blockId, ctx.blockArgs, ctx.preNodes ++ lhsNodes ++ ctx.postNodes⟩ =
      blockTerminator? ⟨ctx.blockId, ctx.blockArgs, ctx.preNodes ++ rhsNodes ++ ctx.postNodes⟩)
    (hnoMid :
      checkNoMidBlockTerminators_L4 (ctx.preNodes ++ rhsNodes ++ ctx.postNodes) = true)
    (hsyms :
      (lhsNodes.filterMap extractNodeSymbolDef?).map (·.name) =
      (rhsNodes.filterMap extractNodeSymbolDef?).map (·.name)) :
    checkCompositeWF (ctx.plug rhsNodes) = true := by
  unfold checkCompositeWF at hlhs ⊢
  simp only [BlockContext.plug, Bool.and_eq_true] at hlhs ⊢
  rcases hlhs with ⟨⟨⟨⟨hL1, hL3⟩, hPl⟩, hL4⟩, hL5⟩
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · exact context_plug_preserves_L1 ctx _ lhsNodes rhsNodes hL1 hrhs_L1 hdefs hterm
  · exact context_plug_preserves_L3_deep ctx lhsNodes rhsNodes hL3 hrhs_L3
  · exact context_plug_preserves_placement_deep ctx _ _ lhsNodes rhsNodes hPl hrhs_Pl
  · exact context_plug_preserves_L4_deep ctx _ lhsNodes rhsNodes hL4 hrhs_L4 hterm hnoMid
  · exact context_plug_preserves_L5_deep ctx _ lhsNodes rhsNodes hL5 hrhs_L5 hsyms


end Essence
