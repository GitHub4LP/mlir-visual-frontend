import Essence.Morphism.Template
import Essence.Morphism.SSA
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

/-- A copy also moves the storage type of the payload, even to a fresh node
    or a differently named property. -/
def copyNodeProp (src : IRNode) (field : String) (dst : IRNode) (name : String) (v : Term) : IRNode :=
  let other := dst.propTypes.filter (·.1 != name)
  let types := match src.propTypes.lookup field with
    | some ty => (name, ty) :: other
    | none => other
  { setNodeProp dst name v with propTypes := types }

/-- Apply a single declarative `PropTransform` from `matchedNodes` onto `rhsNodes`. -/
def applyOnePropTransform (matchedNodes : List IRNode) (pt : PropTransform)
    (rhsNodes : List IRNode) : Option (List IRNode) :=
  match pt with
  | .copy srcIdx srcProp dstIdx dstProp => do
      let sn ← matchedNodes[srcIdx]?
      let v ← getNodeProp sn srcProp
      let dn ← rhsNodes[dstIdx]?
      return rhsNodes.set dstIdx (copyNodeProp sn srcProp dn dstProp v)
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
        rhsNodes[d]? = some dn ∧ out[d]? = some (copyNodeProp sn sp dn dp v) ∧
        getNodeProp (copyNodeProp sn sp dn dp v) dp = some v) ∧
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
        rhsNodes[d]? = some dn ∧ out[d]? = some (copyNodeProp sn sp dn dp v) ∧
        getNodeProp (copyNodeProp sn sp dn dp v) dp = some v := by
    intro rhsNodes s sp d dp out h
    unfold applyOnePropTransform at h
    cases hs : matchedNodes[s]? with
    | none => simp [hs] at h
    | some sn =>
        cases hp : getNodeProp sn sp with
        | none => simp [hs, hp] at h
        | some v =>
            cases hd : rhsNodes[d]? with
            | none => simp [hs, hd] at h
            | some dn =>
                simp [hs, hp, hd] at h
                subst h
                have hdlt : d < rhsNodes.length := (List.getElem?_eq_some_iff.mp hd).1
                refine ⟨List.length_set, sn, v, dn, rfl, hp, rfl, ?_, by simp [getNodeProp, copyNodeProp, setNodeProp]⟩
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

def IRNode.singleResultSource? (n : IRNode) : Option TypeSource := do
  let [slot] := n.schema.results | none
  n.schema.source? n.schema.inputTerms slot

/-- Attribute copies have already been applied. Missing values and type
    observations cannot be read from the payload of a different binding. -/
def IRNode.inferSingleResult? (n : IRNode) (types : List (ValueId × Term)) : Option Term := do
  let src ← n.singleResultSource?
  let inputs := (n.schema.operands.zip n.operandVals).filterMap fun (s, vs) => do
    let [v] := vs | none
    return (← s.elemVar?, ← types.lookup v)
  let props := n.schema.properties.flatMap (·.bindings n.propTerms n.propTypes)
  src.eval ((inputs ++ props).lookup ·)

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
  deriving Repr

/-- Reuse both complete WF reports. Definite failure overrides either unknown. -/
private def graphPairVerdict (lhs rhs : DerivedComposite) : Verdict :=
  Verdict.and (Verdict.and lhs.wfVerdict rhs.wfVerdict)
    (Verdict.ofBool (!lhs.unsat && !rhs.unsat))

private theorem graphPairVerdict_reject_iff (lhs rhs : CompositeDef) (rounds : Nat) :
    let l := deriveComposite lhs rounds
    let r := deriveComposite rhs rounds
    graphPairVerdict l r = .reject ↔
      (l.wellFormed && r.wellFormed && !l.unsat && !r.unsat) = false := by
  have wf (c : CompositeDef) : (deriveComposite c rounds).wfVerdict = .reject ↔
      (deriveComposite c rounds).wellFormed = false := diagnoseCompositeWF_verdict_reject_iff c
  simp only [graphPairVerdict, Verdict.and_reject_iff, wf]
  grind [Verdict.ofBool]

/-- A concrete redirect may defer alias checking to the actual host. Other
    structural obligations are never discharged by type evidence. -/
def GraphRewriteReport.canSpecialize (r : GraphRewriteReport) (redirect : Bool := false) : Bool :=
  !r.valid && r.lhsWF && r.rhsWF && !r.lhsUnsat && !r.rhsUnsat &&
    (r.refinement.structureRefines || (redirect && r.refinement.structureExceptAliases))

/-- Reuse both derivations when an expansion requires mutual refinement. -/
def checkDerivedRewrite (dL dR : DerivedComposite) : GraphRewriteReport :=
  let ref   := checkSchemaRefinement dL.schema dR.schema
  let ok    := dL.wellFormed && dR.wellFormed && !dL.unsat && !dR.unsat && ref.refines
  { valid      := ok
    verdict    := Verdict.and (graphPairVerdict dL dR) ref.verdict
    lhsWF      := dL.wellFormed
    rhsWF      := dR.wellFormed
    lhsUnsat   := dL.unsat
    rhsUnsat   := dR.unsat
    refinement := ref }

/-- Certified checker for a `Graph₁ ⟹ Graph₂` rewrite rule:
    both sides must be deeply well-formed (L1/Placement/L3/L4/L5) without a detected contradiction,
    and `derive(rhs)` must refine `derive(lhs)` across all 7 mechanism families,
    port domains, and cross-port relational equalities.
    Acceptance requires definite WF on both sides and a definite refinement. -/
def checkGraphRewrite (rw : GraphRewrite) : GraphRewriteReport :=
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
  /-- Zero-based RHS positions with no source. All other targets are
      linked in order, independently on each side. -/
  createdOperands     : List Nat := []
  createdResults      : List Nat := []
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

/-- Reserve the created slots before placing the ordered source groups. -/
private def linkedPositions (count : Nat) (created : List Nat) : List Nat :=
  (List.range count).filter fun i => !created.contains i

private def placeLinks (count : Nat) (created : List Nat) (links : List (PortRef × PortRef)) :=
  if created.isEmpty then links else
  let positions := linkedPositions count created
  links.map fun (p, q) => (p, { q with index := positions[q.index]?.getD count })

def BoundaryMorphism.toTau (m : BoundaryMorphism) (src tgt : CompositeBoundary) : Tau src tgt :=
  let (ins, inDrops) := sideLinksAndDrops .input 0 0 m.operandArities
  let (outs, outDrops) := sideLinksAndDrops .output 0 0 m.resultArities
  { links := placeLinks tgt.operands.length m.createdOperands ins ++
             placeLinks tgt.results.length m.createdResults outs
    dropped := inDrops ++ outDrops
    created := m.createdOperands.map (PortRef.mk .input) ++ m.createdResults.map (PortRef.mk .output)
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
  m.createdOperands.isEmpty && m.createdResults.isEmpty && !m.changesTypes &&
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
  /-- Instance evidence for newly generated values only. -/
  rhsTypes       : List (ValueId × Term) := []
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
        let b := gm.boundary
        let inferred := τ.induceBoundary lhsOpDoms lhsResDoms b.allowedAddedEffects b.allowWeakerSpec
        if b.createdOperands.isEmpty && b.createdResults.isEmpty then inferred else
          -- Converter domains describe linked positions only. Check them
          -- separately from any constraints on the entire RHS.
          { inferred with
            createdOperands := b.createdOperands, createdResults := b.createdResults
            targetOpDomains := b.targetOpDomains, targetResDomains := b.targetResDomains }
      else gm.boundary
  | none => gm.boundary

/-- Structured verification report for a `GraphMorphism`. -/
structure GraphMorphismReport where
  valid       : Bool
  verdict     : Verdict := .accept
  constraintVerdict : Verdict
  unmatchedCalls : List OpaquePred
  isIdentity  : Bool
  lhsWF       : Bool
  rhsWF       : Bool
  lhsUnsat    : Bool
  rhsUnsat    : Bool
  violations  : List RefinementViolation
  sitePremises : List EnvironmentUse := []
  deriving Repr

/-- An inconclusive core implication can be checked on a concrete match.
    Structural failures and refuted implications cannot be bypassed. -/
def GraphMorphismReport.canSpecialize (r : GraphMorphismReport) : Bool :=
  !r.isIdentity && !r.valid && r.lhsWF && r.rhsWF && !r.lhsUnsat && !r.rhsUnsat &&
    r.violations.isEmpty && r.constraintVerdict == .unknown

/-- Scheduling never changes the generic certificate. -/
def GraphMorphismReport.schedulable (r : GraphMorphismReport) : Bool :=
  r.valid || r.canSpecialize || !r.sitePremises.isEmpty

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

/-- Three-valued domain agreement between a supplied value domain `dSup` and an expected
    target domain `dExp`:
    - `.reject`  when `meetTermC dSup dExp = none` (provably disjoint across all models);
    - `.accept`  when `dSup ≠ .any` and `termCSubsumes dSup dExp` (every model of `dSup`
      semantically satisfies `dExp`);
    - `.unknown` otherwise (unconstrained `.any` or overlapping non-subsuming domains). -/
def domainAgreementVerdict (dSup dExp : TermConstraint) : Verdict :=
  if (meetTermC dSup dExp).isNone then .reject
  else if dSup != .any && termCSubsumes dSup dExp then .accept
  else .unknown

def Tau.targetIndices {src tgt} (τ : Tau src tgt) (side : PortSide) (i : Nat) : List Nat :=
  τ.links.filterMap fun (p, q) => if p == ⟨side, i⟩ then some q.index else none

/-- Read the same ordered links in the checker and the materializer. The
    second component says whether the host value itself is reused. -/
def Tau.route {src tgt} (τ : Tau src tgt) (side : PortSide) (i : Nat)
    (mask : List Bool) (changesTypes : Bool) : List Nat × Bool :=
  let js := τ.targetIndices side i
  (js, js.length == 1 && !(mask[i]?.getD (changesTypes || τ.created.isEmpty)))

/-- Keep all constraints on both sides. A non-identity correspondence
    compares the jointly retained ports, including their ordered ranges.
    Retyped and private ports still need a witness in the target formula. -/
def BoundaryMorphism.contracts {src tgt} (b : BoundaryMorphism) (τ : Tau src tgt)
    (lhs rhs : OpSchema) : BoundaryContract × BoundaryContract :=
  let uses := rhs.mechanisms.symbol.symbolUses
  if b.isIdentity lhs.operands.length lhs.results.length then
    (lhs.contractOn uses, rhs.contract)
  else
    let direct (side : PortSide) (mask : List Bool) (xs ys : List PortSlot) :=
      xs.zipIdx.filterMap fun (x, i) => do
        let ([j], true) := τ.route side i mask b.changesTypes | none
        let y ← ys[j]?
        -- Compare scalar aliases only when both sides provide them.
        if x.elemVar?.isSome && y.elemVar?.isSome then return (x, y)
        return ({ x with elemVar? := none }, { y with elemVar? := none })
    let pairs := direct .input b.operandCastMask lhs.operands rhs.operands ++
      direct .output b.resultCastMask lhs.results rhs.results
    (lhs.contractOn uses (pairs.map Prod.fst), rhs.contractOn uses (pairs.map Prod.snd))

def GraphMorphism.contracts (gm : GraphMorphism) : BoundaryContract × BoundaryContract :=
  let lhs := deriveComposite gm.lhs gm.rounds
  let rhs := deriveComposite gm.rhs gm.rounds
  let b := gm.effectiveBoundary lhs
  b.contracts (b.toTau gm.lhs.boundary gm.rhs.boundary) lhs.schema rhs.schema

def GraphMorphism.agrees (gm : GraphMorphism) (ρ σ : Env) : Prop :=
  gm.contracts.1.observe ρ = gm.contracts.2.observe σ

/-- The converter constrains only linked targets, in group order. A manual
    arity cannot bypass a converter's domain requirements. -/
def TypeConverterSpec.boundaryChecks {src tgt} (tc : TypeConverterSpec)
    (lhs rhs : OpSchema) (τ : Tau src tgt) : List (Verdict × RefinementViolation) :=
  let dom := fun (schema : OpSchema) (slot : PortSlot) =>
    (slot.elemVar?.map (lookupPortDomain schema.formula.core)).getD .any
  let checkSide (kind : String) (side : PortSide) (fromSlots toSlots : List PortSlot) :
      List (Verdict × RefinementViolation) :=
    fromSlots.zipIdx.flatMap fun (slot, i) =>
      match matchTypeConversionMany tc.rules (dom lhs slot) with
      | none => []
      | some expected =>
        let indices := τ.targetIndices side i
        if indices.length != expected.length then
          [(Verdict.reject, { dimension := "type_converter", message := s!"{kind} port {i} disagrees with converter arity" })]
        else (indices.zip expected).map fun (j, d) =>
          let actual := (toSlots[j]?.map (dom rhs)).getD .any
          let msg := s!"RHS {kind} {j} conflicts with converter target for source {i}"
          (domainAgreementVerdict actual d, { dimension := "target_domains", message := msg })
  checkSide "operand" .input lhs.operands rhs.operands ++
  checkSide "result" .output lhs.results rhs.results

/-- Certified checker for a general `GraphMorphism`:
    - When `boundary` is `1:1` same-type identity (`τ = id`), reduces identically to `checkGraphRewrite`
      (full 7-family + port-domain + cross-port relational refinement).
    - For general `1:1` cross-type, `1:N`, or `0:1` boundaries, enforces deep WF, satisfiability,
      exact accounting of linked, dropped and created ports, `IsolatedFromAbove`, effect accounting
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
      constraintVerdict := rep.refinement.constraintVerdict
      unmatchedCalls := rep.refinement.unmatchedCalls
      isIdentity := true
      lhsWF      := rep.lhsWF
      rhsWF      := rep.rhsWF
      lhsUnsat   := rep.lhsUnsat
      rhsUnsat   := rep.rhsUnsat
      violations := rep.refinement.violations
      sitePremises := rep.sitePremises }
  else
    let opLenOk  := effB.operandArities.length == dL.schema.operands.length
    let opSumOk  := effB.operandArities.sum + effB.createdOperands.length == dR.schema.operands.length
    let resLenOk := effB.resultArities.length == dL.schema.results.length
    let resSumOk := effB.resultArities.sum + effB.createdResults.length == dR.schema.results.length
    let τ := effB.toTau gm.lhs.boundary gm.rhs.boundary
    let tauOk := τ.verdict == .accept && effB.createdOperands.Nodup && effB.createdResults.Nodup
    let isoOk    := !(dL.schema.mechanisms.placement.isolatedFromAbove && !dR.schema.mechanisms.placement.isolatedFromAbove)
    let effOk    := effectSetSubsumesWithAllowed dR.schema.mechanisms.effect.effects
                      dL.schema.mechanisms.effect.effects effB.allowedAddedEffects
    let specOk   := effB.allowWeakerSpec ||
                      specLe dL.schema.mechanisms.effect.speculatability dR.schema.mechanisms.effect.speculatability
    let opDomViols  := checkTargetDomains dR.schema.formula.core dR.schema.operands effB.targetOpDomains "operand"
    let resDomViols := checkTargetDomains dR.schema.formula.core dR.schema.results effB.targetResDomains "result"
    let tcChecks := gm.typeConverter?.toList.flatMap (·.boundaryChecks dL.schema dR.schema τ)
    let tcViols := tcChecks.filterMap fun (v, issue) => if v == .reject then some issue else none
    let (src, tgt) := effB.contracts τ dL.schema dR.schema
    let comparison := src.compare tgt
    let constraintVerdict := comparison.verdict
    let failures := if constraintVerdict == .reject then
        { dimension := "constraints", message := "no target model for a retained boundary assignment" } :: tcViols
      else tcViols
    let viols : List RefinementViolation :=
      checkSlotGroups dL.schema.fixedGroups dR.schema.fixedGroups "property/region/successor" ++
      (if opLenOk then [] else [{ dimension := "boundary", message := "operandArities length mismatch with LHS" }]) ++
      (if opSumOk then [] else [{ dimension := "boundary", message := "linked and created operand counts mismatch RHS" }]) ++
      (if resLenOk then [] else [{ dimension := "boundary", message := "resultArities length mismatch with LHS" }]) ++
      (if resSumOk then [] else [{ dimension := "boundary", message := "linked and created result counts mismatch RHS" }]) ++
      (if tauOk then [] else [{ dimension := "tau", message := "BoundaryMorphism does not induce an accepted relational Tau correspondence" }]) ++
      (if isoOk then [] else [{ dimension := "placement", message := "RHS loses IsolatedFromAbove" }]) ++
      (if effOk then [] else [{ dimension := "effect", message := "RHS introduces unlicensed memory effects beyond LHS" }]) ++
      (if specOk then [] else [{ dimension := "speculatability", message := "RHS weakens speculatability" }]) ++
      opDomViols ++ resDomViols ++ failures
    let coreOK := constraintVerdict == .accept || src.coversCore tgt
    let ok := dL.wellFormed && dR.wellFormed && !dL.unsat && !dR.unsat && coreOK && viols.isEmpty
    let covered := dR.schema.requirements.all dL.schema.requirements.contains &&
      dR.schema.mechanisms.symbol.symbolUses.all dL.schema.mechanisms.symbol.symbolUses.contains
    -- A source-free input still needs a materialization at the match site.
    let checks := refinementVerdict viols.isEmpty (covered && effB.createdOperands.isEmpty &&
      tcChecks.all (·.1 == .accept) && constraintVerdict == .accept)
    { valid      := ok
      verdict    := Verdict.and (graphPairVerdict dL dR) checks
      constraintVerdict
      unmatchedCalls := comparison.unmatchedCalls
      isIdentity := false
      lhsWF      := dL.wellFormed
      rhsWF      := dR.wellFormed
      lhsUnsat   := dL.unsat
      rhsUnsat   := dR.unsat
      violations := viols }

private theorem refinementVerdict_accept_right {x y : Bool} :
    refinementVerdict x y = .accept → y = true := by
  cases x <;> cases y <;> decide

/-- Generic execution requires a witness for the modeled constraints
    even when an external verifier remains open. -/
theorem checkGraphMorphism_core_sound (gm : GraphMorphism)
    (ok : (checkGraphMorphism gm).valid = true) :
    gm.contracts.1.CoreEntails gm.contracts.2 := by
  unfold checkGraphMorphism at ok
  unfold GraphMorphism.contracts
  dsimp only at ok ⊢
  split at ok
  · rename_i same
    simp only [BoundaryMorphism.contracts, same, ↓reduceIte]
    exact checkGraphRewrite_core_sound _ ok
  · have core := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
    rw [Bool.or_eq_true, beq_iff_eq] at core
    exact core.elim (fun h => (BoundaryContract.check_accept _ _ h).core)
      (BoundaryContract.coversCore_sound _ _)

/-- A single witness transfers the complete formula on the observed
    boundary for both rewrites and conversions. -/
theorem checkGraphMorphism_transfers (gm : GraphMorphism)
    (ok : (checkGraphMorphism gm).verdict = .accept) :
    (deriveComposite gm.lhs gm.rounds).schema.formula.Transfers
      (deriveComposite gm.rhs gm.rounds).schema.formula gm.agrees id := by
  unfold checkGraphMorphism at ok
  unfold GraphMorphism.agrees GraphMorphism.contracts
  dsimp only at ok ⊢
  split at ok
  · rename_i same
    simp only [BoundaryMorphism.contracts, same, ↓reduceIte]
    exact (checkGraphRewrite_verdict_accept_sound _ ok).2
  · rename_i general
    have checks := refinementVerdict_accept_right (Verdict.and_accept_iff.mp ok).2
    simp only [Bool.and_eq_true, beq_iff_eq] at checks
    have law := BoundaryContract.check_accept _ _ checks.2
    simp only [BoundaryMorphism.contracts, general] at law ⊢
    exact law

theorem checkGraphMorphism_verdict_reject_iff (gm : GraphMorphism) :
    let r := checkGraphMorphism gm
    r.verdict = .reject ↔
      (r.lhsWF && r.rhsWF && !r.lhsUnsat && !r.rhsUnsat) = false ∨
      (if r.isIdentity then
        (checkSchemaRefinement (deriveComposite gm.lhs gm.rounds).schema
          (deriveComposite gm.rhs gm.rounds).schema).verdict = .reject
      else r.violations.isEmpty = false) := by
  unfold checkGraphMorphism
  dsimp only
  split
  · exact checkGraphRewrite_verdict_reject_iff _
  · simp only [Verdict.and_reject_iff, graphPairVerdict_reject_iff, refinementVerdict_reject_iff,
      Bool.false_eq_true, ↓reduceIte]

theorem checkGraphMorphism_verdict_accept_valid (gm : GraphMorphism)
    (hacc : (checkGraphMorphism gm).verdict = .accept) :
    (checkGraphMorphism gm).valid = true := by
  have hn : ¬ (checkGraphMorphism gm).verdict = .reject := by rw [hacc]; decide
  have hr := checkGraphMorphism_verdict_reject_iff gm
  dsimp only at hr
  rw [hr] at hn
  unfold checkGraphMorphism at hacc hn ⊢
  dsimp only at hacc hn ⊢
  split at hacc
  · rename_i hid
    simp only [hid, ↓reduceIte]
    exact (checkGraphRewrite_verdict_accept_sound _ hacc).1
  · rename_i hid
    simp only [hid, ↓reduceIte, Bool.false_eq_true, not_or] at hn ⊢
    have ok (x : Bool) (h : ¬ x = false) : x = true := by simpa using h
    have checks := refinementVerdict_accept_right (Verdict.and_accept_iff.mp hacc).2
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true]
    exact ⟨⟨ok _ hn.1, Or.inl (Bool.and_eq_true_iff.mp checks).2⟩, ok _ hn.2⟩

/-- The non-identity driver can only schedule complete, disjoint correspondences. -/
theorem checkGraphMorphism_tau (gm : GraphMorphism) (ok : (checkGraphMorphism gm).valid = true)
    (general : (checkGraphMorphism gm).isIdentity = false) :
    let b := gm.effectiveBoundary (deriveComposite gm.lhs gm.rounds)
    (b.toTau gm.lhs.boundary gm.rhs.boundary).Accepted ∧
      b.createdOperands.Nodup ∧ b.createdResults.Nodup := by
  unfold checkGraphMorphism at ok general
  dsimp only at ok general ⊢
  split at ok
  · rename_i h
    simp [h] at general
  · simp only [Bool.and_eq_true, List.isEmpty_iff, List.append_eq_nil_iff] at ok
    have tau := ok.2.1.1.1.1.1.1.2
    split at tau
    · rename_i h
      simp only [beq_iff_eq, decide_eq_true_eq] at h
      exact ⟨(Tau.verdict_accept_iff _).mp h.1.1, h.1.2, h.2⟩
    · contradiction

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
  simp [checkGraphMorphism, GraphMorphism.effectiveBoundary, BoundaryMorphism.isIdentity, BoundaryMorphism.identity, checkGraphRewrite, checkDerivedRewrite]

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
      rcases hok with ⟨⟨⟨⟨⟨hlhsWF, hrhsWF⟩, _⟩, _⟩, _⟩, hviols⟩
      have hiso := hviols.1.1.1.1.1.2
      have heff := hviols.1.1.1.1.2
      have hspec := hviols.1.1.1.2
      refine ⟨⟨(diagnoseCompositeWF_sound _ hlhsWF).1, (diagnoseCompositeWF_sound _ hrhsWF).1⟩, ?_, ?_⟩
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
      unfold checkGraphRewrite checkDerivedRewrite at hok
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
      CompositeDef.effectSummary, eliminateLocalEffects, exportEffects, EffectSet.isEmpty]
  · simp [deriveComposite, Mechanisms.isPure, EffectMech.isPure, heff_r, hspec_r,
      CompositeDef.effectSummary, eliminateLocalEffects, exportEffects, EffectSet.isEmpty]

-- Capture of a given SSA value depends only on that value's scope membership.
mutual
private theorem capture_region {s t : List ValueId} {v : ValueId} (h : v ∈ s → v ∈ t) (r : IRRegion) :
    v ∈ collectFreeCapturesRegion t r → v ∈ collectFreeCapturesRegion s r := by
  unfold collectFreeCapturesRegion
  apply capture_blocks
  simp only [List.mem_append]
  exact Or.imp h id
termination_by sizeOf r

private theorem capture_blocks {s t : List ValueId} {v : ValueId} (h : v ∈ s → v ∈ t) :
    ∀ bs, v ∈ collectFreeCapturesBlocks t bs → v ∈ collectFreeCapturesBlocks s bs
  | [], hv => by simp [collectFreeCapturesBlocks] at hv
  | ⟨_, _, ns⟩ :: bs, hv => by
    simp only [collectFreeCapturesBlocks, List.mem_append] at hv ⊢
    exact hv.imp (capture_nodes h ns) (capture_blocks h bs)
termination_by bs => sizeOf bs

private theorem capture_nodes {s t : List ValueId} {v : ValueId} (h : v ∈ s → v ∈ t) :
    ∀ ns, v ∈ collectFreeCapturesNodes t ns → v ∈ collectFreeCapturesNodes s ns
  | [], hv => by simp [collectFreeCapturesNodes] at hv
  | n :: ns, hv => by
    have := n.sizeOf_regions_lt
    simp only [collectFreeCapturesNodes, List.mem_union_iff, List.mem_filter, Bool.not_eq_true',
      ← Bool.not_eq_true, List.contains_iff_mem] at hv ⊢
    refine hv.imp (Or.imp (fun ⟨a, b⟩ => ⟨a, mt h b⟩) (capture_regions ?_ n.regions)) (capture_nodes h ns)
    split <;> first | exact id | exact h
termination_by ns => sizeOf ns

private theorem capture_regions {s t : List ValueId} {v : ValueId} (h : v ∈ s → v ∈ t) :
    ∀ rs, v ∈ collectFreeCapturesRegions t rs → v ∈ collectFreeCapturesRegions s rs
  | [], hv => by simp [collectFreeCapturesRegions] at hv
  | r :: rs, hv => by
    simp only [collectFreeCapturesRegions, List.mem_union_iff] at hv ⊢
    exact hv.imp (capture_region h r) (capture_regions h rs)
termination_by rs => sizeOf rs
end

namespace BlockContext

def scope (ctx : BlockContext) (inputs : List ValueId) (ns : List IRNode) :=
  inputs ++ regionTopLevelDefined (ctx.plug ns).body

private theorem split_captures (ctx : BlockContext) (s : List ValueId) (ns : List IRNode) (v : ValueId) :
    v ∈ collectFreeCapturesBlocks s (ctx.plug ns).body.blocks ↔
      v ∈ collectFreeCapturesNodes s ns ∨ v ∈ collectFreeCapturesBlocks s (ctx.plug []).body.blocks := by
  have nodes (a b : List IRNode) : v ∈ collectFreeCapturesNodes s (a ++ b) ↔
      v ∈ collectFreeCapturesNodes s a ∨ v ∈ collectFreeCapturesNodes s b := by
    induction a <;> simp [collectFreeCapturesNodes, List.mem_union_iff, *, or_assoc]
  have blocks (a b : List IRBlock) : v ∈ collectFreeCapturesBlocks s (a ++ b) ↔
      v ∈ collectFreeCapturesBlocks s a ∨ v ∈ collectFreeCapturesBlocks s b := by
    induction a with
    | nil => simp [collectFreeCapturesBlocks]
    | cons u _ ih => cases u; simp [collectFreeCapturesBlocks, ih, or_assoc]
  simp only [plug, List.append_nil, blocks, collectFreeCapturesBlocks, nodes]
  grind

/-- Private SSA definitions may disappear. Only names read by the untouched
    blocks and siblings have to remain bound. -/
theorem captures_mono (ctx : BlockContext) (inputs : List ValueId) (xs ys : List IRNode)
    (retain : ∀ v ∈ collectFreeCapturesBlocks [] (ctx.plug []).body.blocks,
      v ∈ ctx.scope inputs xs → v ∈ ctx.scope inputs ys)
    (uses : collectFreeCapturesNodes (ctx.scope inputs ys) ys ⊆
      collectFreeCapturesNodes (ctx.scope inputs xs) xs) :
    collectFreeCapturesRegion inputs (ctx.plug ys).body ⊆ collectFreeCapturesRegion inputs (ctx.plug xs).body := by
  intro v hv
  unfold collectFreeCapturesRegion at hv ⊢
  rw [ctx.split_captures] at hv ⊢
  exact hv.imp (fun h => uses h) fun h => capture_blocks
    (retain v (capture_blocks (fun hn => False.elim (List.not_mem_nil hn)) _ h)) _ h

end BlockContext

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
  have sub := ctx.captures_mono boundInputs lhsNodes rhsNodes (fun _ _ => hsub _)
    (by unfold BlockContext.scope; rw [hcap_rhs]; exact List.nil_subset _)
  simp only [deriveComposite, List.isEmpty_iff]
  rw [hlhs_nil] at sub
  exact List.eq_nil_of_subset_nil sub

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

namespace BlockContext

def focus (ctx : BlockContext) (ns : List IRNode) : IRBlock :=
  ⟨ctx.blockId, ctx.blockArgs, ctx.preNodes ++ ns ++ ctx.postNodes⟩

/-- Only the forwarding list of the edited block can change CFG bindings. -/
theorem forwarding_eq (ctx : BlockContext) (xs ys : List IRNode)
    (h : (ctx.focus xs).forwarded = (ctx.focus ys).forwarded) :
    ∀ {α : Type} (f : SuccessorFlow → List ValueId → List α),
      successorFacts (ctx.plug xs).body f = successorFacts (ctx.plug ys).body f := by
  intro α f
  have args (bid : BlockId) :
      ((ctx.plug xs).body.blocks.find? (·.id == bid)).map (·.args) =
      ((ctx.plug ys).body.blocks.find? (·.id == bid)).map (·.args) := by
    simp only [plug, List.find?_append, List.find?_cons]
    cases ctx.preBlocks.find? (·.id == bid) with
    | some _ => rfl
    | none => cases ctx.blockId == bid <;> rfl
  unfold successorFacts
  simp only [args]
  unfold focus at h
  simp only [plug, List.flatMap_append, List.flatMap_cons, h]

/-- Only the terminator of the edited SSA block can change the returned tuples. -/
theorem returnRows_eq (ctx : BlockContext) {xs ys : List IRNode}
    (last : ctx.host.body.kind = .ssaCFG → blockTerminator? (ctx.focus xs) = blockTerminator? (ctx.focus ys)) :
    (ctx.plug xs).body.returnRows = (ctx.plug ys).body.returnRows := by
  by_cases hk : ctx.host.body.kind = .ssaCFG
  · have same : (ctx.focus xs).returned? = (ctx.focus ys).returned? := by
      unfold IRBlock.returned?; rw [last hk]
    unfold focus at same
    simp only [IRRegion.returnRows, plug, List.filterMap_append,
      List.filterMap_cons, same]
  · simp [IRRegion.returnRows, plug, hk]

/-- The untouched constraints include all siblings, CFG forwarding, symbol
    definitions and delegated links. -/
def frame (ctx : BlockContext) (ns : List IRNode) : Formula :=
  let c := ctx.plug ns
  ((blocksFormula (ctx.plug []).body.blocks).append c.body.forwardingFormula).append c.bindingFormula

theorem frame_eq (ctx : BlockContext) (xs ys : List IRNode)
    (edges : (ctx.focus xs).forwarded = (ctx.focus ys).forwarded)
    (rows : (ctx.plug xs).body.returnRows = (ctx.plug ys).body.returnRows)
    (defs : bindSymbolTableDefs ctx.host.boundary.isSymbolTable (ctx.plug xs).body =
      bindSymbolTableDefs ctx.host.boundary.isSymbolTable (ctx.plug ys).body)
    (links : (ctx.plug xs).delegation.formula = (ctx.plug ys).delegation.formula) :
    ctx.frame xs = ctx.frame ys := by
  have bound (ns) : (ctx.plug ns).boundary = ctx.host.boundary := rfl
  simp only [frame, IRRegion.forwardingFormula, successorEdges, ctx.forwarding_eq xs ys edges,
    CompositeDef.bindingFormula, bound, rows, defs, links]

theorem blocks_append (xs ys : List IRBlock) (scope : List String) :
    blocksFormula (xs ++ ys) scope = (blocksFormula xs scope).append (blocksFormula ys scope) := by
  induction xs with
  | nil => simp [blocksFormula, Formula.empty, Formula.append]
  | cons b bs ih => cases b; simp only [List.cons_append, blocksFormula, ih, Formula.append, List.append_assoc]

theorem escapeNodes_append (a b : List IRNode) : collectEscapeEdgesNodes (a ++ b) =
    collectEscapeEdgesNodes a ++ collectEscapeEdgesNodes b := by
  induction a <;> simp [collectEscapeEdgesNodes, *, List.append_assoc]

theorem escapeBlocks_append (a b : List IRBlock) : collectEscapeEdgesBlocks (a ++ b) =
    collectEscapeEdgesBlocks a ++ collectEscapeEdgesBlocks b := by
  induction a with
  | nil => simp [collectEscapeEdgesBlocks]
  | cons b _ ih => cases b; simp [collectEscapeEdgesBlocks, ih, List.append_assoc]

theorem escape_edges (ctx : BlockContext) (ns : List IRNode) (edge : ValueId × ValueId) :
    edge ∈ collectEscapeEdgesRegion (ctx.plug ns).body ↔
      edge ∈ collectEscapeEdgesNodes ns ∨ edge ∈ successorEscapeEdges (ctx.plug ns).body ∨
        edge ∈ collectEscapeEdgesBlocks (ctx.plug []).body.blocks := by
  simp only [collectEscapeEdgesRegion, plug, List.append_nil, escapeBlocks_append, collectEscapeEdgesBlocks,
    escapeNodes_append, List.mem_append]
  grind

theorem split_formula (ctx : BlockContext) (ns : List IRNode) (o : ExtOracle) (ρ : Env) :
    let whole := compositeInlinedFormula (ctx.plug ns)
    let parts := (nodesFormula ns).append (ctx.frame ns)
    (whole.Accepts o ρ ↔ parts.Accepts o ρ) ∧ (whole.Rejects o ρ ↔ parts.Rejects o ρ) := by
  simp only [compositeInlinedFormula, regionFormula, frame, plug, List.append_nil,
    blocks_append, blocksFormula, nodes_append, Formula.append_accepts_iff, Formula.append_rejects_iff]
  simp only [and_assoc, or_assoc]
  constructor
  · rw [@and_left_comm _ ((nodesFormula ns).Accepts o ρ) _, @and_left_comm _ ((nodesFormula ns).Accepts o ρ) _]
  · rw [@or_left_comm _ ((nodesFormula ns).Rejects o ρ) _, @or_left_comm _ ((nodesFormula ns).Rejects o ρ) _]

end BlockContext

/-- **Theorem 28 (Semantic Formula-Layer Outer-Context Refinement Composition)**:
    Chaining directly with Theorem 1 (`composite_inline_accepts_equiv`), for ANY outer
    `BlockContext` `C[·]`, ANY `lhsNodes ↦ rhsNodes` whose local inlined formula is
    semantically implied by `lhsNodes`'s formula under oracle `𝒪` (`hlocal`), and ANY
    splice preserving terminators, symbol definitions and delegated bindings:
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
    (hlinks : (ctx.plug lhsNodes).delegation.formula = (ctx.plug rhsNodes).delegation.formula)
    (hext : (ctx.plug lhsNodes).extVars = (ctx.plug rhsNodes).extVars)
    (hacc : (deriveComposite (ctx.plug lhsNodes) rounds).schema.formula.ExistsAccepts
              (ctx.plug lhsNodes).extVars 𝒪 ρ_ext) :
    (deriveComposite (ctx.plug rhsNodes) rounds).schema.formula.ExistsAccepts
      (ctx.plug rhsNodes).extVars 𝒪 ρ_ext := by
  obtain ⟨ρ, agree, ha⟩ := (composite_inline_accepts_equiv _ rounds 𝒪 ρ_ext).mp hacc
  apply (composite_inline_accepts_equiv _ rounds 𝒪 ρ_ext).mpr
  refine ⟨ρ, hext ▸ agree, (ctx.split_formula rhsNodes 𝒪 ρ).1.mpr ?_⟩
  have hs := (ctx.split_formula lhsNodes 𝒪 ρ).1.mp ha
  have edges : (ctx.focus lhsNodes).forwarded = (ctx.focus rhsNodes).forwarded := by
    simp only [IRBlock.forwarded, BlockContext.focus, hterm]
  rw [Formula.append_accepts_iff, ctx.frame_eq _ _ edges (ctx.returnRows_eq fun _ => hterm) hsym_def hlinks] at hs
  exact (Formula.append_accepts_iff ..).mpr ⟨hlocal ρ hs.1, hs.2⟩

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

theorem nodesDirectResults_append (xs ys : List IRNode) :
    nodesDirectResults (xs ++ ys) = nodesDirectResults xs ++ nodesDirectResults ys := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp [nodesDirectResults, ih, List.append_assoc]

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

theorem plug_entryBlockHasNoPreds_eq (ctx : BlockContext) (lhsNodes rhsNodes : List IRNode)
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

theorem plug_computeDominators_eq (ctx : BlockContext) (lhsNodes rhsNodes : List IRNode)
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

theorem checkBlocksDominanceL1_append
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

theorem checkNodesDominanceL1_append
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

theorem checkBlocksChildrenL1_append (inScope : List ValueId) (bs₁ bs₂ : List IRBlock) :
    checkBlocksChildrenL1 inScope (bs₁ ++ bs₂) =
      (checkBlocksChildrenL1 inScope bs₁ && checkBlocksChildrenL1 inScope bs₂) := by
  induction bs₁ with
  | nil => simp [checkBlocksChildrenL1]
  | cons b rest ih =>
      cases b
      simp only [List.cons_append, checkBlocksChildrenL1, ih, Bool.and_assoc]

theorem checkNodesChildrenL1_append (inScope : List ValueId) (xs ys : List IRNode) :
    checkNodesChildrenL1 inScope (xs ++ ys) =
      (checkNodesChildrenL1 inScope xs && checkNodesChildrenL1 inScope ys) := by
  induction xs with
  | nil => simp [checkNodesChildrenL1]
  | cons x rest ih =>
      simp only [List.cons_append, checkNodesChildrenL1, ih, Bool.and_assoc]

namespace BlockContext

def siblingReads (before after : List IRNode) (outer : List ValueId) : List ValueId :=
  collectUsedValsNodes before ++ collectUsedValsNodes after ++ outer

def otherBlockReads (before after : List IRBlock) (outer : List ValueId) : List ValueId :=
  collectUsedValsBlocks before ++ collectUsedValsBlocks after ++ outer

/-- Use the greedy driver's read set, including nested uses, CFG edges and exports. -/
def frameReads (ctx : BlockContext) : List ValueId :=
  siblingReads ctx.preNodes ctx.postNodes (otherBlockReads ctx.preBlocks ctx.postBlocks
    (ctx.host.boundary.results.flatMap Prod.snd))

/-- Providers for the frame. Check the replacement itself locally. -/
structure Wiring (ctx : BlockContext) (xs ys : List IRNode) (σ : SSAMap) (inputs : List ValueId) : Prop where
  fixed : SSA.Fixed σ (inputs ++ ctx.blockArgs ++ blocksAllDefined ctx.preBlocks ++
    nodesAllDefined ctx.preNodes ++ nodesAllDefined ctx.postNodes ++ blocksAllDefined ctx.postBlocks)
  routes : SSA.Routes σ ctx.frameReads (ctx.plug xs).body (ctx.plug ys).body inputs
  suffix : ctx.host.body.kind = .ssaCFG →
    SSA.Supplies σ (collectUsedValsNodes ctx.postNodes)
      (inputs ++ ctx.blockArgs ++ nodesDirectResults (ctx.preNodes ++ xs))
      (inputs ++ ctx.blockArgs ++ nodesDirectResults (ctx.preNodes ++ ys))

variable {ctx : BlockContext} {xs ys : List IRNode} {inputs : List ValueId} {σ : SSAMap}

instance : Decidable (ctx.Wiring xs ys σ inputs) :=
  decidable_of_iff (_ ∧ _ ∧ _) ⟨fun h => ⟨h.1, h.2.1, h.2.2⟩, fun h => ⟨h.fixed, h.routes, h.suffix⟩⟩

theorem origins_eq {v : ValueId}
    (same : (nodesDirectResults xs).contains v = (nodesDirectResults ys).contains v) :
    SSA.origins (ctx.plug xs).body.blocks v = SSA.origins (ctx.plug ys).body.blocks v := by
  simp only [SSA.origins, plug, List.filter_append, List.filter_cons, nodesDirectResults_append,
    List.contains_append, same, List.map_append]
  split <;> rfl

/-- Unread private results can disappear or be introduced without a redirect. -/
theorem Wiring.of_reads (same : ∀ v ∈ ctx.frameReads,
    (nodesDirectResults xs).contains v = (nodesDirectResults ys).contains v) : ctx.Wiring xs ys [] inputs := by
  refine ⟨SSA.fixedNil _, fun v hv _ => .inr (origins_eq (same v hv)), ?_⟩
  intro _ v hv hm
  change v ∈ _
  have he := same v (by simp [frameReads, siblingReads, hv])
  rw [← List.contains_iff_mem] at hm ⊢
  simpa only [nodesDirectResults_append, List.contains_append, he] using hm

theorem Wiring.dominance (wire : ctx.Wiring xs ys σ inputs)
    (last : ctx.host.body.kind = .ssaCFG → blockTerminator? (ctx.focus xs) = blockTerminator? (ctx.focus ys))
    (source : checkRegionWF_L1 inputs (ctx.plug xs).body = true)
    (site : let r := substValsRegion σ (ctx.plug ys).body
            let ns := substValsNodes σ ys
            match ctx.host.body.kind with
            | .ssaCFG => checkNodesDominanceL1 inputs r (computeDominators r) ctx.blockId ctx.preNodes.length
                (inputs ++ ctx.blockArgs ++ nodesDirectResults ctx.preNodes) ns = true
            | .graphRegion => checkNodesChildrenL1 (inputs ++ regionTopLevelDefined r) ns = true) :
    checkRegionWF_L1 inputs (substValsRegion σ (ctx.plug ys).body) = true := by
  let a := (ctx.plug xs).body
  let b := (ctx.plug ys).body
  let c := substValsRegion σ b
  obtain ⟨f, after⟩ := wire.fixed.split
  obtain ⟨f, tail⟩ := f.split
  obtain ⟨f, head⟩ := f.split
  obtain ⟨f, before⟩ := f.split
  have supply (u) : SSA.Supplies σ u inputs inputs := fun v _ h => by rw [f.split.1 v h]; exact h
  have routes : SSA.Routes σ (collectUsedValsBlocks ctx.preBlocks ++ collectUsedValsNodes ctx.preNodes ++
      collectUsedValsNodes ctx.postNodes ++ collectUsedValsBlocks ctx.postBlocks ++
      ctx.host.boundary.results.flatMap Prod.snd) a c inputs := by
    intro v hv hm
    have live : v ∈ ctx.frameReads := by
      simp only [frameReads, siblingReads, otherBlockReads, List.mem_append] at hv ⊢
      grind
    simpa only [c, b, substValsRegion, SSA.origins_subst] using wire.routes v live hm
  have ea : a.blocks = ctx.preBlocks ++ [ctx.focus xs] ++ ctx.postBlocks := rfl
  have ec : c.blocks = substValsBlocks σ ctx.preBlocks ++
      [⟨ctx.blockId, ctx.blockArgs, substValsNodes σ ctx.preNodes ++ substValsNodes σ ys ++
        substValsNodes σ ctx.postNodes⟩] ++ substValsBlocks σ ctx.postBlocks := by
    simp [c, b, substValsRegion, SSA.blocks, SSA.block, SSA.nodes, plug]
  have ek : c.kind = ctx.host.body.kind := by simp [c, b, substValsRegion, plug]
  have ak : a.kind = ctx.host.body.kind := rfl
  change checkRegionWF_L1 inputs a = true at source
  change checkRegionWF_L1 inputs c = true
  rw [checkRegionWF_L1, ak] at source
  rw [checkRegionWF_L1, ek]
  cases hk : ctx.host.body.kind <;> simp only [hk] at site source
  case graphRegion =>
    have all := (routes.top (supply _)).split.1
    rw [ea] at source
    rw [ec]
    simp only [focus, checkBlocksChildrenL1_append, checkBlocksChildrenL1, checkNodesChildrenL1_append,
      Bool.and_true, Bool.and_eq_true] at source ⊢
    rcases source with ⟨⟨pre, ⟨start, _⟩, finish⟩, post⟩
    exact ⟨⟨SSA.graphBlocks _ before all.split.1.split.1.split.1 pre,
      ⟨SSA.graphNodes _ head all.split.1.split.1.split.2 start, site⟩,
      SSA.graphNodes _ tail all.split.1.split.2 finish⟩, SSA.graphBlocks _ after all.split.2 post⟩
  case ssaCFG =>
    have he : entryBlockHasNoPreds a = entryBlockHasNoPreds c := by
      rw [SSA.entry]; exact plug_entryBlockHasNoPreds_eq ctx xs ys (last hk)
    have hd : computeDominators a = computeDominators c := by
      rw [SSA.doms]; exact plug_computeDominators_eq ctx xs ys (last hk)
    rw [he, hd, ea] at source
    rw [ec]
    simp only [focus, checkBlocksDominanceL1_append, checkBlocksDominanceL1, checkNodesDominanceL1_append,
      Bool.and_true, Bool.and_eq_true, Nat.zero_add, SSA.direct] at source ⊢
    rcases source with ⟨entry, ⟨pre, ⟨start, _⟩, finish⟩, post⟩
    have all := routes.split.1
    have len : (substValsNodes σ ctx.preNodes).length = ctx.preNodes.length := by simp [SSA.nodes]
    rw [len, nodesDirectResults_append, SSA.direct, SSA.direct, ← nodesDirectResults_append]
    exact ⟨entry, ⟨SSA.cfgBlocks _ before (supply _) all.split.1.split.1.split.1 _ pre,
      ⟨SSA.cfgNodes _ head ((supply _).extend f.split.2) (all.split.1.split.1.split.2.weaken _) _ _ _ _ _ _ start, site⟩,
      SSA.cfgNodes _ tail (wire.suffix hk) ((all.split.1.split.2.weaken _).weaken _) _ _ _ _ _ _ finish⟩,
      SSA.cfgBlocks _ after (supply _) all.split.2 _ post⟩

end BlockContext

theorem plug_regionTopLevelDefined_contains_eq (ctx : BlockContext) (lhsNodes rhsNodes : List IRNode)
    (hdefs : ∀ v, (nodesDirectResults lhsNodes).contains v = (nodesDirectResults rhsNodes).contains v) :
    ∀ v, (regionTopLevelDefined (ctx.plug lhsNodes).body).contains v =
         (regionTopLevelDefined (ctx.plug rhsNodes).body).contains v := by
  intro v
  rw [Bool.eq_iff_iff]
  simp only [List.contains_iff_mem, SSA.mem_top, BlockContext.origins_eq (ctx := ctx) (hdefs v)]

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
  have wiring : ctx.Wiring lhsNodes rhsNodes [] outerInScope := .of_reads (fun v _ => hdefs v)
  simpa only [SSA.nilRegion] using wiring.dominance (fun _ => hterm) hlhs
    (by simpa only [SSA.nilRegion, SSA.nilNodes, hkind] using hrhs)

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
  have wiring : ctx.Wiring lhsNodes rhsNodes [] outerInScope := .of_reads (fun v _ => hdefs v)
  simpa only [SSA.nilRegion] using wiring.dominance (fun h => by simp [hkind] at h) hlhs
    (by simpa only [SSA.nilRegion, SSA.nilNodes, hkind] using hrhs)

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

namespace BlockContext
open SSA

/-- Replacement IDs may reuse removed definitions. They must be distinct
    from each other, the retained frame and every external input. -/
def FreshDefinitions (ctx : BlockContext) (ys : List IRNode) : Prop :=
  (nodesAllDefined ys).Nodup ∧
  (nodesAllDefined ys).Disjoint (regionAllDefined (ctx.plug []).body) ∧
  (nodesAllDefined ys).Disjoint (ctx.host.boundary.operands.flatMap Prod.snd)

private theorem FreshDefinitions.redirect {ctx : BlockContext} {xs ys : List IRNode} {σ : SSAMap}
    (site : ctx.FreshDefinitions ys) (src : (ctx.plug xs).uniqueSSA = true) :
    (redirectResults (ctx.plug ys) σ).uniqueSSA = true := by
  have ns (a b) : nodesAllDefined (a ++ b) = nodesAllDefined a ++ nodesAllDefined b := by
    induction a <;> simp [nodesAllDefined, *, List.append_assoc]
  have bs (a b) : blocksAllDefined (a ++ b) = blocksAllDefined a ++ blocksAllDefined b := by
    induction a with
    | nil => simp [blocksAllDefined]
    | cons x => cases x; simp [blocksAllDefined, *, List.append_assoc]
  simp only [CompositeDef.uniqueSSA, Bool.and_eq_true, decide_eq_true_eq] at src ⊢
  obtain ⟨src, nd⟩ := src
  obtain ⟨localDefs, apart, inputs⟩ := site
  refine ⟨?_, ?_⟩
  · have fresh : ∀ v ∈ ctx.host.boundary.operands.flatMap Prod.snd, v ∉ nodesAllDefined ys :=
      fun _ hv h => inputs h hv
    rw [CompositeDef.unambiguousInputs, body, (redirectResults_boundary ..).1, substValsRegion]
    cases pre : ctx.preBlocks with
    | nil =>
      simp only [CompositeDef.unambiguousInputs, plug, pre, List.nil_append, List.cons_append,
        substValsBlocks, (readsNodes σ _).2, (readsBlocks σ _).2, ns, List.all_eq_true,
        Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff] at src ⊢
      grind
    | cons b rest =>
      cases b
      simp only [CompositeDef.unambiguousInputs, plug, pre, List.cons_append, substValsBlocks,
        (readsNodes σ _).2, (readsBlocks σ _).2, bs, blocksAllDefined, ns, List.all_eq_true,
        Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff] at src ⊢
      grind
  · let before := blocksAllDefined ctx.preBlocks ++ ctx.blockArgs ++ nodesAllDefined ctx.preNodes
    let after := nodesAllDefined ctx.postNodes ++ blocksAllDefined ctx.postBlocks
    have defs (zs) : regionAllDefined (ctx.plug zs).body = before ++ nodesAllDefined zs ++ after := by
      simp [regionAllDefined, plug, before, after, ns, bs, blocksAllDefined, List.append_assoc]
    rw [body, (reads σ _).2, defs]
    rw [defs] at nd apart
    simp only [nodesAllDefined, List.append_nil] at apart
    simp only [List.nodup_append, ← List.disjoint_iff_ne, List.disjoint_append_left] at nd ⊢
    obtain ⟨left, right⟩ := List.disjoint_append_right.mp apart
    exact ⟨⟨nd.1.1, localDefs, fun _ h k => left k h⟩, nd.2.1, nd.2.2.1, right⟩

end BlockContext

/-- Structural premises of the multi-block WF theorem at the splice site. -/
structure BlockContext.WellPlaced (ctx : BlockContext) (xs ys : List IRNode) (σ : SSAMap := []) : Prop where
  dominance :
    let inputs := ctx.host.boundary.operands.flatMap Prod.snd
    let r := substValsRegion σ (ctx.plug ys).body
    let ns := substValsNodes σ ys
    match ctx.host.body.kind with
    | .ssaCFG => checkNodesDominanceL1 inputs r (computeDominators r) ctx.blockId ctx.preNodes.length
        (inputs ++ ctx.blockArgs ++ nodesDirectResults ctx.preNodes) ns = true
    | .graphRegion => checkNodesChildrenL1 (inputs ++ regionTopLevelDefined r) ns = true
  segments : checkNodesSegments_L3_deep ys = true
  placement :
    let parent := ctx.host.boundary.enclosingOp?
    checkNodesPlacement_deep parent (match parent with | some p => [p] | none => []) ys = true
  terminators : checkNodesTermChildren_L4 ys = true
  symbols : checkNodesSymbols_L5_deep ys = true
  fresh : ctx.FreshDefinitions ys
  wiring : ctx.Wiring xs ys σ (ctx.host.boundary.operands.flatMap Prod.snd)
  forwarding : (ctx.focus xs).forwarded = (ctx.focus ys).forwarded
  last : ctx.host.body.kind = .ssaCFG → blockTerminator? (ctx.focus xs) = blockTerminator? (ctx.focus ys)
  middle : ctx.host.body.kind = .ssaCFG → checkNoMidBlockTerminators_L4 (ctx.focus ys).nodes = true

theorem boundary_inputs (c : CompositeDef) :
    c.boundary.operands.foldl (fun acc (_, vs) => acc ++ vs) [] = c.boundary.operands.flatMap Prod.snd := by
  generalize c.boundary.operands = xs
  suffices h : ∀ acc : List ValueId, xs.foldl (fun acc (_, vs) => acc ++ vs) acc =
      acc ++ xs.flatMap Prod.snd by simpa using h []
  induction xs <;> simp [*, List.append_assoc]

/-- Local placement and use-def correspondence suffice for structural WF after
    the same simultaneous substitution used by rewriting and inlining. -/
theorem BlockContext.WellPlaced.redirect {ctx : BlockContext} {lhsNodes rhsNodes : List IRNode} {σ : SSAMap}
    (wf : ctx.WellPlaced lhsNodes rhsNodes σ) (hlhs : checkCompositeWF (ctx.plug lhsNodes) = true)
    (hsyms : (lhsNodes.filterMap extractNodeSymbolDef?).map (·.name) =
      (rhsNodes.filterMap extractNodeSymbolDef?).map (·.name)) :
    checkCompositeWF (redirectResults (ctx.plug rhsNodes) σ) = true := by
  let c := ctx.plug rhsNodes
  have p : (redirectResults c σ).boundary.enclosingOp? = c.boundary.enclosingOp? := by cases σ <;> rfl
  have k : (redirectResults c σ).boundary.regionKind = c.boundary.regionKind := by cases σ <;> rfl
  have t : (redirectResults c σ).boundary.isSymbolTable = c.boundary.isSymbolTable := by cases σ <;> rfl
  have ⟨h₁, h₂, h₃, h₄⟩ := SSA.shape σ c.body c.boundary.enclosingOp?
    (match c.boundary.enclosingOp? with | some p => [p] | none => []) (c.boundary.regionKind == .graphRegion)
    c.boundary.isSymbolTable
  change checkCompositeWF (redirectResults c σ) = true
  unfold checkCompositeWF at hlhs ⊢
  simp only [boundary_inputs, Bool.and_eq_true] at hlhs
  simp only [boundary_inputs, SSA.body, (redirectResults_boundary c σ).1, p, k, t, h₁, h₃, h₄, Bool.and_eq_true]
  rcases hlhs with ⟨⟨⟨⟨⟨ids, hL1⟩, hL3⟩, hPl⟩, hL4⟩, hL5⟩
  refine ⟨⟨⟨⟨⟨wf.fresh.redirect ids, wf.wiring.dominance wf.last hL1 wf.dominance⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · exact context_plug_preserves_L3_deep ctx lhsNodes rhsNodes hL3 wf.segments
  · exact h₂.trans (context_plug_preserves_placement_deep ctx _ _ lhsNodes rhsNodes hPl wf.placement)
  · cases hk : ctx.host.body.kind with
    | ssaCFG => exact context_plug_preserves_L4_deep ctx _ lhsNodes rhsNodes hL4 wf.terminators (wf.last hk) (wf.middle hk)
    | graphRegion =>
      have children := wf.terminators
      unfold c
      simp only [checkRegionTerminators_L4_deep, checkRegionTerminators_L4, BlockContext.plug, hk,
        checkBlocksTermChildren_L4_append, checkBlocksTermChildren_L4, checkNodesTermChildren_L4_append,
        Bool.and_eq_true, Bool.and_true] at hL4 ⊢
      grind
  · exact context_plug_preserves_L5_deep ctx _ lhsNodes rhsNodes hL5 wf.symbols hsyms

theorem BlockContext.WellPlaced.preserves {ctx : BlockContext} {xs ys : List IRNode}
    (wf : ctx.WellPlaced xs ys) (source : checkCompositeWF (ctx.plug xs) = true)
    (syms : (xs.filterMap extractNodeSymbolDef?).map (·.name) = (ys.filterMap extractNodeSymbolDef?).map (·.name)) :
    checkCompositeWF (ctx.plug ys) = true := wf.redirect source syms

/-- **Full Constructive Outer-Context WF Preservation (`context_plug_preserves_checkCompositeWF`)**:
    In ANY arbitrary multi-block `ssaCFG` or `graphRegion` `BlockContext` `C[·]`, substituting
    locally well-formed `rhsNodes` for `lhsNodes` constructively preserves the ENTIRE deep
    `checkCompositeWF` predicate (L1 dominance/isolation + L3 segments + Placement +
    L4 terminators/CFG arities + L5 symbol tables) — with ZERO reliance on a runtime WF guard. -/
theorem context_plug_preserves_checkCompositeWF (ctx : BlockContext)
    (lhsNodes rhsNodes : List IRNode)
    (hlhs : checkCompositeWF (ctx.plug lhsNodes) = true)
    (fresh : ctx.FreshDefinitions rhsNodes)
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
  have edges : (ctx.focus lhsNodes).forwarded = (ctx.focus rhsNodes).forwarded := by
    simp only [IRBlock.forwarded, BlockContext.focus, hterm]
  rw [boundary_inputs ctx.host] at hrhs_L1
  exact BlockContext.WellPlaced.preserves ⟨by simpa only [SSA.nilNodes, SSA.nilRegion] using hrhs_L1,
    hrhs_L3, hrhs_Pl, hrhs_L4, hrhs_L5, fresh, .of_reads (fun v _ => hdefs v),
    edges, fun _ => hterm, fun _ => hnoMid⟩ hlhs hsyms

end Essence
