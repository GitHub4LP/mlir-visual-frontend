module

public import Essence.Affine
public import Essence.Constraints.Sources
public import Essence.IR.Model

/-! Transfer declared properties and read the resulting type sources. -/

public section

namespace Essence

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

end Essence
