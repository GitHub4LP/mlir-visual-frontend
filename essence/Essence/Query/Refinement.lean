module

public import Essence.Query.Comparison
public import Essence.Query.Effects
public import Essence.Constraints.Signature
public import Essence.Contract.Determination
public import Essence.IR.Invocation

/-! Check a schema against a claimed contract and identify the observations that failed. -/

public section

namespace Essence

structure RefinementViolation where
  dimension : String
  message   : String
  deriving DecidableEq, Repr

structure RefinementReport where
  refines    : Bool
  /-- Structural and mechanism checks, excluding the formula obligations. -/
  structureRefines : Bool
  /-- A concrete SSA redirect may check escape in the actual host. -/
  structureExceptAliases : Bool
  constraintVerdict : Verdict
  unmatchedCalls : List OpaquePred
  counterexample? : Option BoundaryWitness := none
  verdict    : Verdict := .accept
  violations : List RefinementViolation
  deriving DecidableEq, Repr

def checkSlotGroups (xs ys : List SlotGroup.Bindings) (part : String) :
    List RefinementViolation :=
  let a := xs.map SlotGroup.shape
  let b := ys.map SlotGroup.shape
  if a = b then [] else
    let i := (a.zip b).findIdx fun (x, y) => x != y
    [⟨"slots", s!"{part} mismatch at position {i} (role, options or grouping)"⟩]

theorem checkSlotGroups_nil_iff (xs ys : List SlotGroup.Bindings) (part : String) :
    checkSlotGroups xs ys part = [] ↔ xs.map SlotGroup.shape = ys.map SlotGroup.shape := by
  simp [checkSlotGroups]

private def checkCond (cond : Bool) (dim msg : String) : List RefinementViolation :=
  if cond then [{ dimension := dim, message := msg }] else []

private def checkCrossPortEqs (userCore derivedCore : List Constraint) :
    List (String × VarId × VarId) → List RefinementViolation
  | [] => []
  | (n₁, uv₁, dv₁) :: rest =>
      let here := rest.filterMap fun (n₂, uv₂, dv₂) =>
        if (coreImpliesTermEq derivedCore dv₁ dv₂ || coreImpliesTermEq derivedCore dv₂ dv₁) &&
           !coreForcesEq userCore uv₁ uv₂ then
          some { dimension := "relations"
                 message := s!"user omits required cross-port type equality between '{n₁}' and '{n₂}'" }
        else none
      here ++ checkCrossPortEqs userCore derivedCore rest

private theorem checkCrossPortEqs_nil_sound (userCore derivedCore : List Constraint)
    (entries : List (String × VarId × VarId))
    (hnil : checkCrossPortEqs userCore derivedCore entries = []) :
    ∀ n₁ uv₁ dv₁ n₂ uv₂ dv₂,
      (n₁, uv₁, dv₁) ∈ entries → (n₂, uv₂, dv₂) ∈ entries →
      coreImpliesTermEq derivedCore dv₁ dv₂ = true →
      ∀ ρ, satCore ρ userCore → ρ.tVal uv₁ = ρ.tVal uv₂ := by
  induction entries with
  | nil => intro _ _ _ _ _ _ h1; cases h1
  | cons hd tl ih =>
      rcases hd with ⟨nh, uvh, dvh⟩
      simp only [checkCrossPortEqs, List.append_eq_nil_iff] at hnil
      rcases hnil with ⟨hhere, htl⟩
      intro n₁ uv₁ dv₁ n₂ uv₂ dv₂ h1 h2 hdeq ρ hsat
      simp only [List.mem_cons] at h1 h2
      have hhere_all : ∀ p ∈ tl,
          (coreImpliesTermEq derivedCore dvh p.2.2 || coreImpliesTermEq derivedCore p.2.2 dvh) = true →
          coreForcesEq userCore uvh p.2.1 = true := by
        intro p hp hdp
        cases hcf : coreForcesEq userCore uvh p.2.1 with
        | true => rfl
        | false =>
            exfalso
            have hmem : { dimension := "relations",
                          message := s!"user omits required cross-port type equality between '{nh}' and '{p.1}'" : RefinementViolation } ∈
                (tl.filterMap fun (n₂, uv₂, dv₂) =>
                  if (coreImpliesTermEq derivedCore dvh dv₂ || coreImpliesTermEq derivedCore dv₂ dvh) &&
                     !coreForcesEq userCore uvh uv₂ then
                    some { dimension := "relations"
                           message := s!"user omits required cross-port type equality between '{nh}' and '{n₂}'" }
                  else none) := by
              rw [List.mem_filterMap]
              refine ⟨p, hp, ?_⟩
              simp [hdp, hcf]
            rw [hhere] at hmem
            cases hmem
      cases h1 with
      | inl heq1 =>
          rcases Prod.mk.inj heq1 with ⟨rfl, heq1'⟩
          rcases Prod.mk.inj heq1' with ⟨rfl, rfl⟩
          cases h2 with
          | inl heq2 =>
              rcases Prod.mk.inj heq2 with ⟨rfl, heq2'⟩
              rcases Prod.mk.inj heq2' with ⟨rfl, rfl⟩
              rfl
          | inr h2tl =>
              have hdisj : (coreImpliesTermEq derivedCore dv₁ dv₂ || coreImpliesTermEq derivedCore dv₂ dv₁) = true := by
                simp [hdeq]
              exact coreForcesEq_sound ρ userCore uv₁ uv₂ (hhere_all (n₂, uv₂, dv₂) h2tl hdisj) hsat
      | inr h1tl =>
          cases h2 with
          | inl heq2 =>
              rcases Prod.mk.inj heq2 with ⟨rfl, heq2'⟩
              rcases Prod.mk.inj heq2' with ⟨rfl, rfl⟩
              have hdisj : (coreImpliesTermEq derivedCore dv₂ dv₁ || coreImpliesTermEq derivedCore dv₁ dv₂) = true := by
                simp [hdeq]
              exact (coreForcesEq_sound ρ userCore uv₂ uv₁ (hhere_all (n₁, uv₁, dv₁) h1tl hdisj) hsat).symm
          | inr h2tl =>
              exact ih htl n₁ uv₁ dv₁ n₂ uv₂ dv₂ h1tl h2tl hdeq ρ hsat

@[expose] def refinementVerdict (noViols noUnaccountedOpaques : Bool) : Verdict :=
  if !noViols then .reject
  else if !noUnaccountedOpaques then .unknown
  else .accept

private def schemaVerdict (structureOK projectionOK : Bool) (contract : Verdict) : Verdict :=
  if !structureOK then .reject
  else if contract == .reject then .reject
  else if projectionOK then contract else .unknown

private theorem schemaVerdict_accept_iff (s p : Bool) (c : Verdict) :
    schemaVerdict s p c = .accept ↔ s = true ∧ p = true ∧ c = .accept := by
  cases s <;> cases p <;> cases c <;> decide

private theorem schemaVerdict_reject_iff (s p : Bool) (c : Verdict) :
    schemaVerdict s p c = .reject ↔ s = false ∨ c = .reject := by
  cases s <;> cases p <;> cases c <;> decide

theorem refinementVerdict_reject_iff (v o : Bool) :
    refinementVerdict v o = .reject ↔ v = false := by
  cases v <;> cases o <;> simp [refinementVerdict]

/-- The bare schema cannot compare different call attachments by its
    port constraints alone. A changed attachment needs instance evidence. -/
def OpSchema.sameCallBinding (a b : OpSchema) :=
  let x := a.mechanisms.symbol
  let y := b.mechanisms.symbol
  x.callable? == y.callable? && x.invocation? == y.invocation? && (x.invocation?.isNone ||
    (x.sameCallTypes == y.sameCallTypes && x.calleeTypeIsSignature == y.calleeTypeIsSignature &&
      x.direct? == y.direct? && a.callChecks == b.callChecks))

/-- Keep projected compatibility separate from proof of the complete contract.
    Unresolved projection checks can prevent execution without proving rejection. -/
def checkSchemaRefinement (user derived : OpSchema) : RefinementReport :=
  let missingSyms := derived.mechanisms.symbol.symbolUses.filter fun du =>
    !user.mechanisms.symbol.symbolUses.contains du
  let badInfer := user.mechanisms.algebraic.inferableResultSlots.filter fun idx =>
    !derived.mechanisms.algebraic.inferableResultSlots.contains idx
  let opPairs := user.operands.zip derived.operands
  let resPairs := user.results.zip derived.results
  let allPairs := opPairs ++ resPairs
  let dExtVars := derived.operands.filterMap (·.elemVar?) ++ derived.results.filterMap (·.elemVar?)
  let domPairs := allPairs.filterMap fun (us, ds) =>
    match us.elemVar?, ds.elemVar? with
    | some uv, some dv =>
        some (lookupPortDomain user.formula.core uv, lookupPortDomain derived.formula.core dv)
    | _, _ => none
  let source := user.contractOn derived.mechanisms.symbol.symbolUses
  let comparison := source.compare derived.contract
  let constraintVerdict := comparison.verdict
  let coreOK := source.coversCore derived.contract
  let checkPort := jointPortCheck user.formula.core derived.formula.core dExtVars domPairs
  let portViols := allPairs.filterMap fun (us, ds) =>
    match us.elemVar?, ds.elemVar? with
    | some uv, some dv =>
        let uDom := lookupPortDomain user.formula.core uv
        let dDom := lookupPortDomain derived.formula.core dv
        if coreOK || checkPort uDom dDom then none
        else some { dimension := "types", message := s!"port '{us.name}' domain containment not proved with shared witnesses" }
    | _, _ => none
  let mappedVars : List (String × VarId × VarId) :=
    allPairs.filterMap fun (us, ds) =>
      match us.elemVar?, ds.elemVar? with
      | some uv, some dv => some (us.name, uv, dv)
      | _, _ => none
  let relViols := checkCrossPortEqs user.formula.core derived.formula.core mappedVars
  let structureViols :=
    checkSlotGroups user.portGroups derived.portGroups "operand/result" ++
    checkSlotGroups user.fixedGroups derived.fixedGroups "property/region/successor" ++
    checkCond (user.mechanisms.placement.isolatedFromAbove && !derived.mechanisms.placement.isolatedFromAbove)
      "placement" "user claims IsolatedFromAbove but composite has free SSA captures" ++
    (checkCond (!missingSyms.isEmpty)
      "symbol" s!"user omits {missingSyms.length} unresolved symbol use(s)" ++
     checkCond (!(derived.requirements.all user.requirements.contains))
      "environment" "replacement introduces a use-site requirement") ++
    checkCond (!effectSetSubsumes derived.mechanisms.effect.effects user.mechanisms.effect.effects)
      "effect" "user claims narrower memory effects than derived body" ++
    (checkCond (!specLe user.mechanisms.effect.speculatability derived.mechanisms.effect.speculatability)
      "speculatability" "user claims stronger speculatability than derived body" ++
     checkCond (!preservesForwarding derived.mechanisms.effect user.mechanisms.effect)
      "forwarding" "replacement loses an exact result-to-input binding") ++
    checkCond (derived.mechanisms.segment.attrSizedOperandSegments && !user.mechanisms.segment.attrSizedOperandSegments)
      "segment" "user omits required AttrSizedOperandSegments" ++
    checkCond (derived.mechanisms.segment.attrSizedResultSegments && !user.mechanisms.segment.attrSizedResultSegments)
      "segment" "user omits required AttrSizedResultSegments" ++
    checkCond (user.mechanisms.algebraic.sameOperandsAndResultType &&
        !derived.mechanisms.algebraic.sameOperandsAndResultType && !(coreOK && user.uniformOnSource derived))
      "algebraic" "uniform types not guaranteed for the admitted inputs" ++
    checkCond (!badInfer.isEmpty)
      "algebraic" "user claims non-inferable result slot(s)" ++
    checkCond (!user.validElements || !derived.validElements)
      "alias" "inconsistent element and slot bindings"
  let binding := checkCond (!user.sameCallBinding derived) "call"
    "callee or forwarded positions have no common binding"
  let residual := checkCond (!coreOK || constraintVerdict == .reject) "constraints"
    (if constraintVerdict == .reject then "a source model has no target model with the same boundary"
     else "unproved obligations in the complete boundary contract")
  let aliasesOK := aliasesWithin derived.mechanisms.effect user.mechanisms.effect
  let aliasViols := checkCond (!aliasesOK) "alias" "new result-to-operand alias may expose a local allocation"
  let structureOK := structureViols.isEmpty && aliasesOK
  let allViols := structureViols ++ (portViols ++ residual) ++ ((binding ++ aliasViols) ++ relViols)
  { refines := allViols.isEmpty
    structureRefines := structureOK
    structureExceptAliases := structureViols.isEmpty
    constraintVerdict
    unmatchedCalls := comparison.unmatchedCalls
    counterexample? := comparison.counterexample?
    verdict := schemaVerdict structureOK allViols.isEmpty constraintVerdict
    violations := allViols }

private theorem checkCond_eq_nil_iff (c : Bool) (d m : String) :
    checkCond c d m = [] ↔ c = false := by
  cases c <;> simp [checkCond]

/-- Soundness of Pure refinement: if `checkSchemaRefinement user derived` succeeds
    and `user` claims `isPure`, then `derived` is guaranteed `isPure`. -/
theorem checkSchemaRefinement_pure_sound (user derived : OpSchema)
    (href : (checkSchemaRefinement user derived).refines = true)
    (hup : user.mechanisms.isPure = true) :
    derived.mechanisms.isPure = true := by
  simp only [checkSchemaRefinement, List.isEmpty_iff, List.append_eq_nil_iff,
    checkCond_eq_nil_iff, Bool.not_eq_false'] at href
  have hno_eff : effectSetSubsumes derived.mechanisms.effect.effects user.mechanisms.effect.effects = true :=
    href.1.1.1.1.1.1.1.1.2
  have hno_spec : specLe user.mechanisms.effect.speculatability derived.mechanisms.effect.speculatability = true :=
    href.1.1.1.1.1.1.1.2.1
  simp only [Mechanisms.isPure, EffectMech.isPure, Bool.and_eq_true, _root_.beq_iff_eq] at hup ⊢
  rcases hup with ⟨hemp, hsp⟩
  constructor
  · cases hue : user.mechanisms.effect.effects with
    | unknown => simp [hue, EffectSet.isEmpty] at hemp
    | known ues =>
        cases ues with
        | cons _ _ => simp [hue, EffectSet.isEmpty] at hemp
        | nil =>
            cases hde : derived.mechanisms.effect.effects with
            | unknown => simp [hue, hde, effectSetSubsumes] at hno_eff
            | known des =>
                cases des with
                | nil => rfl
                | cons _ _ => simp [hue, hde, effectSetSubsumes] at hno_eff
  · rw [hsp] at hno_spec
    cases hds : derived.mechanisms.effect.speculatability <;> simp [hds, specLe] at hno_spec ⊢

/-- Soundness of EffectSet refinement: if `checkSchemaRefinement user derived` succeeds,
    then `derived`'s effects are subsumed by `user`'s claimed effects. -/
theorem checkSchemaRefinement_effects_sound (user derived : OpSchema)
    (href : (checkSchemaRefinement user derived).refines = true) :
    effectSetSubsumes derived.mechanisms.effect.effects user.mechanisms.effect.effects = true := by
  simp only [checkSchemaRefinement, List.isEmpty_iff, List.append_eq_nil_iff,
    checkCond_eq_nil_iff, Bool.not_eq_false'] at href
  exact href.1.1.1.1.1.1.1.1.2

/-- A path alone cannot discharge a changed operation or signature requirement. -/
theorem checkSchemaRefinement_symbols (user derived : OpSchema)
    (h : (checkSchemaRefinement user derived).refines = true) :
    derived.mechanisms.symbol.symbolUses ⊆ user.mechanisms.symbol.symbolUses := by
  simp only [checkSchemaRefinement, List.isEmpty_iff, List.append_eq_nil_iff,
    checkCond_eq_nil_iff, Bool.not_eq_false'] at h
  have missing := h.1.1.1.1.1.1.1.1.1.2.1
  intro u hu
  apply Classical.byContradiction
  intro hn
  have mem : u ∈ derived.mechanisms.symbol.symbolUses.filter
      (fun d => !user.mechanisms.symbol.symbolUses.contains d) := by simp [hu, hn]
  rw [missing] at mem
  exact List.not_mem_nil mem

theorem checkSchemaRefinement_dependencies (user derived : OpSchema)
    (h : (checkSchemaRefinement user derived).refines = true) :
    derived.requirements ⊆ user.requirements := by
  simp only [checkSchemaRefinement, List.isEmpty_iff, List.append_eq_nil_iff,
    checkCond_eq_nil_iff, Bool.not_eq_false'] at h
  have sub := h.1.1.1.1.1.1.1.1.1.2.2
  simp only [List.all_eq_true, List.contains_iff_mem] at sub
  exact fun _ h => sub _ h

private theorem checkSchemaRefinement_aliasesWithin (user derived : OpSchema)
    (h : (checkSchemaRefinement user derived).refines = true) :
    aliasesWithin derived.mechanisms.effect user.mechanisms.effect = true := by
  simp only [checkSchemaRefinement, List.isEmpty_iff, List.append_eq_nil_iff,
    checkCond_eq_nil_iff, Bool.not_eq_false'] at h
  exact h.2.1.2

theorem checkSchemaRefinement_calls (a b : OpSchema)
    (h : (checkSchemaRefinement a b).refines = true) : a.sameCallBinding b := by
  simp only [checkSchemaRefinement, List.isEmpty_iff, List.append_eq_nil_iff,
    checkCond_eq_nil_iff, Bool.not_eq_false'] at h
  exact h.2.1.1

#print axioms checkSchemaRefinement_calls

/-- A reusable replacement can remove possible paths but cannot introduce new ones. -/
theorem checkSchemaRefinement_aliases (user derived : OpSchema)
    (h : (checkSchemaRefinement user derived).refines = true) :
    ∀ a ∈ derived.mechanisms.effect.aliasing, a ∈ user.mechanisms.effect.aliasing := by
  have ha := checkSchemaRefinement_aliasesWithin _ _ h
  simp only [aliasesWithin, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at ha
  exact ha.1

theorem checkSchemaRefinement_bindings (user derived : OpSchema)
    (h : (checkSchemaRefinement user derived).refines = true) :
    let a := user.mechanisms.effect
    let b := derived.mechanisms.effect
    a.forwarding ⊆ b.forwarding ∧
      ∀ e ∈ a.elementForwarding, b.partition = a.partition ∧ e ∈ b.elementForwarding := by
  simp only [checkSchemaRefinement, List.isEmpty_iff, List.append_eq_nil_iff,
    checkCond_eq_nil_iff, Bool.not_eq_false'] at h
  have sub := h.1.1.1.1.1.1.1.2.2
  simp only [preservesForwarding, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem,
    _root_.beq_iff_eq] at sub
  exact ⟨fun _ h => sub.1 _ h, sub.2⟩

theorem checkSchemaRefinement_forwarding (user derived : OpSchema)
    (h : (checkSchemaRefinement user derived).refines = true) :
    user.mechanisms.effect.forwarding ⊆ derived.mechanisms.effect.forwarding :=
  (checkSchemaRefinement_bindings user derived h).1

private theorem mem_slot (vs : List (List ValueId)) (i : Nat) (x : ValueId)
    (h : x ∈ ((singles vs)[i]?).getD []) :
    x ∈ (vs[slotOf (vs.map List.length) i]?).getD [] := by
  induction vs generalizing i with
  | nil => simp [singles] at h
  | cons v vs ih =>
    simp only [singles, List.flatten_cons, List.getElem?_map] at h
    simp only [List.map_cons, slotOf]
    split
    · rename_i hi
      rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi] at h
      simp at h
      subst x
      exact List.getElem_mem hi
    · rename_i hi
      rw [List.getElem?_append_right (Nat.le_of_not_gt hi)] at h
      exact ih _ (by simpa only [singles, List.getElem?_map] using h)

private theorem project_aliases (os rs : List (List ValueId)) (e : ElementBindings)
    (slots : List AliasingEdge) (ho : e.operands = os.map List.length) (hr : e.results = rs.map List.length)
    (sub : ∀ a ∈ e.aliasing, a.project e.partition ∈ slots) :
    instantiateRelation (singles rs) (singles os) e.aliasing ⊆ instantiateRelation rs os slots := by
  intro p hp
  obtain ⟨a, ha, h⟩ := List.mem_flatMap.mp hp
  obtain ⟨x, hx, h⟩ := List.mem_flatMap.mp h
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
  refine List.mem_flatMap.mpr ⟨_, sub a ha, ?_⟩
  simp only [AliasingEdge.project, ElementBindings.partition, ho, hr]
  exact List.mem_flatMap.mpr ⟨x, mem_slot _ _ _ hx, List.mem_map.mpr ⟨y, mem_slot _ _ _ hy, rfl⟩⟩

/-- Substituting the refined slot relation at equal SSA bindings cannot expose
    a new escaping value, even on cyclic paths through arbitrary host edges. -/
theorem checkSchemaRefinement_escape (before after : IRNode)
    (h : (checkSchemaRefinement before.schema after.schema).refines = true)
    (hin : after.operandVals = before.operandVals) (hout : after.resultVals = before.resultVals)
    (ctx : List (ValueId × ValueId)) (seeds : List ValueId) (v : ValueId)
    (hv : v ∈ computeEscapingValues (ctx ++ instantiateAliases after) seeds) :
    v ∈ computeEscapingValues (ctx ++ instantiateAliases before) seeds := by
  rw [mem_computeEscapingValues_iff] at hv ⊢
  induction hv with
  | seed hs => exact .seed hs
  | step he _ ih =>
    apply Escapes.step _ ih
    rcases List.mem_append.mp he with hc | ha
    · exact List.mem_append_left _ hc
    · apply List.mem_append_right
      have rel := checkSchemaRefinement_aliasesWithin _ _ h
      simp only [aliasesWithin, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.contains_iff_mem,
        EffectMech.partition, EffectMech.elementAliases, _root_.beq_iff_eq] at rel
      simp only [instantiateAliases, IRNode.elements, hin, hout] at ha ⊢
      have mono {os rs : List (List ValueId)} {p q : List AliasingEdge} (h : ∀ a ∈ p, a ∈ q) :
          instantiateRelation rs os p ⊆ instantiateRelation rs os q := by
        intro e he
        obtain ⟨a, hmem, he⟩ := List.mem_flatMap.mp he
        exact List.mem_flatMap.mpr ⟨a, h _ hmem, he⟩
      rcases rel.2 with incl | empty
      case inr =>
        simp only [List.isEmpty_iff] at empty
        cases a : after.schema.mechanisms.effect.elements <;>
          simp [a, Option.filter, empty.1, instantiateRelation] at empty ha
        split at ha <;> simp_all [instantiateRelation]
      replace rel := And.intro rel.1 incl
      cases a : after.schema.mechanisms.effect.elements <;>
        cases b : before.schema.mechanisms.effect.elements <;>
        simp only [a, b, Option.map_none, Option.map_some, Option.some.injEq, ElementBindings.partition, Prod.mk.injEq,
          Option.getD_some, Option.filter_none, reduceCtorEq, false_and, or_false, false_or,
          true_and] at rel ha ⊢
      · exact mono rel.1 ha
      · simp at rel
      · rename_i e
        simp only [Option.filter] at ha
        by_cases he : (e.operands == before.operandVals.map List.length &&
          e.results == before.resultVals.map List.length) = true
        · simp only [he, ↓reduceIte] at ha
          simp only [Bool.and_eq_true, _root_.beq_iff_eq] at he
          exact project_aliases _ _ e _ he.1 he.2 rel.2 ha
        · simp only [he] at ha
          exact mono rel.1 ha
      · simp only [Option.filter, rel.2.1.1, rel.2.1.2] at ha ⊢
        rename_i _ e
        by_cases he : (e.operands == before.operandVals.map List.length &&
          e.results == before.resultVals.map List.length) = true <;> simp only [he, ↓reduceIte] at ha ⊢
        · exact mono rel.2.2 ha
        · exact mono rel.1 ha

/-- Soundness of IsolatedFromAbove refinement. -/
theorem checkSchemaRefinement_iso_sound (user derived : OpSchema)
    (href : (checkSchemaRefinement user derived).refines = true)
    (hiso : user.mechanisms.placement.isolatedFromAbove = true) :
    derived.mechanisms.placement.isolatedFromAbove = true := by
  simp only [checkSchemaRefinement, List.isEmpty_iff, List.append_eq_nil_iff,
    checkCond_eq_nil_iff] at href
  have h := href.1.1.1.1.1.1.1.1.1.1.2
  rw [hiso, Bool.true_and, Bool.not_eq_false'] at h
  exact h

/-- Soundness of cross-port relational refinement: whenever `checkSchemaRefinement user derived`
    succeeds, any cross-port type equality required by `derived` holds in EVERY model of `user`! -/
theorem checkSchemaRefinement_crossPortEq_sound (user derived : OpSchema)
    (href : (checkSchemaRefinement user derived).refines = true) :
    let allPairs := user.operands.zip derived.operands ++ user.results.zip derived.results
    let mappedVars := allPairs.filterMap fun (us, ds) =>
      match us.elemVar?, ds.elemVar? with
      | some uv, some dv => some (us.name, uv, dv)
      | _, _ => none
    ∀ n₁ uv₁ dv₁ n₂ uv₂ dv₂,
      (n₁, uv₁, dv₁) ∈ mappedVars → (n₂, uv₂, dv₂) ∈ mappedVars →
      coreImpliesTermEq derived.formula.core dv₁ dv₂ = true →
      ∀ ρ, satCore ρ user.formula.core → ρ.tVal uv₁ = ρ.tVal uv₂ := by
  simp only [checkSchemaRefinement, List.isEmpty_iff, List.append_eq_nil_iff] at href
  exact checkCrossPortEqs_nil_sound user.formula.core derived.formula.core _ href.2.2

theorem checkSchemaRefinement_core_sound (user derived : OpSchema)
    (h : (checkSchemaRefinement user derived).refines = true) :
    (user.contractOn derived.mechanisms.symbol.symbolUses).CoreEntails derived.contract := by
  simp only [checkSchemaRefinement, List.isEmpty_iff, List.append_eq_nil_iff,
    checkCond_eq_nil_iff, Bool.not_eq_false'] at h
  have hv := h.1.2.2
  simp at hv
  exact BoundaryContract.coversCore_sound _ _ hv.1

/-- Acceptance covers the whole formula at equal boundary values. -/
theorem checkSchemaRefinement_verdict_accept_sound (user derived : OpSchema)
    (h : (checkSchemaRefinement user derived).verdict = .accept) :
    (checkSchemaRefinement user derived).refines = true ∧
    (user.contractOn derived.mechanisms.symbol.symbolUses).Entails derived.contract := by
  simp only [checkSchemaRefinement, schemaVerdict_accept_iff] at h ⊢
  exact ⟨h.2.1, BoundaryContract.check_accept _ _ h.2.2⟩

theorem checkSchemaRefinement_layout (user derived : OpSchema)
    (h : (checkSchemaRefinement user derived).refines = true) :
    user.portGroups.map SlotGroup.shape = derived.portGroups.map SlotGroup.shape ∧
    user.fixedGroups.map SlotGroup.shape = derived.fixedGroups.map SlotGroup.shape := by
  simp only [checkSchemaRefinement, List.isEmpty_iff, List.append_eq_nil_iff,
    checkSlotGroups_nil_iff, and_assoc] at h
  exact ⟨h.1, h.2.1⟩

theorem checkSchemaRefinement_signature (user derived : OpSchema)
    (h : (checkSchemaRefinement user derived).verdict = .accept) :
    user.SignatureRefines derived := by
  obtain ⟨ok, law⟩ := checkSchemaRefinement_verdict_accept_sound _ _ h
  obtain ⟨ports, fixed⟩ := checkSchemaRefinement_layout _ _ ok
  exact OpSchema.signatureRefines_of_entails ports fixed (checkSchemaRefinement_symbols _ _ ok) law

theorem checkSchemaRefinement_verdict_reject_iff (user derived : OpSchema) :
    let r := checkSchemaRefinement user derived
    r.verdict = .reject ↔ r.structureRefines = false ∨ r.constraintVerdict = .reject := by
  simp only [checkSchemaRefinement, schemaVerdict_reject_iff]

end Essence
