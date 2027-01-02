module

public import Essence.Query.IntWitness

/-! Choose one consistent assignment for all observed ports. -/

public section

namespace Essence

/-- Lookup a `TermVar` in a simultaneous renaming map `σT`. -/
def lookupTermVarWitness (σT : List (VarId × VarId)) (v : VarId) : VarId :=
  match σT.find? (fun kv => kv.1 == v) with
  | some (_, u) => u
  | none => v

mutual
/-- Simultaneously rename `.var` binders in a `TermConstraint` using `σT`. -/
def substTMapTermC (σT : List (VarId × VarId)) : TermConstraint → TermConstraint
  | .any => .any
  | .base d n => .base d n
  | .test g => .test g
  | .product k ps => .product k (substTMapTermCList σT ps)
  | .listOf e len? => .listOf (substTMapTermC σT e) len?
  | .intVal e => .intVal e
  | .eqConst t => .eqConst t
  | .anyOf cs => .anyOf (substTMapTermCList σT cs)
  | .allOf cs => .allOf (substTMapTermCList σT cs)
  | .var v inner => .var (lookupTermVarWitness σT v) (substTMapTermC σT inner)

def substTMapTermCList (σT : List (VarId × VarId)) : List TermConstraint → List TermConstraint
  | [] => []
  | c :: cs => substTMapTermC σT c :: substTMapTermCList σT cs
end

/-- Witness environment induced by a simultaneous `TermVar` renaming `σT`. -/
@[expose] def applyTermWitnessEnv (ρ : Env) (σT : List (VarId × VarId)) : Env :=
  { ρ with tVal := fun v => ρ.tVal (lookupTermVarWitness σT v) }

theorem applyTermWitnessEnv_iVal (ρ : Env) (σT : List (VarId × VarId)) :
    (applyTermWitnessEnv ρ σT).iVal = ρ.iVal := rfl

theorem applyTermWitnessEnv_rVal (ρ : Env) (σT : List (VarId × VarId)) :
    (applyTermWitnessEnv ρ σT).rVal = ρ.rVal := rfl

theorem applyTermWitnessEnv_ext (ρ : Env) (σT : List (VarId × VarId)) (w : VarId)
    (hnot : ∀ kv ∈ σT, kv.1 ≠ w) :
    (applyTermWitnessEnv ρ σT).tVal w = ρ.tVal w := by
  simp only [applyTermWitnessEnv, lookupTermVarWitness]
  cases hf : σT.find? (fun kv => kv.1 == w) with
  | none => rfl
  | some kv =>
      have hmem := List.mem_of_find?_eq_some hf
      have hpred := List.find?_some hf
      exact absurd (_root_.beq_iff_eq.mp hpred) (hnot kv hmem)

private theorem satTermCListOf_substTMapTermC (ρ : Env) (σT : List (VarId × VarId))
    (e : TermConstraint) (ih : ∀ x, satTermC ρ x (substTMapTermC σT e) ↔ satTermC (applyTermWitnessEnv ρ σT) x e) :
    ∀ es, satTermCListOf ρ es (substTMapTermC σT e) ↔ satTermCListOf (applyTermWitnessEnv ρ σT) es e
  | [] => by simp [satTermCListOf]
  | x :: xs => by
      simp only [satTermCListOf]
      exact and_congr (ih x) (satTermCListOf_substTMapTermC ρ σT e ih xs)

mutual
theorem satTermC_substTMapTermC (ρ : Env) (σT : List (VarId × VarId)) :
    ∀ (tc : TermConstraint) (t : Term),
      satTermC ρ t (substTMapTermC σT tc) ↔ satTermC (applyTermWitnessEnv ρ σT) t tc
  | .any, _ => by simp [substTMapTermC, satTermC]
  | .base _ _, _ | .test _, _ => by simp [substTMapTermC, satTermC]
  | .intVal _, _ => by simp [substTMapTermC, satTermC, applyTermWitnessEnv]
  | .eqConst _, _ => by simp [substTMapTermC, satTermC]
  | .product k ps, t => by
      simp only [substTMapTermC, satTermC_product, satTermCParams_substTMapTermC ρ σT ps]
  | .listOf e len?, t => by
      cases t with
      | list es =>
          cases len? with
          | none =>
              simp only [substTMapTermC, satTermC]
              exact and_congr_left fun _ =>
                satTermCListOf_substTMapTermC ρ σT e (satTermC_substTMapTermC ρ σT e) es
          | some le =>
              simp only [substTMapTermC, satTermC, applyTermWitnessEnv]
              exact and_congr_left fun _ =>
                satTermCListOf_substTMapTermC ρ σT e (satTermC_substTMapTermC ρ σT e) es
      | atom _ | ctor _ _ _ | dict _ | affine _ | intSet _ =>
          simp [substTMapTermC, satTermC]
  | .anyOf cs, t => by
      simp only [substTMapTermC, satTermC]
      exact satTermCAny_substTMapTermC ρ σT cs t
  | .allOf cs, t => by
      simp only [substTMapTermC, satTermC]
      exact satTermCAll_substTMapTermC ρ σT cs t
  | .var v inner, t => by
      simp only [substTMapTermC, satTermC, applyTermWitnessEnv]
      exact and_congr_right fun _ => satTermC_substTMapTermC ρ σT inner t

theorem satTermCParams_substTMapTermC (ρ : Env) (σT : List (VarId × VarId)) :
    ∀ (ps : List TermConstraint) (ts : List Term),
      satTermCParams ρ ts (substTMapTermCList σT ps) ↔ satTermCParams (applyTermWitnessEnv ρ σT) ts ps
  | [], [] => by simp [substTMapTermCList, satTermCParams]
  | [], _ :: _ => by simp [substTMapTermCList, satTermCParams]
  | _ :: _, [] => by simp [substTMapTermCList, satTermCParams]
  | p :: ps, t :: ts => by
      simp only [substTMapTermCList, satTermCParams]
      exact and_congr (satTermC_substTMapTermC ρ σT p t)
        (satTermCParams_substTMapTermC ρ σT ps ts)

theorem satTermCAny_substTMapTermC (ρ : Env) (σT : List (VarId × VarId)) :
    ∀ (cs : List TermConstraint) (t : Term),
      satTermCAny ρ t (substTMapTermCList σT cs) ↔ satTermCAny (applyTermWitnessEnv ρ σT) t cs
  | [], _ => by simp [substTMapTermCList, satTermCAny]
  | c :: cs, t => by
      simp only [substTMapTermCList, satTermCAny]
      exact or_congr (satTermC_substTMapTermC ρ σT c t)
        (satTermCAny_substTMapTermC ρ σT cs t)

theorem satTermCAll_substTMapTermC (ρ : Env) (σT : List (VarId × VarId)) :
    ∀ (cs : List TermConstraint) (t : Term),
      satTermCAll ρ t (substTMapTermCList σT cs) ↔ satTermCAll (applyTermWitnessEnv ρ σT) t cs
  | [], _ => by simp [substTMapTermCList, satTermCAll]
  | c :: cs, t => by
      simp only [substTMapTermCList, satTermCAll]
      exact and_congr (satTermC_substTMapTermC ρ σT c t)
        (satTermCAll_substTMapTermC ρ σT cs t)
end

private def constraintUsesTopTermVar (v : VarId) : Constraint → Bool
  | .termSat u _ => u == v
  | .termEq u w => u == v || w == v
  | .relate _ xs => (xs.filterMap BindingRef.term?).contains v
  | .rangeAt _ _ u => u == v
  | .sum ref _ _ => ref.term? == some v
  | _ => false

/-- True iff `v` is a purely internal existential binder (not an external port variable
    and not constrained at top level in `dCore`). -/
def isInternalExistentialTermVar (dCore : List Constraint) (extVars : List VarId) (v : VarId) : Bool :=
  !extVars.contains v && !dCore.any (constraintUsesTopTermVar v)

mutual
private def proposeTermVarWitnesses : TermConstraint → TermConstraint → List (VarId × VarId)
  | .var vu c₁, .var vd c₂ =>
      (if vu == vd then [] else [(vd, vu)]) ++ proposeTermVarWitnesses c₁ c₂
  | .product k ps₁, .product l ps₂ =>
      if k == l then proposeTermVarWitnessesList ps₁ ps₂ else []
  | .listOf e₁ _, .listOf e₂ _ => proposeTermVarWitnesses e₁ e₂
  | .allOf cs₁, .allOf cs₂ =>
      proposeTermVarWitnessesList cs₁ cs₂ ++ proposeTermVarWitnessesAllLeft cs₁ (.allOf cs₂)
  | .allOf cs₁, sup => proposeTermVarWitnessesAllLeft cs₁ sup
  | sub, .allOf cs₂ => proposeTermVarWitnessesAllRight sub cs₂
  | .anyOf cs₁, .anyOf cs₂ => proposeTermVarWitnessesAny cs₁ cs₂
  | sub, .anyOf cs₂ =>
      match tcCtorKey sub with
      | some k => proposeTermVarWitnessesFindCtor sub k cs₂
      | none => []
  | _, _ => []
termination_by c₁ c₂ => sizeOf c₁ + sizeOf c₂

private def proposeTermVarWitnessesList : List TermConstraint → List TermConstraint → List (VarId × VarId)
  | [], [] => []
  | a :: as, b :: bs => proposeTermVarWitnesses a b ++ proposeTermVarWitnessesList as bs
  | _, _ => []
termination_by as bs => sizeOf as + sizeOf bs

private def proposeTermVarWitnessesAllLeft : List TermConstraint → TermConstraint → List (VarId × VarId)
  | [], _ => []
  | c :: cs, sup => proposeTermVarWitnesses c sup ++ proposeTermVarWitnessesAllLeft cs sup
termination_by cs sup => sizeOf cs + sizeOf sup

private def proposeTermVarWitnessesAllRight (sub : TermConstraint) : List TermConstraint → List (VarId × VarId)
  | [] => []
  | c :: cs => proposeTermVarWitnesses sub c ++ proposeTermVarWitnessesAllRight sub cs
termination_by cs => sizeOf sub + sizeOf cs

private def proposeTermVarWitnessesFindCtor (c₁ : TermConstraint) (k : TermHead) :
    List TermConstraint → List (VarId × VarId)
  | [] => []
  | .anyOf subCs :: rest =>
      proposeTermVarWitnessesFindCtor c₁ k subCs ++ proposeTermVarWitnessesFindCtor c₁ k rest
  | c₂ :: rest =>
      if tcCtorKey c₂ == some k then proposeTermVarWitnesses c₁ c₂
      else proposeTermVarWitnessesFindCtor c₁ k rest
termination_by cs₂ => sizeOf c₁ + sizeOf cs₂

private def proposeTermVarWitnessesAny : List TermConstraint → List TermConstraint → List (VarId × VarId)
  | [], _ => []
  | .anyOf subCs :: rest, cs₂ =>
      proposeTermVarWitnessesAny subCs cs₂ ++ proposeTermVarWitnessesAny rest cs₂
  | c₁ :: rest, cs₂ =>
      let here := match tcCtorKey c₁ with
        | some k => proposeTermVarWitnessesFindCtor c₁ k cs₂
        | none => []
      here ++ proposeTermVarWitnessesAny rest cs₂
termination_by cs₁ cs₂ => sizeOf cs₁ + sizeOf cs₂
end

private def addCertifiedTermWitness (dCore : List Constraint) (extVars : List VarId)
    (acc : List (VarId × VarId)) (cand : VarId × VarId) : List (VarId × VarId) :=
  let (vd, vu) := cand
  if vd == vu || acc.any (fun kv => kv.1 == vd) || !isInternalExistentialTermVar dCore extVars vd then
    acc
  else
    (vd, vu) :: acc

/-- Build a single functional existential `TermVar` renaming across all port domain pairs,
    never touching any external port variable in `extVars`. -/
def buildCertifiedTermWitness (dCore : List Constraint) (extVars : List VarId)
    (domPairs : List (TermConstraint × TermConstraint)) : List (VarId × VarId) :=
  let raw := domPairs.foldl (fun acc (uDom, dDom) => acc ++ proposeTermVarWitnesses uDom dDom) []
  raw.foldl (addCertifiedTermWitness dCore extVars) []

private theorem addCertifiedTermWitness_disjoint_ext (dCore : List Constraint) (extVars : List VarId)
    (acc : List (VarId × VarId)) (cand : VarId × VarId)
    (hacc : ∀ kv ∈ acc, !extVars.contains kv.1 = true) :
    ∀ kv ∈ addCertifiedTermWitness dCore extVars acc cand, !extVars.contains kv.1 = true := by
  rcases cand with ⟨vd, vu⟩
  unfold addCertifiedTermWitness
  dsimp only
  split
  · exact hacc
  · rename_i hskip
    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at hskip
    have hint : isInternalExistentialTermVar dCore extVars vd = true := by
      cases h : isInternalExistentialTermVar dCore extVars vd
      · exact absurd h hskip.2
      · rfl
    simp only [isInternalExistentialTermVar, Bool.and_eq_true] at hint
    intro kv hkv
    simp only [List.mem_cons] at hkv
    cases hkv with
    | inl heq => subst heq; exact hint.1
    | inr hmem => exact hacc kv hmem

theorem buildCertifiedTermWitness_disjoint_ext (dCore : List Constraint) (extVars : List VarId)
    (domPairs : List (TermConstraint × TermConstraint)) :
    ∀ w ∈ extVars, ∀ kv ∈ buildCertifiedTermWitness dCore extVars domPairs, kv.1 ≠ w := by
  unfold buildCertifiedTermWitness
  suffices h : ∀ (raw acc : List (VarId × VarId)),
      (∀ kv ∈ acc, !extVars.contains kv.1 = true) →
      ∀ kv ∈ raw.foldl (addCertifiedTermWitness dCore extVars) acc, !extVars.contains kv.1 = true by
    intro w hw kv hkv heq
    have hnot := h _ [] (fun _ hmem => by cases hmem) kv hkv
    rw [heq] at hnot
    have hcont : extVars.contains w = true := List.contains_iff_mem.mpr hw
    rw [hcont] at hnot
    cases hnot
  intro raw
  induction raw with
  | nil => intro acc hacc; exact hacc
  | cons cand rest ih =>
      intro acc hacc
      simp only [List.foldl_cons]
      exact ih _ (addCertifiedTermWitness_disjoint_ext dCore extVars acc cand hacc)

/-- **Soundness of Combined Certified Existential `TermVar` + `IntVar` Witness Subsumption**:
    Whenever `portDomainWitness uCore dCore uDom (substTMapTermC σT dDom) = some σI` where `σT`
    comes from `buildCertifiedTermWitness dCore extVars domPairs`, for EVERY model `ρ` of
    `uCore` and `t` satisfying `uDom`, there exists `ρ'` agreeing with `ρ` on EVERY external
    port variable `w ∈ extVars` and on all `rVal`, satisfying `dDom` and all `intRel` bounds
    for `σI` in `dCore`! -/
theorem portDomainRefines_termWitness_sound (uCore dCore : List Constraint)
    (extVars : List VarId) (domPairs : List (TermConstraint × TermConstraint))
    (uDom dDom : TermConstraint) (σI : List (VarId × IntExpr))
    (hw : portDomainWitness uCore dCore uDom
            (substTMapTermC (buildCertifiedTermWitness dCore extVars domPairs) dDom) = some σI)
    (ρ : Env) (huCore : satCore ρ uCore) (t : Term) (ht : satTermC ρ t uDom) :
    ∃ ρ', (∀ w ∈ extVars, ρ'.tVal w = ρ.tVal w) ∧ ρ'.rVal = ρ.rVal ∧ satTermC ρ' t dDom ∧
      ∀ vd ∈ σI.map Prod.fst, ∀ c ∈ dCore, intRelMentionsSat ρ' vd c := by
  let σT := buildCertifiedTermWitness dCore extVars domPairs
  obtain ⟨ρ₁, htVal₁, hrVal₁, hsatSub, hbounds⟩ :=
    portDomainRefines_sound uCore dCore uDom (substTMapTermC σT dDom) σI hw ρ huCore t ht
  let ρ' := applyTermWitnessEnv ρ₁ σT
  have hsatD : satTermC ρ' t dDom := (satTermC_substTMapTermC ρ₁ σT dDom t).mp hsatSub
  have hext : ∀ w ∈ extVars, ρ'.tVal w = ρ.tVal w := by
    intro w hw'
    rw [applyTermWitnessEnv_ext ρ₁ σT w (buildCertifiedTermWitness_disjoint_ext dCore extVars domPairs w hw')]
    exact congrFun htVal₁ w
  refine ⟨ρ', hext, hrVal₁, hsatD, ?_⟩
  intro vd hvd c hc
  have h1 := hbounds vd hvd c hc
  cases c with
  | intRel cmp a b => exact h1
  | termSat _ _ | termEq _ _ | relate _ _ | rangeSat _ _ | rangeEq _ _ | rangeAt _ _ _ | rangeLenEq _ _ | sum _ _ _ =>
      exact h1

def jointPortCheck (uCore dCore : List Constraint) (ext : List VarId)
    (pairs : List (TermConstraint × TermConstraint)) : TermConstraint → TermConstraint → Bool :=
  let σT := buildCertifiedTermWitness dCore ext pairs
  let σI := jointIntWitness uCore dCore pairs
  fun u d => termCSubsumes u (substIMapTermC σI (substTMapTermC σT d))

/-- A single environment realizes all successful port checks at once, including
    each substituted integer's certified bounds. This does not decide opaque predicates. -/
theorem jointPortCheck_sound (uCore dCore : List Constraint) (ext : List VarId)
    (pairs : List (TermConstraint × TermConstraint)) (ρ : Env) (hu : satCore ρ uCore) :
    ∃ ρ', (∀ w ∈ ext, ρ'.tVal w = ρ.tVal w) ∧ ρ'.rVal = ρ.rVal ∧
      (∀ u d, jointPortCheck uCore dCore ext pairs u d = true →
        ∀ t, satTermC ρ t u → satTermC ρ' t d) ∧
      ∀ v ∈ (jointIntWitness uCore dCore pairs).map Prod.fst, ∀ c ∈ dCore, intRelMentionsSat ρ' v c := by
  let σI := jointIntWitness uCore dCore pairs
  let σT := buildCertifiedTermWitness dCore ext pairs
  let ρI := applyIntWitnessEnv ρ σI
  refine ⟨applyTermWitnessEnv ρI σT, ?_, applyIntWitnessEnv_rVal ρ σI, ?_, ?_⟩
  · intro w hw
    rw [applyTermWitnessEnv_ext ρI σT w (buildCertifiedTermWitness_disjoint_ext dCore ext pairs w hw)]
    exact congrFun (applyIntWitnessEnv_tVal ρ σI) w
  · intro u d h t ht
    apply (satTermC_substTMapTermC ρI σT d t).mp
    apply (satTermC_substIMapTermC ρ t σI _).mp
    exact termCSubsumes_sound ρ t u _ h ht
  · intro v hv c hc
    have h := jointIntWitness_sound uCore dCore pairs ρ hu v hv c hc
    cases c <;> exact h

end Essence
