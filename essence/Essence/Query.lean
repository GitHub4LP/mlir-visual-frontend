import Essence.Term
import Essence.IR
import Essence.Unify

/-!
# MLIR Essence Metamodel — Formally Sound Refinement & Design-Time Queries (`Essence.Query`)

Built directly on the single authoritative Lean 4 kernel (`Essence.Term`, `Essence.IR`,
`Essence.Unify`), zero external dependencies, 0 `sorryAx`.

Provides two core capabilities for humans and AI designing MLIR ops & composites:
1. **`checkSchemaRefinement`**: Checks whether a user/AI-authored `OpSchema` validly
   refines a kernel-derived `OpSchema` across all 6 orthogonal Mechanism families and
   port type domains, returning structured per-dimension diagnostics on failure.
   Backed by `termCSubsumes_sound`, `checkSchemaRefinement_pure_sound`, and
   `checkSchemaRefinement_iso_sound`.
2. **`checkPortConnectable`**: Uses the proved `canonicalize` engine to decide whether
   output slot `srcIdx` of `srcSchema` can be wired into input slot `dstIdx` of
   `dstSchema`, returning the merged principal domain and opaque-boundary flag.
   Backed by `checkPortConnectable_unsat_sound` (0 false rejections).
-/

namespace Essence

-- ============================================================================
-- 1. Sound Decidable TermConstraint Subsumption (`termCSubsumes`)
-- ============================================================================

mutual
/-- Sound syntactic subsumption `sub ⊆ sup` over `TermConstraint`.
    Returns `true` only when every `Term` satisfying `sub` is guaranteed to satisfy `sup`. -/
def termCSubsumes (c₁ c₂ : TermConstraint) : Bool :=
  match c₁, c₂ with
  | _, .any => true
  | c₁, c₂ =>
      if c₁ == c₂ then true
      else match c₁, c₂ with
      | .param d₁ n₁ _, .base d₂ n₂ => d₁ == d₂ && n₁ == n₂
      | .param d₁ n₁ ps₁, .param d₂ n₂ ps₂ =>
          d₁ == d₂ && n₁ == n₂ && termCSubsumesParams ps₁ ps₂
      | .eqConst (.ctor d₁ n₁ _), .base d₂ n₂ => d₁ == d₂ && n₁ == n₂
      | .eqConst (.ctor d₁ n₁ ts), .param d₂ n₂ ps =>
          d₁ == d₂ && n₁ == n₂ && termSatParamsConst ts ps
      | .anyOf cs, sup => termCSubsumesAllLeft cs sup
      | sub, .allOf cs => termCSubsumesAllRight sub cs
      | sub, .anyOf cs => termCSubsumesAnyRight sub cs
      | .allOf cs, sup => termCSubsumesAnyLeft cs sup
      | _, _ => false
termination_by sizeOf c₁ + sizeOf c₂

def termCSubsumesParams : List TermConstraint → List TermConstraint → Bool
  | [], [] => true
  | p₁ :: ps₁, p₂ :: ps₂ => termCSubsumes p₁ p₂ && termCSubsumesParams ps₁ ps₂
  | _, _ => false
termination_by ps₁ ps₂ => sizeOf ps₁ + sizeOf ps₂

def termSatParamsConst : List Term → List TermConstraint → Bool
  | [], [] => true
  | t :: ts, p :: ps => termCSubsumes (.eqConst t) p && termSatParamsConst ts ps
  | _, _ => false
termination_by ts ps => sizeOf ts + sizeOf ps + 1

def termCSubsumesAllLeft : List TermConstraint → TermConstraint → Bool
  | [], _ => true
  | c :: cs, sup => termCSubsumes c sup && termCSubsumesAllLeft cs sup
termination_by cs sup => sizeOf cs + sizeOf sup

def termCSubsumesAllRight : TermConstraint → List TermConstraint → Bool
  | _, [] => true
  | sub, c :: cs => termCSubsumes sub c && termCSubsumesAllRight sub cs
termination_by sub cs => sizeOf sub + sizeOf cs

def termCSubsumesAnyRight : TermConstraint → List TermConstraint → Bool
  | _, [] => false
  | sub, c :: cs => termCSubsumes sub c || termCSubsumesAnyRight sub cs
termination_by sub cs => sizeOf sub + sizeOf cs

def termCSubsumesAnyLeft : List TermConstraint → TermConstraint → Bool
  | [], _ => false
  | c :: cs, sup => termCSubsumes c sup || termCSubsumesAnyLeft cs sup
termination_by cs sup => sizeOf cs + sizeOf sup
end

mutual
theorem termCSubsumes_sound (ρ : Env) (t : Term) (sub sup : TermConstraint)
    (hsub : termCSubsumes sub sup = true) (hsat : satTermC ρ t sub) :
    satTermC ρ t sup := by
  cases sup with
  | any => simp [satTermC]
  | eqConst t₂ =>
      unfold termCSubsumes at hsub
      by_cases heq : sub == .eqConst t₂
      · have h := _root_.beq_iff_eq.mp heq; subst h; exact hsat
      · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hsub
        cases sub with
        | anyOf cs =>
            simp only [satTermC] at hsat
            exact termCSubsumesAllLeft_sound ρ t cs (.eqConst t₂) hsub hsat
        | allOf cs =>
            simp only [satTermC] at hsat
            exact termCSubsumesAnyLeft_sound ρ t cs (.eqConst t₂) hsub hsat
        | eqConst tc => cases tc <;> cases hsub
        | any | base _ _ | param _ _ _ | listOf _ _ | intVal _ | var _ _ =>
            cases hsub
  | base d₂ n₂ =>
      unfold termCSubsumes at hsub
      by_cases heq : sub == .base d₂ n₂
      · have h := _root_.beq_iff_eq.mp heq; subst h; exact hsat
      · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hsub
        cases sub with
        | param d₁ n₁ ps =>
            simp only [Bool.and_eq_true, _root_.beq_iff_eq] at hsub
            rcases hsub with ⟨rfl, rfl⟩
            cases t with
            | ctor d' n' ts =>
                simp only [satTermC] at hsat ⊢
                rcases hsat with ⟨rfl, rfl, _⟩
                exact ⟨ts, rfl⟩
            | atom _ | list _ | dict _ | affine _ | intSet _ => simp [satTermC] at hsat
        | eqConst tc =>
            cases tc with
            | ctor d₁ n₁ ts =>
                simp only [Bool.and_eq_true, _root_.beq_iff_eq] at hsub
                rcases hsub with ⟨rfl, rfl⟩
                simp only [satTermC] at hsat ⊢
                subst hsat; exact ⟨ts, rfl⟩
            | atom _ | list _ | dict _ | affine _ | intSet _ => cases hsub
        | anyOf cs =>
            simp only [satTermC] at hsat
            exact termCSubsumesAllLeft_sound ρ t cs (.base d₂ n₂) hsub hsat
        | allOf cs =>
            simp only [satTermC] at hsat
            exact termCSubsumesAnyLeft_sound ρ t cs (.base d₂ n₂) hsub hsat
        | any | base _ _ | listOf _ _ | intVal _ | var _ _ => cases hsub
  | param d₂ n₂ ps₂ =>
      unfold termCSubsumes at hsub
      by_cases heq : sub == .param d₂ n₂ ps₂
      · have h := _root_.beq_iff_eq.mp heq; subst h; exact hsat
      · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hsub
        cases sub with
        | param d₁ n₁ ps₁ =>
            simp only [Bool.and_eq_true, _root_.beq_iff_eq] at hsub
            rcases hsub with ⟨⟨rfl, rfl⟩, hps⟩
            cases t with
            | ctor d' n' ts =>
                simp only [satTermC] at hsat ⊢
                rcases hsat with ⟨rfl, rfl, hsatp⟩
                exact ⟨rfl, rfl, termCSubsumesParams_sound ρ ts ps₁ ps₂ hps hsatp⟩
            | atom _ | list _ | dict _ | affine _ | intSet _ => simp [satTermC] at hsat
        | eqConst tc =>
            cases tc with
            | ctor d₁ n₁ ts =>
                simp only [Bool.and_eq_true, _root_.beq_iff_eq] at hsub
                rcases hsub with ⟨⟨rfl, rfl⟩, hps⟩
                simp only [satTermC] at hsat
                subst hsat
                simp only [satTermC]
                exact ⟨trivial, trivial, termSatParamsConst_sound ρ ts ps₂ hps⟩
            | atom _ | list _ | dict _ | affine _ | intSet _ => cases hsub
        | anyOf cs =>
            simp only [satTermC] at hsat
            exact termCSubsumesAllLeft_sound ρ t cs (.param d₂ n₂ ps₂) hsub hsat
        | allOf cs =>
            simp only [satTermC] at hsat
            exact termCSubsumesAnyLeft_sound ρ t cs (.param d₂ n₂ ps₂) hsub hsat
        | any | base _ _ | listOf _ _ | intVal _ | var _ _ => cases hsub
  | listOf e₂ l₂ =>
      unfold termCSubsumes at hsub
      by_cases heq : sub == .listOf e₂ l₂
      · have h := _root_.beq_iff_eq.mp heq; subst h; exact hsat
      · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hsub
        cases sub with
        | anyOf cs =>
            simp only [satTermC] at hsat
            exact termCSubsumesAllLeft_sound ρ t cs (.listOf e₂ l₂) hsub hsat
        | allOf cs =>
            simp only [satTermC] at hsat
            exact termCSubsumesAnyLeft_sound ρ t cs (.listOf e₂ l₂) hsub hsat
        | eqConst tc => cases tc <;> cases hsub
        | any | base _ _ | param _ _ _ | listOf _ _ | intVal _ | var _ _ => cases hsub
  | intVal e₂ =>
      unfold termCSubsumes at hsub
      by_cases heq : sub == .intVal e₂
      · have h := _root_.beq_iff_eq.mp heq; subst h; exact hsat
      · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hsub
        cases sub with
        | anyOf cs =>
            simp only [satTermC] at hsat
            exact termCSubsumesAllLeft_sound ρ t cs (.intVal e₂) hsub hsat
        | allOf cs =>
            simp only [satTermC] at hsat
            exact termCSubsumesAnyLeft_sound ρ t cs (.intVal e₂) hsub hsat
        | eqConst tc => cases tc <;> cases hsub
        | any | base _ _ | param _ _ _ | listOf _ _ | intVal _ | var _ _ => cases hsub
  | var v₂ inner₂ =>
      unfold termCSubsumes at hsub
      by_cases heq : sub == .var v₂ inner₂
      · have h := _root_.beq_iff_eq.mp heq; subst h; exact hsat
      · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hsub
        cases sub with
        | anyOf cs =>
            simp only [satTermC] at hsat
            exact termCSubsumesAllLeft_sound ρ t cs (.var v₂ inner₂) hsub hsat
        | allOf cs =>
            simp only [satTermC] at hsat
            exact termCSubsumesAnyLeft_sound ρ t cs (.var v₂ inner₂) hsub hsat
        | eqConst tc => cases tc <;> cases hsub
        | any | base _ _ | param _ _ _ | listOf _ _ | intVal _ | var _ _ => cases hsub
  | allOf cs₂ =>
      unfold termCSubsumes at hsub
      by_cases heq : sub == .allOf cs₂
      · have h := _root_.beq_iff_eq.mp heq; subst h; exact hsat
      · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hsub
        cases sub with
        | anyOf cs₁ =>
            simp only [satTermC] at hsat
            exact termCSubsumesAllLeft_sound ρ t cs₁ (.allOf cs₂) hsub hsat
        | eqConst tc =>
            cases tc <;> (simp only [satTermC]; exact termCSubsumesAllRight_sound ρ t _ cs₂ hsub hsat)
        | any | base _ _ | param _ _ _ | listOf _ _ | intVal _ | var _ _ | allOf _ =>
            simp only [satTermC]
            exact termCSubsumesAllRight_sound ρ t _ cs₂ hsub hsat
  | anyOf cs₂ =>
      unfold termCSubsumes at hsub
      by_cases heq : sub == .anyOf cs₂
      · have h := _root_.beq_iff_eq.mp heq; subst h; exact hsat
      · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hsub
        cases sub with
        | anyOf cs₁ =>
            simp only [satTermC] at hsat
            exact termCSubsumesAllLeft_sound ρ t cs₁ (.anyOf cs₂) hsub hsat
        | eqConst tc =>
            cases tc <;> (simp only [satTermC]; exact termCSubsumesAnyRight_sound ρ t _ cs₂ hsub hsat)
        | any | base _ _ | param _ _ _ | listOf _ _ | intVal _ | var _ _ | allOf _ =>
            simp only [satTermC]
            exact termCSubsumesAnyRight_sound ρ t _ cs₂ hsub hsat
termination_by sizeOf sub + sizeOf sup

theorem termCSubsumesParams_sound (ρ : Env) (ts : List Term) (ps₁ ps₂ : List TermConstraint)
    (h : termCSubsumesParams ps₁ ps₂ = true) (hsat : satTermCParams ρ ts ps₁) :
    satTermCParams ρ ts ps₂ := by
  cases ts with
  | nil =>
      cases ps₁ with
      | nil =>
          cases ps₂ with
          | nil => trivial
          | cons _ _ => simp [termCSubsumesParams] at h
      | cons _ _ => simp [satTermCParams] at hsat
  | cons t ts =>
      cases ps₁ with
      | nil => simp [satTermCParams] at hsat
      | cons p₁ ps₁ =>
          cases ps₂ with
          | nil => simp [termCSubsumesParams] at h
          | cons p₂ ps₂ =>
              simp only [termCSubsumesParams, Bool.and_eq_true] at h
              simp only [satTermCParams] at hsat ⊢
              exact ⟨termCSubsumes_sound ρ t p₁ p₂ h.1 hsat.1,
                     termCSubsumesParams_sound ρ ts ps₁ ps₂ h.2 hsat.2⟩
termination_by sizeOf ps₁ + sizeOf ps₂

theorem termSatParamsConst_sound (ρ : Env) (ts : List Term) (ps : List TermConstraint)
    (h : termSatParamsConst ts ps = true) :
    satTermCParams ρ ts ps := by
  cases ts with
  | nil =>
      cases ps with
      | nil => simp [satTermCParams]
      | cons _ _ => simp [termSatParamsConst] at h
  | cons t ts =>
      cases ps with
      | nil => simp [termSatParamsConst] at h
      | cons p ps =>
          simp only [termSatParamsConst, Bool.and_eq_true] at h
          simp only [satTermCParams]
          exact ⟨termCSubsumes_sound ρ t (.eqConst t) p h.1 (by simp [satTermC]),
                 termSatParamsConst_sound ρ ts ps h.2⟩
termination_by sizeOf ts + sizeOf ps + 1

theorem termCSubsumesAllLeft_sound (ρ : Env) (t : Term) (cs : List TermConstraint)
    (sup : TermConstraint) (h : termCSubsumesAllLeft cs sup = true) (hsat : satTermCAny ρ t cs) :
    satTermC ρ t sup := by
  cases cs with
  | nil => simp [satTermCAny] at hsat
  | cons c cs =>
      simp only [termCSubsumesAllLeft, Bool.and_eq_true] at h
      simp only [satTermCAny] at hsat
      cases hsat with
      | inl hc => exact termCSubsumes_sound ρ t c sup h.1 hc
      | inr hcs => exact termCSubsumesAllLeft_sound ρ t cs sup h.2 hcs
termination_by sizeOf cs + sizeOf sup

theorem termCSubsumesAllRight_sound (ρ : Env) (t : Term) (sub : TermConstraint)
    (cs : List TermConstraint) (h : termCSubsumesAllRight sub cs = true) (hsat : satTermC ρ t sub) :
    satTermCAll ρ t cs := by
  cases cs with
  | nil => simp [satTermCAll]
  | cons c cs =>
      simp only [termCSubsumesAllRight, Bool.and_eq_true] at h
      simp only [satTermCAll]
      exact ⟨termCSubsumes_sound ρ t sub c h.1 hsat,
             termCSubsumesAllRight_sound ρ t sub cs h.2 hsat⟩
termination_by sizeOf sub + sizeOf cs

theorem termCSubsumesAnyRight_sound (ρ : Env) (t : Term) (sub : TermConstraint)
    (cs : List TermConstraint) (h : termCSubsumesAnyRight sub cs = true) (hsat : satTermC ρ t sub) :
    satTermCAny ρ t cs := by
  cases cs with
  | nil => simp [termCSubsumesAnyRight] at h
  | cons c cs =>
      simp only [termCSubsumesAnyRight, Bool.or_eq_true] at h
      simp only [satTermCAny]
      cases h with
      | inl h1 => exact Or.inl (termCSubsumes_sound ρ t sub c h1 hsat)
      | inr h2 => exact Or.inr (termCSubsumesAnyRight_sound ρ t sub cs h2 hsat)
termination_by sizeOf sub + sizeOf cs

theorem termCSubsumesAnyLeft_sound (ρ : Env) (t : Term) (cs : List TermConstraint)
    (sup : TermConstraint) (h : termCSubsumesAnyLeft cs sup = true) (hsat : satTermCAll ρ t cs) :
    satTermC ρ t sup := by
  cases cs with
  | nil => simp [termCSubsumesAnyLeft] at h
  | cons c cs =>
      simp only [termCSubsumesAnyLeft, Bool.or_eq_true] at h
      simp only [satTermCAll] at hsat
      cases h with
      | inl hc => exact termCSubsumes_sound ρ t c sup hc hsat.1
      | inr hcs => exact termCSubsumesAnyLeft_sound ρ t cs sup hcs hsat.2
termination_by sizeOf cs + sizeOf sup
end

-- ============================================================================
-- 2. Sound Cross-Port Equality Closure & 6-Family Schema Refinement (`checkSchemaRefinement`)
-- ============================================================================

/-- One step of reflexive/symmetric/transitive closure over `.termEq` constraints in `core`. -/
private def termEqStep (core : List Constraint) (reach : List VarId) : List VarId :=
  core.foldl (fun acc c =>
    match c with
    | .termEq u v =>
        let acc1 := if acc.contains u && !acc.contains v then v :: acc else acc
        if acc1.contains v && !acc1.contains u then u :: acc1 else acc1
    | _ => acc) reach

/-- Bounded fixpoint reachability of `target` from `src` through `.termEq` edges in `core`. -/
def coreImpliesTermEq (core : List Constraint) (src target : VarId) : Bool :=
  if src == target then true
  else
    let rec go : Nat → List VarId → List VarId
      | 0, reach => reach
      | k + 1, reach => go k (termEqStep core reach)
    (go core.length [src]).contains target

private theorem termEqStep_sound (ρ : Env) (core : List Constraint) (src : VarId)
    (hsat : satCore ρ core) :
    ∀ reach, (∀ w ∈ reach, ρ.tVal w = ρ.tVal src) →
      ∀ w ∈ termEqStep core reach, ρ.tVal w = ρ.tVal src := by
  intro reach hreach
  unfold termEqStep
  have hfold : ∀ (cs : List Constraint) (acc : List VarId),
      (∀ c ∈ cs, satConstraint ρ c) →
      (∀ w ∈ acc, ρ.tVal w = ρ.tVal src) →
      ∀ w ∈ cs.foldl (fun acc c =>
        match c with
        | .termEq u v =>
            let acc1 := if acc.contains u && !acc.contains v then v :: acc else acc
            if acc1.contains v && !acc1.contains u then u :: acc1 else acc1
        | _ => acc) acc, ρ.tVal w = ρ.tVal src := by
    intro cs
    induction cs with
    | nil => intro acc _ hacc; exact hacc
    | cons c rest ih =>
        intro acc hcs hacc
        have hc : satConstraint ρ c := hcs c (by simp)
        have hrest : ∀ c' ∈ rest, satConstraint ρ c' := fun c' hc' => hcs c' (by simp [hc'])
        simp only [List.foldl_cons]
        apply ih _ hrest
        cases c with
        | termEq u v =>
            simp only [satConstraint] at hc
            let acc1 := if acc.contains u && !acc.contains v then v :: acc else acc
            have h1 : ∀ w ∈ acc1, ρ.tVal w = ρ.tVal src := by
              dsimp only [acc1]
              split
              · rename_i hcond
                simp only [Bool.and_eq_true, List.contains_iff_mem] at hcond
                intro w hw
                simp only [List.mem_cons] at hw
                cases hw with
                | inl hwv => subst hwv; rw [← hc]; exact hacc u hcond.1
                | inr hmem => exact hacc w hmem
              · exact hacc
            change ∀ w ∈ (if acc1.contains v && !acc1.contains u then u :: acc1 else acc1),
              ρ.tVal w = ρ.tVal src
            split
            · rename_i hcond2
              simp only [Bool.and_eq_true, List.contains_iff_mem] at hcond2
              intro w hw
              simp only [List.mem_cons] at hw
              cases hw with
              | inl hwu => subst hwu; rw [hc]; exact h1 v hcond2.1
              | inr hmem => exact h1 w hmem
            · exact h1
        | termSat _ _ | compatShp _ _ | rangeSat _ _ | rangeEq _ _
        | rangeAt _ _ _ | rangeLenEq _ _ | intRel _ _ _ | dimSum _ _ _ =>
            exact hacc
  exact hfold core reach hsat hreach

theorem coreImpliesTermEq_sound (ρ : Env) (core : List Constraint) (a b : VarId)
    (h : coreImpliesTermEq core a b = true) (hsat : satCore ρ core) :
    ρ.tVal a = ρ.tVal b := by
  unfold coreImpliesTermEq at h
  by_cases heq : a == b
  · have h' := _root_.beq_iff_eq.mp heq; subst h'; rfl
  · simp only [heq, Bool.false_eq_true, ↓reduceIte, List.contains_iff_mem] at h
    have hgo : ∀ n reach, (∀ w ∈ reach, ρ.tVal w = ρ.tVal a) →
        ∀ w ∈ coreImpliesTermEq.go core n reach, ρ.tVal w = ρ.tVal a := by
      intro n
      induction n with
      | zero => intro reach hr; exact hr
      | succ k ih =>
          intro reach hr
          exact ih (termEqStep core reach) (termEqStep_sound ρ core a hsat reach hr)
    have hba := hgo core.length [a] (by intro w hw; simp at hw; subst hw; rfl) b h
    exact hba.symm

/-- Check whether `core` forces `v₁ = v₂` either via `.termEq` closure or by pinning both
    variables to the exact same concrete constant `Term`. -/
def coreForcesEq (core : List Constraint) (v₁ v₂ : VarId) : Bool :=
  if coreImpliesTermEq core v₁ v₂ then true
  else
    match lookupPortDomain core v₁, lookupPortDomain core v₂ with
    | .eqConst t₁, .eqConst t₂ => t₁ == t₂
    | _, _ => false

theorem coreForcesEq_sound (ρ : Env) (core : List Constraint) (v₁ v₂ : VarId)
    (h : coreForcesEq core v₁ v₂ = true) (hsat : satCore ρ core) :
    ρ.tVal v₁ = ρ.tVal v₂ := by
  unfold coreForcesEq at h
  split at h
  · rename_i himp; exact coreImpliesTermEq_sound ρ core v₁ v₂ himp hsat
  · have hd1 := lookupPortDomain_sound ρ core v₁ hsat
    have hd2 := lookupPortDomain_sound ρ core v₂ hsat
    cases h1 : lookupPortDomain core v₁ <;> rw [h1] at h hd1
    all_goals try cases h
    cases h2 : lookupPortDomain core v₂ <;> rw [h2] at h hd2
    all_goals try cases h
    have heq := _root_.beq_iff_eq.mp h
    simp only [satTermC] at hd1 hd2
    rw [hd1, hd2, heq]

/-- Effect subsumption: `actual` is permitted by `claimed`. -/
def effectSetSubsumes (actual claimed : EffectSet) : Bool :=
  match actual, claimed with
  | _, .unknown => true
  | .unknown, .known _ => false
  | .known a, .known c => a.all fun e => c.contains e

/-- Speculatability ordering: `claimed` is no more speculatable than `actual`. -/
def specLe (claimed actual : Speculatability) : Bool :=
  match claimed, actual with
  | .never, _ => true
  | .conditional, .conditional | .conditional, .always => true
  | .recursive, .recursive | .recursive, .always => true
  | .always, .always => true
  | _, _ => false

structure RefinementViolation where
  dimension : String
  message   : String
  deriving DecidableEq, Repr

structure RefinementReport where
  refines    : Bool
  violations : List RefinementViolation
  deriving DecidableEq, Repr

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

/-- Check whether `user` validly refines `derived` across all 6 orthogonal MLIR
    Mechanism families, port arities/variadicities, port type domains, AND
    required cross-port type equalities. -/
def checkSchemaRefinement (user derived : OpSchema) : RefinementReport :=
  let missingSyms := derived.mechanisms.symbol.symbolUses.filter fun du =>
    !(user.mechanisms.symbol.symbolUses.any fun uu => uu.symName? == du.symName?)
  let badInfer := user.mechanisms.algebraic.inferableResultSlots.filter fun idx =>
    !derived.mechanisms.algebraic.inferableResultSlots.contains idx
  let opPairs := user.operands.zip derived.operands
  let resPairs := user.results.zip derived.results
  let allPairs := opPairs ++ resPairs
  let varViols := allPairs.filterMap fun (us, ds) =>
    if us.variadicity == ds.variadicity then none
    else some { dimension := "slots", message := s!"port '{us.name}' variadicity mismatch" }
  let portViols := allPairs.filterMap fun (us, ds) =>
    match us.elemVar?, ds.elemVar? with
    | some uv, some dv =>
        let uDom := lookupPortDomain user.formula.core uv
        let dDom := lookupPortDomain derived.formula.core dv
        if termCSubsumes uDom dDom then none
        else some { dimension := "types", message := s!"port '{us.name}' domain is not contained in derived domain" }
    | _, _ => none
  let mappedVars : List (String × VarId × VarId) :=
    allPairs.filterMap fun (us, ds) =>
      match us.elemVar?, ds.elemVar? with
      | some uv, some dv => some (us.name, uv, dv)
      | _, _ => none
  let relViols := checkCrossPortEqs user.formula.core derived.formula.core mappedVars
  let allViols :=
    checkCond (user.operands.length != derived.operands.length)
      "slots" s!"operand count mismatch: user={user.operands.length} derived={derived.operands.length}" ++
    checkCond (user.results.length != derived.results.length)
      "slots" s!"result count mismatch: user={user.results.length} derived={derived.results.length}" ++
    checkCond (user.regions.length != derived.regions.length)
      "slots" s!"region count mismatch: user={user.regions.length} derived={derived.regions.length}" ++
    checkCond (user.successors.length != derived.successors.length)
      "slots" s!"successor count mismatch: user={user.successors.length} derived={derived.successors.length}" ++
    checkCond (user.mechanisms.placement.isolatedFromAbove && !derived.mechanisms.placement.isolatedFromAbove)
      "placement" "user claims IsolatedFromAbove but composite has free SSA captures" ++
    checkCond (!missingSyms.isEmpty)
      "symbol" s!"user omits {missingSyms.length} unresolved symbol use(s)" ++
    checkCond (!effectSetSubsumes derived.mechanisms.effect.effects user.mechanisms.effect.effects)
      "effect" "user claims narrower memory effects than derived body" ++
    checkCond (!specLe user.mechanisms.effect.speculatability derived.mechanisms.effect.speculatability)
      "speculatability" "user claims stronger speculatability than derived body" ++
    checkCond (derived.mechanisms.segment.attrSizedOperandSegments && !user.mechanisms.segment.attrSizedOperandSegments)
      "segment" "user omits required AttrSizedOperandSegments" ++
    checkCond (derived.mechanisms.segment.attrSizedResultSegments && !user.mechanisms.segment.attrSizedResultSegments)
      "segment" "user omits required AttrSizedResultSegments" ++
    checkCond (user.mechanisms.algebraic.sameOperandsAndResultType && !derived.mechanisms.algebraic.sameOperandsAndResultType)
      "algebraic" "user claims SameOperandsAndResultType but derived ports are not unified" ++
    checkCond (!badInfer.isEmpty)
      "algebraic" "user claims non-inferable result slot(s)" ++
    varViols ++ portViols ++ relViols
  { refines := allViols.isEmpty, violations := allViols }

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
    href.1.1.1.1.1.1.1.2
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
  exact checkCrossPortEqs_nil_sound user.formula.core derived.formula.core _ href.2

-- ============================================================================
-- 3. Design-Time Port Connectability Query (`checkPortConnectable`)
-- ============================================================================

structure ConnectabilityReport where
  connectable  : Bool
  mergedDomain : TermConstraint
  hasOpaques   : Bool
  deriving Repr

/-- Decide whether `srcSchema`'s result slot `srcIdx` can connect to `dstSchema`'s
    operand slot `dstIdx` (covering single↔single, single↔variadic/optional, and
    variadic/optional↔variadic/optional) by running the proved `canonicalize` engine. -/
def checkPortConnectable (srcSchema : OpSchema) (srcIdx : Nat)
    (dstSchema : OpSchema) (dstIdx : Nat) (rounds : Nat := 8) : ConnectabilityReport :=
  match srcSchema.results[srcIdx]?, dstSchema.operands[dstIdx]? with
  | some sSlot, some dSlot =>
      let fSrc := srcSchema.formula.prefixVars "src"
      let fDst := dstSchema.formula.prefixVars "dst"
      match sSlot.elemVar?, dSlot.elemVar? with
      | some sv, some dv =>
          let sVar := nsVar "src" sv
          let dVar := nsVar "dst" dv
          let combined := Formula.append (Formula.append fSrc fDst) ⟨[.termEq sVar dVar], []⟩
          let ext : ExtVars := { tVars := [sVar, dVar], iVars := [], rVars := [] }
          let canon := canonicalize ext combined rounds
          { connectable  := !canon.unsat
            mergedDomain := lookupPortDomain canon.formula.core sVar
            hasOpaques   := !canon.formula.opaques.isEmpty }
      | some sv, none =>
          -- Single result wired as an element of a variadic/optional operand slot!
          let sVar := nsVar "src" sv
          let dR := nsVar "dst" dSlot.rangeVar
          let combined := Formula.append (Formula.append fSrc fDst) ⟨[.rangeAt dR (.const 0) sVar], []⟩
          let ext : ExtVars := { tVars := [sVar], iVars := [], rVars := [dR] }
          let canon := canonicalize ext combined rounds
          { connectable  := !canon.unsat
            mergedDomain := lookupPortDomain canon.formula.core sVar
            hasOpaques   := !canon.formula.opaques.isEmpty }
      | none, some dv =>
          -- Element of a variadic/optional result slot wired into a single operand slot!
          let sR := nsVar "src" sSlot.rangeVar
          let dVar := nsVar "dst" dv
          let combined := Formula.append (Formula.append fSrc fDst) ⟨[.rangeAt sR (.const 0) dVar], []⟩
          let ext : ExtVars := { tVars := [dVar], iVars := [], rVars := [sR] }
          let canon := canonicalize ext combined rounds
          { connectable  := !canon.unsat
            mergedDomain := lookupPortDomain canon.formula.core dVar
            hasOpaques   := !canon.formula.opaques.isEmpty }
      | none, none =>
          -- Element-level compatibility between two variadic/optional slots
          let sR := nsVar "src" sSlot.rangeVar
          let dR := nsVar "dst" dSlot.rangeVar
          let elemV := "$conn"
          let combined := Formula.append (Formula.append fSrc fDst)
            ⟨[.rangeAt sR (.const 0) elemV, .rangeAt dR (.const 0) elemV], []⟩
          let ext : ExtVars := { tVars := [elemV], iVars := [], rVars := [sR, dR] }
          let canon := canonicalize ext combined rounds
          { connectable  := !canon.unsat
            mergedDomain := lookupPortDomain canon.formula.core elemV
            hasOpaques   := !canon.formula.opaques.isEmpty }
  | _, _ =>
      { connectable := false, mergedDomain := .any, hasOpaques := false }

/-- Soundness of `checkPortConnectable` (0 false rejections, single↔single):
    Whenever `checkPortConnectable` reports `connectable = false` for valid single-slot
    ports, NO environment `ρ` can satisfy both schemas with equal port types! -/
theorem checkPortConnectable_unsat_sound (srcSchema dstSchema : OpSchema)
    (srcIdx dstIdx : Nat) (sSlot dSlot : PortSlot) (sv dv : VarId) (rounds : Nat)
    (hs : srcSchema.results[srcIdx]? = some sSlot)
    (hd : dstSchema.operands[dstIdx]? = some dSlot)
    (hsv : sSlot.elemVar? = some sv)
    (hdv : dSlot.elemVar? = some dv)
    (hno : (checkPortConnectable srcSchema srcIdx dstSchema dstIdx rounds).connectable = false)
    (ρ : Env) :
    ¬ (satCore ρ (srcSchema.formula.prefixVars "src").core ∧
       satCore ρ (dstSchema.formula.prefixVars "dst").core ∧
       ρ.tVal (nsVar "src" sv) = ρ.tVal (nsVar "dst" dv)) := by
  simp only [checkPortConnectable, hs, hd, hsv, hdv, Bool.not_eq_false'] at hno
  intro ⟨h1, h2, heq⟩
  let sVar := nsVar "src" sv
  let dVar := nsVar "dst" dv
  let combined := Formula.append (Formula.append (srcSchema.formula.prefixVars "src")
                    (dstSchema.formula.prefixVars "dst")) ⟨[.termEq sVar dVar], []⟩
  let ext : ExtVars := { tVars := [sVar, dVar], iVars := [], rVars := [] }
  have hsat : satCore ρ combined.core := by
    simp only [combined, Formula.append, satCore_append]
    refine ⟨⟨h1, h2⟩, ?_⟩
    simp only [satCore, List.mem_singleton, forall_eq, satConstraint]
    exact heq
  have hop : evalOpaques (fun _ _ _ _ => some true) ρ combined.opaques = some true := by
    induction combined.opaques with
    | nil => rfl
    | cons _ _ ih => simp [evalOpaques, OpaquePred.eval, ih]
  exact canonicalize_unsat_orig_no_accept ext combined rounds hno (fun _ _ _ _ => some true) ρ
    ⟨hsat, hop⟩

/-- Soundness of `checkPortConnectable` (0 false rejections, single→variadic/optional):
    Whenever `checkPortConnectable` rejects wiring a single result into a variadic/optional
    operand slot, NO model `ρ` can satisfy both schemas with `ρ.rVal dR[0] = ρ.tVal sVar`! -/
theorem checkPortConnectable_single_to_range_unsat_sound (srcSchema dstSchema : OpSchema)
    (srcIdx dstIdx : Nat) (sSlot dSlot : PortSlot) (sv : VarId) (rounds : Nat)
    (hs : srcSchema.results[srcIdx]? = some sSlot)
    (hd : dstSchema.operands[dstIdx]? = some dSlot)
    (hsv : sSlot.elemVar? = some sv)
    (hdv : dSlot.elemVar? = none)
    (hno : (checkPortConnectable srcSchema srcIdx dstSchema dstIdx rounds).connectable = false)
    (ρ : Env) :
    ¬ (satCore ρ (srcSchema.formula.prefixVars "src").core ∧
       satCore ρ (dstSchema.formula.prefixVars "dst").core ∧
       (ρ.rVal (nsVar "dst" dSlot.rangeVar))[0]? = some (ρ.tVal (nsVar "src" sv))) := by
  simp only [checkPortConnectable, hs, hd, hsv, hdv, Bool.not_eq_false'] at hno
  intro ⟨h1, h2, hidx⟩
  let sVar := nsVar "src" sv
  let dR := nsVar "dst" dSlot.rangeVar
  let combined := Formula.append (Formula.append (srcSchema.formula.prefixVars "src")
                    (dstSchema.formula.prefixVars "dst")) ⟨[.rangeAt dR (.const 0) sVar], []⟩
  let ext : ExtVars := { tVars := [sVar], iVars := [], rVars := [dR] }
  have hsat : satCore ρ combined.core := by
    simp only [combined, Formula.append, satCore_append]
    refine ⟨⟨h1, h2⟩, ?_⟩
    simp only [satCore, List.mem_singleton, forall_eq, satConstraint, IntExpr.eval]
    exact ⟨by decide, hidx⟩
  have hop : evalOpaques (fun _ _ _ _ => some true) ρ combined.opaques = some true := by
    induction combined.opaques with
    | nil => rfl
    | cons _ _ ih => simp [evalOpaques, OpaquePred.eval, ih]
  exact canonicalize_unsat_orig_no_accept ext combined rounds hno (fun _ _ _ _ => some true) ρ
    ⟨hsat, hop⟩

-- Axiom guards: 0 sorryAx, standard Lean axioms only!
#print axioms termCSubsumes_sound
#print axioms coreImpliesTermEq_sound
#print axioms checkSchemaRefinement_pure_sound
#print axioms checkSchemaRefinement_iso_sound
#print axioms checkSchemaRefinement_crossPortEq_sound
#print axioms checkPortConnectable_unsat_sound
#print axioms checkPortConnectable_single_to_range_unsat_sound

end Essence
