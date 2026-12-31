import Essence.Term
import Essence.IR
import Essence.Unify
import Essence.Contract
import Essence.Constraints.Signature

/-!
# Schema refinement and port connectability

Refinement transfers complete boundary observations, with structural and
opaque obligations reported separately. A connection needs a checked joint
model for acceptance. Inconclusive searches return an unknown verdict.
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
      | .eqConst t, .test g => g.eval t
      | .base d n, .test g | .param d n _, .test g => g.eval (.ctor d n [])
      | .param d₁ n₁ _, .base d₂ n₂ => d₁ == d₂ && n₁ == n₂
      | .param d₁ n₁ ps₁, .param d₂ n₂ ps₂ =>
          d₁ == d₂ && n₁ == n₂ && termCSubsumesParams ps₁ ps₂
      | .eqConst (.ctor d₁ n₁ _), .base d₂ n₂ => d₁ == d₂ && n₁ == n₂
      | .eqConst (.ctor d₁ n₁ ts), .param d₂ n₂ ps =>
          d₁ == d₂ && n₁ == n₂ && termSatParamsConst ts ps
      | .eqConst (.atom (.int k₁)), .intVal (.const k₂) => k₁ == k₂
      | .listOf e₁ l₁?, .listOf e₂ l₂? =>
          termCSubsumes e₁ e₂ && (l₂?.isNone || l₁? == l₂?)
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
        | eqConst tc =>
            cases tc with
            | atom a => cases a <;> cases hsub
            | ctor _ _ _ | list _ | dict _ | affine _ | intSet _ => cases hsub
        | any | test _ | base _ _ | param _ _ _ | listOf _ _ | intVal _ | var _ _ =>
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
            | atom a => cases a <;> cases hsub
            | list _ | dict _ | affine _ | intSet _ => cases hsub
        | anyOf cs =>
            simp only [satTermC] at hsat
            exact termCSubsumesAllLeft_sound ρ t cs (.base d₂ n₂) hsub hsat
        | allOf cs =>
            simp only [satTermC] at hsat
            exact termCSubsumesAnyLeft_sound ρ t cs (.base d₂ n₂) hsub hsat
        | any | test _ | base _ _ | listOf _ _ | intVal _ | var _ _ => cases hsub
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
            | atom a => cases a <;> cases hsub
            | list _ | dict _ | affine _ | intSet _ => cases hsub
        | anyOf cs =>
            simp only [satTermC] at hsat
            exact termCSubsumesAllLeft_sound ρ t cs (.param d₂ n₂ ps₂) hsub hsat
        | allOf cs =>
            simp only [satTermC] at hsat
            exact termCSubsumesAnyLeft_sound ρ t cs (.param d₂ n₂ ps₂) hsub hsat
        | any | test _ | base _ _ | listOf _ _ | intVal _ | var _ _ => cases hsub
  | listOf e₂ l₂ =>
      unfold termCSubsumes at hsub
      by_cases heq : sub == .listOf e₂ l₂
      · have h := _root_.beq_iff_eq.mp heq; subst h; exact hsat
      · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hsub
        cases sub with
        | listOf e₁ l₁ =>
            simp only [Bool.and_eq_true, Bool.or_eq_true, _root_.beq_iff_eq] at hsub
            rcases hsub with ⟨he, hl⟩
            cases t with
            | list ts =>
                unfold satTermC at hsat ⊢
                dsimp only at hsat ⊢
                refine ⟨?_, ?_⟩
                · have hlist : ∀ xs, satTermCListOf ρ xs e₁ → satTermCListOf ρ xs e₂ := by
                    intro xs
                    induction xs with
                    | nil => intro _; simp [satTermCListOf]
                    | cons x xs ih =>
                        intro hx
                        simp only [satTermCListOf] at hx ⊢
                        exact ⟨termCSubsumes_sound ρ x e₁ e₂ he hx.1, ih hx.2⟩
                  exact hlist ts hsat.1
                · cases hl with
                  | inl hnone => cases l₂ <;> simp at hnone ⊢
                  | inr hleq => subst hleq; exact hsat.2
            | atom _ | ctor _ _ _ | dict _ | affine _ | intSet _ => simp [satTermC] at hsat
        | anyOf cs =>
            simp only [satTermC] at hsat
            exact termCSubsumesAllLeft_sound ρ t cs (.listOf e₂ l₂) hsub hsat
        | allOf cs =>
            simp only [satTermC] at hsat
            exact termCSubsumesAnyLeft_sound ρ t cs (.listOf e₂ l₂) hsub hsat
        | eqConst tc =>
            cases tc with
            | atom a => cases a <;> cases hsub
            | ctor _ _ _ | list _ | dict _ | affine _ | intSet _ => cases hsub
        | any | test _ | base _ _ | param _ _ _ | intVal _ | var _ _ => cases hsub
  | intVal e₂ =>
      unfold termCSubsumes at hsub
      by_cases heq : sub == .intVal e₂
      · have h := _root_.beq_iff_eq.mp heq; subst h; exact hsat
      · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hsub
        cases sub with
        | eqConst tc =>
            cases tc with
            | atom a =>
                cases a with
                | int k₁ =>
                    cases e₂ with
                    | const k₂ =>
                        have hk : k₁ = k₂ := _root_.beq_iff_eq.mp hsub
                        subst hk
                        simp only [satTermC, IntExpr.eval] at hsat ⊢
                        exact hsat
                    | var _ | add _ _ | sub _ _ | mul _ _ | floorDiv _ _ | ceilDiv _ _ | mod _ _ =>
                        cases hsub
                | _ => cases e₂ <;> cases hsub
            | _ => cases e₂ <;> cases hsub
        | anyOf cs =>
            simp only [satTermC] at hsat
            exact termCSubsumesAllLeft_sound ρ t cs (.intVal e₂) hsub hsat
        | allOf cs =>
            simp only [satTermC] at hsat
            exact termCSubsumesAnyLeft_sound ρ t cs (.intVal e₂) hsub hsat
        | any | test _ | base _ _ | param _ _ _ | listOf _ _ | intVal _ | var _ _ => cases hsub
  | test g =>
      unfold termCSubsumes at hsub
      by_cases eq : sub == .test g
      · exact _root_.beq_iff_eq.mp eq ▸ hsat
      simp only [eq, Bool.false_eq_true, ↓reduceIte] at hsub
      cases sub with
      | anyOf cs => exact termCSubsumesAllLeft_sound ρ t cs (.test g) hsub (by simpa [satTermC] using hsat)
      | allOf cs => exact termCSubsumesAnyLeft_sound ρ t cs (.test g) hsub (by simpa [satTermC] using hsat)
      | eqConst c =>
          simp only [satTermC] at hsat ⊢
          exact hsat.symm ▸ hsub
      | base d n =>
          obtain ⟨_, rfl⟩ := (show ∃ ps, t = .ctor d n ps by simpa [satTermC] using hsat)
          rw [satTermC, TermTest.eval_ctor]
          exact hsub
      | param d n ps =>
          cases t <;> simp [satTermC] at hsat
          obtain ⟨rfl, rfl, _⟩ := hsat
          rw [satTermC, TermTest.eval_ctor]
          exact hsub
      | _ => cases hsub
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
        | eqConst tc =>
            cases tc with
            | atom a => cases a <;> cases hsub
            | ctor _ _ _ | list _ | dict _ | affine _ | intSet _ => cases hsub
        | any | test _ | base _ _ | param _ _ _ | listOf _ _ | intVal _ | var _ _ => cases hsub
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
            cases tc with
            | atom a => cases a <;> (simp only [satTermC]; exact termCSubsumesAllRight_sound ρ t _ cs₂ hsub hsat)
            | ctor _ _ _ | list _ | dict _ | affine _ | intSet _ =>
                simp only [satTermC]; exact termCSubsumesAllRight_sound ρ t _ cs₂ hsub hsat
        | any | test _ | base _ _ | param _ _ _ | listOf _ _ | intVal _ | var _ _ | allOf _ =>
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
            cases tc with
            | atom a => cases a <;> (simp only [satTermC]; exact termCSubsumesAnyRight_sound ρ t _ cs₂ hsub hsat)
            | ctor _ _ _ | list _ | dict _ | affine _ | intSet _ =>
                simp only [satTermC]; exact termCSubsumesAnyRight_sound ρ t _ cs₂ hsub hsat
        | any | test _ | base _ _ | param _ _ _ | listOf _ _ | intVal _ | var _ _ | allOf _ =>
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
-- 1b. Certified Existential `IntVar` Witness Subsumption (`portDomainRefines`)
-- ============================================================================
-- Enables alpha-equivalent refinement across distinct internal `IntVar` names
-- (e.g., `n1.ods_w:0 ≥ 1` in a nested `scf.if` refining `n0.ods_w:0 ≥ 1` in a flat RHS,
--  or concrete `i32` refining polymorphic `int(w ≥ 1, "signless")`), with full soundness!

/-- Apply a sequential list of `IntVar ↦ IntExpr` witness substitutions to a `TermConstraint`. -/
def substIMapTermC : List (VarId × IntExpr) → TermConstraint → TermConstraint
  | [], tc => tc
  | (v, e) :: rest, tc => substIMapTermC rest (tc.substI v e)

/-- Corresponding sequential witness environment update. -/
def applyIntWitnessEnv (ρ : Env) : List (VarId × IntExpr) → Env
  | [] => ρ
  | (v, e) :: rest =>
      let ρ' := applyIntWitnessEnv ρ rest
      ρ'.setI v (e.eval ρ'.iVal)

theorem applyIntWitnessEnv_tVal (ρ : Env) :
    ∀ σ, (applyIntWitnessEnv ρ σ).tVal = ρ.tVal
  | [] => rfl
  | (_, _) :: rest => by simp [applyIntWitnessEnv, Env.setI, applyIntWitnessEnv_tVal ρ rest]

theorem applyIntWitnessEnv_rVal (ρ : Env) :
    ∀ σ, (applyIntWitnessEnv ρ σ).rVal = ρ.rVal
  | [] => rfl
  | (_, _) :: rest => by simp [applyIntWitnessEnv, Env.setI, applyIntWitnessEnv_rVal ρ rest]

theorem satTermC_substIMapTermC (ρ : Env) (t : Term) :
    ∀ (σ : List (VarId × IntExpr)) (tc : TermConstraint),
      satTermC ρ t (substIMapTermC σ tc) ↔ satTermC (applyIntWitnessEnv ρ σ) t tc
  | [], tc => Iff.rfl
  | (v, e) :: rest, tc => by
      simp only [substIMapTermC, applyIntWitnessEnv]
      exact (satTermC_substIMapTermC ρ t rest (tc.substI v e)).trans
        (satTermC_substI v e (applyIntWitnessEnv ρ rest) tc t)

private def checkSimpleBoundStep (v : VarId) (b : Option Int × Option Int) (c : Constraint) :
    Option (Option Int × Option Int) :=
  let (lo?, hi?) := b
  match c with
  | .termSat _ _ | .termEq _ _ | .compatShp _ _ | .rangeSat _ _ | .rangeEq _ _ =>
      some (lo?, hi?)
  | .rangeAt _ idx _ => if idx.vars.contains v then none else some (lo?, hi?)
  | .rangeLenEq _ le => if le.vars.contains v then none else some (lo?, hi?)
  | .dimSum _ ax out => if ax.vars.contains v || out.vars.contains v then none else some (lo?, hi?)
  | .intRel cmp a b =>
      if !a.vars.contains v && !b.vars.contains v then
        some (lo?, hi?)
      else
        match cmp, a, b with
        | .le, .const k, .var u => if u == v then some (mergeLower lo? (some k), hi?) else none
        | .lt, .const k, .var u => if u == v then some (mergeLower lo? (some (k + 1)), hi?) else none
        | .le, .var u, .const k => if u == v then some (lo?, mergeUpper hi? (some k)) else none
        | .lt, .var u, .const k => if u == v then some (lo?, mergeUpper hi? (some (k - 1))) else none
        | .eq, .var u, .const k => if u == v then some (mergeLower lo? (some k), mergeUpper hi? (some k)) else none
        | .eq, .const k, .var u => if u == v then some (mergeLower lo? (some k), mergeUpper hi? (some k)) else none
        | _, _, _ => none

private def isSimpleBoundedIntVarAux (v : VarId) :
    List Constraint → Option Int × Option Int → Option (Option Int × Option Int)
  | [], b => some b
  | c :: cs, b =>
      match checkSimpleBoundStep v b c with
      | none => none
      | some b' => isSimpleBoundedIntVarAux v cs b'

/-- Inspect whether `v` in `core` has ONLY simple constant `IntRel` bounds `[lo?, hi?]`
    (not coupled to any other `IntVar` or `rangeLenEq`/`rangeAt`/`dimSum`). -/
def isSimpleBoundedIntVar (core : List Constraint) (v : VarId) : Option (Option Int × Option Int) :=
  isSimpleBoundedIntVarAux v core (none, none)

private theorem mergeLower_bounds (a : Option Int) (k x : Int)
    (h : ∀ l, mergeLower a (some k) = some l → l ≤ x) :
    (∀ l, a = some l → l ≤ x) ∧ k ≤ x := by
  cases a with
  | none =>
      have hk := h k (by simp [mergeLower])
      exact ⟨(fun _ h' => by cases h'), hk⟩
  | some y =>
      have hm := h (max y k) (by simp [mergeLower])
      exact ⟨(fun l hl => by cases hl; omega), by omega⟩

private theorem mergeUpper_bounds (a : Option Int) (k x : Int)
    (h : ∀ u, mergeUpper a (some k) = some u → x ≤ u) :
    (∀ u, a = some u → x ≤ u) ∧ x ≤ k := by
  cases a with
  | none =>
      have hk := h k (by simp [mergeUpper])
      exact ⟨(fun _ h' => by cases h'), hk⟩
  | some y =>
      have hm := h (min y k) (by simp [mergeUpper])
      exact ⟨(fun u hu => by cases hu; omega), by omega⟩

/-- Helper predicate: if `c` is an `.intRel` mentioning `v`, then `satConstraint ρ' c`. -/
def intRelMentionsSat (ρ' : Env) (v : VarId) : Constraint → Prop
  | .intRel cmp ea eb => (ea.vars.contains v || eb.vars.contains v) = true → satConstraint ρ' (.intRel cmp ea eb)
  | _ => True

private theorem checkSimpleBoundStep_sound (v : VarId) (b b' : Option Int × Option Int)
    (c : Constraint) (hstep : checkSimpleBoundStep v b c = some b')
    (ρ' : Env)
    (hlo : ∀ l, b'.1 = some l → l ≤ ρ'.iVal v)
    (hhi : ∀ u, b'.2 = some u → ρ'.iVal v ≤ u) :
    (∀ l, b.1 = some l → l ≤ ρ'.iVal v) ∧
    (∀ u, b.2 = some u → ρ'.iVal v ≤ u) ∧
    intRelMentionsSat ρ' v c := by
  rcases b with ⟨lo?, hi?⟩
  cases c with
  | termSat _ _ | termEq _ _ | compatShp _ _ | rangeSat _ _ | rangeEq _ _ =>
      simp only [checkSimpleBoundStep, Option.some.injEq] at hstep
      subst hstep; exact ⟨hlo, hhi, trivial⟩
  | rangeAt _ idx _ =>
      simp only [checkSimpleBoundStep] at hstep
      split at hstep
      · cases hstep
      · cases hstep; exact ⟨hlo, hhi, trivial⟩
  | rangeLenEq _ le =>
      simp only [checkSimpleBoundStep] at hstep
      split at hstep
      · cases hstep
      · cases hstep; exact ⟨hlo, hhi, trivial⟩
  | dimSum _ ax out =>
      simp only [checkSimpleBoundStep] at hstep
      split at hstep
      · cases hstep
      · cases hstep; exact ⟨hlo, hhi, trivial⟩
  | intRel cmp ea eb =>
      simp only [checkSimpleBoundStep] at hstep
      by_cases hnot : (!ea.vars.contains v && !eb.vars.contains v) = true
      · simp only [hnot, ↓reduceIte, Option.some.injEq] at hstep
        subst hstep
        refine ⟨hlo, hhi, fun hmem => ?_⟩
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnot
        simp only [Bool.or_eq_true, hnot.1, hnot.2, Bool.false_eq_true, or_self] at hmem
      · simp only [hnot, Bool.false_eq_true, ↓reduceIte] at hstep
        cases cmp with
        | le =>
            cases ea with
            | const k =>
                cases eb with
                | var u =>
                    dsimp only at hstep
                    by_cases huv : (u == v) = true
                    · simp only [huv, ↓reduceIte, Option.some.injEq] at hstep
                      have hu : u = v := _root_.beq_iff_eq.mp huv
                      subst hu; subst hstep
                      have hm := mergeLower_bounds lo? k (ρ'.iVal u) hlo
                      refine ⟨hm.1, hhi, fun _ => ?_⟩
                      simp only [satConstraint, IntCmp.eval, IntExpr.eval]; omega
                    · simp only [huv, Bool.false_eq_true, ↓reduceIte] at hstep; cases hstep
                | _ => cases hstep
            | var u =>
                cases eb with
                | const k =>
                    dsimp only at hstep
                    by_cases huv : (u == v) = true
                    · simp only [huv, ↓reduceIte, Option.some.injEq] at hstep
                      have hu : u = v := _root_.beq_iff_eq.mp huv
                      subst hu; subst hstep
                      have hm := mergeUpper_bounds hi? k (ρ'.iVal u) hhi
                      refine ⟨hlo, hm.1, fun _ => ?_⟩
                      simp only [satConstraint, IntCmp.eval, IntExpr.eval]; omega
                    · simp only [huv, Bool.false_eq_true, ↓reduceIte] at hstep; cases hstep
                | _ => cases hstep
            | _ => cases hstep
        | lt =>
            cases ea with
            | const k =>
                cases eb with
                | var u =>
                    dsimp only at hstep
                    by_cases huv : (u == v) = true
                    · simp only [huv, ↓reduceIte, Option.some.injEq] at hstep
                      have hu : u = v := _root_.beq_iff_eq.mp huv
                      subst hu; subst hstep
                      have hm := mergeLower_bounds lo? (k + 1) (ρ'.iVal u) hlo
                      refine ⟨hm.1, hhi, fun _ => ?_⟩
                      simp only [satConstraint, IntCmp.eval, IntExpr.eval]; omega
                    · simp only [huv, Bool.false_eq_true, ↓reduceIte] at hstep; cases hstep
                | _ => cases hstep
            | var u =>
                cases eb with
                | const k =>
                    dsimp only at hstep
                    by_cases huv : (u == v) = true
                    · simp only [huv, ↓reduceIte, Option.some.injEq] at hstep
                      have hu : u = v := _root_.beq_iff_eq.mp huv
                      subst hu; subst hstep
                      have hm := mergeUpper_bounds hi? (k - 1) (ρ'.iVal u) hhi
                      refine ⟨hlo, hm.1, fun _ => ?_⟩
                      simp only [satConstraint, IntCmp.eval, IntExpr.eval]; omega
                    · simp only [huv, Bool.false_eq_true, ↓reduceIte] at hstep; cases hstep
                | _ => cases hstep
            | _ => cases hstep
        | eq =>
            cases ea with
            | const k =>
                cases eb with
                | var u =>
                    dsimp only at hstep
                    by_cases huv : (u == v) = true
                    · simp only [huv, ↓reduceIte, Option.some.injEq] at hstep
                      have hu : u = v := _root_.beq_iff_eq.mp huv
                      subst hu; subst hstep
                      have hml := mergeLower_bounds lo? k (ρ'.iVal u) hlo
                      have hmu := mergeUpper_bounds hi? k (ρ'.iVal u) hhi
                      refine ⟨hml.1, hmu.1, fun _ => ?_⟩
                      simp only [satConstraint, IntCmp.eval, IntExpr.eval]; omega
                    · simp only [huv, Bool.false_eq_true, ↓reduceIte] at hstep; cases hstep
                | _ => cases hstep
            | var u =>
                cases eb with
                | const k =>
                    dsimp only at hstep
                    by_cases huv : (u == v) = true
                    · simp only [huv, ↓reduceIte, Option.some.injEq] at hstep
                      have hu : u = v := _root_.beq_iff_eq.mp huv
                      subst hu; subst hstep
                      have hml := mergeLower_bounds lo? k (ρ'.iVal u) hlo
                      have hmu := mergeUpper_bounds hi? k (ρ'.iVal u) hhi
                      refine ⟨hml.1, hmu.1, fun _ => ?_⟩
                      simp only [satConstraint, IntCmp.eval, IntExpr.eval]; omega
                    · simp only [huv, Bool.false_eq_true, ↓reduceIte] at hstep; cases hstep
                | _ => cases hstep
            | _ => cases hstep
        | ne => cases hstep

private theorem isSimpleBoundedIntVarAux_sound (v : VarId) :
    ∀ (cs : List Constraint) (b bEnd : Option Int × Option Int),
      isSimpleBoundedIntVarAux v cs b = some bEnd →
      ∀ (ρ' : Env),
        (∀ l, bEnd.1 = some l → l ≤ ρ'.iVal v) →
        (∀ u, bEnd.2 = some u → ρ'.iVal v ≤ u) →
        (∀ l, b.1 = some l → l ≤ ρ'.iVal v) ∧
        (∀ u, b.2 = some u → ρ'.iVal v ≤ u) ∧
        (∀ c ∈ cs, intRelMentionsSat ρ' v c)
  | [], b, bEnd, h, ρ', hlo, hhi => by
      simp only [isSimpleBoundedIntVarAux, Option.some.injEq] at h
      subst h
      exact ⟨hlo, hhi, fun _ hmem => by cases hmem⟩
  | c :: cs, b, bEnd, h, ρ', hlo, hhi => by
      simp only [isSimpleBoundedIntVarAux] at h
      cases hs : checkSimpleBoundStep v b c with
      | none => simp [hs] at h
      | some b' =>
          simp only [hs] at h
          have ih := isSimpleBoundedIntVarAux_sound v cs b' bEnd h ρ' hlo hhi
          have hst := checkSimpleBoundStep_sound v b b' c hs ρ' ih.1 ih.2.1
          refine ⟨hst.1, hst.2.1, fun c' hc' => ?_⟩
          simp only [List.mem_cons] at hc'
          cases hc' with
          | inl heq => subst heq; exact hst.2.2
          | inr hrest => exact ih.2.2 c' hrest

theorem isSimpleBoundedIntVar_intRel_sound (dCore : List Constraint) (v : VarId)
    (dB : Option Int × Option Int) (h : isSimpleBoundedIntVar dCore v = some dB)
    (ρ' : Env)
    (hlo : ∀ l, dB.1 = some l → l ≤ ρ'.iVal v)
    (hhi : ∀ u, dB.2 = some u → ρ'.iVal v ≤ u) :
    ∀ c ∈ dCore, intRelMentionsSat ρ' v c :=
  (isSimpleBoundedIntVarAux_sound v dCore (none, none) dB h ρ' hlo hhi).2.2

private theorem lookupDiffVarBounds_sound (ρ : Env) (edges : List DiffEdge) (v : VarId)
    (hes : ∀ e ∈ edges, diffEdgeHolds ρ e) :
    let (lo?, hi?) := lookupDiffVarBounds edges v
    (∀ l, lo? = some l → l ≤ ρ.iVal v) ∧ (∀ h, hi? = some h → ρ.iVal v ≤ h) := by
  unfold lookupDiffVarBounds
  by_cases hzv : v == zeroNode
  · simp only [hzv, ↓reduceIte]
    exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
  · simp only [hzv, Bool.false_eq_true, ↓reduceIte]
    suffices hgen : ∀ (es : List DiffEdge) (init : Option Int × Option Int),
        (∀ e ∈ es, diffEdgeHolds ρ e) →
        ((∀ l, init.1 = some l → l ≤ ρ.iVal v) ∧ (∀ h, init.2 = some h → ρ.iVal v ≤ h)) →
        let r := es.foldl (fun (lo?, hi?) (a, b, w) =>
          if a == zeroNode && b == v then (mergeLower lo? (some (-w)), hi?)
          else if a == v && b == zeroNode then (lo?, mergeUpper hi? (some w))
          else (lo?, hi?)) init
        (∀ l, r.1 = some l → l ≤ ρ.iVal v) ∧ (∀ h, r.2 = some h → ρ.iVal v ≤ h) by
      exact hgen edges (none, none) hes ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
    intro es
    induction es with
    | nil => intro init _ hinit; exact hinit
    | cons e rest ih =>
        rcases e with ⟨a, b, w⟩
        intro init hmem hinit
        simp only [List.foldl_cons]
        apply ih _ (fun e' he' => hmem e' (by simp [he']))
        have he := hmem (a, b, w) (by simp)
        by_cases h1 : (a == zeroNode && b == v) = true
        · simp only [h1, ↓reduceIte]
          simp only [Bool.and_eq_true, _root_.beq_iff_eq] at h1
          rcases h1 with ⟨rfl, rfl⟩
          simp only [diffEdgeHolds, evalDiffNode, beq_self_eq_true, hzv,
            Bool.false_eq_true, ↓reduceIte] at he
          refine ⟨fun l hl => ?_, hinit.2⟩
          cases hi1 : init.1 with
          | none =>
              rw [hi1] at hl; simp only [mergeLower, Option.some.injEq] at hl; omega
          | some x =>
              have hx := hinit.1 x hi1
              rw [hi1] at hl; simp only [mergeLower, Option.some.injEq] at hl; omega
        · simp only [h1, Bool.false_eq_true, ↓reduceIte]
          by_cases h2 : (a == v && b == zeroNode) = true
          · simp only [h2, ↓reduceIte]
            simp only [Bool.and_eq_true, _root_.beq_iff_eq] at h2
            rcases h2 with ⟨rfl, rfl⟩
            simp only [diffEdgeHolds, evalDiffNode, beq_self_eq_true, hzv,
              Bool.false_eq_true, ↓reduceIte] at he
            refine ⟨hinit.1, fun h hh => ?_⟩
            cases hi2 : init.2 with
            | none =>
                rw [hi2] at hh; simp only [mergeUpper, Option.some.injEq] at hh; omega
            | some x =>
                have hx := hinit.2 x hi2
                rw [hi2] at hh; simp only [mergeUpper, Option.some.injEq] at hh; omega
          · simp only [h2, Bool.false_eq_true, ↓reduceIte]
            exact hinit

/-- Check whether every integer in `[uLo?, uHi?]` lies within `[dLo?, dHi?]`. -/
def intBoundsContained (uB dB : Option Int × Option Int) : Bool :=
  let loOk := match dB.1 with
    | none => true
    | some dl => match uB.1 with | some ul => decide (dl ≤ ul) | none => false
  let hiOk := match dB.2 with
    | none => true
    | some dh => match uB.2 with | some uh => decide (uh ≤ dh) | none => false
  loOk && hiOk

private theorem intBoundsContained_sound (uB dB : Option Int × Option Int) (x : Int)
    (hc : intBoundsContained uB dB = true)
    (hulo : ∀ l, uB.1 = some l → l ≤ x)
    (huhi : ∀ u, uB.2 = some u → x ≤ u) :
    (∀ l, dB.1 = some l → l ≤ x) ∧ (∀ u, dB.2 = some u → x ≤ u) := by
  unfold intBoundsContained at hc
  simp only [Bool.and_eq_true] at hc
  rcases hc with ⟨hlo, hhi⟩
  constructor
  · intro l hl
    rw [hl] at hlo
    cases hu : uB.1 with
    | none => simp [hu] at hlo
    | some ul =>
        simp only [hu, decide_eq_true_eq] at hlo
        have := hulo ul hu; omega
  · intro u hu'
    rw [hu'] at hhi
    cases hu : uB.2 with
    | none => simp [hu] at hhi
    | some uh =>
        simp only [hu, decide_eq_true_eq] at hhi
        have := huhi uh hu; omega

private def tcCtorKey : TermConstraint → Option (DialectName × CtorName)
  | .base d n => some (d, n)
  | .param d n _ => some (d, n)
  | .eqConst (.ctor d n _) => some (d, n)
  | _ => none

private def proposeIntWitnessesTerms : List Term → List TermConstraint → List (VarId × IntExpr)
  | [], [] => []
  | .atom (.int k) :: ts, .intVal (.var vd) :: ps =>
      (vd, .const k) :: proposeIntWitnessesTerms ts ps
  | .ctor d₁ n₁ args₁ :: ts, .param d₂ n₂ ps₂ :: ps =>
      (if d₁ == d₂ && n₁ == n₂ then proposeIntWitnessesTerms args₁ ps₂ else []) ++
        proposeIntWitnessesTerms ts ps
  | .list es :: ts, .listOf _ (some (.var vd)) :: ps =>
      (vd, .const (Int.ofNat es.length)) :: proposeIntWitnessesTerms ts ps
  | _ :: ts, _ :: ps => proposeIntWitnessesTerms ts ps
  | _, _ => []
termination_by ts ps => sizeOf ts + sizeOf ps

mutual
/-- Heuristically propose candidate `(dIntVar, uIntExpr)` witnesses by structural alignment. -/
private def proposeIntWitnesses : TermConstraint → TermConstraint → List (VarId × IntExpr)
  | .intVal eu, .intVal (.var vd) => if eu == .var vd then [] else [(vd, eu)]
  | .eqConst (.atom (.int k)), .intVal (.var vd) => [(vd, .const k)]
  | .eqConst (.ctor d₁ n₁ args₁), .param d₂ n₂ ps₂ =>
      if d₁ == d₂ && n₁ == n₂ then proposeIntWitnessesTerms args₁ ps₂ else []
  | .listOf e₁ (some eu), .listOf e₂ (some (.var vd)) =>
      (if eu == .var vd then [] else [(vd, eu)]) ++ proposeIntWitnesses e₁ e₂
  | .listOf e₁ _, .listOf e₂ _ => proposeIntWitnesses e₁ e₂
  | .param d₁ n₁ ps₁, .param d₂ n₂ ps₂ =>
      if d₁ == d₂ && n₁ == n₂ then proposeIntWitnessesList ps₁ ps₂ else []
  -- Try positional witnesses first. A Cartesian product can bind a shared
  -- variable to the first conjunct of only one constructor alternative.
  | .allOf cs₁, .allOf cs₂ =>
      proposeIntWitnessesList cs₁ cs₂ ++ proposeIntWitnessesAllLeft cs₁ (.allOf cs₂)
  | .allOf cs₁, sup => proposeIntWitnessesAllLeft cs₁ sup
  | sub, .allOf cs₂ => proposeIntWitnessesAllRight sub cs₂
  | .anyOf cs₁, .anyOf cs₂ => proposeIntWitnessesAny cs₁ cs₂
  | sub, .anyOf cs₂ =>
      match tcCtorKey sub with
      | some k => proposeIntWitnessesFindCtor sub k cs₂
      | none => []
  | _, _ => []
termination_by c₁ c₂ => sizeOf c₁ + sizeOf c₂

private def proposeIntWitnessesList : List TermConstraint → List TermConstraint → List (VarId × IntExpr)
  | [], [] => []
  | a :: as, b :: bs => proposeIntWitnesses a b ++ proposeIntWitnessesList as bs
  | _, _ => []
termination_by as bs => sizeOf as + sizeOf bs

private def proposeIntWitnessesAllLeft : List TermConstraint → TermConstraint → List (VarId × IntExpr)
  | [], _ => []
  | c :: cs, sup => proposeIntWitnesses c sup ++ proposeIntWitnessesAllLeft cs sup
termination_by cs sup => sizeOf cs + sizeOf sup

private def proposeIntWitnessesAllRight (sub : TermConstraint) : List TermConstraint → List (VarId × IntExpr)
  | [] => []
  | c :: cs => proposeIntWitnesses sub c ++ proposeIntWitnessesAllRight sub cs
termination_by cs => sizeOf sub + sizeOf cs

private def proposeIntWitnessesFindCtor (c₁ : TermConstraint) (k : DialectName × CtorName) :
    List TermConstraint → List (VarId × IntExpr)
  | [] => []
  | c₂ :: rest =>
      if tcCtorKey c₂ == some k then proposeIntWitnesses c₁ c₂
      else proposeIntWitnessesFindCtor c₁ k rest
termination_by cs₂ => sizeOf c₁ + sizeOf cs₂

private def proposeIntWitnessesAny : List TermConstraint → List TermConstraint → List (VarId × IntExpr)
  | [], _ => []
  | c₁ :: rest, cs₂ =>
      let here := match tcCtorKey c₁ with
        | some k => proposeIntWitnessesFindCtor c₁ k cs₂
        | none => []
      here ++ proposeIntWitnessesAny rest cs₂
termination_by cs₁ cs₂ => sizeOf cs₁ + sizeOf cs₂
end

private def WitnessValid (uEdges : List DiffEdge) (dCore : List Constraint) :
    List (VarId × IntExpr) → Prop
  | [] => True
  | (vd, eu) :: rest =>
      WitnessValid uEdges dCore rest ∧
      (∀ kv ∈ rest, kv.1 ≠ vd) ∧
      (∀ kv ∈ rest, ∀ w ∈ eu.vars, kv.1 ≠ w) ∧
      ∃ dB uB,
        isSimpleBoundedIntVar dCore vd = some dB ∧
        intBoundsContained uB dB = true ∧
        ((∃ k, eu = .const k ∧ uB = (some k, some k)) ∨
         (∃ vu, eu = .var vu ∧ vu ≠ zeroNode ∧ uB = lookupDiffVarBounds uEdges vu))

private def addCertifiedWitness (uEdges : List DiffEdge) (dCore : List Constraint)
    (acc : List (VarId × IntExpr)) (cand : VarId × IntExpr) : List (VarId × IntExpr) :=
  let (vd, eu) := cand
  if vd == zeroNode || acc.any (fun kv => kv.1 == vd) || acc.any (fun kv => eu.vars.contains kv.1) then
    acc
  else
    match isSimpleBoundedIntVar dCore vd with
    | none => acc
    | some dB =>
        match eu with
        | .const k =>
            if intBoundsContained (some k, some k) dB then (vd, .const k) :: acc else acc
        | .var vu =>
            if vu != zeroNode && intBoundsContained (lookupDiffVarBounds uEdges vu) dB then
              (vd, .var vu) :: acc
            else acc
        | _ => acc

private theorem addCertifiedWitness_valid (uEdges : List DiffEdge) (dCore : List Constraint)
    (acc : List (VarId × IntExpr)) (cand : VarId × IntExpr)
    (hacc : WitnessValid uEdges dCore acc) :
    WitnessValid uEdges dCore (addCertifiedWitness uEdges dCore acc cand) := by
  rcases cand with ⟨vd, eu⟩
  unfold addCertifiedWitness
  by_cases hskip : (vd == zeroNode || acc.any (fun kv => kv.1 == vd) ||
      acc.any (fun kv => eu.vars.contains kv.1)) = true
  · simp only [hskip, ↓reduceIte]; exact hacc
  · simp only [hskip, Bool.false_eq_true, ↓reduceIte]
    simp only [Bool.or_eq_true, not_or] at hskip
    have hnoDup : ∀ kv ∈ acc, kv.1 ≠ vd := by
      intro kv hkv heq
      apply hskip.1.2
      rw [List.any_eq_true]
      exact ⟨kv, hkv, _root_.beq_iff_eq.mpr heq⟩
    have hdisj : ∀ kv ∈ acc, ∀ w ∈ eu.vars, kv.1 ≠ w := by
      intro kv hkv w hw heq
      apply hskip.2
      rw [List.any_eq_true]
      exact ⟨kv, hkv, List.contains_iff_mem.mpr (heq ▸ hw)⟩
    cases hdb : isSimpleBoundedIntVar dCore vd with
    | none => exact hacc
    | some dB =>
        cases eu with
        | const k =>
            dsimp only
            split
            · rename_i hcont
              exact ⟨hacc, hnoDup, hdisj, dB, (some k, some k), hdb, hcont, Or.inl ⟨k, rfl, rfl⟩⟩
            · exact hacc
        | var vu =>
            dsimp only
            split
            · rename_i hok
              simp only [Bool.and_eq_true, bne_iff_ne] at hok
              exact ⟨hacc, hnoDup, hdisj, dB, lookupDiffVarBounds uEdges vu, hdb, hok.2,
                Or.inr ⟨vu, rfl, hok.1, rfl⟩⟩
            · exact hacc
        | add _ _ | sub _ _ | mul _ _ | floorDiv _ _ | ceilDiv _ _ | mod _ _ =>
            exact hacc

/-- Filter proposed witness bindings so EVERY entry is certified sound against
    `uCore` difference-logic bounds and `dCore` simple constant bounds, with no cycles. -/
def buildCertifiedIntWitness (uCore dCore : List Constraint) (uDom dDom : TermConstraint) :
    List (VarId × IntExpr) :=
  let uEdges := closeDiffEdges (extractDiffEdges uCore)
  let raw := proposeIntWitnesses uDom dDom
  raw.foldl (addCertifiedWitness uEdges dCore) []

private theorem foldCertifiedWitnesses_valid (uCore dCore : List Constraint)
    (candidates : List (VarId × IntExpr)) :
    WitnessValid (closeDiffEdges (extractDiffEdges uCore)) dCore
      (candidates.foldl (addCertifiedWitness (closeDiffEdges (extractDiffEdges uCore)) dCore) []) := by
  suffices h : ∀ (raw acc : List (VarId × IntExpr)),
      WitnessValid (closeDiffEdges (extractDiffEdges uCore)) dCore acc →
      WitnessValid (closeDiffEdges (extractDiffEdges uCore)) dCore
        (raw.foldl (addCertifiedWitness (closeDiffEdges (extractDiffEdges uCore)) dCore) acc) by
    exact h candidates [] trivial
  intro raw
  induction raw with
  | nil => intro acc hacc; exact hacc
  | cons cand rest ih =>
      intro acc hacc
      simp only [List.foldl_cons]
      exact ih _ (addCertifiedWitness_valid _ _ acc cand hacc)

private theorem applyIntWitnessEnv_iVal_not_mem (ρ : Env) (w : VarId) :
    ∀ σ, (∀ kv ∈ σ, kv.1 ≠ w) → (applyIntWitnessEnv ρ σ).iVal w = ρ.iVal w
  | [], _ => rfl
  | (v, e) :: rest, hne => by
      have hv : v ≠ w := hne (v, e) (by simp)
      have hrest : ∀ kv ∈ rest, kv.1 ≠ w := fun kv hkv => hne kv (by simp [hkv])
      have hbeq : (w == v) = false := Bool.eq_false_iff.mpr (fun h => hv (_root_.beq_iff_eq.mp h).symm)
      simp only [applyIntWitnessEnv, Env.setI, hbeq]
      exact applyIntWitnessEnv_iVal_not_mem ρ w rest hrest

private theorem witnessValid_bounds_sound (uEdges : List DiffEdge) (dCore : List Constraint)
    (ρ : Env) (hes : ∀ e ∈ uEdges, diffEdgeHolds ρ e) :
    ∀ (σ : List (VarId × IntExpr)), WitnessValid uEdges dCore σ →
      ∀ v ∈ σ.map Prod.fst,
        ∃ dB, isSimpleBoundedIntVar dCore v = some dB ∧
          (∀ l, dB.1 = some l → l ≤ (applyIntWitnessEnv ρ σ).iVal v) ∧
          (∀ u, dB.2 = some u → (applyIntWitnessEnv ρ σ).iVal v ≤ u)
  | [], _, _, hmem => by cases hmem
  | (vd, eu) :: rest, hval, v, hmem => by
      rcases hval with ⟨hrestVal, hnoDup, hdisj, dB, uB, hdb, hcont, hu⟩
      simp only [List.map_cons, List.mem_cons] at hmem
      cases hmem with
      | inl hveq =>
          subst hveq
          refine ⟨dB, hdb, ?_⟩
          simp only [applyIntWitnessEnv, Env.setI, beq_self_eq_true, ↓reduceIte]
          rcases hu with ⟨k, rfl, rfl⟩ | ⟨vu, rfl, _, rfl⟩
          · simp only [IntExpr.eval]
            exact intBoundsContained_sound (some k, some k) dB k hcont
              (fun l hl => by cases hl; omega) (fun u hu' => by cases hu'; omega)
          · have hvuNot : ∀ kv ∈ rest, kv.1 ≠ vu := fun kv hkv => hdisj kv hkv vu (by simp [IntExpr.vars])
            have heval : (IntExpr.var vu).eval (applyIntWitnessEnv ρ rest).iVal = ρ.iVal vu := by
              simp only [IntExpr.eval]
              exact applyIntWitnessEnv_iVal_not_mem ρ vu rest hvuNot
            rw [heval]
            have hlb := lookupDiffVarBounds_sound ρ uEdges vu hes
            exact intBoundsContained_sound (lookupDiffVarBounds uEdges vu) dB (ρ.iVal vu) hcont
              hlb.1 hlb.2
      | inr hvRest =>
          obtain ⟨dBv, hdbv, hlo, hhi⟩ := witnessValid_bounds_sound uEdges dCore ρ hes rest hrestVal v hvRest
          have hne : v ≠ vd := by
            rw [List.mem_map] at hvRest
            obtain ⟨kv, hkv, rfl⟩ := hvRest
            exact hnoDup kv hkv
          have hbeq : (v == vd) = false := Bool.eq_false_iff.mpr (fun h => hne (_root_.beq_iff_eq.mp h))
          refine ⟨dBv, hdbv, ?_, ?_⟩
          · intro l hl
            simp only [applyIntWitnessEnv, Env.setI, hbeq]
            exact hlo l hl
          · intro u hu'
            simp only [applyIntWitnessEnv, Env.setI, hbeq]
            exact hhi u hu'

/-- Compute a certified existential `IntVar` witness substitution `σ` proving `uDom ⊆ dDom`. -/
def portDomainWitness (uCore dCore : List Constraint) (uDom dDom : TermConstraint) :
    Option (List (VarId × IntExpr)) :=
  if termCSubsumes uDom dDom then some []
  else
    let σ := buildCertifiedIntWitness uCore dCore uDom dDom
    if termCSubsumes uDom (substIMapTermC σ dDom) then some σ else none

/-- Certified port-domain refinement: checks syntactic `termCSubsumes` first, then
    existential `IntVar` witness subsumption (`substIMapTermC σ dDom`) so alpha-renamed
    internal ODS bitwidth/rank variables and concrete refinements pass soundly! -/
def portDomainRefines (uCore dCore : List Constraint) (uDom dDom : TermConstraint) : Bool :=
  (portDomainWitness uCore dCore uDom dDom).isSome

/-- **Soundness of Certified Existential `IntVar` Witness Subsumption**:
    Whenever `portDomainWitness uCore dCore uDom dDom = some σ`, for EVERY model `ρ`
    of `uCore` and term `t` satisfying `uDom`, there exists a witness environment `ρ'`
    agreeing with `ρ` on ALL `tVal` and `rVal` such that:
    1. `satTermC ρ' t dDom`, AND
    2. EVERY `intRel` bound constraint in `dCore` mentioning ANY substituted witness
       variable `vd ∈ σ.map Prod.fst` is satisfied by `ρ'`! -/
theorem portDomainRefines_sound (uCore dCore : List Constraint) (uDom dDom : TermConstraint)
    (σ : List (VarId × IntExpr))
    (hw : portDomainWitness uCore dCore uDom dDom = some σ)
    (ρ : Env) (huCore : satCore ρ uCore) (t : Term) (ht : satTermC ρ t uDom) :
    ∃ ρ', ρ'.tVal = ρ.tVal ∧ ρ'.rVal = ρ.rVal ∧ satTermC ρ' t dDom ∧
      ∀ vd ∈ σ.map Prod.fst, ∀ c ∈ dCore, intRelMentionsSat ρ' vd c := by
  unfold portDomainWitness at hw
  split at hw
  · rename_i hsub
    cases hw
    exact ⟨ρ, rfl, rfl, termCSubsumes_sound ρ t uDom dDom hsub ht, fun _ hmem => by cases hmem⟩
  · dsimp only at hw
    split at hw
    · rename_i hsub
      cases hw
      let σ₀ := buildCertifiedIntWitness uCore dCore uDom dDom
      have hsatSub : satTermC ρ t (substIMapTermC σ₀ dDom) :=
        termCSubsumes_sound ρ t uDom (substIMapTermC σ₀ dDom) hsub ht
      have hes : ∀ e ∈ closeDiffEdges (extractDiffEdges uCore), diffEdgeHolds ρ e :=
        closeDiffEdges_sound ρ _ (extractDiffEdges_sound ρ uCore huCore)
      have hval := foldCertifiedWitnesses_valid uCore dCore (proposeIntWitnesses uDom dDom)
      refine ⟨applyIntWitnessEnv ρ σ₀, applyIntWitnessEnv_tVal ρ σ₀, applyIntWitnessEnv_rVal ρ σ₀,
        (satTermC_substIMapTermC ρ t σ₀ dDom).mp hsatSub, ?_⟩
      intro vd hvd
      obtain ⟨dB, hdb, hlo, hhi⟩ := witnessValid_bounds_sound _ dCore ρ hes σ₀ hval vd hvd
      exact isSimpleBoundedIntVar_intRel_sound dCore vd dB hdb (applyIntWitnessEnv ρ σ₀) hlo hhi
    · cases hw

-- ============================================================================
-- 1c. Certified Existential `TermVar` Renaming (`substTMapTermC`)
-- ============================================================================
-- Enables alpha-equivalent refinement across distinct internal `TermVar` binders
-- (e.g., `n1.i1shp:pred_1` from `arith.cmpi` at node 1 refining `n0.i1shp:pred_1`
--  at node 0) using a single functional substitution `σT` across ALL ports so
-- cross-port shape/element coupling is strictly preserved!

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
  | .param d n ps => .param d n (substTMapTermCList σT ps)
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
def applyTermWitnessEnv (ρ : Env) (σT : List (VarId × VarId)) : Env :=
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
  | .param d n ps, t => by
      cases t with
      | ctor d' n' ts =>
          simp only [substTMapTermC, satTermC]
          exact and_congr_right fun _ => and_congr_right fun _ =>
            satTermCParams_substTMapTermC ρ σT ps ts
      | atom _ | list _ | dict _ | affine _ | intSet _ =>
          simp [substTMapTermC, satTermC]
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
  | .compatShp u w => u == v || w == v
  | .rangeAt _ _ u => u == v
  | .dimSum u _ _ => u == v
  | _ => false

/-- True iff `v` is a purely internal existential binder (not an external port variable
    and not constrained at top level in `dCore`). -/
def isInternalExistentialTermVar (dCore : List Constraint) (extVars : List VarId) (v : VarId) : Bool :=
  !extVars.contains v && !dCore.any (constraintUsesTopTermVar v)

mutual
private def proposeTermVarWitnesses : TermConstraint → TermConstraint → List (VarId × VarId)
  | .var vu c₁, .var vd c₂ =>
      (if vu == vd then [] else [(vd, vu)]) ++ proposeTermVarWitnesses c₁ c₂
  | .param d₁ n₁ ps₁, .param d₂ n₂ ps₂ =>
      if d₁ == d₂ && n₁ == n₂ then proposeTermVarWitnessesList ps₁ ps₂ else []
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

private def proposeTermVarWitnessesFindCtor (c₁ : TermConstraint) (k : DialectName × CtorName) :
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
  | termSat _ _ | termEq _ _ | compatShp _ _ | rangeSat _ _ | rangeEq _ _ | rangeAt _ _ _ | rangeLenEq _ _ | dimSum _ _ _ =>
      exact h1

/-- Integer witnesses, like term binders, must be chosen once across all ports.
    In particular, a shared width cannot be instantiated independently at two slots. -/
private def portIntProposals (pairs : List (TermConstraint × TermConstraint)) :=
  pairs.flatMap fun (u, d) => if termCSubsumes u d then [] else proposeIntWitnesses u d

private def jointIntWitness (uCore dCore : List Constraint)
    (pairs : List (TermConstraint × TermConstraint)) : List (VarId × IntExpr) :=
  (portIntProposals pairs).foldl (addCertifiedWitness (closeDiffEdges (extractDiffEdges uCore)) dCore) []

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
    have hes := closeDiffEdges_sound ρ _ (extractDiffEdges_sound ρ uCore hu)
    have hval : WitnessValid (closeDiffEdges (extractDiffEdges uCore)) dCore σI :=
      foldCertifiedWitnesses_valid _ _ _
    obtain ⟨b, hb, hlo, hhi⟩ := witnessValid_bounds_sound _ dCore ρ hes σI hval v hv
    have h := isSimpleBoundedIntVar_intRel_sound dCore v b hb ρI hlo hhi c hc
    cases c <;> exact h

-- ============================================================================
-- 2. Sound Cross-Port Equality Closure & 6-Family Schema Refinement (`checkSchemaRefinement`)
-- ============================================================================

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

def EffectMech.partition (e : EffectMech) := e.elements.map ElementBindings.partition
def EffectMech.elementAliases (e : EffectMech) := (e.elements.map (·.aliasing)).getD []
def EffectMech.elementForwarding (e : EffectMech) := (e.elements.map (·.forwarding)).getD []

/-- Keep the slot fallback. Where the caller knows positions, compare them at
    the same partition. A slot-only caller covers projected pairs. The empty
    relation needs no partition evidence. -/
def aliasesWithin (actual claimed : EffectMech) : Bool :=
  actual.aliasing.all claimed.aliasing.contains &&
    ((actual.partition == claimed.partition && actual.elementAliases.all claimed.elementAliases.contains) ||
     (claimed.partition == none && actual.elementAliases.all fun a =>
       claimed.aliasing.contains (a.project (actual.partition.getD ([], [])))) ||
     (actual.aliasing.isEmpty && actual.elementAliases.isEmpty))

/-- Exact bindings must survive at their promised group lengths. -/
def preservesForwarding (actual claimed : EffectMech) : Bool :=
  claimed.forwarding.all actual.forwarding.contains && claimed.elementForwarding.all fun a =>
    actual.partition == claimed.partition && actual.elementForwarding.contains a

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
  /-- Structural and mechanism checks, excluding the formula obligations. -/
  structureRefines : Bool
  /-- A concrete SSA redirect may check escape in the actual host. -/
  structureExceptAliases : Bool
  constraintVerdict : Verdict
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

/-- Three-valued judgment of a `Formula` at `(𝒪, ρ)`:
    - `.accept` iff `satCore ρ Φ.core ∧ evalOpaques 𝒪 ρ Φ.opaques = some true`;
    - `.reject` iff `¬ satCore ρ Φ.core ∨ evalOpaques 𝒪 ρ Φ.opaques = some false`;
    - `.unknown` iff `satCore ρ Φ.core ∧ evalOpaques 𝒪 ρ Φ.opaques = none`. -/
noncomputable def Formula.verdict (𝒪 : ExtOracle) (ρ : Env) (Φ : Formula) : Verdict :=
  letI := Classical.propDecidable (satCore ρ Φ.core)
  if satCore ρ Φ.core then
    Verdict.ofOptionBool (evalOpaques 𝒪 ρ Φ.opaques)
  else
    .reject

theorem Formula.verdict_accept_iff (𝒪 : ExtOracle) (ρ : Env) (Φ : Formula) :
    Φ.verdict 𝒪 ρ = .accept ↔ Φ.Accepts 𝒪 ρ := by
  unfold Formula.verdict Formula.Accepts
  by_cases hc : satCore ρ Φ.core
  · simp only [hc, ↓reduceIte, true_and]
    cases h : evalOpaques 𝒪 ρ Φ.opaques with
    | none => simp [Verdict.ofOptionBool]
    | some b => cases b <;> simp [Verdict.ofOptionBool]
  · simp [hc]

theorem Formula.verdict_reject_iff (𝒪 : ExtOracle) (ρ : Env) (Φ : Formula) :
    Φ.verdict 𝒪 ρ = .reject ↔ Φ.Rejects 𝒪 ρ := by
  unfold Formula.verdict Formula.Rejects
  by_cases hc : satCore ρ Φ.core
  · simp only [hc, ↓reduceIte, not_true_eq_false, false_or]
    cases h : evalOpaques 𝒪 ρ Φ.opaques with
    | none => simp [Verdict.ofOptionBool]
    | some b => cases b <;> simp [Verdict.ofOptionBool]
  · simp [hc]

theorem Formula.verdict_append (𝒪 : ExtOracle) (ρ : Env) (f₁ f₂ : Formula) :
    (f₁.append f₂).verdict 𝒪 ρ = Verdict.and (f₁.verdict 𝒪 ρ) (f₂.verdict 𝒪 ρ) := by
  cases h : (f₁.append f₂).verdict 𝒪 ρ with
  | accept =>
      have ha := (Formula.verdict_accept_iff 𝒪 ρ (f₁.append f₂)).mp h
      rw [Formula.append_accepts_iff] at ha
      rw [(Formula.verdict_accept_iff 𝒪 ρ f₁).mpr ha.1,
          (Formula.verdict_accept_iff 𝒪 ρ f₂).mpr ha.2]
      rfl
  | reject =>
      have hr := (Formula.verdict_reject_iff 𝒪 ρ (f₁.append f₂)).mp h
      rw [Formula.append_rejects_iff] at hr
      symm
      rw [Verdict.and_reject_iff, Formula.verdict_reject_iff, Formula.verdict_reject_iff]
      exact hr
  | unknown =>
      have hna : ¬ (f₁.append f₂).Accepts 𝒪 ρ := by
        intro ha; have := (Formula.verdict_accept_iff 𝒪 ρ _).mpr ha; rw [h] at this; cases this
      have hnr : ¬ (f₁.append f₂).Rejects 𝒪 ρ := by
        intro hr; have := (Formula.verdict_reject_iff 𝒪 ρ _).mpr hr; rw [h] at this; cases this
      rw [Formula.append_accepts_iff] at hna
      rw [Formula.append_rejects_iff] at hnr
      cases h1 : f₁.verdict 𝒪 ρ <;> cases h2 : f₂.verdict 𝒪 ρ
      · exact False.elim (hna ⟨(Formula.verdict_accept_iff _ _ _).mp h1,
                               (Formula.verdict_accept_iff _ _ _).mp h2⟩)
      · exact False.elim (hnr (Or.inr ((Formula.verdict_reject_iff _ _ _).mp h2)))
      · rfl
      · exact False.elim (hnr (Or.inl ((Formula.verdict_reject_iff _ _ _).mp h1)))
      · exact False.elim (hnr (Or.inl ((Formula.verdict_reject_iff _ _ _).mp h1)))
      · exact False.elim (hnr (Or.inl ((Formula.verdict_reject_iff _ _ _).mp h1)))
      · rfl
      · exact False.elim (hnr (Or.inr ((Formula.verdict_reject_iff _ _ _).mp h2)))
      · rfl

/-- Exact two-sided three-valued formula refinement over all oracles and environments:
    `Refines3` holds pointwise on `(𝒪, ρ)` whenever `fR`'s core implies `fL`'s core AND
    every opaque predicate of `fL` is already enforced by `fR`. -/
theorem Formula.refines3_of_core_and_opaques (fL fR : Formula)
    (hcore : ∀ ρ, satCore ρ fR.core → satCore ρ fL.core)
    (hopq  : ∀ o ∈ fL.opaques, o ∈ fR.opaques) :
    Verdict.Refines3 (fun p : ExtOracle × Env => fL.verdict p.1 p.2)
                     (fun p : ExtOracle × Env => fR.verdict p.1 p.2) := by
  have heval_true : ∀ (𝒪 : ExtOracle) (ρ : Env) (ls rs : List OpaquePred),
      (∀ o ∈ ls, o ∈ rs) → evalOpaques 𝒪 ρ rs = some true → evalOpaques 𝒪 ρ ls = some true := by
    intro 𝒪 ρ ls rs hsub hrt
    have hmem_true : ∀ o ∈ rs, o.eval 𝒪 ρ = some true := by
      clear hsub ls
      induction rs with
      | nil => intro _ h; cases h
      | cons x xs ih =>
          intro o ho
          simp only [evalOpaques] at hrt
          cases hx : x.eval 𝒪 ρ with
          | none =>
              cases hxs : evalOpaques 𝒪 ρ xs with
              | none => simp [hx, hxs] at hrt
              | some b => cases b <;> simp [hx, hxs] at hrt
          | some b =>
              cases b with
              | false => simp [hx] at hrt
              | true =>
                  simp only [hx] at hrt
                  rcases List.mem_cons.mp ho with rfl | hmem
                  · exact hx
                  · exact ih hrt o hmem
    induction ls with
    | nil => rfl
    | cons x xs ih =>
        have hx := hmem_true x (hsub x (by simp))
        simp [evalOpaques, hx, ih (fun o ho => hsub o (by simp [ho]))]
  have heval_false : ∀ (𝒪 : ExtOracle) (ρ : Env) (ls rs : List OpaquePred),
      (∀ o ∈ ls, o ∈ rs) → evalOpaques 𝒪 ρ ls = some false → evalOpaques 𝒪 ρ rs = some false := by
    intro 𝒪 ρ ls rs hsub hlf
    have hex_false : ∃ o ∈ ls, o.eval 𝒪 ρ = some false := by
      clear hsub rs
      induction ls with
      | nil => simp [evalOpaques] at hlf
      | cons x xs ih =>
          simp only [evalOpaques] at hlf
          cases hx : x.eval 𝒪 ρ with
          | none =>
              cases hxs : evalOpaques 𝒪 ρ xs with
              | none => simp [hx, hxs] at hlf
              | some b =>
                  cases b with
                  | true => simp [hx, hxs] at hlf
                  | false =>
                      obtain ⟨o, ho, hof⟩ := ih hxs
                      exact ⟨o, by simp [ho], hof⟩
          | some b =>
              cases b with
              | false => exact ⟨x, by simp, hx⟩
              | true =>
                  simp only [hx] at hlf
                  obtain ⟨o, ho, hof⟩ := ih hlf
                  exact ⟨o, by simp [ho], hof⟩
    obtain ⟨o, ho, hof⟩ := hex_false
    have hor : o ∈ rs := hsub o ho
    clear hsub ls hlf ho
    induction rs with
    | nil => cases hor
    | cons x xs ih =>
        rcases List.mem_cons.mp hor with rfl | htl
        · simp [evalOpaques, hof]
        · have hxs := ih htl
          simp only [evalOpaques]
          cases hx : x.eval 𝒪 ρ with
          | none => simp [hxs]
          | some b => cases b <;> simp [hxs]
  constructor
  · rintro ⟨𝒪, ρ⟩ hacc
    rw [Formula.verdict_accept_iff] at hacc ⊢
    exact ⟨hcore ρ hacc.1, heval_true 𝒪 ρ fL.opaques fR.opaques hopq hacc.2⟩
  · rintro ⟨𝒪, ρ⟩ hrej
    rw [Formula.verdict_reject_iff] at hrej ⊢
    rcases hrej with hnc | hof
    · exact Or.inl (fun hcr => hnc (hcore ρ hcr))
    · exact Or.inr (heval_false 𝒪 ρ fL.opaques fR.opaques hopq hof)

namespace BoundaryContract

/-- A contradiction after adjoining the complement certifies the original
    integer relation. The same difference closure handles transitive bounds. -/
private def complement (a b : IntExpr) : IntCmp → Constraint
  | .eq => .intRel .ne a b
  | .ne => .intRel .eq a b
  | .le => .intRel .lt b a
  | .lt => .intRel .le b a

private def forcesInt (core : List Constraint) (cmp : IntCmp) (a b : IntExpr) : Bool :=
  let cs := complement a b cmp :: core
  checkCoreContradiction cs (closeDiffEdges (extractDiffEdges cs))

private theorem forcesInt_sound (core : List Constraint) (ρ : Env) (hs : satCore ρ core)
    (cmp : IntCmp) (a b : IntExpr) (h : forcesInt core cmp a b) :
    satConstraint ρ (.intRel cmp a b) := by
  apply Classical.byContradiction
  intro hn
  have hc : satConstraint ρ (complement a b cmp) := by
    cases cmp <;> simp [satConstraint, IntCmp.eval, complement] at hn ⊢ <;> omega
  have hall : satCore ρ (complement a b cmp :: core) := by
    intro c hmem
    rcases List.mem_cons.mp hmem with rfl | hp
    · exact hc
    · exact hs c hp
  unfold forcesInt at h
  rw [checkCoreContradiction_sound _ _ hall] at h
  contradiction

/-- An obligation is covered by membership, by domain containment at the
    same binding, or by a proved equality in the source. No residual is skipped. -/
private def covered (core : List Constraint) (c : Constraint) : Bool :=
  core.contains c || match c with
    | .termSat v d => termCSubsumes (lookupPortDomain core v) d
    | .termEq v w => coreForcesEq core v w
    | .rangeAt r i v => core.any fun c => match c with
      | .rangeAt s j w => r == s && i == j && coreForcesEq core v w
      | _ => false
    | .intRel cmp a b => forcesInt core cmp a b
    | _ => false

private theorem covered_sound (core : List Constraint) (ρ : Env) (h : satCore ρ core)
    (c : Constraint) (hc : covered core c) : satConstraint ρ c := by
  simp only [covered, Bool.or_eq_true, List.contains_iff_mem] at hc
  rcases hc with hc | hc
  · exact h c hc
  cases c with
  | termSat v d => exact termCSubsumes_sound ρ _ _ _ hc (lookupPortDomain_sound _ _ _ h)
  | termEq v w => exact coreForcesEq_sound ρ core v w hc h
  | rangeAt r i v =>
    obtain ⟨c, hc, h⟩ := List.any_eq_true.mp hc
    cases c <;> try contradiction
    rename_i s j w
    simp only [Bool.and_eq_true, _root_.beq_iff_eq] at h
    obtain ⟨⟨rfl, rfl⟩, he⟩ := h
    simp only [satConstraint, coreForcesEq_sound ρ core v w he ‹satCore ρ core›]
    exact ‹satCore ρ core› _ hc
  | intRel cmp a b => exact forcesInt_sound core ρ h cmp a b hc
  | _ => contradiction

/-- Try the existing joint port witnesses only after aligning the scopes. -/
private def alignedTarget (a b : BoundaryContract) : BoundaryContract :=
  let t := a.align b
  let ps := (a.terms.zip t.terms).map fun (v,w) =>
    (lookupPortDomain a.formula.core v, lookupPortDomain t.formula.core w)
  if ps.all (fun (u,d) => termCSubsumes u d) then t
  else t.specialize (buildCertifiedTermWitness t.formula.core t.terms ps)
    -- Coupled integers can be proposed here because the resulting full
    -- formula, including the coupled relations, is checked again.
    ((portIntProposals ps).foldl (fun acc p =>
      if acc.any (fun q => q.1 == p.1) then acc else p :: acc) [])

private theorem alignedTarget_entails (a b : BoundaryContract) : (alignedTarget a b).Entails b := by
  unfold alignedTarget
  dsimp only
  split
  · exact align_entails a b
  · exact (specialize_entails _ _ _).trans (align_entails a b)

/-- Keep successful witnesses. A new private group need not already exist in the source. -/
def targetFor (a b : BoundaryContract) : BoundaryContract :=
  let t := a.alignedTarget b
  if t.formula.core.all (covered a.formula.core) then t else t.fillGroups

theorem targetFor_entails (a b : BoundaryContract) : (targetFor a b).Entails b := by
  unfold targetFor
  dsimp only
  split
  · exact alignedTarget_entails a b
  · exact (fillGroups_entails _).trans (alignedTarget_entails a b)

private def coreOnly (b : BoundaryContract) : BoundaryContract :=
  { b with formula := ⟨b.formula.core, []⟩ }

private def checkedCore (a t : BoundaryContract) : Bool :=
  let known := covered a.formula.core
  let coupled := t.coupled known
  a.terms == t.terms && a.ranges == t.ranges && t.localWitness (fun c => known c && !coupled c)

/-- Opaque arguments are hidden only for the core judgment. Try alignment
    first, then eliminate private witnesses before aligning the two scopes. -/
def coversCore (a b : BoundaryContract) : Bool :=
  a.checkedCore (a.targetFor b.coreOnly) ||
  a.checkedCore (a.targetFor b.coreOnly.projectPrivate)

private theorem coreWitness (a b : BoundaryContract) (h : a.coversCore b) :
    ∃ t : BoundaryContract, t.Entails b.coreOnly ∧ a.terms = t.terms ∧ a.ranges = t.ranges ∧
      t.localWitness (fun c => covered a.formula.core c && !(t.coupled (covered a.formula.core)) c) := by
  simp only [coversCore, checkedCore, Bool.or_eq_true, Bool.and_eq_true, _root_.beq_iff_eq] at h
  rcases h with h | h
  · exact ⟨_, targetFor_entails a b.coreOnly, h.1.1, h.1.2, h.2⟩
  · exact ⟨_, (targetFor_entails a _).trans (projectPrivate_entails b.coreOnly), h.1.1, h.1.2, h.2⟩

theorem coversCore_sound (a b : BoundaryContract) (h : a.coversCore b) : a.CoreEntails b := by
  intro ρ hr
  obtain ⟨t, transfer, ht, hrange, hw⟩ := coreWitness a b h
  obtain ⟨τ, he, hs⟩ := localWitness_sound _ _ hw ρ
    (fun _ hc => covered_sound _ _ hr _ (Bool.and_eq_true_iff.mp (List.mem_filter.mp hc).2).1)
  obtain ⟨σ, he', hs'⟩ := transfer.core τ hs
  refine ⟨σ, ?_, hs'⟩
  exact (show a.observe ρ = t.observe ρ by simp only [observe, ht, hrange]).trans (he.trans he')

private theorem noOpaqueTarget (a b : BoundaryContract) (h : a.coversCore b)
    (ho : b.formula.opaques.isEmpty) : a.Entails b := by
  intro ρ
  by_cases hs : satCore ρ a.formula.core
  · obtain ⟨σ, he, ht⟩ := coversCore_sound a b h ρ hs
    refine ⟨σ, he, fun o => ?_⟩
    have accept : b.formula.Accepts o σ := ⟨ht, by rw [List.isEmpty_iff.mp ho]; rfl⟩
    exact ⟨fun _ => accept, fun hr => False.elim (Formula.accepts_not_rejects accept hr)⟩
  · obtain ⟨t, transfer, ht, hr, _⟩ := coreWitness a b h
    obtain ⟨σ, he, _⟩ := transfer ρ
    have eq : a.observe ρ = t.observe ρ := by simp only [observe, ht, hr]
    exact ⟨σ, eq.trans he, fun _ => ⟨fun ha => False.elim (hs ha.1), fun _ => Or.inl hs⟩⟩

/-- A failed search in either direction carries no truth value. -/
def check (a b : BoundaryContract) : Verdict :=
  let target := a.targetFor b
  if b.formula.opaques.isEmpty && a.coversCore b then .accept
  else if a.terms == target.terms && a.ranges == target.ranges &&
      target.formula.core.all (covered a.formula.core) then
    if target.formula.opaques.all a.formula.opaques.contains then .accept else .unknown
  else if a.refuted b then .reject
  else .unknown

theorem check_accept (a b : BoundaryContract) (h : a.check b = .accept) : a.Entails b := by
  unfold check at h
  dsimp only at h
  split at h
  · rename_i hcore
    simp only [Bool.and_eq_true] at hcore
    exact noOpaqueTarget a b hcore.2 hcore.1
  apply Entails.trans _ (targetFor_entails a b)
  split at h
  · rename_i hc
    split at h <;> try contradiction
    rename_i ho
    simp only [Bool.and_eq_true, _root_.beq_iff_eq, List.all_eq_true] at hc
    have rel := Formula.refines3_of_core_and_opaques (a.targetFor b).formula a.formula
      (fun ρ hs c hm => covered_sound _ _ hs _ (hc.2 c hm))
      (fun o hm => List.contains_iff_mem.mp (List.all_eq_true.mp ho _ hm))
    intro ρ
    refine ⟨ρ, by simp only [observe, hc.1.1, hc.1.2], fun o => ⟨?_, ?_⟩⟩
    · simpa only [Formula.verdict_accept_iff] using rel.1 (o, ρ)
    · simpa only [Formula.verdict_reject_iff] using rel.2 (o, ρ)
  · split at h <;> contradiction

theorem check_reject (a b : BoundaryContract) (h : a.check b = .reject) : ¬ a.Entails b := by
  unfold check at h
  dsimp only at h
  split at h
  · contradiction
  split at h
  · split at h <;> contradiction
  · split at h
    · exact refuted_sound _ _ (by assumption)
    · contradiction

end BoundaryContract

def refinementVerdict (noViols noUnaccountedOpaques : Bool) : Verdict :=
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
  let constraintVerdict := source.check derived.contract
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
     checkCond (!(derived.dependencies.all user.dependencies.contains))
      "environment" "replacement introduces an interface or layout requirement") ++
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
    checkCond (user.mechanisms.algebraic.sameOperandsAndResultType && !derived.mechanisms.algebraic.sameOperandsAndResultType)
      "algebraic" "user claims SameOperandsAndResultType but derived ports are not unified" ++
    checkCond (!badInfer.isEmpty)
      "algebraic" "user claims non-inferable result slot(s)" ++
    checkCond (!user.validElements || !derived.validElements)
      "alias" "inconsistent element and slot bindings"
  let residual := checkCond (!coreOK || constraintVerdict == .reject) "constraints"
    (if constraintVerdict == .reject then "a source model has no target model with the same boundary"
     else "unproved obligations in the complete boundary contract")
  let aliasesOK := aliasesWithin derived.mechanisms.effect user.mechanisms.effect
  let aliasViols := checkCond (!aliasesOK) "alias" "new result-to-operand alias may expose a local allocation"
  let structureOK := structureViols.isEmpty && aliasesOK
  let allViols := structureViols ++ (portViols ++ residual) ++ (aliasViols ++ relViols)
  { refines := allViols.isEmpty
    structureRefines := structureOK
    structureExceptAliases := structureViols.isEmpty
    constraintVerdict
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
    derived.dependencies ⊆ user.dependencies := by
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
  exact h.2.1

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

-- ============================================================================
-- 3. Design-Time Port Connectability Query (`checkPortConnectable`)
-- ============================================================================

structure ConnectabilityReport where
  connectable  : Bool
  verdict      : Verdict := .accept
  mergedDomain : TermConstraint
  hasOpaques   : Bool
  environmentChecks : List (EnvironmentUse × Verdict) := []
  deriving Repr

/-- Element-level wiring. The two declarations have separate variable scopes,
    and the shared port (or the first element of a range) is explicit. -/
structure Connection where
  formula : Formula
  ext : ExtVars
  port : VarId

def connection? (src : OpSchema) (i : Nat) (dst : OpSchema) (j : Nat) : Option Connection := do
  let s ← src.results[i]?
  let d ← dst.operands[j]?
  let both := Formula.append (src.formula.prefixVars "src") (dst.formula.prefixVars "dst")
  let problem (v : VarId) (ts rs : List VarId) (links : List Constraint) : Connection :=
    ⟨Formula.append both ⟨links, []⟩, ⟨ts, [], rs⟩, v⟩
  let sr := nsVar "src" s.rangeVar
  let dr := nsVar "dst" d.rangeVar
  return match s.elemVar?, d.elemVar? with
  | some x, some y =>
    let a := nsVar "src" x
    let b := nsVar "dst" y
    problem a [a, b] [] [.termEq a b]
  | some x, none =>
    let a := nsVar "src" x
    problem a [a] [dr] [.rangeAt dr (.const 0) a]
  | none, some y =>
    let b := nsVar "dst" y
    problem b [b] [sr] [.rangeAt sr (.const 0) b]
  | none, none =>
    problem "$conn" ["$conn"] [sr, dr] [.rangeAt sr (.const 0) "$conn", .rangeAt dr (.const 0) "$conn"]

/-- A positive satisfiability verdict needs a model of the full formula. -/
def CanonicalResult.modelVerdict (c : CanonicalResult) : Verdict :=
  if c.unsat then .reject
  else if c.formula.opaques.isEmpty && Concrete.hasModel [] c.formula.core then .accept
  else .unknown

theorem canonicalize_modelVerdict_accept (ext : ExtVars) (φ : Formula) (rounds : Nat)
    (h : (canonicalize ext φ rounds).modelVerdict = .accept) :
    ∀ 𝒪, ∃ ρ, φ.Accepts 𝒪 ρ := by
  intro 𝒪
  unfold CanonicalResult.modelVerdict at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i ok
  simp only [Bool.and_eq_true] at ok
  obtain ⟨empty, model⟩ := ok
  obtain ⟨ρ, _, hs⟩ := Concrete.hasModel_sound _ _ model
  have hp : (canonicalize ext φ rounds).formula.ExistsAccepts ext 𝒪 ρ :=
    ⟨ρ, Env.agreeOnExt_refl _ _, hs, by rw [List.isEmpty_iff.mp empty]; rfl⟩
  obtain ⟨ρ', _, ha⟩ := ((canonicalize_extEquiv ext φ rounds).1 𝒪 ρ).mpr hp
  exact ⟨ρ', ha⟩

/-- The compatibility bit rules out proved conflicts. -/
def Connection.check (p : Connection) (rounds : Nat) (env : UseEnvironment)
    (uses : List EnvironmentUse) (symbolsPending : Bool) : ConnectabilityReport :=
  let c := canonicalize p.ext p.formula rounds
  let evidence := env.check uses
  let verdict := Verdict.and c.modelVerdict
    (Verdict.and evidence (if symbolsPending then .unknown else .accept))
  { connectable := !c.unsat && evidence != .reject, verdict,
    mergedDomain := lookupPortDomain c.formula.core p.port, hasOpaques := !c.formula.opaques.isEmpty,
    environmentChecks := uses.map fun q => (q, q.resolve env) }

def checkPortConnectable (src : OpSchema) (i : Nat) (dst : OpSchema) (j : Nat)
    (rounds : Nat := 8) (env : UseEnvironment := {}) : ConnectabilityReport :=
  match connection? src i dst j with
  | some p => p.check rounds env (src.dependencies ++ dst.dependencies)
      (!src.mechanisms.symbol.symbolUses.isEmpty || !dst.mechanisms.symbol.symbolUses.isEmpty)
  | none => { connectable := false, verdict := .reject, mergedDomain := .any, hasOpaques := false }

theorem checkPortConnectable_verdict_reject_iff (src dst : OpSchema) (i j rounds : Nat)
    (env : UseEnvironment := {}) :
    (checkPortConnectable src i dst j rounds env).verdict = .reject ↔
    (checkPortConnectable src i dst j rounds env).connectable = false := by
  unfold checkPortConnectable
  split
  · simp only [Connection.check, Verdict.and_reject_iff, CanonicalResult.modelVerdict]
    grind
  · simp

theorem checkPortConnectable_verdict_accept_no_opaques (src dst : OpSchema) (i j rounds : Nat) (env : UseEnvironment := {})
    (h : (checkPortConnectable src i dst j rounds env).verdict = .accept) :
    (checkPortConnectable src i dst j rounds env).connectable = true ∧
    (checkPortConnectable src i dst j rounds env).hasOpaques = false := by
  unfold checkPortConnectable at *
  split at * <;> try contradiction
  simp only [Connection.check, Verdict.and_accept_iff, CanonicalResult.modelVerdict] at *
  obtain ⟨model, evidence, _⟩ := h
  split at model <;> try contradiction
  split at model <;> simp_all

/-- A positive answer supplies a common instance for the original two schemas
    and the requested wire, independently of the choice of opaque oracle. -/
theorem checkPortConnectable_accept_model (src dst : OpSchema) (i j rounds : Nat) (env : UseEnvironment := {})
    (h : (checkPortConnectable src i dst j rounds env).verdict = .accept) :
    ∃ p, connection? src i dst j = some p ∧ ∀ 𝒪, ∃ ρ, p.formula.Accepts 𝒪 ρ := by
  unfold checkPortConnectable at h
  cases hp : connection? src i dst j with
  | none => simp [hp] at h
  | some p =>
    simp only [hp, Connection.check, Verdict.and_accept_iff] at h
    exact ⟨p, rfl, canonicalize_modelVerdict_accept p.ext p.formula rounds h.1⟩

/-- Every requirement on either side was discharged by the same environment. -/
theorem checkPortConnectable_environment (src dst : OpSchema) (i j rounds : Nat) (env : UseEnvironment)
    (h : (checkPortConnectable src i dst j rounds env).verdict = .accept) :
    ∀ q ∈ src.dependencies ++ dst.dependencies, q.resolve env = .accept := by
  unfold checkPortConnectable at h
  split at h <;> try contradiction
  simp only [Connection.check, Verdict.and_accept_iff, UseEnvironment.check, Verdict.all_accept_iff] at h
  exact fun q hq => h.2.1 _ (List.mem_map_of_mem hq)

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
  simp [checkPortConnectable, connection?, Connection.check, hs, hd, hsv, hdv] at hno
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
  simp [checkPortConnectable, connection?, Connection.check, hs, hd, hsv, hdv] at hno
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
#print axioms portDomainRefines_sound
#print axioms portDomainRefines_termWitness_sound
#print axioms jointPortCheck_sound
#print axioms coreImpliesTermEq_sound
#print axioms checkSchemaRefinement_pure_sound
#print axioms checkSchemaRefinement_effects_sound
#print axioms checkSchemaRefinement_symbols
#print axioms checkSchemaRefinement_dependencies
#print axioms checkSchemaRefinement_aliases
#print axioms checkSchemaRefinement_bindings
#print axioms checkSchemaRefinement_forwarding
#print axioms checkSchemaRefinement_escape
#print axioms checkSchemaRefinement_iso_sound
#print axioms checkSchemaRefinement_crossPortEq_sound
#print axioms checkPortConnectable_unsat_sound
#print axioms Formula.verdict_accept_iff
#print axioms Formula.verdict_reject_iff
#print axioms Formula.verdict_append
#print axioms Formula.refines3_of_core_and_opaques
#print axioms BoundaryContract.coreEntails_on
#print axioms BoundaryContract.fillGroups_entails
#print axioms BoundaryContract.check_accept
#print axioms BoundaryContract.check_reject
#print axioms checkSchemaRefinement_core_sound
#print axioms checkSchemaRefinement_signature
#print axioms checkSchemaRefinement_verdict_accept_sound
#print axioms checkSchemaRefinement_verdict_reject_iff
#print axioms checkPortConnectable_verdict_reject_iff
#print axioms checkPortConnectable_verdict_accept_no_opaques
#print axioms canonicalize_modelVerdict_accept
#print axioms checkPortConnectable_accept_model
#print axioms checkPortConnectable_environment
#print axioms incompatibleResidues_sound
#print axioms checkPortConnectable_single_to_range_unsat_sound

end Essence
