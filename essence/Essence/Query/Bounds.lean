module

public import Essence.Unify.Witness
import all Essence.Unify.Witness

/-! Certified bounds for an integer witness and the constraints it must satisfy. -/

public section

namespace Essence

private def checkSimpleBoundStep (v : VarId) (b : Option Int × Option Int) (c : Constraint) :
    Option (Option Int × Option Int) :=
  let (lo?, hi?) := b
  match c with
  | .termSat _ _ | .termEq _ _ | .relate _ _ | .rangeSat _ _ | .rangeEq _ _ =>
      some (lo?, hi?)
  | .rangeAt _ idx _ => if idx.vars.contains v then none else some (lo?, hi?)
  | .rangeLenEq _ le => if le.vars.contains v then none else some (lo?, hi?)
  | .sum _ ax out => if ax.vars.contains v || out.vars.contains v then none else some (lo?, hi?)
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
@[expose] def intRelMentionsSat (ρ' : Env) (v : VarId) : Constraint → Prop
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
  | termSat _ _ | termEq _ _ | relate _ _ | rangeSat _ _ | rangeEq _ _ =>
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
  | sum _ ax out =>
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

theorem lookupDiffVarBounds_sound (ρ : Env) (edges : List DiffEdge) (v : VarId)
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

theorem intBoundsContained_sound (uB dB : Option Int × Option Int) (x : Int)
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

end Essence
