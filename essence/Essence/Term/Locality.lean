module

public import Essence.Term.Semantics
public import Essence.Term.Variables

/-! Only the variables read by a constraint can affect its truth. -/

public section

namespace Essence

mutual
theorem satTermC_congr {ρ₁ ρ₂ : Env} :
    ∀ (c : TermConstraint) (t : Term),
      (∀ v ∈ c.tVars, ρ₁.tVal v = ρ₂.tVal v) →
      (∀ v ∈ c.iVars, ρ₁.iVal v = ρ₂.iVal v) →
      (satTermC ρ₁ t c ↔ satTermC ρ₂ t c)
  | .any, _, _, _ => by simp [satTermC]
  | .eqConst _, _, _, _ => by simp [satTermC]
  | .base _ _, _, _, _ | .test _, _, _, _ => by simp [satTermC]
  | .product k pcs, t, ht, hi => by
      rw [satTermC_product, satTermC_product]
      exact exists_congr fun ts => and_congr Iff.rfl (satTermCParams_congr pcs ts ht hi)
  | .listOf e len?, t, ht, hi => by
      cases t with
      | list ts =>
          unfold satTermC; dsimp only
          have h1 := satTermCListOf_congr e ts ht (fun v hv => hi v (by simp [TermConstraint.iVars, hv]))
          cases len? with
          | none => exact and_congr_left fun _ => h1
          | some le =>
              dsimp only
              have h2 : le.eval ρ₁.iVal = le.eval ρ₂.iVal :=
                IntExpr.eval_congr le (fun v hv => hi v (by simp [TermConstraint.iVars, hv]))
              rw [h2]; exact and_congr_left fun _ => h1
      | _ => unfold satTermC; exact Iff.rfl
  | .intVal e, t, _, hi => by
      simp only [satTermC]
      rw [IntExpr.eval_congr e hi]
  | .var v inner, t, ht, hi => by
      simp only [satTermC]
      have hv : ρ₁.tVal v = ρ₂.tVal v := ht v (by simp [TermConstraint.tVars])
      rw [hv]
      exact and_congr_right fun _ =>
        satTermC_congr inner t (fun x hx => ht x (by simp [TermConstraint.tVars, hx])) hi
  | .allOf cs, t, ht, hi => by simp only [satTermC]; exact satTermCAll_congr cs t ht hi
  | .anyOf cs, t, ht, hi => by simp only [satTermC]; exact satTermCAny_congr cs t ht hi

theorem satTermCParams_congr {ρ₁ ρ₂ : Env} :
    ∀ (pcs : List TermConstraint) (ts : List Term),
      (∀ v ∈ TermConstraint.tVarsList pcs, ρ₁.tVal v = ρ₂.tVal v) →
      (∀ v ∈ TermConstraint.iVarsList pcs, ρ₁.iVal v = ρ₂.iVal v) →
      (satTermCParams ρ₁ ts pcs ↔ satTermCParams ρ₂ ts pcs)
  | [], [], _, _ => by simp [satTermCParams]
  | c :: cs, t :: ts, ht, hi => by
      simp only [satTermCParams]
      exact and_congr
        (satTermC_congr c t
          (fun v hv => ht v (by simp [TermConstraint.tVarsList, hv]))
          (fun v hv => hi v (by simp [TermConstraint.iVarsList, hv])))
        (satTermCParams_congr cs ts
          (fun v hv => ht v (by simp [TermConstraint.tVarsList, hv]))
          (fun v hv => hi v (by simp [TermConstraint.iVarsList, hv])))
  | [], _ :: _, _, _ => by simp [satTermCParams]
  | _ :: _, [], _, _ => by simp [satTermCParams]

theorem satTermCListOf_congr {ρ₁ ρ₂ : Env} (c : TermConstraint) :
    ∀ (ts : List Term),
      (∀ v ∈ c.tVars, ρ₁.tVal v = ρ₂.tVal v) →
      (∀ v ∈ c.iVars, ρ₁.iVal v = ρ₂.iVal v) →
      (satTermCListOf ρ₁ ts c ↔ satTermCListOf ρ₂ ts c)
  | [], _, _ => by simp [satTermCListOf]
  | t :: ts, ht, hi => by
      simp only [satTermCListOf]
      exact and_congr (satTermC_congr c t ht hi) (satTermCListOf_congr c ts ht hi)

theorem satTermCAll_congr {ρ₁ ρ₂ : Env} :
    ∀ (cs : List TermConstraint) (t : Term),
      (∀ v ∈ TermConstraint.tVarsList cs, ρ₁.tVal v = ρ₂.tVal v) →
      (∀ v ∈ TermConstraint.iVarsList cs, ρ₁.iVal v = ρ₂.iVal v) →
      (satTermCAll ρ₁ t cs ↔ satTermCAll ρ₂ t cs)
  | [], _, _, _ => by simp [satTermCAll]
  | c :: cs, t, ht, hi => by
      simp only [satTermCAll]
      exact and_congr
        (satTermC_congr c t
          (fun v hv => ht v (by simp [TermConstraint.tVarsList, hv]))
          (fun v hv => hi v (by simp [TermConstraint.iVarsList, hv])))
        (satTermCAll_congr cs t
          (fun v hv => ht v (by simp [TermConstraint.tVarsList, hv]))
          (fun v hv => hi v (by simp [TermConstraint.iVarsList, hv])))

theorem satTermCAny_congr {ρ₁ ρ₂ : Env} :
    ∀ (cs : List TermConstraint) (t : Term),
      (∀ v ∈ TermConstraint.tVarsList cs, ρ₁.tVal v = ρ₂.tVal v) →
      (∀ v ∈ TermConstraint.iVarsList cs, ρ₁.iVal v = ρ₂.iVal v) →
      (satTermCAny ρ₁ t cs ↔ satTermCAny ρ₂ t cs)
  | [], _, _, _ => by simp [satTermCAny]
  | c :: cs, t, ht, hi => by
      simp only [satTermCAny]
      exact or_congr
        (satTermC_congr c t
          (fun v hv => ht v (by simp [TermConstraint.tVarsList, hv]))
          (fun v hv => hi v (by simp [TermConstraint.iVarsList, hv])))
        (satTermCAny_congr cs t
          (fun v hv => ht v (by simp [TermConstraint.tVarsList, hv]))
          (fun v hv => hi v (by simp [TermConstraint.iVarsList, hv])))
end

mutual
theorem satRangeC_congr {ρ₁ ρ₂ : Env} :
    ∀ (rc : RangeConstraint) (ts : List Term),
      (∀ v ∈ rc.tVars, ρ₁.tVal v = ρ₂.tVal v) →
      (∀ v ∈ rc.iVars, ρ₁.iVal v = ρ₂.iVal v) →
      (∀ r ∈ rc.rVars, ρ₁.rVal r = ρ₂.rVal r) →
      (satRangeC ρ₁ ts rc ↔ satRangeC ρ₂ ts rc)
  | .anyRange, _, _, _, _ => Iff.rfl
  | .single c, ts, ht, hi, _ => by
      simp only [satRangeC]
      exact exists_congr fun t => and_congr_right fun _ => satTermC_congr c t ht hi
  | .rangeOf c, ts, ht, hi, _ => satTermCListOf_congr c ts ht hi
  | .rangeLen inner le, ts, ht, hi, hr => by
      simp only [satRangeC]
      have h1 := satRangeC_congr inner ts ht
        (fun v hv => hi v (by simp [RangeConstraint.iVars, hv])) hr
      have h2 := IntExpr.eval_congr le (fun v hv => hi v (by simp [RangeConstraint.iVars, hv]))
      rw [h2]; exact and_congr_left fun _ => h1
  | .rangeVar r inner, ts, ht, hi, hr => by
      simp only [satRangeC]
      have hrv : ρ₁.rVal r = ρ₂.rVal r := hr r (by simp [RangeConstraint.rVars])
      rw [hrv]
      exact and_congr_right fun _ =>
        satRangeC_congr inner ts ht hi (fun x hx => hr x (by simp [RangeConstraint.rVars, hx]))
  | .concat parts, ts, ht, hi, hr => satRangeConcat_congr parts ts ht hi hr

theorem satRangeConcat_congr {ρ₁ ρ₂ : Env} :
    ∀ (parts : List RangeConstraint) (ts : List Term),
      (∀ v ∈ RangeConstraint.tVarsList parts, ρ₁.tVal v = ρ₂.tVal v) →
      (∀ v ∈ RangeConstraint.iVarsList parts, ρ₁.iVal v = ρ₂.iVal v) →
      (∀ r ∈ RangeConstraint.rVarsList parts, ρ₁.rVal r = ρ₂.rVal r) →
      (satRangeConcat ρ₁ ts parts ↔ satRangeConcat ρ₂ ts parts)
  | [], _, _, _, _ => Iff.rfl
  | p :: ps, ts, ht, hi, hr => by
      simp only [satRangeConcat]
      refine exists_congr fun pre => exists_congr fun suf =>
        and_congr_right fun _ => and_congr ?_ ?_
      · exact satRangeC_congr p pre
          (fun v hv => ht v (by simp [RangeConstraint.tVarsList, hv]))
          (fun v hv => hi v (by simp [RangeConstraint.iVarsList, hv]))
          (fun r hr' => hr r (by simp [RangeConstraint.rVarsList, hr']))
      · exact satRangeConcat_congr ps suf
          (fun v hv => ht v (by simp [RangeConstraint.tVarsList, hv]))
          (fun v hv => hi v (by simp [RangeConstraint.iVarsList, hv]))
          (fun r hr' => hr r (by simp [RangeConstraint.rVarsList, hr']))
end

theorem satConstraint_congr {ρ₁ ρ₂ : Env} (c : Constraint)
    (ht : ∀ v ∈ c.tVars, ρ₁.tVal v = ρ₂.tVal v)
    (hi : ∀ v ∈ c.iVars, ρ₁.iVal v = ρ₂.iVal v)
    (hr : ∀ r ∈ c.rVars, ρ₁.rVal r = ρ₂.rVal r) :
    satConstraint ρ₁ c ↔ satConstraint ρ₂ c := by
  cases c with
  | termSat v tc =>
      simp only [satConstraint]
      have hv := ht v (by simp [Constraint.tVars])
      rw [hv]
      exact satTermC_congr tc (ρ₂.tVal v)
        (fun x hx => ht x (by simp [Constraint.tVars, hx])) hi
  | termEq v₁ v₂ =>
      simp only [satConstraint]
      rw [ht v₁ (by simp [Constraint.tVars]), ht v₂ (by simp [Constraint.tVars])]
  | relate p xs =>
      simp only [satConstraint, BindingRef.values_congr xs ht hr]
  | rangeSat r rc =>
      simp only [satConstraint]
      have hrv := hr r (by simp [Constraint.rVars])
      rw [hrv]
      exact satRangeC_congr rc (ρ₂.rVal r) ht hi
        (fun x hx => hr x (by simp [Constraint.rVars, hx]))
  | rangeEq r₁ r₂ =>
      simp only [satConstraint]
      rw [hr r₁ (by simp [Constraint.rVars]), hr r₂ (by simp [Constraint.rVars])]
  | rangeAt r idx v =>
      simp only [satConstraint]
      rw [hr r (by simp [Constraint.rVars]),
          ht v (by simp [Constraint.tVars]),
          IntExpr.eval_congr idx hi]
  | rangeLenEq r le =>
      simp only [satConstraint]
      rw [hr r (by simp [Constraint.rVars]), IntExpr.eval_congr le hi]
  | intRel cmp a b =>
      simp only [satConstraint]
      rw [IntExpr.eval_congr a (fun v hv => hi v (by simp [Constraint.iVars, hv])),
          IntExpr.eval_congr b (fun v hv => hi v (by simp [Constraint.iVars, hv]))]
  | sum r p out =>
      have terms : r.family ρ₁.tVal ρ₁.rVal = r.family ρ₂.tVal ρ₂.rVal := by
        cases r with
        | term v => simp [BindingRef.family, ht v (by simp [Constraint.tVars, BindingRef.term?])]
        | range v => simp [BindingRef.family, hr v (by simp [Constraint.rVars, BindingRef.range?])]
      have projection : p.read ρ₁.iVal = p.read ρ₂.iVal := by
        cases p with
        | measure => rfl
        | dimension ax =>
          simp only [IntProjection.read, IntExpr.eval_congr (ρ₁ := ρ₁.iVal) (ρ₂ := ρ₂.iVal) ax
            (fun v hv => hi v (by simp [Constraint.iVars, IntProjection.vars, hv]))]
      simp only [satConstraint, terms, projection]
      rw [IntExpr.eval_congr out (fun v hv => hi v (by simp [Constraint.iVars, hv]))]

end Essence
