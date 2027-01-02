module

public import Essence.Unify.Intersection
import all Essence.Unify.Intersection
import all Essence.Term.Value

/-! The computed intersection denotes exactly the common inhabitants. -/

public section

namespace Essence

-- Helper lemmas for `satTermCListOf`
theorem satTermCListOf_and (ρ : Env) (e₁ e₂ m : TermConstraint)
    (hm : ∀ t, (satTermC ρ t e₁ ∧ satTermC ρ t e₂) ↔ satTermC ρ t m) :
    ∀ ts, (satTermCListOf ρ ts e₁ ∧ satTermCListOf ρ ts e₂) ↔ satTermCListOf ρ ts m
  | [] => by simp [satTermCListOf]
  | t :: ts => by
      simp only [satTermCListOf]
      have h1 := hm t
      have h2 := satTermCListOf_and ρ e₁ e₂ m hm ts
      exact ⟨fun ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ => ⟨h1.mp ⟨a1, b1⟩, h2.mp ⟨a2, b2⟩⟩,
             fun ⟨m1, m2⟩ =>
               let ⟨a1, b1⟩ := h1.mpr m1
               let ⟨a2, b2⟩ := h2.mpr m2
               ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩⟩

theorem satTermCListOf_empty_iff (ρ : Env) (e₁ e₂ : TermConstraint)
    (hunsat : ∀ t, ¬ (satTermC ρ t e₁ ∧ satTermC ρ t e₂)) :
    ∀ ts, (satTermCListOf ρ ts e₁ ∧ satTermCListOf ρ ts e₂) ↔ satTermCListOf ρ ts (.anyOf [])
  | [] => by simp [satTermCListOf]
  | t :: ts => by
      simp only [satTermCListOf, satTermC, satTermCAny]
      constructor
      · rintro ⟨⟨h1, _⟩, ⟨h2, _⟩⟩; exact False.elim (hunsat t ⟨h1, h2⟩)
      · rintro ⟨hfalse, _⟩; exact False.elim hfalse

-- Small propositional combinators (zero Mathlib dependency!)
private theorem var_meet_left_iff {P Q R M : Prop}
    (ih : (Q ∧ R) ↔ M) : ((P ∧ Q) ∧ R) ↔ (P ∧ M) :=
  ⟨fun ⟨⟨hp, hq⟩, hr⟩ => ⟨hp, ih.mp ⟨hq, hr⟩⟩,
   fun ⟨hp, hm⟩ => let ⟨hq, hr⟩ := ih.mpr hm; ⟨⟨hp, hq⟩, hr⟩⟩

private theorem var_meet_left_none_iff {P Q R : Prop}
    (ih : (Q ∧ R) ↔ False) : ((P ∧ Q) ∧ R) ↔ False :=
  ⟨fun ⟨⟨_, hq⟩, hr⟩ => ih.mp ⟨hq, hr⟩, False.elim⟩

private theorem var_meet_right_iff {P Q R M : Prop}
    (ih : (P ∧ R) ↔ M) : (P ∧ (Q ∧ R)) ↔ (Q ∧ M) :=
  ⟨fun ⟨hp, ⟨hq, hr⟩⟩ => ⟨hq, ih.mp ⟨hp, hr⟩⟩,
   fun ⟨hq, hm⟩ => let ⟨hp, hr⟩ := ih.mpr hm; ⟨hp, ⟨hq, hr⟩⟩⟩

private theorem var_meet_right_none_iff {P Q R : Prop}
    (ih : (P ∧ R) ↔ False) : (P ∧ (Q ∧ R)) ↔ False :=
  ⟨fun ⟨hp, ⟨_, hr⟩⟩ => ih.mp ⟨hp, hr⟩, False.elim⟩

private theorem satTermC_anyOf (ρ : Env) (t : Term) (cs : List TermConstraint) :
    satTermC ρ t (.anyOf cs) = satTermCAny ρ t cs := by
  simp [satTermC]

-- Exactness proof for `meetTermC` and its mutual helpers!
mutual
theorem meetTermC_spec (ρ : Env) (t : Term) :
    ∀ (c₁ c₂ : TermConstraint),
      (satTermC ρ t c₁ ∧ satTermC ρ t c₂) ↔
      match meetTermC c₁ c₂ with
      | some m => satTermC ρ t m
      | none   => False
  | .any, c => by simp [meetTermC, satTermC]
  | .eqConst t₀, .any => by simp [meetTermC, satTermC]
  | .base d n, .any => by simp [meetTermC, satTermC]
  | .test g, .any => by simp [meetTermC, satTermC]
  | .product k pcs, .any => by simp [meetTermC, satTermC]
  | .listOf e l, .any => by simp [meetTermC, satTermC]
  | .intVal e, .any => by simp [meetTermC, satTermC]
  | .var v inner, .any => by simp [meetTermC, satTermC]
  | .allOf cs, .any => by simp [meetTermC, satTermC]
  | .anyOf cs, .any => by simp [meetTermC, satTermC]
  -- var left (non-any right)
  | .var v inner, .eqConst t₂ => by
      simp only [meetTermC]
      have ih := meetTermC_spec ρ t inner (.eqConst t₂)
      simp only [satTermC] at ih ⊢
      cases hm : meetTermC inner (.eqConst t₂) with
      | none => rw [hm] at ih; simp only [Option.map_none]; exact var_meet_left_none_iff ih
      | some m => rw [hm] at ih; simp only [Option.map_some, satTermC]; exact var_meet_left_iff ih
  | .var v inner, .base d n => by
      simp only [meetTermC]
      have ih := meetTermC_spec ρ t inner (.base d n)
      simp only [satTermC] at ih ⊢
      cases hm : meetTermC inner (.base d n) with
      | none => rw [hm] at ih; simp only [Option.map_none]; exact var_meet_left_none_iff ih
      | some m => rw [hm] at ih; simp only [Option.map_some, satTermC]; exact var_meet_left_iff ih
  | .var v inner, .test g => by
      simp only [meetTermC]
      have ih := meetTermC_spec ρ t inner (.test g)
      simp only [satTermC] at ih ⊢
      cases hm : meetTermC inner (.test g) with
      | none => rw [hm] at ih; simp only [Option.map_none]; exact var_meet_left_none_iff ih
      | some m => rw [hm] at ih; simp only [Option.map_some, satTermC]; exact var_meet_left_iff ih
  | .var v inner, .product k pcs => by
      simp only [meetTermC]
      have ih := meetTermC_spec ρ t inner (.product k pcs)
      simp only [satTermC] at ih ⊢
      cases hm : meetTermC inner (.product k pcs) with
      | none => rw [hm] at ih; simp only [Option.map_none]; exact var_meet_left_none_iff ih
      | some m => rw [hm] at ih; simp only [Option.map_some, satTermC]; exact var_meet_left_iff ih
  | .var v inner, .listOf e l => by
      simp only [meetTermC]
      have ih := meetTermC_spec ρ t inner (.listOf e l)
      simp only [satTermC] at ih ⊢
      cases hm : meetTermC inner (.listOf e l) with
      | none => rw [hm] at ih; simp only [Option.map_none]; exact var_meet_left_none_iff ih
      | some m => rw [hm] at ih; simp only [Option.map_some, satTermC]; exact var_meet_left_iff ih
  | .var v inner, .intVal e => by
      simp only [meetTermC]
      have ih := meetTermC_spec ρ t inner (.intVal e)
      simp only [satTermC] at ih ⊢
      cases hm : meetTermC inner (.intVal e) with
      | none => rw [hm] at ih; simp only [Option.map_none]; exact var_meet_left_none_iff ih
      | some m => rw [hm] at ih; simp only [Option.map_some, satTermC]; exact var_meet_left_iff ih
  | .var v inner, .var v₂ inner₂ => by
      unfold meetTermC
      by_cases heq : v == v₂
      · have hv : v = v₂ := _root_.beq_iff_eq.mp heq
        subst hv
        simp only [heq, ↓reduceIte]
        have ih := meetTermC_spec ρ t inner inner₂
        simp only [satTermC] at ih ⊢
        cases hm : meetTermC inner inner₂ with
        | none =>
            rw [hm] at ih; simp only [Option.map_none]
            exact ⟨fun ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ => ih.mp ⟨h1, h2⟩, False.elim⟩
        | some m =>
            rw [hm] at ih; simp only [Option.map_some, satTermC]
            exact ⟨fun ⟨⟨hv1, h1⟩, ⟨_, h2⟩⟩ => ⟨hv1, ih.mp ⟨h1, h2⟩⟩,
                   fun ⟨hv1, hm'⟩ => let ⟨h1, h2⟩ := ih.mpr hm'; ⟨⟨hv1, h1⟩, ⟨hv1, h2⟩⟩⟩
      · simp only [heq, Bool.false_eq_true, ↓reduceIte]
        by_cases hlt : v < v₂
        · simp only [hlt, ↓reduceIte]
          have ih := meetTermC_spec ρ t inner (.var v₂ inner₂)
          simp only [satTermC] at ih ⊢
          cases hm : meetTermC inner (.var v₂ inner₂) with
          | none => rw [hm] at ih; simp only [Option.map_none]; exact var_meet_left_none_iff ih
          | some m => rw [hm] at ih; simp only [Option.map_some, satTermC]; exact var_meet_left_iff ih
        · simp only [hlt, ↓reduceIte]
          have ih := meetTermC_spec ρ t (.var v inner) inner₂
          simp only [satTermC] at ih ⊢
          cases hm : meetTermC (.var v inner) inner₂ with
          | none => rw [hm] at ih; simp only [Option.map_none]; exact var_meet_right_none_iff ih
          | some m => rw [hm] at ih; simp only [Option.map_some, satTermC]; exact var_meet_right_iff ih
  | .var v inner, .allOf cs => by
      simp only [meetTermC]
      have ih := meetTermC_spec ρ t inner (.allOf cs)
      simp only [satTermC] at ih ⊢
      cases hm : meetTermC inner (.allOf cs) with
      | none => rw [hm] at ih; simp only [Option.map_none]; exact var_meet_left_none_iff ih
      | some m => rw [hm] at ih; simp only [Option.map_some, satTermC]; exact var_meet_left_iff ih
  | .var v inner, .anyOf cs => by
      simp only [meetTermC]
      have ih := meetTermC_spec ρ t inner (.anyOf cs)
      simp only [satTermC] at ih ⊢
      cases hm : meetTermC inner (.anyOf cs) with
      | none => rw [hm] at ih; simp only [Option.map_none]; exact var_meet_left_none_iff ih
      | some m => rw [hm] at ih; simp only [Option.map_some, satTermC]; exact var_meet_left_iff ih
  -- var right (non-any, non-var left)
  | .eqConst t₁, .var v inner => by
      simp only [meetTermC]
      have ih := meetTermC_spec ρ t (.eqConst t₁) inner
      simp only [satTermC] at ih ⊢
      cases hm : meetTermC (.eqConst t₁) inner with
      | none => rw [hm] at ih; simp only [Option.map_none]; exact var_meet_right_none_iff ih
      | some m => rw [hm] at ih; simp only [Option.map_some, satTermC]; exact var_meet_right_iff ih
  | .base d n, .var v inner => by
      simp only [meetTermC]
      have ih := meetTermC_spec ρ t (.base d n) inner
      simp only [satTermC] at ih ⊢
      cases hm : meetTermC (.base d n) inner with
      | none => rw [hm] at ih; simp only [Option.map_none]; exact var_meet_right_none_iff ih
      | some m => rw [hm] at ih; simp only [Option.map_some, satTermC]; exact var_meet_right_iff ih
  | .test g, .var v inner => by
      simp only [meetTermC]
      have ih := meetTermC_spec ρ t (.test g) inner
      simp only [satTermC] at ih ⊢
      cases hm : meetTermC (.test g) inner with
      | none => rw [hm] at ih; simp only [Option.map_none]; exact var_meet_right_none_iff ih
      | some m => rw [hm] at ih; simp only [Option.map_some, satTermC]; exact var_meet_right_iff ih
  | .product k pcs, .var v inner => by
      simp only [meetTermC]
      have ih := meetTermC_spec ρ t (.product k pcs) inner
      simp only [satTermC] at ih ⊢
      cases hm : meetTermC (.product k pcs) inner with
      | none => rw [hm] at ih; simp only [Option.map_none]; exact var_meet_right_none_iff ih
      | some m => rw [hm] at ih; simp only [Option.map_some, satTermC]; exact var_meet_right_iff ih
  | .listOf e l, .var v inner => by
      simp only [meetTermC]
      have ih := meetTermC_spec ρ t (.listOf e l) inner
      simp only [satTermC] at ih ⊢
      cases hm : meetTermC (.listOf e l) inner with
      | none => rw [hm] at ih; simp only [Option.map_none]; exact var_meet_right_none_iff ih
      | some m => rw [hm] at ih; simp only [Option.map_some, satTermC]; exact var_meet_right_iff ih
  | .intVal e, .var v inner => by
      simp only [meetTermC]
      have ih := meetTermC_spec ρ t (.intVal e) inner
      simp only [satTermC] at ih ⊢
      cases hm : meetTermC (.intVal e) inner with
      | none => rw [hm] at ih; simp only [Option.map_none]; exact var_meet_right_none_iff ih
      | some m => rw [hm] at ih; simp only [Option.map_some, satTermC]; exact var_meet_right_iff ih
  | .allOf cs, .var v inner => by
      simp only [meetTermC]
      have ih := meetTermC_spec ρ t (.allOf cs) inner
      simp only [satTermC] at ih ⊢
      cases hm : meetTermC (.allOf cs) inner with
      | none => rw [hm] at ih; simp only [Option.map_none]; exact var_meet_right_none_iff ih
      | some m => rw [hm] at ih; simp only [Option.map_some, satTermC]; exact var_meet_right_iff ih
  | .anyOf cs, .var v inner => by
      simp only [meetTermC]
      have ih := meetTermC_spec ρ t (.anyOf cs) inner
      simp only [satTermC] at ih ⊢
      cases hm : meetTermC (.anyOf cs) inner with
      | none => rw [hm] at ih; simp only [Option.map_none]; exact var_meet_right_none_iff ih
      | some m => rw [hm] at ih; simp only [Option.map_some, satTermC]; exact var_meet_right_iff ih
  -- anyOf left
  | .anyOf cs, .eqConst t₂ => by
      simp only [meetTermC, satTermC_anyOf]
      exact (meetAnyLeft_spec ρ t cs (.eqConst t₂)).trans (satTermC_mkAnyOf ρ t _)
  | .anyOf cs, .base d n => by
      simp only [meetTermC, satTermC_anyOf]
      exact (meetAnyLeft_spec ρ t cs (.base d n)).trans (satTermC_mkAnyOf ρ t _)
  | .anyOf cs, .test g => by
      simp only [meetTermC, satTermC_anyOf]
      exact (meetAnyLeft_spec ρ t cs (.test g)).trans (satTermC_mkAnyOf ρ t _)
  | .anyOf cs, .product k pcs => by
      simp only [meetTermC, satTermC_anyOf]
      exact (meetAnyLeft_spec ρ t cs (.product k pcs)).trans (satTermC_mkAnyOf ρ t _)
  | .anyOf cs, .listOf e l => by
      simp only [meetTermC, satTermC_anyOf]
      exact (meetAnyLeft_spec ρ t cs (.listOf e l)).trans (satTermC_mkAnyOf ρ t _)
  | .anyOf cs, .intVal e => by
      simp only [meetTermC, satTermC_anyOf]
      exact (meetAnyLeft_spec ρ t cs (.intVal e)).trans (satTermC_mkAnyOf ρ t _)
  | .anyOf cs, .allOf cs₂ => by
      simp only [meetTermC, satTermC_anyOf]
      exact (meetAnyLeft_spec ρ t cs (.allOf cs₂)).trans (satTermC_mkAnyOf ρ t _)
  | .anyOf cs, .anyOf cs₂ => by
      have h := meetAnyLeft_spec ρ t cs (.anyOf cs₂)
      rw [satTermC_anyOf] at h
      simp only [meetTermC, satTermC_anyOf]
      exact h.trans (satTermC_mkAnyOf ρ t _)
  -- anyOf right
  | .eqConst t₁, .anyOf cs => by
      simp only [meetTermC, satTermC_anyOf]
      exact (meetAnyRight_spec ρ t (.eqConst t₁) cs).trans (satTermC_mkAnyOf ρ t _)
  | .base d n, .anyOf cs => by
      simp only [meetTermC, satTermC_anyOf]
      exact (meetAnyRight_spec ρ t (.base d n) cs).trans (satTermC_mkAnyOf ρ t _)
  | .test g, .anyOf cs => by
      simp only [meetTermC, satTermC_anyOf]
      exact (meetAnyRight_spec ρ t (.test g) cs).trans (satTermC_mkAnyOf ρ t _)
  | .product k pcs, .anyOf cs => by
      simp only [meetTermC, satTermC_anyOf]
      exact (meetAnyRight_spec ρ t (.product k pcs) cs).trans (satTermC_mkAnyOf ρ t _)
  | .listOf e l, .anyOf cs => by
      simp only [meetTermC, satTermC_anyOf]
      exact (meetAnyRight_spec ρ t (.listOf e l) cs).trans (satTermC_mkAnyOf ρ t _)
  | .intVal e, .anyOf cs => by
      simp only [meetTermC, satTermC_anyOf]
      exact (meetAnyRight_spec ρ t (.intVal e) cs).trans (satTermC_mkAnyOf ρ t _)
  | .allOf cs₁, .anyOf cs₂ => by
      simp only [meetTermC, satTermC_anyOf]
      exact (meetAnyRight_spec ρ t (.allOf cs₁) cs₂).trans (satTermC_mkAnyOf ρ t _)
  -- allOf left / right
  | .allOf [], .eqConst t₂ => by simp [meetTermC, satTermC, satTermCAll]
  | .allOf [], .base d n => by simp [meetTermC, satTermC, satTermCAll]
  | .allOf [], .test g => by simp [meetTermC, satTermC, satTermCAll]
  | .allOf [], .product k pcs => by simp [meetTermC, satTermC, satTermCAll]
  | .allOf [], .listOf e l => by simp [meetTermC, satTermC, satTermCAll]
  | .allOf [], .intVal e => by simp [meetTermC, satTermC, satTermCAll]
  | .allOf [], .allOf cs => by simp [meetTermC, satTermC, satTermCAll]
  | .eqConst t₁, .allOf [] => by simp [meetTermC, satTermC, satTermCAll]
  | .base d n, .allOf [] => by simp [meetTermC, satTermC, satTermCAll]
  | .test g, .allOf [] => by simp [meetTermC, satTermC, satTermCAll]
  | .product k pcs, .allOf [] => by simp [meetTermC, satTermC, satTermCAll]
  | .listOf e l, .allOf [] => by simp [meetTermC, satTermC, satTermCAll]
  | .intVal e, .allOf [] => by simp [meetTermC, satTermC, satTermCAll]
  | .allOf (_ :: _ :: _), .allOf [] => by simp [meetTermC, satTermC, satTermCAll]
  | .allOf [c₁], .eqConst t₂ => by
      have h := meetTermC_spec ρ t c₁ (.eqConst t₂)
      simp only [meetTermC, satTermC, satTermCAll, and_true] at h ⊢; exact h
  | .allOf [c₁], .base d n => by
      have h := meetTermC_spec ρ t c₁ (.base d n)
      simp only [meetTermC, satTermC, satTermCAll, and_true] at h ⊢; exact h
  | .allOf [c₁], .test g => by
      have h := meetTermC_spec ρ t c₁ (.test g)
      simp only [meetTermC, satTermC, satTermCAll, and_true] at h ⊢; exact h
  | .allOf [c₁], .product k pcs => by
      have h := meetTermC_spec ρ t c₁ (.product k pcs)
      simp only [meetTermC, satTermC, satTermCAll, and_true] at h ⊢; exact h
  | .allOf [c₁], .listOf e l => by
      have h := meetTermC_spec ρ t c₁ (.listOf e l)
      simp only [meetTermC, satTermC, satTermCAll, and_true] at h ⊢; exact h
  | .allOf [c₁], .intVal e => by
      have h := meetTermC_spec ρ t c₁ (.intVal e)
      simp only [meetTermC, satTermC, satTermCAll, and_true] at h ⊢; exact h
  | .allOf [c₁], .allOf [] => by simp [meetTermC, satTermC, satTermCAll]
  | .allOf [c₁], .allOf (x :: xs) => by
      have h := meetTermC_spec ρ t c₁ (.allOf (x :: xs))
      simp only [meetTermC, satTermC, satTermCAll, and_true] at h ⊢; exact h
  | .eqConst t₁, .allOf [c₂] => by
      have h := meetTermC_spec ρ t (.eqConst t₁) c₂
      simp only [meetTermC, satTermC, satTermCAll, and_true] at h ⊢; exact h
  | .base d n, .allOf [c₂] => by
      have h := meetTermC_spec ρ t (.base d n) c₂
      simp only [meetTermC, satTermC, satTermCAll, and_true] at h ⊢; exact h
  | .test g, .allOf [c₂] => by
      have h := meetTermC_spec ρ t (.test g) c₂
      simp only [meetTermC, satTermC, satTermCAll, and_true] at h ⊢; exact h
  | .product k pcs, .allOf [c₂] => by
      have h := meetTermC_spec ρ t (.product k pcs) c₂
      simp only [meetTermC, satTermC, satTermCAll, and_true] at h ⊢; exact h
  | .listOf e l, .allOf [c₂] => by
      have h := meetTermC_spec ρ t (.listOf e l) c₂
      simp only [meetTermC, satTermC, satTermCAll, and_true] at h ⊢; exact h
  | .intVal e, .allOf [c₂] => by
      have h := meetTermC_spec ρ t (.intVal e) c₂
      simp only [meetTermC, satTermC, satTermCAll, and_true] at h ⊢; exact h
  | .allOf (a :: b :: rest), .allOf [c₂] => by
      have h := meetTermC_spec ρ t (.allOf (a :: b :: rest)) c₂
      simp only [meetTermC, satTermC, satTermCAll, and_true] at h ⊢; exact h
  | .allOf (a :: b :: rest), .eqConst t₂ => by simp [meetTermC, satTermC_mkAllOf, satTermCAll]
  | .allOf (a :: b :: rest), .base d n => by simp [meetTermC, satTermC_mkAllOf, satTermCAll]
  | .allOf (a :: b :: rest), .test g => by simp [meetTermC, satTermC_mkAllOf, satTermCAll]
  | .allOf (a :: b :: rest), .product k pcs => by simp [meetTermC, satTermC_mkAllOf, satTermCAll]
  | .allOf (a :: b :: rest), .listOf e l => by simp [meetTermC, satTermC_mkAllOf, satTermCAll]
  | .allOf (a :: b :: rest), .intVal e => by simp [meetTermC, satTermC_mkAllOf, satTermCAll]
  | .allOf (a :: b :: rest), .allOf (x :: y :: rs) => by simp [meetTermC, satTermC_mkAllOf, satTermCAll]
  | .eqConst t₁, .allOf (x :: y :: rs) => by simp [meetTermC, satTermC_mkAllOf, satTermCAll]
  | .base d n, .allOf (x :: y :: rs) => by simp [meetTermC, satTermC_mkAllOf, satTermCAll]
  | .test g, .allOf (x :: y :: rs) => by simp [meetTermC, satTermC_mkAllOf, satTermCAll]
  | .product k pcs, .allOf (x :: y :: rs) => by simp [meetTermC, satTermC_mkAllOf, satTermCAll]
  | .listOf e l, .allOf (x :: y :: rs) => by simp [meetTermC, satTermC_mkAllOf, satTermCAll]
  | .intVal e, .allOf (x :: y :: rs) => by simp [meetTermC, satTermC_mkAllOf, satTermCAll]
  | .test g, .eqConst u | .eqConst u, .test g => by
      cases hu : g.eval u <;> simp [meetTermC, hu, satTermC] <;> grind
  | .test g, .base d n | .base d n, .test g => by
      cases h : g.eval (.ctor d n []) <;> cases t <;>
        simp [meetTermC, h, satTermC, TermTest.eval_ctor] <;> grind
  | .test g, .product k cs | .product k cs, .test g => by
      by_cases sat : satTermC ρ t (.product k cs)
      · have eq := g.product_eq sat
        cases h : g.product k cs.length <;> simp only [meetTermC, h, sat, satTermC, eq,
          Bool.false_eq_true, ↓reduceIte, and_true, true_and] at * <;> simp_all
      · cases h : g.product k cs.length <;> simp [meetTermC, h, sat]
  | .test g, .test k => by
      cases g <;> cases k <;> try (simp [meetTermC, satTermC_mkAllOf, satTermCAll]; done)
      cases t <;> simp [meetTermC, satTermC, TermTest.eval, Term.outside, TermConstraint.outside]
  | .test g, .listOf e l | .listOf e l, .test g
  | .test g, .intVal e | .intVal e, .test g => by
      cases g with
      | outside => cases t <;> simp [meetTermC, satTermC, TermTest.eval, Term.outside]
      | compare => simp [meetTermC, satTermC_mkAllOf, satTermCAll]
  -- eqConst vs eqConst
  | .eqConst t₁, .eqConst t₂ => by
      simp only [meetTermC, satTermC]
      by_cases h : t₁ == t₂
      · have heq : t₁ = t₂ := _root_.beq_iff_eq.mp h
        subst heq; simp [satTermC]
      · simp only [h, Bool.false_eq_true, ↓reduceIte]
        constructor
        · rintro ⟨rfl, rfl⟩; exact h (_root_.beq_iff_eq.mpr rfl)
        · exact False.elim
  -- eqConst vs base
  | .eqConst (.ctor d₁ n₁ ts), .base d₂ n₂ => by
      simp only [meetTermC, satTermC]
      by_cases h : d₁ == d₂ && n₁ == n₂
      · simp only [h, ↓reduceIte, satTermC]
        simp only [Bool.and_eq_true, _root_.beq_iff_eq] at h
        rcases h with ⟨rfl, rfl⟩
        exact ⟨fun ⟨h1, _⟩ => h1, fun h1 => ⟨h1, ⟨ts, h1⟩⟩⟩
      · simp only [h, Bool.false_eq_true, ↓reduceIte]
        constructor
        · rintro ⟨rfl, ⟨ps, hp⟩⟩
          injection hp with hd hn _
          exact h (by simp [hd, hn])
        · exact False.elim
  | .base d₂ n₂, .eqConst (.ctor d₁ n₁ ts) => by
      simp only [meetTermC, satTermC]
      by_cases h : d₁ == d₂ && n₁ == n₂
      · simp only [h, ↓reduceIte, satTermC]
        simp only [Bool.and_eq_true, _root_.beq_iff_eq] at h
        rcases h with ⟨rfl, rfl⟩
        exact ⟨fun ⟨_, h2⟩ => h2, fun h2 => ⟨⟨ts, h2⟩, h2⟩⟩
      · simp only [h, Bool.false_eq_true, ↓reduceIte]
        constructor
        · rintro ⟨⟨ps, hp⟩, rfl⟩
          injection hp with hd hn _
          exact h (by simp [hd, hn])
        · exact False.elim
  | .eqConst (.atom _), .base _ _ => by
      simp only [meetTermC, satTermC]; exact ⟨fun ⟨h1, ⟨_, h2⟩⟩ => (by rw [h1] at h2; cases h2), False.elim⟩
  | .eqConst (.list _), .base _ _ => by
      simp only [meetTermC, satTermC]; exact ⟨fun ⟨h1, ⟨_, h2⟩⟩ => (by rw [h1] at h2; cases h2), False.elim⟩
  | .eqConst (.dict _), .base _ _ => by
      simp only [meetTermC, satTermC]; exact ⟨fun ⟨h1, ⟨_, h2⟩⟩ => (by rw [h1] at h2; cases h2), False.elim⟩
  | .eqConst (.affine _), .base _ _ => by
      simp only [meetTermC, satTermC]; exact ⟨fun ⟨h1, ⟨_, h2⟩⟩ => (by rw [h1] at h2; cases h2), False.elim⟩
  | .eqConst (.intSet _), .base _ _ => by
      simp only [meetTermC, satTermC]; exact ⟨fun ⟨h1, ⟨_, h2⟩⟩ => (by rw [h1] at h2; cases h2), False.elim⟩
  | .base _ _, .eqConst (.atom _) => by
      simp only [meetTermC, satTermC]; exact ⟨fun ⟨⟨_, h2⟩, h1⟩ => (by rw [h1] at h2; cases h2), False.elim⟩
  | .base _ _, .eqConst (.list _) => by
      simp only [meetTermC, satTermC]; exact ⟨fun ⟨⟨_, h2⟩, h1⟩ => (by rw [h1] at h2; cases h2), False.elim⟩
  | .base _ _, .eqConst (.dict _) => by
      simp only [meetTermC, satTermC]; exact ⟨fun ⟨⟨_, h2⟩, h1⟩ => (by rw [h1] at h2; cases h2), False.elim⟩
  | .base _ _, .eqConst (.affine _) => by
      simp only [meetTermC, satTermC]; exact ⟨fun ⟨⟨_, h2⟩, h1⟩ => (by rw [h1] at h2; cases h2), False.elim⟩
  | .base _ _, .eqConst (.intSet _) => by
      simp only [meetTermC, satTermC]; exact ⟨fun ⟨⟨_, h2⟩, h1⟩ => (by rw [h1] at h2; cases h2), False.elim⟩
  | .eqConst v, .product k ps | .product k ps, .eqConst v => by
      simp only [meetTermC]
      cases hv : k.unpack v with
      | none =>
        simp only [satTermC]
        grind
      | some ts =>
        have := TermHead.sizeOf_unpack hv
        cases ht : k.unpack t with
        | none =>
          have ne : t ≠ v := fun h => by subst t; simp [hv] at ht
          cases hm : meetConstParams ts ps <;> simp [hm, satTermC, ht, ne]
        | some xs =>
          have eq : t = v ↔ xs = ts := by
            rw [TermHead.unpack_iff.mp ht, TermHead.unpack_iff.mp hv]
            simp
          have ih := meetConstParams_spec ρ xs ts ps
          cases hm : meetConstParams ts ps <;>
            simpa [hm, satTermC, ht, eq, and_comm] using ih
  -- eqConst vs listOf
  | .eqConst (.list ts), .listOf elemC len? => by
      unfold meetTermC
      cases hm : meetConstListOf ts elemC with
      | none =>
          constructor
          · rintro ⟨h1, h2⟩
            simp only [satTermC] at h1; subst h1
            unfold satTermC at h2; dsimp only at h2
            exact meetConstListOf_none ρ ts elemC hm h2.1
          · exact False.elim
      | some _ =>
          cases len? with
          | none => simp [satTermC, satTermCAll]
          | some le =>
              cases le with
              | const k =>
                  by_cases hk : (ts.length : Int) == k
                  · simp [hk, satTermC, satTermCAll]
                  · simp only [hk, Bool.false_eq_true, ↓reduceIte]
                    constructor
                    · rintro ⟨h1, h2⟩
                      simp only [satTermC] at h1; subst h1
                      unfold satTermC at h2; dsimp only [IntExpr.eval] at h2
                      exact hk (_root_.beq_iff_eq.mpr h2.2)
                    · exact False.elim
              | var _ | add _ _ | sub _ _ | mul _ _ | floorDiv _ _ | ceilDiv _ _ | mod _ _ =>
                  simp [satTermC, satTermCAll]
  | .listOf elemC len?, .eqConst (.list ts) => by
      unfold meetTermC
      cases hm : meetConstListOf ts elemC with
      | none =>
          constructor
          · rintro ⟨h2, h1⟩
            simp only [satTermC] at h1; subst h1
            unfold satTermC at h2; dsimp only at h2
            exact meetConstListOf_none ρ ts elemC hm h2.1
          · exact False.elim
      | some _ =>
          cases len? with
          | none => simp [satTermC, satTermCAll]
          | some le =>
              cases le with
              | const k =>
                  by_cases hk : (ts.length : Int) == k
                  · simp [hk, satTermC, satTermCAll]
                  · simp only [hk, Bool.false_eq_true, ↓reduceIte]
                    constructor
                    · rintro ⟨h2, h1⟩
                      simp only [satTermC] at h1; subst h1
                      unfold satTermC at h2; dsimp only [IntExpr.eval] at h2
                      exact hk (_root_.beq_iff_eq.mpr h2.2)
                    · exact False.elim
              | var _ | add _ _ | sub _ _ | mul _ _ | floorDiv _ _ | ceilDiv _ _ | mod _ _ =>
                  simp [satTermC, satTermCAll]
  | .eqConst (.atom _), .listOf _ _ => by
      simp only [meetTermC]; exact ⟨fun ⟨h1, h2⟩ => (by simp only [satTermC] at h1; subst h1; simp only [satTermC] at h2), False.elim⟩
  | .eqConst (.ctor _ _ _), .listOf _ _ => by
      simp only [meetTermC]; exact ⟨fun ⟨h1, h2⟩ => (by simp only [satTermC] at h1; subst h1; simp only [satTermC] at h2), False.elim⟩
  | .eqConst (.dict _), .listOf _ _ => by
      simp only [meetTermC]; exact ⟨fun ⟨h1, h2⟩ => (by simp only [satTermC] at h1; subst h1; simp only [satTermC] at h2), False.elim⟩
  | .eqConst (.affine _), .listOf _ _ => by
      simp only [meetTermC]; exact ⟨fun ⟨h1, h2⟩ => (by simp only [satTermC] at h1; subst h1; simp only [satTermC] at h2), False.elim⟩
  | .eqConst (.intSet _), .listOf _ _ => by
      simp only [meetTermC]; exact ⟨fun ⟨h1, h2⟩ => (by simp only [satTermC] at h1; subst h1; simp only [satTermC] at h2), False.elim⟩
  | .listOf _ _, .eqConst (.atom _) => by
      simp only [meetTermC]; exact ⟨fun ⟨h2, h1⟩ => (by simp only [satTermC] at h1; subst h1; simp only [satTermC] at h2), False.elim⟩
  | .listOf _ _, .eqConst (.ctor _ _ _) => by
      simp only [meetTermC]; exact ⟨fun ⟨h2, h1⟩ => (by simp only [satTermC] at h1; subst h1; simp only [satTermC] at h2), False.elim⟩
  | .listOf _ _, .eqConst (.dict _) => by
      simp only [meetTermC]; exact ⟨fun ⟨h2, h1⟩ => (by simp only [satTermC] at h1; subst h1; simp only [satTermC] at h2), False.elim⟩
  | .listOf _ _, .eqConst (.affine _) => by
      simp only [meetTermC]; exact ⟨fun ⟨h2, h1⟩ => (by simp only [satTermC] at h1; subst h1; simp only [satTermC] at h2), False.elim⟩
  | .listOf _ _, .eqConst (.intSet _) => by
      simp only [meetTermC]; exact ⟨fun ⟨h2, h1⟩ => (by simp only [satTermC] at h1; subst h1; simp only [satTermC] at h2), False.elim⟩
  -- eqConst vs intVal
  | .eqConst (.atom (.int k)), .intVal (.const k₂) => by
      simp only [meetTermC, satTermC, IntExpr.eval]
      by_cases h : k == k₂
      · have heq : k = k₂ := _root_.beq_iff_eq.mp h; subst heq; simp [satTermC]
      · simp only [h, Bool.false_eq_true, ↓reduceIte]
        constructor
        · rintro ⟨rfl, h2⟩; injection h2 with ha; injection ha with hk; exact h (_root_.beq_iff_eq.mpr hk)
        · exact False.elim
  | .intVal (.const k₂), .eqConst (.atom (.int k)) => by
      simp only [meetTermC, satTermC, IntExpr.eval]
      by_cases h : k == k₂
      · have heq : k = k₂ := _root_.beq_iff_eq.mp h; subst heq; simp [satTermC]
      · simp only [h, Bool.false_eq_true, ↓reduceIte]
        constructor
        · rintro ⟨h2, rfl⟩; injection h2 with ha; injection ha with hk; exact h (_root_.beq_iff_eq.mpr hk)
        · exact False.elim
  | .eqConst (.atom (.int k)), .intVal (.var v) => by simp [meetTermC, satTermC, satTermCAll]
  | .eqConst (.atom (.int k)), .intVal (.add a b) => by simp [meetTermC, satTermC, satTermCAll]
  | .eqConst (.atom (.int k)), .intVal (.sub a b) => by simp [meetTermC, satTermC, satTermCAll]
  | .eqConst (.atom (.int k)), .intVal (.mul a b) => by simp [meetTermC, satTermC, satTermCAll]
  | .eqConst (.atom (.int k)), .intVal (.floorDiv a d) => by simp [meetTermC, satTermC, satTermCAll]
  | .eqConst (.atom (.int k)), .intVal (.ceilDiv a d) => by simp [meetTermC, satTermC, satTermCAll]
  | .eqConst (.atom (.int k)), .intVal (.mod a d) => by simp [meetTermC, satTermC, satTermCAll]
  | .intVal (.var v), .eqConst (.atom (.int k)) => by simp [meetTermC, satTermC, satTermCAll]
  | .intVal (.add a b), .eqConst (.atom (.int k)) => by simp [meetTermC, satTermC, satTermCAll]
  | .intVal (.sub a b), .eqConst (.atom (.int k)) => by simp [meetTermC, satTermC, satTermCAll]
  | .intVal (.mul a b), .eqConst (.atom (.int k)) => by simp [meetTermC, satTermC, satTermCAll]
  | .intVal (.floorDiv a d), .eqConst (.atom (.int k)) => by simp [meetTermC, satTermC, satTermCAll]
  | .intVal (.ceilDiv a d), .eqConst (.atom (.int k)) => by simp [meetTermC, satTermC, satTermCAll]
  | .intVal (.mod a d), .eqConst (.atom (.int k)) => by simp [meetTermC, satTermC, satTermCAll]
  | .eqConst (.atom (.bool _)), .intVal _ => by
      simp only [meetTermC, satTermC]; exact ⟨fun ⟨h1, h2⟩ => (by rw [h1] at h2; cases h2), False.elim⟩
  | .eqConst (.atom (.str _)), .intVal _ => by
      simp only [meetTermC, satTermC]; exact ⟨fun ⟨h1, h2⟩ => (by rw [h1] at h2; cases h2), False.elim⟩
  | .eqConst (.atom (.symRef _)), .intVal _ => by
      simp only [meetTermC, satTermC]; exact ⟨fun ⟨h1, h2⟩ => (by rw [h1] at h2; cases h2), False.elim⟩
  | .eqConst (.atom .unit), .intVal _ => by
      simp only [meetTermC, satTermC]; exact ⟨fun ⟨h1, h2⟩ => (by rw [h1] at h2; cases h2), False.elim⟩
  | .eqConst (.atom .dynDim), .intVal _ => by
      simp only [meetTermC, satTermC]; exact ⟨fun ⟨h1, h2⟩ => (by rw [h1] at h2; cases h2), False.elim⟩
  | .eqConst (.ctor _ _ _), .intVal _ => by
      simp only [meetTermC, satTermC]; exact ⟨fun ⟨h1, h2⟩ => (by rw [h1] at h2; cases h2), False.elim⟩
  | .eqConst (.list _), .intVal _ => by
      simp only [meetTermC, satTermC]; exact ⟨fun ⟨h1, h2⟩ => (by rw [h1] at h2; cases h2), False.elim⟩
  | .eqConst (.dict _), .intVal _ => by
      simp only [meetTermC, satTermC]; exact ⟨fun ⟨h1, h2⟩ => (by rw [h1] at h2; cases h2), False.elim⟩
  | .eqConst (.affine _), .intVal _ => by
      simp only [meetTermC, satTermC]; exact ⟨fun ⟨h1, h2⟩ => (by rw [h1] at h2; cases h2), False.elim⟩
  | .eqConst (.intSet _), .intVal _ => by
      simp only [meetTermC, satTermC]; exact ⟨fun ⟨h1, h2⟩ => (by rw [h1] at h2; cases h2), False.elim⟩
  | .intVal _, .eqConst (.atom (.bool _)) => by
      simp only [meetTermC, satTermC]; exact ⟨fun ⟨h2, h1⟩ => (by rw [h1] at h2; cases h2), False.elim⟩
  | .intVal _, .eqConst (.atom (.str _)) => by
      simp only [meetTermC, satTermC]; exact ⟨fun ⟨h2, h1⟩ => (by rw [h1] at h2; cases h2), False.elim⟩
  | .intVal _, .eqConst (.atom (.symRef _)) => by
      simp only [meetTermC, satTermC]; exact ⟨fun ⟨h2, h1⟩ => (by rw [h1] at h2; cases h2), False.elim⟩
  | .intVal _, .eqConst (.atom .unit) => by
      simp only [meetTermC, satTermC]; exact ⟨fun ⟨h2, h1⟩ => (by rw [h1] at h2; cases h2), False.elim⟩
  | .intVal _, .eqConst (.atom .dynDim) => by
      simp only [meetTermC, satTermC]; exact ⟨fun ⟨h2, h1⟩ => (by rw [h1] at h2; cases h2), False.elim⟩
  | .intVal _, .eqConst (.ctor _ _ _) => by
      simp only [meetTermC, satTermC]; exact ⟨fun ⟨h2, h1⟩ => (by rw [h1] at h2; cases h2), False.elim⟩
  | .intVal _, .eqConst (.list _) => by
      simp only [meetTermC, satTermC]; exact ⟨fun ⟨h2, h1⟩ => (by rw [h1] at h2; cases h2), False.elim⟩
  | .intVal _, .eqConst (.dict _) => by
      simp only [meetTermC, satTermC]; exact ⟨fun ⟨h2, h1⟩ => (by rw [h1] at h2; cases h2), False.elim⟩
  | .intVal _, .eqConst (.affine _) => by
      simp only [meetTermC, satTermC]; exact ⟨fun ⟨h2, h1⟩ => (by rw [h1] at h2; cases h2), False.elim⟩
  | .intVal _, .eqConst (.intSet _) => by
      simp only [meetTermC, satTermC]; exact ⟨fun ⟨h2, h1⟩ => (by rw [h1] at h2; cases h2), False.elim⟩
  -- base vs base / param
  | .base d₁ n₁, .base d₂ n₂ => by
      simp only [meetTermC, satTermC]
      by_cases h : d₁ == d₂ && n₁ == n₂
      · simp only [h, ↓reduceIte, satTermC]
        simp only [Bool.and_eq_true, _root_.beq_iff_eq] at h
        rcases h with ⟨rfl, rfl⟩
        exact ⟨fun ⟨a, _⟩ => a, fun a => ⟨a, a⟩⟩
      · simp only [h, Bool.false_eq_true, ↓reduceIte]
        constructor
        · rintro ⟨⟨ps₁, hp₁⟩, ⟨ps₂, hp₂⟩⟩
          rw [hp₁] at hp₂; injection hp₂ with hd hn _; exact h (by simp [hd, hn])
        · exact False.elim
  | .base d n, .product k ps | .product k ps, .base d n => by
      have spec : satTermC ρ t (.product k ps) → (satTermC ρ t (.base d n) ↔ k = .ctor d n) := by
        intro sat
        obtain ⟨ts, rfl, _⟩ := (satTermC_product ..).mp sat
        cases k <;> simp [satTermC, TermHead.pack]
      by_cases h : satTermC ρ t (.product k ps)
      · by_cases eq : k = .ctor d n <;> simp [meetTermC, spec h, h, eq]
      · cases eq : k == TermHead.ctor d n <;> simp [meetTermC, eq, h]
  | .product k ps, .product l qs => by
      by_cases eq : k = l
      · subst l
        cases ht : k.unpack t with
        | none => cases hm : meetTermCParams ps qs <;> simp [meetTermC, hm, satTermC, ht]
        | some ts =>
          have ih := meetTermCParams_spec ρ ts ps qs
          cases hm : meetTermCParams ps qs <;> simpa [meetTermC, hm, satTermC, ht] using ih
      · simp only [meetTermC, beq_iff_eq, eq, ↓reduceIte, satTermC_product]
        constructor
        · rintro ⟨⟨_, rfl, _⟩, ⟨_, he, _⟩⟩
          exact eq (TermHead.pack_inj.mp he).1
        · exact False.elim
  -- Disjoint structural heads
  | .base _ _, .listOf _ _ => by cases t <;> simp [meetTermC, satTermC]
  | .base _ _, .intVal _ => by cases t <;> simp [meetTermC, satTermC]
  | .param _ _ _, .listOf _ _ => by cases t <;> simp [meetTermC, TermConstraint.param, satTermC, TermHead.unpack]
  | .product k _, .intVal _ => by cases k <;> cases t <;> simp [meetTermC, satTermC, TermHead.unpack]
  | .listOf _ _, .base _ _ => by cases t <;> simp [meetTermC, satTermC]
  | .listOf _ _, .param _ _ _ => by cases t <;> simp [meetTermC, TermConstraint.param, satTermC, TermHead.unpack]
  | .listOf _ _, .intVal _ => by cases t <;> simp [meetTermC, satTermC]
  | .intVal _, .base _ _ => by cases t <;> simp [meetTermC, satTermC]
  | .intVal _, .product k _ => by cases k <;> cases t <;> simp [meetTermC, satTermC, TermHead.unpack]
  | .intVal _, .listOf _ _ => by cases t <;> simp [meetTermC, satTermC]
  | .items ps, .listOf e l | .listOf e l, .items ps => by
      simp [meetTermC, TermConstraint.items, satTermC_mkAllOf, satTermCAll]
  -- listOf vs listOf
  | .listOf e₁ len₁?, .listOf e₂ len₂? => by
      unfold meetTermC; dsimp only
      have helem : ∀ ts, (satTermCListOf ρ ts e₁ ∧ satTermCListOf ρ ts e₂) ↔
          satTermCListOf ρ ts (match meetTermC e₁ e₂ with | some m => m | none => .anyOf []) := by
        cases hm : meetTermC e₁ e₂ with
        | some m =>
            exact satTermCListOf_and ρ e₁ e₂ m fun x => by
              have h := meetTermC_spec ρ x e₁ e₂; rw [hm] at h; exact h
        | none =>
            exact satTermCListOf_empty_iff ρ e₁ e₂ fun x => by
              have h := meetTermC_spec ρ x e₁ e₂; rw [hm] at h; exact h.mp
      cases len₁? with
      | none =>
          cases t with
          | list ts =>
              unfold satTermC; dsimp only
              have hts := helem ts
              cases len₂? with
              | none =>
                  dsimp only
                  exact ⟨fun ⟨⟨a, _⟩, ⟨b, _⟩⟩ => ⟨hts.mp ⟨a, b⟩, trivial⟩,
                         fun ⟨m, _⟩ => let ⟨a, b⟩ := hts.mpr m; ⟨⟨a, trivial⟩, ⟨b, trivial⟩⟩⟩
              | some l2 =>
                  dsimp only
                  exact ⟨fun ⟨⟨a, _⟩, ⟨b, hl⟩⟩ => ⟨hts.mp ⟨a, b⟩, hl⟩,
                         fun ⟨m, hl⟩ => let ⟨a, b⟩ := hts.mpr m; ⟨⟨a, trivial⟩, ⟨b, hl⟩⟩⟩
          | _ => unfold satTermC; exact ⟨fun ⟨h, _⟩ => h, fun h => ⟨h, h⟩⟩
      | some l1 =>
          cases len₂? with
          | none =>
              cases t with
              | list ts =>
                  unfold satTermC; dsimp only
                  have hts := helem ts
                  exact ⟨fun ⟨⟨a, hl⟩, ⟨b, _⟩⟩ => ⟨hts.mp ⟨a, b⟩, hl⟩,
                         fun ⟨m, hl⟩ => let ⟨a, b⟩ := hts.mpr m; ⟨⟨a, hl⟩, ⟨b, trivial⟩⟩⟩
              | _ => unfold satTermC; exact ⟨fun ⟨h, _⟩ => h, fun h => ⟨h, h⟩⟩
          | some l2 =>
              by_cases hl : l1 == l2
              · simp only [hl, ↓reduceIte]
                have heq : l1 = l2 := _root_.beq_iff_eq.mp hl
                subst heq
                cases t with
                | list ts =>
                    unfold satTermC; dsimp only
                    have hts := helem ts
                    exact ⟨fun ⟨⟨a, hlen⟩, ⟨b, _⟩⟩ => ⟨hts.mp ⟨a, b⟩, hlen⟩,
                           fun ⟨m, hlen⟩ => let ⟨a, b⟩ := hts.mpr m; ⟨⟨a, hlen⟩, ⟨b, hlen⟩⟩⟩
                | _ => unfold satTermC; exact ⟨fun ⟨h, _⟩ => h, fun h => ⟨h, h⟩⟩
              · simp only [hl, Bool.false_eq_true, ↓reduceIte]
                cases l1 <;> cases l2 <;> try (simp [satTermC, satTermCAll]; done)
                rename_i k1 k2
                by_cases hk : k1 == k2
                · exfalso; exact hl (_root_.beq_iff_eq.mpr (congrArg IntExpr.const (_root_.beq_iff_eq.mp hk)))
                · simp only [hk, Bool.false_eq_true, ↓reduceIte]
                  cases t with
                  | list ts =>
                      unfold satTermC; dsimp only [IntExpr.eval]
                      constructor
                      · rintro ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
                        exact hk (_root_.beq_iff_eq.mpr (h1.symm.trans h2))
                      · exact False.elim
                  | _ => unfold satTermC; exact ⟨fun ⟨h, _⟩ => h, False.elim⟩
  -- intVal vs intVal
  | .intVal e₁, .intVal e₂ => by
      unfold meetTermC
      by_cases he : e₁ == e₂
      · have heq : e₁ = e₂ := _root_.beq_iff_eq.mp he; subst heq; simp [satTermC]
      · simp only [he, Bool.false_eq_true, ↓reduceIte]
        cases e₁ <;> cases e₂ <;> try (simp [satTermC, satTermCAll]; done)
        rename_i k1 k2
        by_cases hk : k1 == k2
        · exfalso; exact he (_root_.beq_iff_eq.mpr (congrArg IntExpr.const (_root_.beq_iff_eq.mp hk)))
        · simp only [hk, Bool.false_eq_true, ↓reduceIte, satTermC, IntExpr.eval]
          constructor
          · rintro ⟨rfl, h2⟩; injection h2 with ha; injection ha with heq
            exact hk (_root_.beq_iff_eq.mpr heq)
          · exact False.elim
termination_by c₁ c₂ => sizeOf c₁ + sizeOf c₂

theorem meetTermCParams_spec (ρ : Env) :
    ∀ (ts : List Term) (pcs₁ pcs₂ : List TermConstraint),
      (satTermCParams ρ ts pcs₁ ∧ satTermCParams ρ ts pcs₂) ↔
      match meetTermCParams pcs₁ pcs₂ with
      | some ms => satTermCParams ρ ts ms
      | none    => False
  | [], [], [] => by simp [meetTermCParams, satTermCParams]
  | t :: ts, p₁ :: ps₁, p₂ :: ps₂ => by
      simp only [meetTermCParams, satTermCParams]
      have h1 := meetTermC_spec ρ t p₁ p₂
      have h2 := meetTermCParams_spec ρ ts ps₁ ps₂
      cases hm1 : meetTermC p₁ p₂ with
      | none =>
          rw [hm1] at h1
          exact ⟨fun ⟨⟨a1, _⟩, ⟨b1, _⟩⟩ => h1.mp ⟨a1, b1⟩, False.elim⟩
      | some m =>
          rw [hm1] at h1
          cases hm2 : meetTermCParams ps₁ ps₂ with
          | none =>
              rw [hm2] at h2
              exact ⟨fun ⟨⟨_, a2⟩, ⟨_, b2⟩⟩ => h2.mp ⟨a2, b2⟩, False.elim⟩
          | some ms =>
              rw [hm2] at h2
              simp only [satTermCParams]
              exact ⟨fun ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ => ⟨h1.mp ⟨a1, b1⟩, h2.mp ⟨a2, b2⟩⟩,
                     fun ⟨m1, m2⟩ =>
                       let ⟨a1, b1⟩ := h1.mpr m1
                       let ⟨a2, b2⟩ := h2.mpr m2
                       ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩⟩
  | [], _ :: _, _ => by
      simp only [satTermCParams, false_and]
      cases hm : meetTermCParams (_ :: _) _ with
      | none => exact Iff.rfl
      | some ms =>
          cases ms with
          | nil =>
              exfalso
              rename_i p0 ps0 pcs2
              cases pcs2 with
              | nil => simp [meetTermCParams] at hm
              | cons q0 qs0 =>
                  simp only [meetTermCParams] at hm
                  cases h1 : meetTermC p0 q0 <;> cases h2 : meetTermCParams ps0 qs0 <;> simp [h1, h2] at hm
          | cons _ _ => simp [satTermCParams]
  | [], [], _ :: _ => by simp [meetTermCParams, satTermCParams]
  | _ :: _, [], _ => by
      simp only [satTermCParams, false_and]
      cases hm : meetTermCParams [] _ with
      | none => exact Iff.rfl
      | some ms =>
          rename_i pcs2
          cases pcs2 with
          | nil => simp [meetTermCParams] at hm; subst hm; simp [satTermCParams]
          | cons _ _ => simp [meetTermCParams] at hm
  | _ :: _, _ :: _, [] => by simp [meetTermCParams, satTermCParams]
termination_by _ pcs₁ pcs₂ => sizeOf pcs₁ + sizeOf pcs₂

theorem meetConstParams_spec (ρ : Env) :
    ∀ (ts' ts : List Term) (pcs : List TermConstraint),
      (ts' = ts ∧ satTermCParams ρ ts' pcs) ↔
      match meetConstParams ts pcs with
      | some ms => satTermCParams ρ ts' ms
      | none    => False
  | [], [], [] => by simp [meetConstParams, satTermCParams]
  | t' :: ts', t :: ts, p :: pcs => by
      simp only [meetConstParams, satTermCParams, List.cons.injEq]
      have h1 := meetTermC_spec ρ t' (.eqConst t) p
      simp only [satTermC] at h1
      have h2 := meetConstParams_spec ρ ts' ts pcs
      cases hm1 : meetTermC (.eqConst t) p with
      | none =>
          rw [hm1] at h1
          exact ⟨fun ⟨⟨ht, _⟩, ⟨hp, _⟩⟩ => h1.mp ⟨ht, hp⟩, False.elim⟩
      | some m =>
          rw [hm1] at h1
          cases hm2 : meetConstParams ts pcs with
          | none =>
              rw [hm2] at h2
              exact ⟨fun ⟨⟨_, hts⟩, ⟨_, hps⟩⟩ => h2.mp ⟨hts, hps⟩, False.elim⟩
          | some ms =>
              rw [hm2] at h2
              simp only [satTermCParams]
              exact ⟨fun ⟨⟨ht, hts⟩, ⟨hp, hps⟩⟩ => ⟨h1.mp ⟨ht, hp⟩, h2.mp ⟨hts, hps⟩⟩,
                     fun ⟨m1, m2⟩ =>
                       let ⟨ht, hp⟩ := h1.mpr m1
                       let ⟨hts, hps⟩ := h2.mpr m2
                       ⟨⟨ht, hts⟩, ⟨hp, hps⟩⟩⟩
  | [], _ :: _, _ => by
      simp only [reduceCtorEq, false_and]
      cases hm : meetConstParams (_ :: _) _ with
      | none => exact Iff.rfl
      | some ms =>
          cases ms with
          | nil =>
              exfalso
              rename_i t₀ ts₀ pcs₀
              cases pcs₀ with
              | nil => simp [meetConstParams] at hm
              | cons p₀ ps₀ =>
                  simp only [meetConstParams] at hm
                  cases h1 : meetTermC (.eqConst t₀) p₀ <;> cases h2 : meetConstParams ts₀ ps₀ <;> simp [h1, h2] at hm
          | cons _ _ => simp [satTermCParams]
  | _ :: _, [], _ => by
      simp only [List.cons_ne_nil, false_and]
      cases hm : meetConstParams [] _ with
      | none => exact Iff.rfl
      | some ms =>
          rename_i pcs₀
          cases pcs₀ with
          | nil => simp [meetConstParams] at hm; subst hm; simp [satTermCParams]
          | cons _ _ => simp [meetConstParams] at hm
  | [], [], _ :: _ => by simp [meetConstParams, satTermCParams]
  | _ :: _, _ :: _, [] => by simp [meetConstParams, satTermCParams]
termination_by _ ts pcs => sizeOf ts + sizeOf pcs + 1

theorem meetConstListOf_none (ρ : Env) :
    ∀ (ts : List Term) (elemC : TermConstraint),
      meetConstListOf ts elemC = none → ¬ satTermCListOf ρ ts elemC
  | [], _, h => by simp [meetConstListOf] at h
  | t :: ts, elemC, h => by
      simp only [meetConstListOf] at h
      intro hlist
      simp only [satTermCListOf] at hlist
      rcases hlist with ⟨h1, h2⟩
      have hs := meetTermC_spec ρ t (.eqConst t) elemC
      simp only [satTermC, true_and] at hs
      cases hm1 : meetTermC (.eqConst t) elemC with
      | none => rw [hm1] at hs; exact hs.mp h1
      | some _ =>
          rw [hm1] at h
          cases hm2 : meetConstListOf ts elemC with
          | none => exact meetConstListOf_none ρ ts elemC hm2 h2
          | some _ => rw [hm2] at h; cases h
termination_by ts elemC => sizeOf ts + sizeOf elemC + 1

theorem meetAnyLeft_spec (ρ : Env) (t : Term) :
    ∀ (cs : List TermConstraint) (c : TermConstraint),
      (satTermCAny ρ t cs ∧ satTermC ρ t c) ↔ satTermCAny ρ t (meetAnyLeft cs c)
  | [], _ => by simp [meetAnyLeft, satTermCAny]
  | x :: xs, c => by
      simp only [meetAnyLeft, satTermCAny]
      have h1 := meetTermC_spec ρ t x c
      have h2 := meetAnyLeft_spec ρ t xs c
      cases hm : meetTermC x c with
      | none =>
          rw [hm] at h1
          exact ⟨fun ⟨hx, hc⟩ => hx.elim (fun h => False.elim (h1.mp ⟨h, hc⟩)) (fun h => h2.mp ⟨h, hc⟩),
                 fun hr => let ⟨hxs, hc⟩ := h2.mpr hr; ⟨Or.inr hxs, hc⟩⟩
      | some m =>
          rw [hm] at h1
          simp only [satTermCAny]
          exact ⟨fun ⟨hx, hc⟩ => hx.elim (fun h => Or.inl (h1.mp ⟨h, hc⟩)) (fun h => Or.inr (h2.mp ⟨h, hc⟩)),
                 fun hr => hr.elim
                   (fun h => let ⟨hx, hc⟩ := h1.mpr h; ⟨Or.inl hx, hc⟩)
                   (fun h => let ⟨hxs, hc⟩ := h2.mpr h; ⟨Or.inr hxs, hc⟩)⟩
termination_by cs c => sizeOf cs + sizeOf c

theorem meetAnyRight_spec (ρ : Env) (t : Term) :
    ∀ (c : TermConstraint) (cs : List TermConstraint),
      (satTermC ρ t c ∧ satTermCAny ρ t cs) ↔ satTermCAny ρ t (meetAnyRight c cs)
  | _, [] => by simp [meetAnyRight, satTermCAny]
  | c, x :: xs => by
      simp only [meetAnyRight, satTermCAny]
      have h1 := meetTermC_spec ρ t c x
      have h2 := meetAnyRight_spec ρ t c xs
      cases hm : meetTermC c x with
      | none =>
          rw [hm] at h1
          exact ⟨fun ⟨hc, hx⟩ => hx.elim (fun h => False.elim (h1.mp ⟨hc, h⟩)) (fun h => h2.mp ⟨hc, h⟩),
                 fun hr => let ⟨hc, hxs⟩ := h2.mpr hr; ⟨hc, Or.inr hxs⟩⟩
      | some m =>
          rw [hm] at h1
          simp only [satTermCAny]
          exact ⟨fun ⟨hc, hx⟩ => hx.elim (fun h => Or.inl (h1.mp ⟨hc, h⟩)) (fun h => Or.inr (h2.mp ⟨hc, h⟩)),
                 fun hr => hr.elim
                   (fun h => let ⟨hc, hx⟩ := h1.mpr h; ⟨hc, Or.inl hx⟩)
                   (fun h => let ⟨hc, hxs⟩ := h2.mpr h; ⟨hc, Or.inr hxs⟩)⟩
termination_by c cs => sizeOf c + sizeOf cs
end

end Essence
