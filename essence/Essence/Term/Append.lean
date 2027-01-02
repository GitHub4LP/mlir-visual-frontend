module

public import Essence.Term.Semantics

/-! Conjunction preserves acceptance and propagates rejection. -/

public section

namespace Essence

theorem Formula.accepts_not_rejects {𝒪 : ExtOracle} {ρ : Env} {Φ : Formula}
    (h : Φ.Accepts 𝒪 ρ) : ¬ Φ.Rejects 𝒪 ρ := by
  intro hr
  cases hr with
  | inl hnc => exact hnc h.1
  | inr hnf => rw [h.2] at hnf; cases hnf

theorem evalOpaques_append_true (𝒪 : ExtOracle) (ρ : Env) (l₁ l₂ : List OpaquePred) :
    evalOpaques 𝒪 ρ (l₁ ++ l₂) = some true ↔
    evalOpaques 𝒪 ρ l₁ = some true ∧ evalOpaques 𝒪 ρ l₂ = some true := by
  induction l₁ with
  | nil => simp [evalOpaques]
  | cons o rest ih =>
      simp only [List.cons_append, evalOpaques]
      cases h : o.eval 𝒪 ρ with
      | none =>
          constructor
          · intro h1
            cases h2 : evalOpaques 𝒪 ρ (rest ++ l₂) with
            | none => rw [h2] at h1; cases h1
            | some b => cases b <;> (rw [h2] at h1; cases h1)
          · rintro ⟨h1, _⟩
            cases h2 : evalOpaques 𝒪 ρ rest with
            | none => rw [h2] at h1; cases h1
            | some b => cases b <;> (rw [h2] at h1; cases h1)
      | some b =>
          cases b with
          | false => simp
          | true => exact ih

theorem evalOpaques_append_false (𝒪 : ExtOracle) (ρ : Env) (l₁ l₂ : List OpaquePred) :
    evalOpaques 𝒪 ρ (l₁ ++ l₂) = some false ↔
    evalOpaques 𝒪 ρ l₁ = some false ∨ evalOpaques 𝒪 ρ l₂ = some false := by
  induction l₁ with
  | nil => simp [evalOpaques]
  | cons o rest ih =>
      simp only [List.cons_append, evalOpaques]
      cases h : o.eval 𝒪 ρ with
      | none =>
          constructor
          · intro h1
            cases h2 : evalOpaques 𝒪 ρ (rest ++ l₂) with
            | none => rw [h2] at h1; cases h1
            | some b =>
                cases b with
                | true => rw [h2] at h1; cases h1
                | false =>
                    rcases ih.mp h2 with hr | hl2
                    · left; rw [hr]
                    · right; exact hl2
          · intro h1
            have hf : evalOpaques 𝒪 ρ (rest ++ l₂) = some false := by
              apply ih.mpr
              rcases h1 with hr | hl2
              · left
                cases h2 : evalOpaques 𝒪 ρ rest with
                | none => rw [h2] at hr; cases hr
                | some b => cases b with
                  | false => rfl
                  | true => rw [h2] at hr; cases hr
              · exact Or.inr hl2
            rw [hf]
      | some b =>
          cases b with
          | false => simp
          | true => exact ih

theorem Formula.append_accepts_iff (𝒪 : ExtOracle) (ρ : Env) (f₁ f₂ : Formula) :
    (f₁.append f₂).Accepts 𝒪 ρ ↔ f₁.Accepts 𝒪 ρ ∧ f₂.Accepts 𝒪 ρ := by
  simp only [Formula.Accepts, Formula.append, satCore, List.mem_append,
    evalOpaques_append_true]
  constructor
  · rintro ⟨hc, h1, h2⟩
    exact ⟨⟨fun c h => hc c (Or.inl h), h1⟩, ⟨fun c h => hc c (Or.inr h), h2⟩⟩
  · rintro ⟨⟨hc1, h1⟩, ⟨hc2, h2⟩⟩
    exact ⟨fun c h => h.elim (hc1 c) (hc2 c), h1, h2⟩

theorem Formula.append_rejects_iff (𝒪 : ExtOracle) (ρ : Env) (f₁ f₂ : Formula) :
    (f₁.append f₂).Rejects 𝒪 ρ ↔ f₁.Rejects 𝒪 ρ ∨ f₂.Rejects 𝒪 ρ := by
  simp only [Formula.Rejects, Formula.append, satCore, List.mem_append,
    evalOpaques_append_false]
  constructor
  · rintro (hnc | (h1 | h2))
    · by_cases hc1 : ∀ c ∈ f₁.core, satConstraint ρ c
      · right; left; intro hc2
        exact hnc (fun c h => h.elim (hc1 c) (hc2 c))
      · left; left; exact hc1
    · exact Or.inl (Or.inr h1)
    · exact Or.inr (Or.inr h2)
  · rintro ((h1 | h1) | (h2 | h2))
    · left; intro hall; exact h1 (fun c hc => hall c (Or.inl hc))
    · exact Or.inr (Or.inl h1)
    · left; intro hall; exact h2 (fun c hc => hall c (Or.inr hc))
    · exact Or.inr (Or.inr h2)

end Essence
