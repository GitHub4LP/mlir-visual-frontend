module

public import Essence.Unify.DiffLogic
public import Essence.Unify.Refine

/-! Iterate certified transformations on formulas while preserving their boundary. -/

public section

namespace Essence

structure CanonicalResult where
  formula   : Formula
  unsat     : Bool
  diffEdges : List DiffEdge
  deriving Repr

@[expose] def canonRound (ext : ExtVars) (Φ : Formula) : Formula × Bool :=
  let Φ1 := elimLoop ext (Φ.core.length + 16) Φ
  let core2 := unpackCore Φ1.core
  match mergeTermSats core2 with
  | none => (Φ1, true)
  | some core3 =>
      let core3b := refineCoreWithDoms core3
      let extra := propagateDerived core3b
      let Φ4 : Formula := ⟨core3b ++ extra, Φ1.opaques⟩
      let Φ5 := elimLoop ext (Φ4.core.length + 16) Φ4
      let core6 := unpackCore Φ5.core
      match mergeTermSats core6 with
      | none => (Φ5, true)
      | some core7 =>
          let core7b := refineCoreWithDoms core7
          let diff := closeDiffEdges (extractDiffEdges core7b)
          let uns := checkCoreContradiction core7b diff
          (⟨core7b, Φ5.opaques⟩, uns)

theorem canonRound_spec (ext : ExtVars) (Φ : Formula) :
    Formula.ExtEquiv ext Φ (canonRound ext Φ).1 ∧
    ((canonRound ext Φ).2 = true → ∀ ρ, ¬ satCore ρ (canonRound ext Φ).1.core) := by
  unfold canonRound
  dsimp only
  have h1 := elimLoop_extEquiv ext (Φ.core.length + 16) Φ
  generalize hΦ1 : elimLoop ext (Φ.core.length + 16) Φ = Φ1 at h1 ⊢
  cases hm1 : mergeTermSats (unpackCore Φ1.core) with
  | none =>
      refine ⟨h1, fun _ ρ hsat => ?_⟩
      have hspec := mergeTermSats_spec ρ (unpackCore Φ1.core)
      rw [hm1] at hspec
      exact hspec.mp ((satCore_unpackCore ρ Φ1.core).mpr hsat)
  | some core3 =>
      dsimp only
      have h13 : Formula.ExtEquiv ext Φ1 ⟨core3, Φ1.opaques⟩ := by
        refine Formula.ExtEquiv.of_satCore_iff ?_ rfl
        intro ρ
        have hm := mergeTermSats_spec ρ (unpackCore Φ1.core)
        rw [hm1] at hm
        exact (satCore_unpackCore ρ Φ1.core).symm.trans hm
      have h33b : Formula.ExtEquiv ext ⟨core3, Φ1.opaques⟩ ⟨refineCoreWithDoms core3, Φ1.opaques⟩ :=
        Formula.ExtEquiv.of_satCore_iff (fun ρ => (satCore_refineCoreWithDoms ρ core3).symm) rfl
      have h34 : Formula.ExtEquiv ext ⟨refineCoreWithDoms core3, Φ1.opaques⟩
          ⟨refineCoreWithDoms core3 ++ propagateDerived (refineCoreWithDoms core3), Φ1.opaques⟩ :=
        Formula.ExtEquiv.addImplied (fun ρ hsat => propagateDerived_sound ρ (refineCoreWithDoms core3) hsat)
      have h45 := elimLoop_extEquiv ext
        ((refineCoreWithDoms core3 ++ propagateDerived (refineCoreWithDoms core3)).length + 16)
        ⟨refineCoreWithDoms core3 ++ propagateDerived (refineCoreWithDoms core3), Φ1.opaques⟩
      generalize hΦ5 : elimLoop ext
        ((refineCoreWithDoms core3 ++ propagateDerived (refineCoreWithDoms core3)).length + 16)
        ⟨refineCoreWithDoms core3 ++ propagateDerived (refineCoreWithDoms core3), Φ1.opaques⟩ = Φ5 at h45 ⊢
      cases hm2 : mergeTermSats (unpackCore Φ5.core) with
      | none =>
          dsimp only
          refine ⟨h1.trans (h13.trans (h33b.trans (h34.trans h45))), fun _ ρ hsat => ?_⟩
          have hspec := mergeTermSats_spec ρ (unpackCore Φ5.core)
          rw [hm2] at hspec
          exact hspec.mp ((satCore_unpackCore ρ Φ5.core).mpr hsat)
      | some core7 =>
          dsimp only
          have h57 : Formula.ExtEquiv ext Φ5 ⟨core7, Φ5.opaques⟩ := by
            refine Formula.ExtEquiv.of_satCore_iff ?_ rfl
            intro ρ
            have hm := mergeTermSats_spec ρ (unpackCore Φ5.core)
            rw [hm2] at hm
            exact (satCore_unpackCore ρ Φ5.core).symm.trans hm
          have h77b : Formula.ExtEquiv ext ⟨core7, Φ5.opaques⟩ ⟨refineCoreWithDoms core7, Φ5.opaques⟩ :=
            Formula.ExtEquiv.of_satCore_iff (fun ρ => (satCore_refineCoreWithDoms ρ core7).symm) rfl
          refine ⟨h1.trans (h13.trans (h33b.trans (h34.trans (h45.trans (h57.trans h77b))))), ?_⟩
          intro huns ρ hsat
          have hcf := checkCoreContradiction_sound ρ (refineCoreWithDoms core7) hsat
          rw [huns] at hcf; cases hcf

@[expose] def canonLoop (ext : ExtVars) : Nat → Formula → Formula × Bool
  | 0, Φ => (Φ, false)
  | k + 1, Φ =>
      let (Φ', uns) := canonRound ext Φ
      if uns then (Φ', true)
      else if Φ'.core == Φ.core then (Φ', false)
      else canonLoop ext k Φ'

theorem canonLoop_spec (ext : ExtVars) :
    ∀ (k : Nat) (Φ : Formula),
      Formula.ExtEquiv ext Φ (canonLoop ext k Φ).1 ∧
      ((canonLoop ext k Φ).2 = true → ∀ ρ, ¬ satCore ρ (canonLoop ext k Φ).1.core)
  | 0, Φ => ⟨Formula.ExtEquiv.refl ext Φ, fun h => by cases h⟩
  | k + 1, Φ => by
      simp only [canonLoop]
      have ⟨heq, huns⟩ := canonRound_spec ext Φ
      cases hr : canonRound ext Φ with
      | mk Φ' uns =>
          rw [hr] at heq huns
          dsimp only at heq huns
          cases uns with
          | true => exact ⟨heq, huns⟩
          | false =>
              dsimp only
              by_cases hfix : Φ'.core == Φ.core
              · simp only [hfix, ↓reduceIte]
                exact ⟨heq, fun h => by cases h⟩
              · simp only [hfix, Bool.false_eq_true, ↓reduceIte]
                have ⟨heq2, huns2⟩ := canonLoop_spec ext k Φ'
                exact ⟨heq.trans heq2, huns2⟩

@[expose] def canonicalize (ext : ExtVars) (Φ : Formula) (rounds : Nat := 8) : CanonicalResult :=
  let (Φ', uns) := canonLoop ext rounds Φ
  let diff := closeDiffEdges (extractDiffEdges Φ'.core)
  let unsFinal := uns || checkCoreContradiction Φ'.core diff
  { formula := Φ', unsat := unsFinal, diffEdges := diff }

theorem canonicalize_extEquiv (ext : ExtVars) (Φ : Formula) (rounds : Nat := 8) :
    Formula.ExtEquiv ext Φ (canonicalize ext Φ rounds).formula :=
  (canonLoop_spec ext rounds Φ).1

/-- Private witnesses can change. A single normalized model agrees on
    every retained observation, even when some external calls are open. -/
theorem canonicalize_model (ext : ExtVars) (φ : Formula) (rounds : Nat)
    {ρ : Env} (sat : satCore ρ φ.core) :
    ∃ η, Env.agreeOnExt ext ρ η ∧ satCore η (canonicalize ext φ rounds).formula.core := by
  let oracle : ExtOracle := fun _ _ _ _ => some true
  have calls : evalOpaques oracle ρ φ.opaques = some true := by
    induction φ.opaques with
    | nil => rfl
    | cons _ _ ih => simp [evalOpaques, OpaquePred.eval, oracle, ih]
  obtain ⟨η, same, model, _⟩ := ((canonicalize_extEquiv ext φ rounds).1 oracle ρ).mp
    ⟨ρ, Env.agreeOnExt_refl _ _, sat, calls⟩
  exact ⟨η, same, model⟩

#print axioms canonicalize_model

theorem canonicalize_unsat_sound (ext : ExtVars) (Φ : Formula) (rounds : Nat := 8)
    (huns : (canonicalize ext Φ rounds).unsat = true) :
    ∀ ρ, ¬ satCore ρ (canonicalize ext Φ rounds).formula.core := by
  simp only [canonicalize, Bool.or_eq_true] at huns
  intro ρ hsat
  cases huns with
  | inl h1 => exact (canonLoop_spec ext rounds Φ).2 h1 ρ hsat
  | inr h2 =>
      have hcf := checkCoreContradiction_sound ρ (canonLoop ext rounds Φ).1.core hsat
      rw [h2] at hcf; cases hcf

theorem canonicalize_unsat_orig_no_accept (ext : ExtVars) (Φ : Formula) (rounds : Nat := 8)
    (huns : (canonicalize ext Φ rounds).unsat = true) :
    ∀ 𝒪 ρ, ¬ Φ.Accepts 𝒪 ρ := by
  intro 𝒪 ρ hacc
  have hex : Φ.ExistsAccepts ext 𝒪 ρ := ⟨ρ, Env.agreeOnExt_refl ext ρ, hacc⟩
  have hex' := ((canonicalize_extEquiv ext Φ rounds).1 𝒪 ρ).mp hex
  rcases hex' with ⟨ρ', _, hacc'⟩
  exact canonicalize_unsat_sound ext Φ rounds huns ρ' hacc'.1

theorem canonicalize_diffEdges_sound (ext : ExtVars) (Φ : Formula) (rounds : Nat := 8)
    (ρ : Env) (hsat : satCore ρ (canonicalize ext Φ rounds).formula.core) :
    ∀ e ∈ (canonicalize ext Φ rounds).diffEdges, diffEdgeHolds ρ e :=
  closeDiffEdges_sound ρ _ (extractDiffEdges_sound ρ _ hsat)

end Essence
