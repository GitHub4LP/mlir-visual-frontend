module

public import Essence.Contract
public import Essence.Contract.Relations
public import Essence.Query.PortWitness
import Essence.Term.Append

/-! Compare boundary formulas under the same external interpretation. -/

public section

namespace Essence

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
  have step (ρ : Env) := (Formula.transfer_iff_calls fR fL ρ ρ).mpr fun h =>
    ⟨hcore ρ h, List.map_subset _ hopq⟩
  constructor
  · rintro ⟨o, ρ⟩ h
    rw [Formula.verdict_accept_iff] at h ⊢
    exact (step ρ o).1 h
  · rintro ⟨o, ρ⟩ h
    rw [Formula.verdict_reject_iff] at h ⊢
    exact (step ρ o).2 h

namespace BoundaryContract

/-- An obligation is covered by membership, by domain containment at the
    same binding, or by a proved equality in the source. No residual is skipped. -/
private def covered (core : List Constraint) (c : Constraint) : Bool :=
  core.contains c || match c with
    | .termSat v d => termCSubsumes (lookupPortDomain core v) d
    | .termEq v w => coreForcesEq core v w
    | .rangeEq r s => sameRange core r s
    | .relate p xs => coversRelation core p xs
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
  | rangeEq r s => exact sameRange_sound h r s hc
  | relate p xs => exact coversRelation_sound h hc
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
  if t.formula.core.all (covered a.assumptions) then t else t.fillGroups

theorem targetFor_entails (a b : BoundaryContract) : (targetFor a b).Entails b := by
  unfold targetFor
  dsimp only
  split
  · exact alignedTarget_entails a b
  · exact (fillGroups_entails _).trans (alignedTarget_entails a b)

private def coreOnly (b : BoundaryContract) : BoundaryContract :=
  { b with formula := ⟨b.formula.core, []⟩ }

private def checkedCore (a t : BoundaryContract) : Bool :=
  let known := covered a.assumptions
  let coupled := t.coupled known
  a.terms == t.terms && a.ranges == t.ranges && t.localWitness (fun c => known c && !coupled c)

/-- Opaque arguments are hidden only for the core judgment. Try alignment
    first, then eliminate private witnesses before aligning the two scopes. -/
def coversCore (a b : BoundaryContract) : Bool :=
  a.checkedCore (a.targetFor b.coreOnly) ||
  a.checkedCore (a.targetFor b.coreOnly.projectPrivate)

private theorem coreWitness (a b : BoundaryContract) (h : a.coversCore b) :
    ∃ t : BoundaryContract, t.Entails b.coreOnly ∧ a.terms = t.terms ∧ a.ranges = t.ranges ∧
      t.localWitness (fun c => covered a.assumptions c && !(t.coupled (covered a.assumptions)) c) := by
  simp only [coversCore, checkedCore, Bool.or_eq_true, Bool.and_eq_true, _root_.beq_iff_eq] at h
  rcases h with h | h
  · exact ⟨_, targetFor_entails a b.coreOnly, h.1.1, h.1.2, h.2⟩
  · exact ⟨_, (targetFor_entails a _).trans (projectPrivate_entails b.coreOnly), h.1.1, h.1.2, h.2⟩

theorem coversCore_sound (a b : BoundaryContract) (h : a.coversCore b) : a.CoreEntails b := by
  intro ρ hr
  obtain ⟨t, transfer, ht, hrange, hw⟩ := coreWitness a b h
  obtain ⟨τ, he, hs⟩ := localWitness_sound _ _ hw ρ
    (fun _ hc => covered_sound _ _ ((assumptions_iff a ρ).mpr hr) _ (Bool.and_eq_true_iff.mp (List.mem_filter.mp hc).2).1)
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

structure Comparison where
  verdict : Verdict
  unmatchedCalls : List OpaquePred := []
  counterexample? : Option BoundaryWitness := none

/-- Return open requests only for a witness that already transfers the core. -/
def compare (a b : BoundaryContract) : Comparison :=
  let target := a.targetFor b
  if b.formula.opaques.isEmpty && a.coversCore b then ⟨.accept, [], none⟩
  else if a.terms == target.terms && a.ranges == target.ranges &&
      target.formula.core.all (covered a.assumptions) then
    let pending := a.unmatched target
    ⟨if pending.isEmpty then .accept else .unknown, pending, none⟩
  else match a.counterexample? b with
    | some w => ⟨.reject, [], some w⟩
    | none => ⟨.unknown, [], none⟩

@[expose] def check (a b : BoundaryContract) : Verdict := (a.compare b).verdict

private theorem transfer_with_calls (a b : BoundaryContract)
    (h : (a.compare b).verdict = .accept ∨ (a.compare b).unmatchedCalls ≠ []) :
    (a.requiring (a.compare b).unmatchedCalls).Entails b := by
  unfold compare at h ⊢
  dsimp only at h ⊢
  split
  · rename_i hcore
    simp only [Bool.and_eq_true] at hcore
    rw [requiring_empty]
    exact noOpaqueTarget a b hcore.2 hcore.1
  · split
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hc
      apply Entails.trans _ (targetFor_entails a b)
      exact requiring_entails hc.1.1 hc.1.2 (fun ρ hs c hm =>
        covered_sound _ _ ((assumptions_iff a ρ).mpr hs) _ (hc.2 c hm))
    · split <;> simp_all

theorem check_accept (a b : BoundaryContract) (h : a.check b = .accept) : a.Entails b := by
  have law := transfer_with_calls a b (.inl h)
  have empty : (a.compare b).unmatchedCalls = [] := by
    unfold check compare at h
    unfold compare
    dsimp only at h ⊢
    split
    · rfl
    · split
      · rename_i hn hm
        simp only [ite_eq_right hn, ite_eq_left hm] at h
        split at h
        · exact List.isEmpty_iff.mp ‹_›
        · contradiction
      · split <;> rfl
  rwa [empty, requiring_empty] at law

theorem compare_open (a b : BoundaryContract) (h : (a.compare b).unmatchedCalls ≠ []) :
    (a.requiring (a.compare b).unmatchedCalls).Entails b :=
  transfer_with_calls a b (.inr h)

theorem check_reject (a b : BoundaryContract) (h : a.check b = .reject) : ¬ a.Entails b := by
  unfold check compare at h
  dsimp only at h
  split at h
  · contradiction
  split at h
  · split at h <;> contradiction
  · split at h
    · exact refuted_sound (by assumption)
    · contradiction

theorem compare_counterexample {a b : BoundaryContract} {w}
    (h : (a.compare b).counterexample? = some w) :
    a.formula.Realizes a.visible w ∧ ∀ σ, b.visible.read σ = w.values → ¬satCore σ b.formula.core := by
  apply counterexample_sound
  unfold compare at h
  dsimp only at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases h
  assumption

#print axioms compare_counterexample

end BoundaryContract

end Essence
