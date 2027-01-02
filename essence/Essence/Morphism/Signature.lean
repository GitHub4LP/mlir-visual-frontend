module

public import Essence.Morphism.Core
import all Essence.Morphism.Core

/-! A port correspondence can change SSA groups. It has no action on
    the other slots, whose observations must therefore be preserved. -/

public section

namespace Essence

theorem checkGraphMorphism_layout (gm : GraphMorphism)
    (ok : (checkGraphMorphism gm).valid = true) :
    (deriveComposite gm.lhs gm.rounds).schema.fixedGroups.map SlotGroup.shape =
    (deriveComposite gm.rhs gm.rounds).schema.fixedGroups.map SlotGroup.shape := by
  unfold checkGraphMorphism at ok
  dsimp only at ok
  split at ok
  · simp only [checkGraphRewrite, checkDerivedRewrite, Bool.and_eq_true] at ok
    exact (checkSchemaRefinement_layout _ _ ok.2).2
  · have clean := (Bool.and_eq_true_iff.mp ok).2
    simp only [List.isEmpty_iff, List.append_eq_nil_iff, checkSlotGroups_nil_iff, and_assoc] at clean
    exact clean.1

/-- The witness for the retained SSA ports also preserves the structured
    non-SSA observations, including when ports split or disappear. -/
theorem checkGraphMorphism_signature (gm : GraphMorphism)
    (ok : (checkGraphMorphism gm).verdict = .accept) :
    let a := (deriveComposite gm.lhs gm.rounds).schema
    let b := (deriveComposite gm.rhs gm.rounds).schema
    a.formula.Transfers b.formula (fun ρ σ => gm.agrees ρ σ ∧
      a.fixedGroups.map (SlotGroup.read ρ) = b.fixedGroups.map (SlotGroup.read σ)) id := by
  have layout := checkGraphMorphism_layout gm (checkGraphMorphism_verdict_accept_valid gm ok)
  intro a b ρ
  obtain ⟨σ, eq, law⟩ := checkGraphMorphism_transfers gm ok ρ
  refine ⟨σ, ⟨eq, ?_⟩, law⟩
  unfold GraphMorphism.agrees GraphMorphism.contracts BoundaryMorphism.contracts at eq
  dsimp only at eq
  split at eq <;> exact (OpSchema.fixed_read layout eq).2.2.1

end Essence
