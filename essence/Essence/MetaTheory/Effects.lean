module

public import Essence.Unify.Canonical
import all Essence.Effects.Summary
import all Essence.IR.EffectProjection

/-! Visibility of local and escaping effects in a derived schema. -/

public section

namespace Essence

/-- **Theorem 3c (Family 4 — Conservative Effect & Escape Soundness)**:
    1. Unknown effects in the body are never falsely eliminated to `known`;
    2. Every non-local or escaping effect survives projection onto the boundary;
    3. If all effects target strictly local non-escaping allocations, the
       synthesized composite achieves `NoMemoryEffect` (`effects = .known []`);
    4. MLIR `Pure` holds iff BOTH `NoMemoryEffect` (`effects = .known []`) AND
       `AlwaysSpeculatable` (`speculatability = .always`). -/
theorem synth_effects_unknown_preserved (c : CompositeDef) (rounds : Nat := 8)
    (hunk : effectiveEffectsRegion c.body = .unknown) :
    (deriveComposite c rounds).schema.mechanisms.effect.effects = .unknown := by
  simp only [deriveComposite, CompositeDef.effectSummary, hunk, eliminateLocalEffects, exportEffects]

theorem synth_effects_escaping_preserved (c : CompositeDef) (rounds : Nat := 8)
    (rawEs netEs : List EffectInstance)
    (hraw : effectiveEffectsRegion c.body = .known rawEs)
    (hnet : (deriveComposite c rounds).schema.mechanisms.effect.effects = .known netEs)
    (e : EffectInstance) (he : e ∈ rawEs)
    (hkeep : match effectOrigin c.effectProjection.edges rawEs e with
             | .val v => !(deriveComposite c rounds).localAllocs.contains v ∨
                          (deriveComposite c rounds).escapingVals.contains v
             | .through vs _ => vs.any (deriveComposite c rounds).escapingVals.contains = true
             | _      => True) :
    c.effectProjection.publish e ∈ netEs := by
  let d := deriveComposite c rounds
  have h : exportEffects c.effectProjection (eliminateLocalEffects (.known rawEs) d.localAllocs
      d.escapingVals c.effectProjection.edges) = .known netEs := by rw [← hraw]; exact hnet
  cases hlocal : eliminateLocalEffects (.known rawEs) d.localAllocs d.escapingVals c.effectProjection.edges with
  | unknown => rw [hlocal] at h; contradiction
  | known es =>
    rw [hlocal] at h
    have he' := eliminateLocalEffects_preserves_escaping rawEs d.localAllocs d.escapingVals e he hkeep es hlocal
    rw [← EffectSet.known.inj h]
    exact List.mem_map.mpr ⟨e, he', rfl⟩

theorem synth_effects_all_local_noMemEffect (c : CompositeDef) (rounds : Nat := 8)
    (rawEs : List EffectInstance)
    (hraw : effectiveEffectsRegion c.body = .known rawEs)
    (hall : ∀ e ∈ rawEs, ∃ v,
      effectOrigin c.effectProjection.edges rawEs e = .val v ∧
      (deriveComposite c rounds).localAllocs.contains v = true ∧
      (deriveComposite c rounds).escapingVals.contains v = false) :
    (deriveComposite c rounds).schema.mechanisms.effect.effects = .known [] := by
  let d := deriveComposite c rounds
  change exportEffects c.effectProjection (eliminateLocalEffects (effectiveEffectsRegion c.body)
    d.localAllocs d.escapingVals c.effectProjection.edges) = .known []
  rw [hraw, eliminateLocalEffects_all_local_pure rawEs _ _ hall]
  rfl

theorem synth_pure_iff (c : CompositeDef) (rounds : Nat := 8) :
    (deriveComposite c rounds).schema.mechanisms.effect.isPure = true ↔
    ((deriveComposite c rounds).schema.mechanisms.effect.effects = .known [] ∧
     (deriveComposite c rounds).schema.mechanisms.effect.speculatability = .always) := by
  simp only [EffectMech.isPure, Bool.and_eq_true, _root_.beq_iff_eq]
  cases h : (deriveComposite c rounds).schema.mechanisms.effect.effects with
  | unknown => simp [EffectSet.isEmpty]
  | known es =>
      cases es with
      | nil => simp [EffectSet.isEmpty]
      | cons _ _ => simp [EffectSet.isEmpty]

/-- The legacy bufferization flag certifies empty external effects only. -/
theorem synth_bufferizable_no_external_effects (c : CompositeDef) (rounds : Nat := 8)
    (hbuf : (deriveComposite c rounds).schema.mechanisms.interfaces.isBufferizable = true) :
    (deriveComposite c rounds).schema.mechanisms.effect.effects = .known [] := by
  have hdef : (deriveComposite c rounds).schema.mechanisms.interfaces.isBufferizable =
      (deriveComposite c rounds).schema.mechanisms.effect.effects.isEmpty := rfl
  rw [hdef] at hbuf
  cases he : (deriveComposite c rounds).schema.mechanisms.effect.effects with
  | unknown => rw [he] at hbuf; simp [EffectSet.isEmpty] at hbuf
  | known es =>
      cases es with
      | nil => rfl
      | cons _ _ => rw [he] at hbuf; simp [EffectSet.isEmpty] at hbuf

theorem synth_pure_of_raw (c : CompositeDef) (rounds : Nat)
    (empty : effectiveEffectsRegion c.body = .known [])
    (spec : effectiveSpecRegion c.body = .always) :
    (deriveComposite c rounds).schema.mechanisms.isPure = true :=
  (synth_pure_iff c rounds).mpr
    ⟨synth_effects_all_local_noMemEffect c rounds [] empty (by simp), spec⟩

#print axioms synth_pure_of_raw

end Essence
