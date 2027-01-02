module

public import Essence.Effects.Summary
public import Essence.Morphism.Nodes
public import Essence.Query.Effects

/-! Check erasure at each site and preservation of visible effects across a replacement. -/

@[expose] public section

namespace Essence

/-- Erasure has no result correspondence. A use requiring the original
    producer prevents erasure by the same liveness law as any other use. -/
def isPureRemovable (n : IRNode) : Bool :=
  isNodeEffectivelyPure n && !n.schema.mechanisms.placement.isTerminator &&
    n.schema.mechanisms.symbol.symbolDef?.isNone

def isDeadPureEligible (n : IRNode) (otherUses : List ValueId) : Bool :=
  isPureRemovable n && (nodeAllResults n).all (fun v => !otherUses.contains v)

theorem isDeadPureEligible_iff (n : IRNode) (uses : List ValueId) :
    isDeadPureEligible n uses ↔ isPureRemovable n ∧ ∀ v ∈ nodeAllResults n, v ∉ uses := by
  simp [isDeadPureEligible, List.all_eq_true]

/-- Compare the actual host summaries, including allocations outside the match.
    A concrete redirect can change value identity, but cannot expose a formerly
    local allocation or weaken the effect/speculation guarantee. -/
def EffectMech.coversEffects (before after : EffectMech) : Bool :=
  effectSetSubsumes after.effects before.effects &&
    specLe before.speculatability after.speculatability && preservesForwarding after before

theorem EffectMech.coversEffects_refl (m : EffectMech) : m.coversEffects m = true := by
  unfold coversEffects
  cases m.effects <;> cases m.speculatability <;>
    simp [effectSetSubsumes, specLe, preservesForwarding, List.all_eq_true]

theorem EffectMech.coversEffects_trans (a b c : EffectMech)
    (ab : a.coversEffects b = true) (bc : b.coversEffects c = true) : a.coversEffects c = true := by
  simp only [coversEffects, Bool.and_eq_true] at ab bc ⊢
  obtain ⟨⟨e₁, s₁⟩, f₁⟩ := ab
  obtain ⟨⟨e₂, s₂⟩, f₂⟩ := bc
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · generalize a.effects = ea, b.effects = eb, c.effects = ec at *
    cases ea <;> cases eb <;> cases ec <;>
      simp [effectSetSubsumes, List.all_eq_true] at e₁ e₂ ⊢
    exact fun x hx => e₁ _ (e₂ _ hx)
  · generalize a.speculatability = sa, b.speculatability = sb, c.speculatability = sc at *
    cases sa <;> cases sb <;> cases sc <;> simp [specLe] at s₁ s₂ ⊢
  · simp only [preservesForwarding, Bool.and_eq_true, _root_.beq_iff_eq,
      List.all_eq_true, List.contains_iff_mem] at f₁ f₂ ⊢
    refine ⟨fun x hx => f₂.1 _ (f₁.1 _ hx), fun x hx => ?_⟩
    obtain ⟨eq, mem⟩ := f₁.2 x hx
    obtain ⟨eq', mem'⟩ := f₂.2 x mem
    exact ⟨eq'.trans eq, mem'⟩

def hostEffectsOK (before after : CompositeDef) (redirect : Bool) : Bool :=
  let a := before.effectSummary
  let b := after.effectSummary
  a.effect.coversEffects b.effect &&
    ((a.localAllocs ++ a.possibleAllocs).all fun v =>
      !b.escapingVals.contains v || a.escapingVals.contains v) &&
    (redirect || aliasesWithin b.effect a.effect)

end Essence
