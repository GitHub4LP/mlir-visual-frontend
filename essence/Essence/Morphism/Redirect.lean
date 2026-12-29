import Essence.Morphism.Port

/-! Transport the host's observable effects along the same redirects as its types. -/

namespace Essence
namespace EffectSet

theorem mem_union {e : EffectInstance} {a b : List EffectInstance} :
    e ∈ a ++ b.filter (fun x => !a.contains x) ↔ e ∈ a ∨ e ∈ b := by
  simp only [List.mem_append, List.mem_filter, Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem]
  grind

end EffectSet

namespace SSA

variable (σ : SSAMap)

/-- An effect bound to an operand follows the use. Literal targets and
    definitions keep their names. -/
def retarget (e : EffectInstance) := match e.target with
  | .val v => { e with target := .val (redirected σ v) }
  | _ => e

def Correspond (xs ys : List EffectInstance) : Prop :=
  (∀ y ∈ ys, ∃ x ∈ xs, y = x ∨ y = retarget σ x) ∧
  ∀ x ∈ xs, x ∈ ys ∨ retarget σ x ∈ ys

def Transport (a b : EffectSet) : Prop :=
  ∀ xs, a = .known xs → ∃ ys, b = .known ys ∧ Correspond σ xs ys

variable {σ}

private theorem Transport.refl (a : EffectSet) : Transport σ a a :=
  fun xs h => ⟨xs, h, fun x hx => ⟨x, hx, .inl rfl⟩, fun _ hx => .inl hx⟩

private theorem Transport.union {a b c d : EffectSet} (h : Transport σ a b) (k : Transport σ c d) :
    Transport σ (a.union c) (b.union d) := by
  intro xs hx
  cases a with
  | unknown => contradiction
  | known a =>
    cases c with
    | unknown => contradiction
    | known c =>
      obtain ⟨u, rfl, uIn, uOut⟩ := h a rfl
      obtain ⟨v, rfl, vIn, vOut⟩ := k c rfl
      cases hx
      refine ⟨_, rfl, ?_, ?_⟩
      · intro y hy
        rcases EffectSet.mem_union.mp hy with hu | hv
        · obtain ⟨x, hx, eq⟩ := uIn y hu
          exact ⟨x, EffectSet.mem_union.mpr (.inl hx), eq⟩
        · obtain ⟨x, hx, eq⟩ := vIn y hv
          exact ⟨x, EffectSet.mem_union.mpr (.inr hx), eq⟩
      · intro x hx
        rw [EffectSet.mem_union, EffectSet.mem_union]
        exact (EffectSet.mem_union.mp hx).elim
          (fun hu => (uOut x hu).imp Or.inl Or.inl) (fun hv => (vOut x hv).imp Or.inr Or.inr)

variable (σ)

private theorem own (n : IRNode) : Transport σ (instantiateNodeOwnEffects n) (instantiateNodeOwnEffects (node σ n)) := by
  have slots : aliasSlotsValid (node σ n) = aliasSlotsValid n := by simp [aliasSlotsValid, node]; rfl
  have single (e : EffectInstance) : Correspond σ
      ((instantiateEffectTargets n e.target).map fun t => { e with target := t })
      ((instantiateEffectTargets (node σ n) e.target).map fun t => { e with target := t }) := by
    cases e with | mk kind res t =>
      cases t with
      | operandSlot i =>
        simp only [instantiateEffectTargets, node, List.getElem?_map]
        cases n.operandVals[i]? <;> simp [Correspond, retarget] <;> grind
      | _ => exact ⟨fun x hx => ⟨x, hx, .inl rfl⟩, fun _ hx => .inl hx⟩
  simp only [instantiateNodeOwnEffects, slots]
  split
  · exact .refl _
  · have same : (node σ n).schema = n.schema := rfl
    rw [same]
    cases n.schema.mechanisms.effect.effects with
    | unknown => exact .refl _
    | known es =>
      rintro _ ⟨⟩
      refine ⟨_, rfl, ?_, ?_⟩
      · intro y hy
        obtain ⟨e, he, hy⟩ := List.mem_flatMap.mp hy
        obtain ⟨x, hx, eq⟩ := (single e).1 _ hy
        exact ⟨x, List.mem_flatMap.mpr ⟨e, he, hx⟩, eq⟩
      · intro x hx
        obtain ⟨e, he, hx⟩ := List.mem_flatMap.mp hx
        exact ((single e).2 _ hx).imp (fun h => List.mem_flatMap.mpr ⟨e, he, h⟩)
          (fun h => List.mem_flatMap.mpr ⟨e, he, h⟩)

private theorem aliases (n : IRNode) : instantiateAliases (node σ n) =
    (instantiateAliases n).map (Prod.map id (redirected σ)) := by
  have rel (rs os : List (List ValueId)) (edges : List AliasingEdge) :
      instantiateRelation rs (os.map (·.map (redirected σ))) edges =
        (instantiateRelation rs os edges).map (Prod.map id (redirected σ)) := by
    simp only [instantiateRelation, List.map_flatMap, List.getElem?_map]
    congr 1
    funext a
    cases os[a.operandSlot]? <;> simp [Function.comp_def, Prod.map]
  have eq : (node σ n).elements = n.elements := by simp [IRNode.elements, node, Function.comp_def]
  have splitVals : singles (node σ n).operandVals =
      (singles n.operandVals).map (·.map (redirected σ)) := by
    simp [singles, node, List.map_flatten, Function.comp_def]
  simp only [instantiateAliases, eq]
  cases n.elements with
  | none => exact rel _ _ _
  | some e => simp only [splitVals]; exact rel _ _ _

private theorem exitEdges (n : IRNode) :
    ((node σ n).regions.flatMap fun r => r.yields.flatMap ((node σ n).resultVals.flatten.zip ·)) =
      (n.regions.flatMap fun r => r.yields.flatMap (n.resultVals.flatten.zip ·)).map (Prod.map id (redirected σ)) := by
  simp only [node, listRegions, List.flatMap_map, yields, List.zip_map_right, List.map_flatMap]

mutual
theorem regionEffects (r : IRRegion) :
    Transport σ (effectiveEffectsRegion r) (effectiveEffectsRegion (substValsRegion σ r)) ∧
    effectiveSpecRegion (substValsRegion σ r) = effectiveSpecRegion r ∧
    collectEscapeEdgesRegion (substValsRegion σ r) =
      (collectEscapeEdgesRegion r).map (Prod.map id (redirected σ)) := by
  obtain ⟨e, spec, edges⟩ := blockEffects r.blocks
  simp only [effectiveEffectsRegion, effectiveSpecRegion, collectEscapeEdgesRegion, successors, List.map_append]
  simp only [substValsRegion, spec, edges, e, and_self]
termination_by sizeOf r

private theorem blockEffects (bs : List IRBlock) :
    Transport σ (effectiveEffectsBlocks bs) (effectiveEffectsBlocks (substValsBlocks σ bs)) ∧
    effectiveSpecBlocks (substValsBlocks σ bs) = effectiveSpecBlocks bs ∧
    collectEscapeEdgesBlocks (substValsBlocks σ bs) =
      (collectEscapeEdgesBlocks bs).map (Prod.map id (redirected σ)) := by
  cases bs with
  | nil => simp [substValsBlocks, collectEscapeEdgesBlocks, Transport.refl]
  | cons b bs =>
    cases b with | mk id args ns =>
      obtain ⟨e, spec, edges⟩ := nodeEffects ns
      obtain ⟨f, tail, rest⟩ := blockEffects bs
      simp only [substValsBlocks, effectiveEffectsBlocks, effectiveSpecBlocks, collectEscapeEdgesBlocks,
        List.map_append, spec, edges, tail, rest, e.union f, and_self]
termination_by sizeOf bs

private theorem nodeEffects (ns : List IRNode) :
    Transport σ (effectiveEffectsNodes ns) (effectiveEffectsNodes (substValsNodes σ ns)) ∧
    effectiveSpecNodes (substValsNodes σ ns) = effectiveSpecNodes ns ∧
    collectEscapeEdgesNodes (substValsNodes σ ns) =
      (collectEscapeEdgesNodes ns).map (Prod.map id (redirected σ)) := by
  cases ns with
  | nil => simp [substValsNodes, collectEscapeEdgesNodes, Transport.refl]
  | cons n ns =>
    have := n.sizeOf_regions_lt
    obtain ⟨e, spec, edges⟩ := childEffects n.regions
    obtain ⟨f, tail, rest⟩ := nodeEffects ns
    have own' : Transport σ (effectiveEffectsNode n) (effectiveEffectsNode (node σ n)) := by
      rw [effectiveEffectsNode, effectiveEffectsNode]
      have eq : (node σ n).schema = n.schema := rfl
      simp only [eq]
      split
      · exact (own σ n).union e
      · exact own σ n
    have spec' : effectiveSpecNode (node σ n) = effectiveSpecNode n := by
      rw [effectiveSpecNode, effectiveSpecNode]
      simp only [node, spec]
    rw [nodes, List.map_cons, ← nodes]
    simp only [effectiveEffectsNodes, effectiveSpecNodes, collectEscapeEdgesNodes,
      List.map_append, spec', aliases, exitEdges, tail, rest, own'.union f]
    exact ⟨trivial, trivial, by rw [show (node σ n).regions = substValsRegions σ n.regions from rfl, edges]⟩
termination_by sizeOf ns
decreasing_by all_goals subst_vars <;> simp_wf <;> omega

private theorem childEffects (rs : List IRRegion) :
    Transport σ (effectiveEffectsRegions rs) (effectiveEffectsRegions (substValsRegions σ rs)) ∧
    effectiveSpecRegions (substValsRegions σ rs) = effectiveSpecRegions rs ∧
    collectEscapeEdgesRegions (substValsRegions σ rs) =
      (collectEscapeEdgesRegions rs).map (Prod.map id (redirected σ)) := by
  cases rs with
  | nil => simp [substValsRegions, collectEscapeEdgesRegions, Transport.refl]
  | cons r rs =>
    obtain ⟨e, spec, edges⟩ := regionEffects r
    obtain ⟨f, tail, rest⟩ := childEffects rs
    simp only [substValsRegions, effectiveEffectsRegions, effectiveSpecRegions, collectEscapeEdgesRegions,
      List.map_append, spec, edges, tail, rest, e.union f, and_self]
termination_by sizeOf rs
end

/-- A redirect is justified by a path in the removed fragment. This also
    handles a chain of forwarded values collapsed to one provider. -/
def Paths (xs : List IRNode) : Prop :=
  ∀ p ∈ σ, Escapes (collectEscapeEdgesNodes xs) [p.1] p.2

instance (xs) : Decidable (Paths σ xs) := by
  unfold Paths
  simp only [← mem_computeEscapingValues_iff]
  infer_instance

/-- Compare only surviving raw targets, before hiding any allocation. A known
    allocation keeps its identity. Unknown effects still require escape checks. -/
def Ports (a b : CompositeDef) : Prop :=
  let out := redirectResults b σ
  preservesForwarding out.effectSummary.effect a.effectSummary.effect = true ∧
  match effectiveEffectsRegion a.body, effectiveEffectsRegion out.body with
  | .known es, .known fs => ∀ e ∈ es,
      (e.kind = .alloc → retarget σ e = e) ∧
      ∀ t ∈ fs, t = e ∨ t = retarget σ e →
        effectOrigin out.effectProjection.edges t = effectOrigin a.effectProjection.edges e ∧
        out.effectProjection.publish t = a.effectProjection.publish e
  | _, _ => True

instance (a b) : Decidable (Ports σ a b) := by
  simp only [Ports]
  cases effectiveEffectsRegion a.body <;> cases effectiveEffectsRegion (redirectResults b σ).body <;> infer_instance

end SSA
end Essence
