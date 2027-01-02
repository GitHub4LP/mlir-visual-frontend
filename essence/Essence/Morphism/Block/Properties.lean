module

public import Essence.Morphism.Block.Context
public import Essence.Unify.Canonical
import Essence.MetaTheory.Effects
import all Essence.IR.Effects

/-! Preserve purity and isolation when replacing a sequence of nodes. -/

public section

namespace Essence

private theorem union_eq_known_nil_iff (a b : EffectSet) :
    EffectSet.union a b = .known [] ↔ a = .known [] ∧ b = .known [] := by
  cases a with
  | unknown => simp [EffectSet.union]
  | known xs =>
      cases b with
      | unknown => simp [EffectSet.union]
      | known ys =>
          simp only [EffectSet.union, EffectSet.known.injEq, List.append_eq_nil_iff]
          constructor
          · rintro ⟨rfl, hys⟩
            refine ⟨rfl, ?_⟩
            cases ys with
            | nil => rfl
            | cons y rest => simp at hys
          · rintro ⟨rfl, rfl⟩
            simp

private theorem effectiveEffectsNodes_append_nil_iff (xs ys : List IRNode) :
    effectiveEffectsNodes (xs ++ ys) = .known [] ↔
      effectiveEffectsNodes xs = .known [] ∧ effectiveEffectsNodes ys = .known [] := by
  induction xs with
  | nil =>
      simp [effectiveEffectsNodes, EffectSet.empty]
  | cons x rest ih =>
      simp only [List.cons_append, effectiveEffectsNodes, union_eq_known_nil_iff, ih]
      exact ⟨fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩, fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩⟩

private theorem effectiveEffectsBlocks_append_nil_iff (bs₁ bs₂ : List IRBlock) :
    effectiveEffectsBlocks (bs₁ ++ bs₂) = .known [] ↔
      effectiveEffectsBlocks bs₁ = .known [] ∧ effectiveEffectsBlocks bs₂ = .known [] := by
  induction bs₁ with
  | nil =>
      simp [effectiveEffectsBlocks, EffectSet.empty]
  | cons b rest ih =>
      cases b
      simp only [List.cons_append, effectiveEffectsBlocks, union_eq_known_nil_iff, ih]
      exact ⟨fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩, fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩⟩

private theorem effectiveSpecNodes_append_always_iff (xs ys : List IRNode) :
    effectiveSpecNodes (xs ++ ys) = .always ↔
      effectiveSpecNodes xs = .always ∧ effectiveSpecNodes ys = .always := by
  induction xs with
  | nil =>
      simp [effectiveSpecNodes]
  | cons x rest ih =>
      simp only [List.cons_append, effectiveSpecNodes, Speculatability.meet_eq_always_iff, ih]
      exact ⟨fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩, fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩⟩

private theorem effectiveSpecBlocks_append_always_iff (bs₁ bs₂ : List IRBlock) :
    effectiveSpecBlocks (bs₁ ++ bs₂) = .always ↔
      effectiveSpecBlocks bs₁ = .always ∧ effectiveSpecBlocks bs₂ = .always := by
  induction bs₁ with
  | nil =>
      simp [effectiveSpecBlocks]
  | cons b rest ih =>
      cases b
      simp only [List.cons_append, effectiveSpecBlocks, Speculatability.meet_eq_always_iff, ih]
      exact ⟨fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩, fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩⟩

/-- **Theorem 25 (Algebraic Outer-Context Purity Preservation)**:
    For ANY outer `BlockContext` (arbitrary surrounding blocks and sibling ops),
    ANY local replacement `lhsNodes ↦ rhsNodes` that preserves zero raw effects and
    `.always` speculatability, and ANY `rounds`:
    if `C[lhsNodes]` has zero raw effects and `.always` speculatability, then
    `deriveComposite C[rhsNodes]` is algebraically guaranteed `isPure = true` —
    purely from the compositional laws of `EffectSet` and `Speculatability.meet`,
    WITHOUT appealing to any runtime WF guard. -/
theorem context_plug_preserves_pure (ctx : BlockContext)
    (lhsNodes rhsNodes : List IRNode) (rounds : Nat := 8)
    (heff_local : effectiveEffectsNodes lhsNodes = .known [] → effectiveEffectsNodes rhsNodes = .known [])
    (hspec_local : effectiveSpecNodes lhsNodes = .always → effectiveSpecNodes rhsNodes = .always)
    (hraw_eff : effectiveEffectsRegion (ctx.plug lhsNodes).body = .known [])
    (hraw_spec : effectiveSpecRegion (ctx.plug lhsNodes).body = .always) :
    (deriveComposite (ctx.plug lhsNodes) rounds).schema.mechanisms.isPure = true ∧
    (deriveComposite (ctx.plug rhsNodes) rounds).schema.mechanisms.isPure = true := by
  have heff_r : effectiveEffectsRegion (ctx.plug rhsNodes).body = .known [] := by
    simp only [BlockContext.plug, effectiveEffectsRegion,
      effectiveEffectsBlocks_append_nil_iff, effectiveEffectsBlocks,
      union_eq_known_nil_iff, effectiveEffectsNodes_append_nil_iff, EffectSet.empty] at hraw_eff ⊢
    rcases hraw_eff with ⟨⟨hpreB, ⟨⟨hpreN, hlhsN⟩, hpostN⟩, _⟩, hpostB⟩
    exact ⟨⟨hpreB, ⟨⟨hpreN, heff_local hlhsN⟩, hpostN⟩, trivial⟩, hpostB⟩
  have hspec_r : effectiveSpecRegion (ctx.plug rhsNodes).body = .always := by
    simp only [BlockContext.plug, effectiveSpecRegion,
      effectiveSpecBlocks_append_always_iff, effectiveSpecBlocks,
      Speculatability.meet_eq_always_iff, effectiveSpecNodes_append_always_iff] at hraw_spec ⊢
    rcases hraw_spec with ⟨⟨hpreB, ⟨⟨hpreN, hlhsN⟩, hpostN⟩, _⟩, hpostB⟩
    exact ⟨⟨hpreB, ⟨⟨hpreN, hspec_local hlhsN⟩, hpostN⟩, trivial⟩, hpostB⟩
  exact ⟨synth_pure_of_raw _ rounds hraw_eff hraw_spec, synth_pure_of_raw _ rounds heff_r hspec_r⟩

private theorem foldl_append_nodes_eq (acc : List ValueId) (ns : List IRNode) :
    ns.foldl (fun a n => a ++ nodeAllResults n) acc = acc ++ nodesTopLevelDefined ns := by
  unfold nodesTopLevelDefined
  induction ns generalizing acc with
  | nil => simp
  | cons n rest ih =>
      simp only [List.foldl_cons, List.nil_append]
      rw [ih (acc ++ nodeAllResults n), ih (nodeAllResults n), List.append_assoc]

private theorem foldl_append_blocks_eq (acc : List ValueId) (bs : List IRBlock) :
    bs.foldl (fun a b => a ++ b.args ++ b.nodes.foldl (fun a2 n => a2 ++ nodeAllResults n) []) acc =
      acc ++ bs.foldl (fun a b => a ++ b.args ++ b.nodes.foldl (fun a2 n => a2 ++ nodeAllResults n) []) [] := by
  induction bs generalizing acc with
  | nil => simp
  | cons b rest ih =>
      simp only [List.foldl_cons, List.nil_append]
      rw [ih (acc ++ b.args ++ b.nodes.foldl (fun a2 n => a2 ++ nodeAllResults n) []),
          ih (b.args ++ b.nodes.foldl (fun a2 n => a2 ++ nodeAllResults n) [])]
      simp [List.append_assoc]

private theorem regionTopLevelDefined_plug_subset (ctx : BlockContext)
    (lhsNodes rhsNodes : List IRNode)
    (hdef : ∀ v, v ∈ nodesTopLevelDefined lhsNodes → v ∈ nodesTopLevelDefined rhsNodes) :
    ∀ v, v ∈ regionTopLevelDefined (ctx.plug lhsNodes).body →
         v ∈ regionTopLevelDefined (ctx.plug rhsNodes).body := by
  intro v hv
  unfold BlockContext.plug regionTopLevelDefined at hv ⊢
  simp only [List.foldl_append, List.foldl_cons, List.foldl_nil] at hv ⊢
  rw [foldl_append_blocks_eq] at hv ⊢
  rw [foldl_append_nodes_eq, foldl_append_nodes_eq] at hv ⊢
  simp only [List.mem_append] at hv ⊢
  rcases hv with (((h1 | h2) | ((h3 | h4) | h5)) | h6)
  · exact Or.inl (Or.inl (Or.inl h1))
  · exact Or.inl (Or.inl (Or.inr h2))
  · exact Or.inl (Or.inr (Or.inl (Or.inl h3)))
  · exact Or.inl (Or.inr (Or.inl (Or.inr (hdef v h4))))
  · exact Or.inl (Or.inr (Or.inr h5))
  · exact Or.inr h6

/-- **Theorem 26 (Algebraic Outer-Context `IsolatedFromAbove` Preservation)**:
    For ANY outer `BlockContext` (arbitrary surrounding blocks and sibling ops),
    ANY local replacement `lhsNodes ↦ rhsNodes` that preserves all top-level defined
    SSA values of `lhsNodes` and introduces no free captures outside the plugged scope,
    and ANY `rounds`:
    if `deriveComposite C[lhsNodes]` is `IsolatedFromAbove`, then
    `deriveComposite C[rhsNodes]` is ALSO algebraically guaranteed `IsolatedFromAbove`! -/
theorem context_plug_preserves_isolatedFromAbove (ctx : BlockContext)
    (lhsNodes rhsNodes : List IRNode) (rounds : Nat := 8)
    (hdef : ∀ v, v ∈ nodesTopLevelDefined lhsNodes → v ∈ nodesTopLevelDefined rhsNodes)
    (hcap_rhs :
      let boundInputs := ctx.host.boundary.operands.foldl (fun acc (_, vs) => acc ++ vs) []
      collectFreeCapturesNodes (boundInputs ++ regionTopLevelDefined (ctx.plug rhsNodes).body) rhsNodes = [])
    (hiso : (deriveComposite (ctx.plug lhsNodes) rounds).schema.mechanisms.placement.isolatedFromAbove = true) :
    (deriveComposite (ctx.plug rhsNodes) rounds).schema.mechanisms.placement.isolatedFromAbove = true := by
  let boundInputs := ctx.host.boundary.operands.foldl (fun acc (_, vs) => acc ++ vs) []
  let scopeL := boundInputs ++ regionTopLevelDefined (ctx.plug lhsNodes).body
  let scopeR := boundInputs ++ regionTopLevelDefined (ctx.plug rhsNodes).body
  have hsub : ∀ v, v ∈ scopeL → v ∈ scopeR := by
    intro v hv
    rcases List.mem_append.mp hv with hv1 | hv2
    · exact List.mem_append_left _ hv1
    · exact List.mem_append_right _ (regionTopLevelDefined_plug_subset ctx lhsNodes rhsNodes hdef v hv2)
  have hlhs_nil : collectFreeCapturesRegion boundInputs (ctx.plug lhsNodes).body = [] := by
    simp only [deriveComposite, List.isEmpty_iff] at hiso
    exact hiso
  have sub := ctx.captures_mono boundInputs lhsNodes rhsNodes (fun _ _ => hsub _)
    (by unfold BlockContext.scope; rw [hcap_rhs]; exact List.nil_subset _)
  simp only [deriveComposite, List.isEmpty_iff]
  rw [hlhs_nil] at sub
  exact List.eq_nil_of_subset_nil sub

/-- **Theorem 27 (Unified Outer-Context Mechanism Refinement Composition)**:
    For ANY outer `BlockContext`, replacing `lhsNodes` with `rhsNodes` under local
    purity-refinement and capture-free boundary-definition preservation algebraically
    preserves BOTH `Pure` and `IsolatedFromAbove` in `deriveComposite`, independent
    of any runtime WF check. -/
theorem context_plug_refines_mechanisms (ctx : BlockContext)
    (lhsNodes rhsNodes : List IRNode) (rounds : Nat := 8)
    (heff_local : effectiveEffectsNodes lhsNodes = .known [] → effectiveEffectsNodes rhsNodes = .known [])
    (hspec_local : effectiveSpecNodes lhsNodes = .always → effectiveSpecNodes rhsNodes = .always)
    (hdef : ∀ v, v ∈ nodesTopLevelDefined lhsNodes → v ∈ nodesTopLevelDefined rhsNodes)
    (hcap_rhs :
      let boundInputs := ctx.host.boundary.operands.foldl (fun acc (_, vs) => acc ++ vs) []
      collectFreeCapturesNodes (boundInputs ++ regionTopLevelDefined (ctx.plug rhsNodes).body) rhsNodes = []) :
    ((effectiveEffectsRegion (ctx.plug lhsNodes).body = .known [] ∧
      effectiveSpecRegion (ctx.plug lhsNodes).body = .always) →
      (deriveComposite (ctx.plug rhsNodes) rounds).schema.mechanisms.isPure = true) ∧
    ((deriveComposite (ctx.plug lhsNodes) rounds).schema.mechanisms.placement.isolatedFromAbove = true →
      (deriveComposite (ctx.plug rhsNodes) rounds).schema.mechanisms.placement.isolatedFromAbove = true) := by
  refine ⟨fun ⟨heff, hspec⟩ => (context_plug_preserves_pure ctx lhsNodes rhsNodes rounds heff_local hspec_local heff hspec).2,
          fun hiso => context_plug_preserves_isolatedFromAbove ctx lhsNodes rhsNodes rounds hdef hcap_rhs hiso⟩

end Essence
