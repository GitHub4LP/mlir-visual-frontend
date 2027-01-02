module

public import Essence.Morphism.Substitution
import all Essence.Query
import all Essence.Morphism.Context
import Essence.Term.Append
import all Essence.IR.Effects

/-! Lift local substitution evidence through an enclosing operation. -/

@[expose] public section

namespace Essence

/-- One enclosing level. Only the body of the block context is inserted.
    The enclosing operation determines the lexical and layout scopes. -/
structure RegionContext where
  block : BlockContext
  owner : IRNode
  before : List IRRegion := []
  after : List IRRegion := []

namespace RegionContext
open BlockContext

def plug (c : RegionContext) (xs : List IRNode) : IRNode :=
  { c.owner with regions := c.before ++ (c.block.plug xs).body :: c.after }

def table (c : RegionContext) : Option NodeId :=
  if c.owner.schema.mechanisms.symbol.isSymbolTable then some c.owner.id else none

def inner (c : RegionContext) (s : List String) := childScope s c.table c.block.host.body

private theorem scope_eq (c : RegionContext) (s : List String) (xs : List IRNode) :
    childScope s c.table (c.block.plug xs).body = c.inner s := by
  unfold inner childScope
  cases c.table <;> rfl

private theorem defs (c : RegionContext) {xs ys : List IRNode} (h : SameDefinitions xs ys) :
    SameDefinitions [c.plug xs] [c.plug ys] := by
  constructor
  · rfl
  · intro name loc path
    have test (ns) : (c.plug ns).definesTable name loc = c.owner.definesTable name loc := rfl
    simp only [nestedLookup, List.find?_cons, test]
    cases c.owner.definesTable name loc with
    | false => rfl
    | true =>
      simp only [Option.map_some, plug]
      cases c.before <;> simp [c.block.lookup_eq h]
  · intro p loc
    have drop (rs : List IRRegion) (k : List String) :
        collectQualifiedSymDefsRegions k false (rs ++ (c.block.plug xs).body :: c.after) =
        collectQualifiedSymDefsRegions k false (rs ++ (c.block.plug ys).body :: c.after) := by
      induction rs <;> simp only [List.nil_append, List.cons_append, collectQualifiedSymDefsRegions,
        c.block.qualified_eq h, *]
    have decl (ns) : extractNodeSymbolDef? (c.plug ns) = extractNodeSymbolDef? c.owner := rfl
    simp only [collectQualifiedSymDefsNodes, decl]
    simp only [plug, drop]
    rfl

private theorem uses (c : RegionContext) {xs ys : List IRNode} {s : List String}
    (h : SameDefinitions xs ys)
    (sub : collectUnresolvedSymUsesNodes (c.inner s) ys ⊆ collectUnresolvedSymUsesNodes (c.inner s) xs) :
    collectUnresolvedSymUsesNodes s [c.plug ys] ⊆ collectUnresolvedSymUsesNodes s [c.plug xs] := by
  have child := c.block.regionUses_mono h c.table.isSome sub
  have regions (rs : List IRRegion) :
      collectUnresolvedSymUsesRegions s c.table (rs ++ (c.block.plug ys).body :: c.after) ⊆
      collectUnresolvedSymUsesRegions s c.table (rs ++ (c.block.plug xs).body :: c.after) := by
    induction rs with
    | nil =>
      simp only [List.nil_append, collectUnresolvedSymUsesRegions, scope_eq]
      exact fun _ hm => List.mem_append.mpr ((List.mem_append.mp hm).imp (fun hv => child hv) id)
    | cons r rs ih =>
      simp only [List.cons_append, collectUnresolvedSymUsesRegions]
      exact fun _ hm => List.mem_append.mpr ((List.mem_append.mp hm).imp id (fun hv => ih hv))
  simp only [collectUnresolvedSymUsesNodes, List.append_nil]
  exact fun _ hm => List.mem_append.mpr ((List.mem_append.mp hm).imp id (fun hv => regions c.before hv))

private theorem dependencies (c : RegionContext) {xs ys : List IRNode}
    (h : ys.flatMap IRNode.environmentUses ⊆ xs.flatMap IRNode.environmentUses) :
    [c.plug ys].flatMap IRNode.environmentUses ⊆ [c.plug xs].flatMap IRNode.environmentUses := by
  let req := fun r : IRRegion => r.blocks.flatMap fun b => b.nodes.flatMap IRNode.environmentUses
  have child : (c.plug ys).regions.flatMap req ⊆ (c.plug xs).regions.flatMap req := by
    have sub : req (c.block.plug ys).body ⊆ req (c.block.plug xs).body := c.block.body_requirements_mono _ _ h
    intro u hu
    simp only [plug, List.flatMap_append, List.flatMap_cons, List.mem_append] at hu ⊢
    exact hu.imp id (Or.imp (fun hv => sub hv) id)
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [IRNode.environmentUses.eq_1 (c.plug ys), IRNode.environmentUses.eq_1 (c.plug xs)]
  exact fun _ hm => List.mem_append.mpr ((List.mem_append.mp hm).imp id
    (fun hv => List.filterMap_subset _ child hv))

/-- All enclosing constraints other than the selected node sequence. -/
def frame (c : RegionContext) (s : List String) (ns : List IRNode) : Formula :=
  let r := (c.block.plug ns).body
  let k := c.inner s
  let siblings := blocksFormula (c.block.plug []).body.blocks k
  let defs : Formula := ⟨bindSymbolTableDefs c.table.isSome r k, []⟩
  let own := (c.owner.schema.formula.prefixVars c.owner.id).append ((c.plug ns).bindingFormula s)
  let body := (defs.append siblings).append r.forwardingFormula
  let left := own.append (regionsFormula s c.table c.before)
  (left.append body).append (regionsFormula s c.table c.after)

private theorem frame_eq (c : RegionContext) {xs ys : List IRNode} (s : List String)
    (h : SameDefinitions xs ys) (edges : (c.block.focus xs).forwarded = (c.block.focus ys).forwarded)
    (flow : (c.block.plug xs).body.flowBindings = (c.block.plug ys).body.flowBindings)
    (rows : (c.block.plug xs).body.bodyRows = (c.block.plug ys).body.bodyRows) :
    c.frame s xs = c.frame s ys := by
  have own : (c.plug xs).bindingFormula s = (c.plug ys).bindingFormula s := by
    apply IRNode.bindingFormula_regions
    simp only [List.map_append, List.map_cons, flow]
    simp only [List.map_append, List.map_cons, rows]
  simp only [frame, own, c.block.bindings_eq h, IRRegion.forwardingFormula, successorEdges,
    c.block.forwarding_eq xs ys edges, c.block.continuation_eq xs ys]

private theorem split_formula (c : RegionContext) (s : List String) (ns : List IRNode) (o : ExtOracle) (ρ : Env) :
    let whole := nodesFormula [c.plug ns] s
    let parts := (nodesFormula ns (c.inner s)).append (c.frame s ns)
    (whole.Accepts o ρ ↔ parts.Accepts o ρ) ∧ (whole.Rejects o ρ ↔ parts.Rejects o ρ) := by
  have regions (a b : List IRRegion) : regionsFormula s c.table (a ++ b) =
      (regionsFormula s c.table a).append (regionsFormula s c.table b) := by
    induction a <;> simp [regionsFormula, Formula.append, Formula.empty, *, List.append_assoc]
  have eq : nodesFormula [c.plug ns] s = (c.owner.schema.formula.prefixVars c.owner.id).append
      (((c.plug ns).bindingFormula s).append (regionsFormula s c.table (c.before ++ (c.block.plug ns).body :: c.after))) :=
    IRNode.single_formula _ _
  simp only [eq, frame, regions, regionsFormula, scope_eq, regionFormula,
    Formula.append_accepts_iff, Formula.append_rejects_iff]
  simp only [BlockContext.plug, List.append_nil, blocks_append, blocksFormula, nodes_append,
    Formula.append_accepts_iff, Formula.append_rejects_iff, and_assoc, or_assoc]
  constructor
  · repeat rw [@and_left_comm _ ((nodesFormula ns (c.inner s)).Accepts o ρ) _]
  · repeat rw [@or_left_comm _ ((nodesFormula ns (c.inner s)).Rejects o ρ) _]

/-- Preserve entry arguments, yield groups and CFG forwarding. -/
structure Stable (c : RegionContext) (xs ys : List IRNode) : Prop where
  edges : (c.block.focus xs).forwarded = (c.block.focus ys).forwarded
  flow : (c.block.plug xs).body.flowBindings = (c.block.plug ys).body.flowBindings
  rows : (c.block.plug xs).body.bodyRows = (c.block.plug ys).body.bodyRows

/-- The conclusion is another local rule, so the same proof applies at each
    enclosing level and feeds directly into block substitution. -/
theorem lift (c : RegionContext) {xs ys : List IRNode} {ts rs us vs : List VarId} {s : List String}
    (rule : LocalRefines xs ys ts rs (c.inner s)) (stable : c.Stable xs ys)
    (fresh : BoundaryContract.Hygienic ⟨ts, rs, nodesFormula ys (c.inner s)⟩ (c.frame s ys) us vs) :
    LocalRefines [c.plug xs] [c.plug ys] us vs s := by
  refine ⟨?_, c.defs rule.defs, c.uses rule.defs rule.uses, c.dependencies rule.dependencies⟩
  intro ρ
  obtain ⟨σ, eq, step⟩ := rule.formula.frame fresh ρ
  refine ⟨σ, eq, fun o => ?_⟩
  have left := c.split_formula s xs o ρ
  rw [c.frame_eq s rule.defs stable.edges stable.flow stable.rows] at left
  have right := c.split_formula s ys o σ
  exact ⟨right.1.mpr ∘ (step o).1 ∘ left.1.mp, left.2.mpr ∘ (step o).2 ∘ right.2.mp⟩

/-- An isolated owner resets the SSA scope for all its regions. -/
def visible (c : RegionContext) (inputs : List ValueId) :=
  if c.owner.schema.mechanisms.placement.isolatedFromAbove then [] else inputs

theorem captures (c : RegionContext) (inputs : List ValueId) {xs ys : List IRNode}
    (retain : ∀ v ∈ collectFreeCapturesBlocks [] (c.block.plug []).body.blocks,
      v ∈ c.block.scope (c.visible inputs) xs → v ∈ c.block.scope (c.visible inputs) ys)
    (sub : collectFreeCapturesNodes (c.block.scope (c.visible inputs) ys) ys ⊆
      collectFreeCapturesNodes (c.block.scope (c.visible inputs) xs) xs) :
    collectFreeCapturesNodes inputs [c.plug ys] ⊆ collectFreeCapturesNodes inputs [c.plug xs] := by
  have child := c.block.captures_mono _ _ _ retain sub
  intro v hv
  have regions (rs : List IRRegion) :
      v ∈ collectFreeCapturesRegions (c.visible inputs) (rs ++ (c.block.plug ys).body :: c.after) →
      v ∈ collectFreeCapturesRegions (c.visible inputs) (rs ++ (c.block.plug xs).body :: c.after) := by
    induction rs with
    | nil =>
      simp only [List.nil_append, collectFreeCapturesRegions, List.mem_union_iff]
      exact Or.imp (fun hv => child hv) id
    | cons r rs ih =>
      simp only [List.cons_append, collectFreeCapturesRegions, List.mem_union_iff]
      exact Or.imp id ih
  simp only [collectFreeCapturesNodes, List.mem_union_iff] at hv ⊢
  exact hv.imp (Or.imp id (regions c.before)) id

private theorem memory (c : RegionContext) {xs ys : List IRNode}
    (h : (effectiveEffectsNodes xs).Refines (effectiveEffectsNodes ys)) :
    (effectiveEffectsNodes [c.plug xs]).Refines (effectiveEffectsNodes [c.plug ys]) := by
  have child (rs : List IRRegion) :
      (effectiveEffectsRegions (rs ++ (c.block.plug xs).body :: c.after)).Refines
        (effectiveEffectsRegions (rs ++ (c.block.plug ys).body :: c.after)) := by
    induction rs with
    | nil =>
      simp only [List.nil_append, effectiveEffectsRegions]
      exact (h.plug c.block).union (.refl _)
    | cons r rs ih =>
      simp only [List.cons_append, effectiveEffectsRegions]
      exact (EffectSet.Refines.refl _).union ih
  simp only [effectiveEffectsNodes, effectiveEffectsNode, plug]
  apply EffectSet.Refines.union _ (.refl _)
  by_cases recMem : c.owner.schema.mechanisms.effect.recursiveMemoryEffects = true <;> simp only [recMem, ↓reduceIte]
  · exact (EffectSet.Refines.refl _).union (child c.before)
  · exact .refl _

private theorem speculation (c : RegionContext) {xs ys : List IRNode}
    (h : specLe (effectiveSpecNodes xs) (effectiveSpecNodes ys) = true) :
    specLe (effectiveSpecNodes [c.plug xs]) (effectiveSpecNodes [c.plug ys]) = true := by
  have child (rs : List IRRegion) : specLe (effectiveSpecRegions (rs ++ (c.block.plug xs).body :: c.after))
      (effectiveSpecRegions (rs ++ (c.block.plug ys).body :: c.after)) = true := by
    induction rs with
    | nil =>
      simp only [List.nil_append, effectiveSpecRegions]
      exact Speculatability.mono _ (Speculatability.resolved_regions _) (Speculatability.plug c.block h)
    | cons r rs ih =>
      simp only [List.cons_append, effectiveSpecRegions]
      rw [Speculatability.meet_comm (effectiveSpecRegion r), Speculatability.meet_comm (effectiveSpecRegion r)]
      exact Speculatability.mono _ (Speculatability.resolved_region _) ih
  simp only [effectiveSpecNodes, effectiveSpecNode, plug]
  apply Speculatability.mono _ (by decide)
  cases c.owner.schema.mechanisms.effect.speculatability <;> first | rfl | exact child c.before

private theorem aliases (c : RegionContext) {xs ys : List IRNode} (stable : c.Stable xs ys)
    (h : NoNewAliases xs ys) : NoNewAliases [c.plug xs] [c.plug ys] := by
  have same : (c.plug xs).regionOrigins = (c.plug ys).regionOrigins := by
    simp [IRNode.regionOrigins, IRNode.transferTable, plug, stable.flow]
  have regions (a b : List IRRegion) : collectEscapeEdgesRegions (a ++ b) =
      collectEscapeEdgesRegions a ++ collectEscapeEdgesRegions b := by
    induction a <;> simp [collectEscapeEdgesRegions, *, List.append_assoc]
  have edges (ns : List IRNode) (e : ValueId × ValueId) :
      e ∈ collectEscapeEdgesNodes [c.plug ns] ↔
        e ∈ collectEscapeEdgesRegion (c.block.plug ns).body ∨
        e ∈ instantiateAliases c.owner ∨
        e ∈ (c.plug ns).regionOrigins ∨
        e ∈ collectEscapeEdgesRegions c.before ∨ e ∈ collectEscapeEdgesRegions c.after := by
    have own : instantiateAliases (c.plug ns) = instantiateAliases c.owner := rfl
    simp only [collectEscapeEdgesNodes, own, List.append_nil, List.mem_append]
    simp only [plug, regions, collectEscapeEdgesRegions, List.mem_append]
    grind
  intro d v hv
  rw [edges] at hv
  rcases hv with hv | hv
  · have path := c.block.escapes_mono stable.edges h [d] (.step hv (.seed (by simp)))
    clear hv
    induction path with
    | seed hs => exact .seed hs
    | step he _ ih => exact .step ((edges _ _).mpr (.inl he)) ih
  · refine .step ((edges _ (d, v)).mpr (.inr ?_)) (.seed (by simp))
    simpa only [same] using hv

/-- Reuse the local effect obligations across recursive and nonrecursive
    owners, preserving yield aliases even when the owner hides child effects. -/
theorem effects (c : RegionContext) {xs ys : List IRNode} (stable : c.Stable xs ys)
    (h : EffectRefines xs ys) : EffectRefines [c.plug xs] [c.plug ys] :=
  ⟨c.memory h.effects, c.speculation h.speculation, c.aliases stable h.aliases⟩

end RegionContext
end Essence
