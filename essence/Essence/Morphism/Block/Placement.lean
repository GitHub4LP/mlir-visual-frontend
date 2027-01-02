module

public import Essence.Morphism.Block.Dominance
public import Essence.Morphism.Block.Structure

/-! Combine freshness, wiring and local structural checks for a well-formed replacement. -/

public section

namespace Essence

namespace BlockContext
open SSA

/-- New binders may reuse the removed fragment's names. -/
@[expose] def FreshIn (ctx : BlockContext) (ys : List IRNode) (d : Definitions) :=
  (nodesAllDefined ys d).Nodup ∧
  (nodesAllDefined ys d).Disjoint (regionAllDefined (ctx.plug []).body d)

@[expose] def FreshDefinitions (ctx : BlockContext) (ys : List IRNode) : Prop :=
  ctx.FreshIn ys .values ∧ ctx.FreshIn ys .owners ∧
  (nodesAllDefined ys).Disjoint (ctx.host.boundary.operands.flatMap Prod.snd)

private theorem FreshIn.redirect {ctx : BlockContext} {xs ys : List IRNode} {σ : SSAMap}
    {d : Definitions} (site : ctx.FreshIn ys d)
    (nd : (regionAllDefined (ctx.plug xs).body d).Nodup) :
    (regionAllDefined (redirectResults (ctx.plug ys) σ).body d).Nodup := by
  obtain ⟨localDefs, apart⟩ := site
  let before := blocksAllDefined ctx.preBlocks d ++ d.args ctx.blockArgs ++ nodesAllDefined ctx.preNodes d
  let after := nodesAllDefined ctx.postNodes d ++ blocksAllDefined ctx.postBlocks d
  have defs (zs) : regionAllDefined (ctx.plug zs).body d = before ++ nodesAllDefined zs d ++ after := by
    simp [regionAllDefined, plug, before, after, nodesAllDefined_append, blocksAllDefined_append,
      blocksAllDefined, List.append_assoc]
  rw [body, (reads σ _ d).2, defs]
  rw [defs] at nd apart
  simp only [nodesAllDefined, List.append_nil] at apart
  simp only [List.nodup_append, ← List.disjoint_iff_ne, List.disjoint_append_left] at nd ⊢
  obtain ⟨left, right⟩ := List.disjoint_append_right.mp apart
  exact ⟨⟨nd.1.1, localDefs, fun _ h k => left k h⟩, nd.2.1, nd.2.2.1, right⟩

private theorem FreshDefinitions.redirect {ctx : BlockContext} {xs ys : List IRNode} {σ : SSAMap}
    (site : ctx.FreshDefinitions ys) (src : (ctx.plug xs).uniqueBinders = true) :
    (redirectResults (ctx.plug ys) σ).uniqueBinders = true := by
  simp only [CompositeDef.uniqueBinders, CompositeDef.uniqueSSA, Bool.and_eq_true, decide_eq_true_eq] at src ⊢
  obtain ⟨⟨src, values⟩, owners⟩ := src
  obtain ⟨newValues, newOwners, inputs⟩ := site
  refine ⟨⟨?_, newValues.redirect values⟩, newOwners.redirect owners⟩
  · have fresh : ∀ v ∈ ctx.host.boundary.operands.flatMap Prod.snd, v ∉ nodesAllDefined ys :=
      fun _ hv h => inputs h hv
    rw [CompositeDef.unambiguousInputs, body, (redirectResults_boundary ..).1, substValsRegion]
    cases pre : ctx.preBlocks with
    | nil =>
      simp only [CompositeDef.unambiguousInputs, plug, pre, List.nil_append, List.cons_append,
        substValsBlocks, (readsNodes σ _).2, (readsBlocks σ _).2, nodesAllDefined_append, List.all_eq_true,
        Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff] at src ⊢
      grind
    | cons b rest =>
      cases b
      simp only [CompositeDef.unambiguousInputs, plug, pre, List.cons_append, substValsBlocks,
        (readsNodes σ _).2, (readsBlocks σ _).2, blocksAllDefined_append, blocksAllDefined,
        nodesAllDefined_append, List.all_eq_true,
        Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff] at src ⊢
      grind

end BlockContext

/-- Structural premises of the multi-block WF theorem at the splice site. -/
structure BlockContext.WellPlaced (ctx : BlockContext) (xs ys : List IRNode) (σ : SSAMap := []) : Prop where
  dominance :
    let inputs := ctx.host.boundary.operands.flatMap Prod.snd
    let r := substValsRegion σ (ctx.plug ys).body
    let ns := substValsNodes σ ys
    match ctx.host.body.kind with
    | .ssaCFG => checkNodesDominanceL1 inputs r (computeDominators r) ctx.blockId ctx.preNodes.length
        (inputs ++ ctx.blockArgs ++ nodesDirectResults ctx.preNodes) ns = true
    | .graphRegion => checkNodesChildrenL1 (inputs ++ regionTopLevelDefined r) ns = true
  segments : checkNodesSegments_L3_deep ys = true
  placement :
    let parent := ctx.host.boundary.enclosingOp?
    checkNodesPlacement_deep parent (match parent with | some p => [p] | none => []) ys = true
  terminators : checkNodesTermChildren_L4 ys = true
  symbols : checkNodesSymbols_L5_deep ys = true
  fresh : ctx.FreshDefinitions ys
  wiring : ctx.Wiring xs ys σ (ctx.host.boundary.operands.flatMap Prod.snd)
  forwarding : (ctx.focus xs).forwarded = (ctx.focus ys).forwarded
  last : ctx.host.body.kind = .ssaCFG → blockTerminator? (ctx.focus xs) = blockTerminator? (ctx.focus ys)
  middle : checkNoMidBlockTerminators_L4 (ctx.focus ys).nodes = true

theorem boundary_inputs (c : CompositeDef) :
    c.boundary.operands.foldl (fun acc (_, vs) => acc ++ vs) [] = c.boundary.operands.flatMap Prod.snd := by
  generalize c.boundary.operands = xs
  suffices h : ∀ acc : List ValueId, xs.foldl (fun acc (_, vs) => acc ++ vs) acc =
      acc ++ xs.flatMap Prod.snd by simpa using h []
  induction xs <;> simp [*, List.append_assoc]

/-- Local placement and use-def correspondence suffice for structural WF after
    the same simultaneous substitution used by rewriting and inlining. -/
theorem BlockContext.WellPlaced.redirect {ctx : BlockContext} {lhsNodes rhsNodes : List IRNode} {σ : SSAMap}
    (wf : ctx.WellPlaced lhsNodes rhsNodes σ) (hlhs : checkCompositeWF (ctx.plug lhsNodes) = true)
    (hsyms : (lhsNodes.filterMap extractNodeSymbolDef?).map (·.name) =
      (rhsNodes.filterMap extractNodeSymbolDef?).map (·.name)) :
    checkCompositeWF (redirectResults (ctx.plug rhsNodes) σ) = true := by
  let c := ctx.plug rhsNodes
  have p : (redirectResults c σ).boundary.enclosingOp? = c.boundary.enclosingOp? := by cases σ <;> rfl
  have k : (redirectResults c σ).boundary.regionKind = c.boundary.regionKind := by cases σ <;> rfl
  have t : (redirectResults c σ).boundary.isSymbolTable = c.boundary.isSymbolTable := by cases σ <;> rfl
  have ⟨h₁, h₂, h₃, h₄⟩ := SSA.shape σ c.body c.boundary.enclosingOp?
    (match c.boundary.enclosingOp? with | some p => [p] | none => []) (c.boundary.regionKind == .graphRegion)
    c.boundary.isSymbolTable
  change checkCompositeWF (redirectResults c σ) = true
  unfold checkCompositeWF at hlhs ⊢
  simp only [boundary_inputs, Bool.and_eq_true] at hlhs
  simp only [boundary_inputs, SSA.body, (redirectResults_boundary c σ).1, p, k, t, h₁, h₃, h₄, Bool.and_eq_true]
  rcases hlhs with ⟨⟨⟨⟨⟨ids, hL1⟩, hL3⟩, hPl⟩, hL4⟩, hL5⟩
  refine ⟨⟨⟨⟨⟨wf.fresh.redirect ids, wf.wiring.dominance wf.last hL1 wf.dominance⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · exact context_plug_preserves_L3_deep ctx lhsNodes rhsNodes hL3 wf.segments
  · exact h₂.trans (context_plug_preserves_placement_deep ctx _ _ lhsNodes rhsNodes hPl wf.placement)
  · apply ctx.preservesEnds _ lhsNodes rhsNodes hL4 wf.terminators _ wf.last wf.middle
    rw [IRBlock.transfers_forwarded, IRBlock.transfers_forwarded, wf.forwarding]
  · exact context_plug_preserves_L5_deep ctx _ lhsNodes rhsNodes hL5 wf.symbols hsyms

theorem BlockContext.WellPlaced.preserves {ctx : BlockContext} {xs ys : List IRNode}
    (wf : ctx.WellPlaced xs ys) (source : checkCompositeWF (ctx.plug xs) = true)
    (syms : (xs.filterMap extractNodeSymbolDef?).map (·.name) = (ys.filterMap extractNodeSymbolDef?).map (·.name)) :
    checkCompositeWF (ctx.plug ys) = true := wf.redirect source syms

/-- **Full Constructive Outer-Context WF Preservation (`context_plug_preserves_checkCompositeWF`)**:
    In ANY arbitrary multi-block `ssaCFG` or `graphRegion` `BlockContext` `C[·]`, substituting
    locally well-formed `rhsNodes` for `lhsNodes` constructively preserves the ENTIRE deep
    `checkCompositeWF` predicate (L1 dominance/isolation + L3 segments + Placement +
    L4 terminators/CFG arities + L5 symbol tables) — with ZERO reliance on a runtime WF guard. -/
theorem context_plug_preserves_checkCompositeWF (ctx : BlockContext)
    (lhsNodes rhsNodes : List IRNode)
    (hlhs : checkCompositeWF (ctx.plug lhsNodes) = true)
    (fresh : ctx.FreshDefinitions rhsNodes)
    (hrhs_L1 :
      let boundInputs := ctx.host.boundary.operands.foldl (fun acc (_, vs) => acc ++ vs) []
      match ctx.host.body.kind with
      | .ssaCFG =>
          checkNodesDominanceL1 boundInputs (ctx.plug rhsNodes).body
            (computeDominators (ctx.plug rhsNodes).body) ctx.blockId ctx.preNodes.length
            (boundInputs ++ ctx.blockArgs ++ nodesDirectResults ctx.preNodes) rhsNodes = true
      | .graphRegion =>
          checkNodesChildrenL1
            (boundInputs ++ regionTopLevelDefined (ctx.plug rhsNodes).body) rhsNodes = true)
    (hrhs_L3 : checkNodesSegments_L3_deep rhsNodes = true)
    (hrhs_Pl :
      let initAnc := match ctx.host.boundary.enclosingOp? with | some p => [p] | none => []
      checkNodesPlacement_deep ctx.host.boundary.enclosingOp? initAnc rhsNodes = true)
    (hrhs_L4 : checkNodesTermChildren_L4 rhsNodes = true)
    (hrhs_L5 : checkNodesSymbols_L5_deep rhsNodes = true)
    (hdefs : ∀ v, (nodesDirectResults lhsNodes).contains v = (nodesDirectResults rhsNodes).contains v)
    (hterm :
      blockTerminator? ⟨ctx.blockId, ctx.blockArgs, ctx.preNodes ++ lhsNodes ++ ctx.postNodes⟩ =
      blockTerminator? ⟨ctx.blockId, ctx.blockArgs, ctx.preNodes ++ rhsNodes ++ ctx.postNodes⟩)
    (hnoMid :
      checkNoMidBlockTerminators_L4 (ctx.preNodes ++ rhsNodes ++ ctx.postNodes) = true)
    (hsyms :
      (lhsNodes.filterMap extractNodeSymbolDef?).map (·.name) =
      (rhsNodes.filterMap extractNodeSymbolDef?).map (·.name)) :
    checkCompositeWF (ctx.plug rhsNodes) = true := by
  have edges : (ctx.focus lhsNodes).forwarded = (ctx.focus rhsNodes).forwarded := by
    simp only [IRBlock.forwarded, BlockContext.focus, hterm]
  rw [boundary_inputs ctx.host] at hrhs_L1
  exact BlockContext.WellPlaced.preserves ⟨by simpa only [SSA.nilNodes, SSA.nilRegion] using hrhs_L1,
    hrhs_L3, hrhs_Pl, hrhs_L4, hrhs_L5, fresh, .of_reads (fun v _ => hdefs v),
    edges, fun _ => hterm, hnoMid⟩ hlhs hsyms

end Essence
