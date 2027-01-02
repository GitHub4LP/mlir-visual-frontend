module

public import Essence.Morphism.Block.Placement

/-! Output visibility under the same use-def correspondence as block substitution. -/

public section

namespace Essence

/-- The weak mode allows pending visibility. Strict mode requires a decision. -/
def BoundaryOutputReport.Valid (r : BoundaryOutputReport) (strict : Bool) : Prop :=
  r.diagnostics = [] ∧ (strict = true → r.unresolved = false)

namespace SSA

private def yielded (r : IRRegion) (arity : Nat) : Bool :=
  !(exitBlocks r).isEmpty && (exitBlocks r).all (fun b => blockYieldsBoundary b arity)

private def visibleOutput (c : CompositeDef) (strict : Bool) (v : ValueId) : Prop :=
  v ∈ c.boundary.operands.flatMap Prod.snd ∨
  ∃ bid, (origins c.body.blocks v).head? = some bid ∧
    (yielded c.body (c.boundary.results.flatMap Prod.snd).length = true ∨
    checkBoundaryOutputVisibility c.body bid = .accept ∨
    (strict = false ∧ checkBoundaryOutputVisibility c.body bid = .unknown))

private theorem outputs (c : CompositeDef) (strict : Bool) : (checkBoundaryOutputs c).Valid strict ↔
    ∀ v ∈ c.boundary.results.flatMap Prod.snd, visibleOutput c strict v := by
  unfold checkBoundaryOutputs
  dsimp only
  split
  · rename_i h
    simp [List.isEmpty_iff.mp h, BoundaryOutputReport.Valid, BoundaryOutputReport.unresolved]
  · rename_i hne
    clear hne
    generalize h : c.boundary.results.flatMap Prod.snd = vs
    generalize hn : vs.length = arity
    simp only [visibleOutput, h, hn, yielded, ← first]
    clear h hn
    induction vs with
    | nil => simp [BoundaryOutputReport.Valid, BoundaryOutputReport.unresolved]
    | cons v vs ih =>
      rw [List.foldr_cons, List.forall_mem_cons, ← ih]
      generalize List.foldr _ _ vs = acc
      by_cases hin : v ∈ c.boundary.operands.flatMap Prod.snd
      · simp [hin]
      · simp only [List.contains_iff_mem, hin, ↓reduceIte, false_or]
        cases findDefInRegion c.body v with
        | none => simp [BoundaryOutputReport.Valid]
        | some k =>
          rcases k with ⟨bid, i⟩
          simp only [Option.map_some, Option.some.injEq, exists_eq_left']
          split
          · simp_all
          · cases checkBoundaryOutputVisibility c.body bid <;> cases strict <;> simp_all [BoundaryOutputReport.Valid, BoundaryOutputReport.unresolved] <;> grind

private theorem visibility {a b : IRRegion}
    (ids : a.blocks.map (·.id) = b.blocks.map (·.id))
    (exits : (exitBlocks a).map (·.id) = (exitBlocks b).map (·.id))
    (kind : a.kind = b.kind) (dom : a.kind = .ssaCFG → computeDominators a = computeDominators b)
    (bid : BlockId) : checkBoundaryOutputVisibility a bid = checkBoundaryOutputVisibility b bid := by
  have ex : (exitBlocks a).isEmpty = (exitBlocks b).isEmpty := by
    simpa using congrArg List.isEmpty exits
  have has : a.blocks.any (·.id == bid) = b.blocks.any (·.id == bid) := by
    simpa [List.any_map, Function.comp_def] using congrArg (fun l => l.any (· == bid)) ids
  have all (d) : (exitBlocks a).all (fun e => blockDominates d bid e.id) =
      (exitBlocks b).all (fun e => blockDominates d bid e.id) := by
    simpa [List.all_map, Function.comp_def] using congrArg (fun l => l.all (blockDominates d bid)) exits
  unfold checkBoundaryOutputVisibility
  cases ha : exitBlocks a <;> cases hb : exitBlocks b <;> simp [ha,hb] at ex <;> try rfl
  rw [has, ← kind]
  cases hk : a.kind with
  | graphRegion => rfl
  | ssaCFG =>
    have he := all (computeDominators b)
    simp only [ha, hb] at he
    simp only [dom hk, he]

private theorem yield_subst (σ : SSAMap) (n : Nat) (b : IRBlock) :
    blockYieldsBoundary (block σ b) n = blockYieldsBoundary b n := by
  simp only [blockYieldsBoundary, blockTerminator?, block, nodes, List.getLast?_map]
  cases b.nodes.getLast? <;> simp only [Option.map_none, Option.map_some, operands, List.length_map] <;> rfl

private theorem exits_subst (σ : SSAMap) (r : IRRegion) :
    exitBlocks (substValsRegion σ r) = (exitBlocks r).map (block σ) := by
  simp [exitBlocks, isExitBlock, substValsRegion, blocks, List.filter_map, Function.comp_def]; rfl

private theorem graphVisible (r : IRRegion) (hk : r.kind = .graphRegion) (v bid arity)
    (hd : (origins r.blocks v).head? = some bid) (hy : yielded r arity = true) :
    checkBoundaryOutputVisibility r bid = .accept := by
  have hm := List.mem_of_mem_head? (show bid ∈ (origins r.blocks v).head? by simp [hd])
  obtain ⟨b, hb, e⟩ := List.mem_map.mp hm
  have has : r.blocks.any (·.id == bid) = true := List.any_eq_true.mpr
    ⟨b, (List.mem_filter.mp hb).1, beq_iff_eq.mpr e⟩
  simp only [yielded, Bool.and_eq_true] at hy
  unfold checkBoundaryOutputVisibility
  cases hx : exitBlocks r <;> simp only [hx, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true] at hy
  · exact False.elim hy.1
  · simp only [has, hk, Bool.and_true, ↓reduceIte]

end SSA

namespace BlockContext
open SSA

/-- No new output diagnostic, and no new pending visibility when the source
    was fully decided. Per-exit yields keep their local dominance check. -/
theorem WellPlaced.outputs {ctx : BlockContext} {xs ys : List IRNode} {σ : SSAMap}
    (wf : ctx.WellPlaced xs ys σ) (strict : Bool)
    (old : (checkBoundaryOutputs (ctx.plug xs)).Valid strict) :
    (checkBoundaryOutputs (redirectResults (ctx.plug ys) σ)).Valid strict := by
  let a := (ctx.plug xs).body
  let b := (ctx.plug ys).body
  let c := substValsRegion σ b
  have k : a.kind = c.kind := by simp [a, c, b, plug, substValsRegion]
  have ids : a.blocks.map (·.id) = c.blocks.map (·.id) := by
    simp [a, c, b, plug, substValsRegion, blocks, block, Function.comp_def]
  have exit : isExitBlock (ctx.focus xs) = isExitBlock (ctx.focus ys) := by
    simp only [isExitBlock, blockSuccIds_forwarded, wf.forwarding]
  have ex : (exitBlocks a).map (·.id) = (exitBlocks c).map (·.id) := by
    rw [exits_subst]
    unfold focus at exit
    simp only [exitBlocks, a, b, plug, List.filter_append, List.filter_cons, List.map_map, exit]
    split <;> simp [Function.comp_def, block]
  have dom (hk : a.kind = .ssaCFG) : computeDominators a = computeDominators c := by
    rw [doms]; exact plug_computeDominators_eq ctx xs ys (wf.last hk)
  have yields (hk : a.kind = .ssaCFG) (n) : yielded a n = yielded c n := by
    have eq : blockYieldsBoundary (ctx.focus xs) n = blockYieldsBoundary (ctx.focus ys) n := by
      unfold blockYieldsBoundary; rw [wf.last hk]
    unfold focus at eq exit
    unfold yielded
    rw [exits_subst]
    simp only [List.isEmpty_map, List.all_map, Function.comp_def, yield_subst]
    simp only [exitBlocks, a, b, plug, List.filter_append, List.filter_cons, exit]
    split <;> simp only [List.isEmpty_append, List.isEmpty_cons, List.all_append, List.all_cons, eq]
  rw [SSA.outputs] at old ⊢
  rw [(redirectResults_boundary _ _).2]
  intro v hv
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
  simp only [visibleOutput, body, (redirectResults_boundary _ _).1, (redirectResults_boundary _ _).2,
    List.length_map] at old ⊢
  have wire := wf.wiring
  rcases old _ hu with hin | ⟨bid, hd, ok⟩
  · exact .inl (by change redirected σ u ∈ _; rw [wire.fixed.split.1.split.1.split.1.split.1.split.1 u hin]; exact hin)
  have live : u ∈ ctx.frameReads := List.mem_append_right _ (List.mem_append_right _ hu)
  rcases wire.routes u live (by intro h; simp [h] at hd) with hin | same
  · exact .inl hin
  · have hc : (origins c.blocks (redirected σ u)).head? = some bid := by
      unfold c b; rw [substValsRegion, origins_subst, ← same]; exact hd
    refine .inr ⟨bid, hc, ?_⟩
    have vis := visibility ids ex k dom bid
    rcases ok with hy | ok
    · cases hk : a.kind with
      | graphRegion => exact .inr (.inl (vis ▸ graphVisible a hk u bid _ hd hy))
      | ssaCFG => exact .inl ((yields hk _).symm.trans hy)
    · exact .inr (by rw [← vis]; exact ok)

end BlockContext
end Essence
