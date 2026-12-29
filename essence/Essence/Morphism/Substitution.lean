import Essence.Morphism.Rewrite
import Essence.Morphism.Redirect
import Essence.Morphism.Instantiation

/-! Sufficient local conditions for substitution in an arbitrary block context. -/

namespace Essence

namespace EffectSet

/-- A known upper bound must stay known. Retain allocation evidence used to
    hide effects in the surrounding graph, even when other effects disappear. -/
def Refines (before after : EffectSet) : Prop :=
  ∀ es, before = .known es → ∃ fs, after = .known fs ∧ fs ⊆ es ∧
    ∀ e ∈ es, e.kind = .alloc → e ∈ fs

private theorem union_assoc (a b c : EffectSet) : (a.union b).union c = a.union (b.union c) := by
  cases a <;> cases b <;> cases c <;> try rfl
  simp only [union, List.filter_append, List.filter_filter, List.append_assoc]
  congr 3
  apply List.filter_congr
  intro e _
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
    List.contains_iff_mem, mem_union]
  grind

theorem Refines.refl (a : EffectSet) : a.Refines a :=
  fun es he => ⟨es, he, List.Subset.refl es, fun _ h _ => h⟩

theorem Refines.union {a b c d : EffectSet} (ac : a.Refines c) (bd : b.Refines d) :
    (a.union b).Refines (c.union d) := by
  intro es he
  cases a with
  | unknown => contradiction
  | known a =>
    cases b with
    | unknown => contradiction
    | known b =>
      obtain ⟨u, rfl, uSub, uAlloc⟩ := ac a rfl
      obtain ⟨v, rfl, vSub, vAlloc⟩ := bd b rfl
      cases he
      refine ⟨_, rfl, fun e h => ?_, fun e h k => ?_⟩
      · exact mem_union.mpr ((mem_union.mp h).imp (@uSub e) (@vSub e))
      · exact mem_union.mpr ((mem_union.mp h).imp (fun he => uAlloc e he k) (fun he => vAlloc e he k))

private theorem nodes_append (xs ys : List IRNode) : effectiveEffectsNodes (xs ++ ys) =
    (effectiveEffectsNodes xs).union (effectiveEffectsNodes ys) := by
  induction xs with
  | nil =>
    simp only [List.nil_append, effectiveEffectsNodes, empty]
    cases effectiveEffectsNodes ys <;> simp [union, List.filter_eq_self.mpr]
  | cons x xs ih => simp only [List.cons_append, effectiveEffectsNodes, ih, union_assoc]

private theorem blocks_append (xs ys : List IRBlock) : effectiveEffectsBlocks (xs ++ ys) =
    (effectiveEffectsBlocks xs).union (effectiveEffectsBlocks ys) := by
  induction xs with
  | nil =>
    simp only [List.nil_append, effectiveEffectsBlocks, empty]
    cases effectiveEffectsBlocks ys <;> simp [union, List.filter_eq_self.mpr]
  | cons x xs ih => cases x; simp only [List.cons_append, effectiveEffectsBlocks, ih, union_assoc]

theorem Refines.plug (ctx : BlockContext) {xs ys : List IRNode}
    (h : Refines (effectiveEffectsNodes xs) (effectiveEffectsNodes ys)) :
    Refines (effectiveEffectsRegion (ctx.plug xs).body) (effectiveEffectsRegion (ctx.plug ys).body) := by
  simp only [BlockContext.plug, effectiveEffectsRegion, blocks_append, effectiveEffectsBlocks, nodes_append]
  exact (((refl _).union ((((refl _).union h).union (refl _)).union (refl _))).union (refl _))

/-- Before hiding effects, compare the published slots and retain the identity
    of each allocation. Otherwise removing a producer can expose a sibling read. -/
private theorem Refines.exported {a b : CompositeDef} {σ : SSAMap} (same : a.boundary = b.boundary)
    (h : Refines (effectiveEffectsRegion a.body) (effectiveEffectsRegion b.body))
    (ports : SSA.Ports σ a b)
    (escape : (redirectResults b σ).effectSummary.escapingVals ⊆ a.effectSummary.escapingVals) :
    effectSetSubsumes (redirectResults b σ).effectSummary.effect.effects a.effectSummary.effect.effects = true := by
  have ports := ports.2
  generalize ha : effectiveEffectsRegion a.body = raw at h ports
  cases raw with
  | unknown => simp [CompositeDef.effectSummary, ha, eliminateLocalEffects, exportEffects, effectSetSubsumes]
  | known es =>
    obtain ⟨mid, hb, sub, alloc⟩ := h es rfl
    obtain ⟨fs, hf, back, fwd⟩ := (SSA.regionEffects σ b.body).1 mid hb
    rw [← SSA.body σ b] at hf
    rw [hf] at ports
    have keep (e) (he : e ∈ es) (k : e.kind = .alloc) : e ∈ fs := by
      simpa only [(ports e he).1 k, or_self] using fwd e (alloc e he k)
    have localAlloc (inputs : List ValueId) :
        collectLocalAllocs (.known es) inputs ⊆ collectLocalAllocs (.known fs) inputs := by
      intro v hv
      obtain ⟨e, he, eq⟩ := List.mem_filterMap.mp hv
      by_cases k : e.kind = .alloc
      · exact List.mem_filterMap.mpr ⟨_, keep _ he k, eq⟩
      · simp [k] at eq
    have inputs : (redirectResults b σ).boundary.operands = a.boundary.operands := by
      rw [(redirectResults_boundary _ _).1, same]
    simp only [CompositeDef.effectSummary, ha, hf, inputs, eliminateLocalEffects, exportEffects,
      effectSetSubsumes, List.all_eq_true, List.contains_iff_mem] at escape ⊢
    intro y hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    obtain ⟨hm, vis⟩ := List.mem_filter.mp hz
    obtain ⟨x, hx, moved⟩ := back z hm
    have old := sub hx
    obtain ⟨origin, published⟩ := (ports _ old).2 z hm moved
    refine List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨old, ?_⟩, published.symm⟩
    rw [origin] at vis
    cases target : effectOrigin a.effectProjection.edges x with
    | val v =>
      rw [target] at vis
      simp only [Bool.not_eq_true', ← Bool.not_eq_true, Bool.and_eq_true, List.contains_iff_mem] at vis ⊢
      exact fun ⟨hv, hn⟩ => vis ⟨localAlloc _ hv, fun h => hn (escape h)⟩
    | _ => rfl

end EffectSet

namespace Speculatability

private theorem resolved {a b : Speculatability} (ha : a ≠ .recursive) (hb : b ≠ .recursive) :
    a.meet b ≠ .recursive := by cases a <;> cases b <;> simp_all [meet]

private theorem resolved_nodes (ns : List IRNode) : effectiveSpecNodes ns ≠ .recursive := by
  induction ns using effectiveSpecNodes.induct
    (motive1 := fun n => effectiveSpecNode n ≠ .recursive)
    (motive2 := fun rs => effectiveSpecRegions rs ≠ .recursive)
    (motive3 := fun r => effectiveSpecRegion r ≠ .recursive)
    (motive4 := fun bs => effectiveSpecBlocks bs ≠ .recursive) with
  | case1 n h ih => simpa only [effectiveSpecNode, h] using ih
  | case2 n h => rw [effectiveSpecNode]; split <;> first | exact h | contradiction
  | case4 _ _ a b | case7 _ _ _ _ a b | case9 _ _ a b =>
    first | rw [effectiveSpecRegions] | rw [effectiveSpecBlocks] | rw [effectiveSpecNodes]
    exact resolved a b
  | case5 r ih => rwa [effectiveSpecRegion]
  | _ => simp [effectiveSpecNodes, effectiveSpecBlocks, effectiveSpecRegions]

private theorem meet_assoc (a b c : Speculatability) : (a.meet b).meet c = a.meet (b.meet c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem mono {a b : Speculatability} (c : Speculatability) (hc : c ≠ .recursive)
    (h : specLe a b = true) : specLe (a.meet c) (b.meet c) = true := by
  cases a <;> cases b <;> cases c <;> first | rfl | contradiction

private theorem nodes (a b : List IRNode) : effectiveSpecNodes (a ++ b) =
    (effectiveSpecNodes a).meet (effectiveSpecNodes b) := by
  induction a <;> simp only [List.nil_append, List.cons_append, effectiveSpecNodes, meet_always_left, *, meet_assoc]

private theorem blocks (bs : List IRBlock) : effectiveSpecBlocks bs = effectiveSpecNodes (bs.flatMap (·.nodes)) := by
  induction bs with
  | nil => simp [effectiveSpecBlocks, effectiveSpecNodes]
  | cons b _ ih => cases b; simp only [List.flatMap_cons, effectiveSpecBlocks, nodes, ih]

theorem resolved_region (r : IRRegion) : effectiveSpecRegion r ≠ .recursive := by
  rw [effectiveSpecRegion, blocks]
  exact resolved_nodes _

theorem resolved_regions (rs : List IRRegion) : effectiveSpecRegions rs ≠ .recursive := by
  induction rs with
  | nil => simp [effectiveSpecRegions]
  | cons r rs ih => rw [effectiveSpecRegions]; exact resolved (resolved_region r) ih

theorem plug (ctx : BlockContext) {xs ys : List IRNode}
    (h : specLe (effectiveSpecNodes xs) (effectiveSpecNodes ys) = true) :
    specLe (effectiveSpecRegion (ctx.plug xs).body) (effectiveSpecRegion (ctx.plug ys).body) = true := by
  have splitSpec (ns : List IRNode) : effectiveSpecRegion (ctx.plug ns).body =
      (effectiveSpecNodes ns).meet (effectiveSpecNodes ((ctx.plug []).body.blocks.flatMap (·.nodes))) := by
    simp only [BlockContext.plug, effectiveSpecRegion, blocks, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, nodes, meet_assoc]
    have swap (a b c : Speculatability) : a.meet (b.meet c) = b.meet (a.meet c) := by
      rw [← meet_assoc, meet_comm a b, meet_assoc]
    rw [swap _ (effectiveSpecNodes ns), swap _ (effectiveSpecNodes ns)]
  rw [splitSpec, splitSpec]
  exact mono _ (resolved_nodes _) h

end Speculatability

namespace BlockContext

/-- Each new edge must already be reachable. Arbitrary seeds cover both
    allocations and individual boundary slots. -/
def NoNewAliases (xs ys : List IRNode) : Prop :=
  ∀ d s, (d, s) ∈ collectEscapeEdgesNodes ys → Escapes (collectEscapeEdgesNodes xs) [d] s

theorem escape_edges (ctx : BlockContext) (ns : List IRNode) (edge : ValueId × ValueId) :
    edge ∈ collectEscapeEdgesRegion (ctx.plug ns).body ↔
      edge ∈ collectEscapeEdgesNodes ns ∨ edge ∈ successorEscapeEdges (ctx.plug ns).body ∨
        edge ∈ collectEscapeEdgesBlocks (ctx.plug []).body.blocks := by
  have nodes (a b : List IRNode) : collectEscapeEdgesNodes (a ++ b) =
      collectEscapeEdgesNodes a ++ collectEscapeEdgesNodes b := by
    induction a <;> simp [collectEscapeEdgesNodes, *, List.append_assoc]
  have blocks (a b : List IRBlock) : collectEscapeEdgesBlocks (a ++ b) =
      collectEscapeEdgesBlocks a ++ collectEscapeEdgesBlocks b := by
    induction a with
    | nil => simp [collectEscapeEdgesBlocks]
    | cons b _ ih => cases b; simp [collectEscapeEdgesBlocks, ih, List.append_assoc]
  simp only [collectEscapeEdgesRegion, plug, List.append_nil, blocks, collectEscapeEdgesBlocks,
    nodes, List.mem_append]
  grind

theorem escapes_mono (ctx : BlockContext) {xs ys : List IRNode}
    (edges : (ctx.focus xs).forwarded = (ctx.focus ys).forwarded) (paths : NoNewAliases xs ys)
    (seeds : List ValueId) {v : ValueId} (hv : Escapes (collectEscapeEdgesRegion (ctx.plug ys).body) seeds v) :
    Escapes (collectEscapeEdgesRegion (ctx.plug xs).body) seeds v := by
  induction hv with
  | seed h => exact .seed h
  | @step d s he _ ih =>
    rw [ctx.escape_edges, ← ctx.forwarding_eq xs ys edges] at he
    rcases he with he | he
    · have path := paths d s he
      clear he
      induction path with
      | seed hd => simpa only [List.mem_singleton.mp hd] using ih
      | step h _ inner => exact .step ((ctx.escape_edges _ _).mpr (.inl h)) inner
    · exact .step ((ctx.escape_edges _ _).mpr (.inr he)) ih

end BlockContext

namespace SSA

variable {σ} {ctx : BlockContext} {xs ys : List IRNode}

private theorem extend {es : List (ValueId × ValueId)} {s : List ValueId} {v w : ValueId}
    (start : Escapes es s v) (path : Escapes es [v] w) : Escapes es s w := by
  induction path with
  | seed h => simpa only [List.mem_singleton.mp h] using start
  | step h _ ih => exact .step h ih

theorem Paths.escape (paths : Paths σ xs) (edges : (ctx.focus xs).forwarded = (ctx.focus ys).forwarded)
    (aliases : BlockContext.NoNewAliases xs ys) (seeds : List ValueId) {v : ValueId}
    (after : Escapes (collectEscapeEdgesRegion (redirectResults (ctx.plug ys) σ).body)
      (seeds.map (redirected σ)) v) : Escapes (collectEscapeEdgesRegion (ctx.plug xs).body) seeds v := by
  have follow {u} (hu : Escapes (collectEscapeEdgesRegion (ctx.plug xs).body) seeds u) :
      Escapes (collectEscapeEdgesRegion (ctx.plug xs).body) seeds (redirected σ u) := by
    rcases redirected_mem (σ := σ) u with eq | mem
    · rwa [eq]
    · have path : Escapes (collectEscapeEdgesNodes xs) [u] (redirected σ u) := paths _ mem
      apply extend hu
      generalize redirected σ u = w at path ⊢
      induction path with
      | seed h => exact .seed h
      | step h _ ih => exact .step ((ctx.escape_edges _ _).mpr (.inl h)) ih
  rw [body, (regionEffects σ (ctx.plug ys).body).2.2] at after
  induction after with
  | seed h =>
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h
    exact follow (.seed hu)
  | @step d w h _ ih =>
    obtain ⟨⟨u,t⟩, ht, eq⟩ := List.mem_map.mp h
    cases eq
    exact follow (extend ih (ctx.escapes_mono edges aliases [u] (.step ht (.seed (by simp)))))

private theorem mappedRows
    (rows : (ctx.plug xs).body.returnRows = (ctx.plug ys).body.returnRows) (σ : SSAMap) :
    (redirectResults (ctx.plug ys) σ).body.returnRows =
      (ctx.plug xs).body.returnRows.map (List.map (redirected σ)) := by
  rw [body, returnRows, rows]

theorem Paths.aliases (paths : Paths σ xs) (edges : (ctx.focus xs).forwarded = (ctx.focus ys).forwarded)
    (rows : (ctx.plug xs).body.returnRows = (ctx.plug ys).body.returnRows)
    (aliases : BlockContext.NoNewAliases xs ys) :
    aliasesWithin (redirectResults (ctx.plug ys) σ).effectSummary.effect (ctx.plug xs).effectSummary.effect = true := by
  have sub (before after : CompositeBoundary) (hi : after.operands = before.operands)
      (ho : after.results = before.results.map (Prod.map id (List.map (redirected σ)))) :
      ∀ a ∈ boundaryAliases after (collectEscapeEdgesRegion (redirectResults (ctx.plug ys) σ).body)
        (redirectResults (ctx.plug ys) σ).body.returnRows,
        a ∈ boundaryAliases before (collectEscapeEdgesRegion (ctx.plug xs).body) (ctx.plug xs).body.returnRows := by
    rintro ⟨i, j⟩ ha
    obtain ⟨r, o, hr, hop, v, hv, h⟩ := (mem_boundaryAliases_iff _ _ _ i j).mp ha
    rw [ho, List.getElem?_map] at hr
    obtain ⟨src, hs, rfl⟩ := Option.map_eq_some_iff.mp hr
    rw [hi] at hop
    have same : (redirectResults (ctx.plug ys) σ).body.returnRows.flatMap (after.resultSlice i) =
        ((ctx.plug xs).body.returnRows.flatMap (before.resultSlice i)).map (redirected σ) := by
      simp [mappedRows rows, CompositeBoundary.resultSlice, ho, List.flatMap_map, List.map_flatMap,
        Function.comp_def, Prod.map]
    simp only [same, Prod.map, ← List.map_append] at h
    exact (mem_boundaryAliases_iff _ _ _ i j).mpr ⟨src, o, hs, hop, v, hv, paths.escape edges aliases _ h⟩
  let b := (ctx.plug xs).boundary
  let a := (redirectResults (ctx.plug ys) σ).boundary
  have mapped : a = { b with results := b.results.map (Prod.map id (List.map (redirected σ))) } :=
    boundary _ _
  have same : a.grouped = b.grouped := by
    simp [mapped, CompositeBoundary.grouped, Prod.map, Function.comp_def]
  have lens : a.results.map (·.2.length) = b.results.map (·.2.length) := by
    simp [mapped, Prod.map, Function.comp_def]
  have ops : a.operands = b.operands := by rw [mapped]
  dsimp only [a, b] at same lens ops
  simp only [aliasesWithin, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true,
    List.contains_iff_mem, _root_.beq_iff_eq]
  refine ⟨sub b a (by rw [mapped]) (by rw [mapped]), .inl (.inl ⟨?_, ?_⟩)⟩
  · simp only [EffectMech.partition, CompositeDef.effectSummary, CompositeDef.elementBindings,
      ops, same, lens]
    split <;> rfl
  · have fine := sub b.elements a.elements (by rw [mapped, CompositeBoundary.elements_mapResults])
      (by rw [mapped, CompositeBoundary.elements_mapResults])
    simp only [EffectMech.elementAliases, CompositeDef.effectSummary, CompositeDef.elementBindings, same]
    split
    · simp
    · exact fine

theorem Paths.escaping (paths : Paths σ xs) (edges : (ctx.focus xs).forwarded = (ctx.focus ys).forwarded)
    (rows : (ctx.plug xs).body.returnRows = (ctx.plug ys).body.returnRows)
    (aliases : BlockContext.NoNewAliases xs ys) :
    (redirectResults (ctx.plug ys) σ).effectSummary.escapingVals ⊆ (ctx.plug xs).effectSummary.escapingVals := by
  intro v hv
  simp only [CompositeDef.effectSummary, List.mem_eraseDups, mem_computeEscapingValues_iff] at hv ⊢
  apply paths.escape edges aliases
  rw [List.map_append, List.map_flatten, rows, body]
  rw [(redirectResults_boundary _ _).2, body, returnRows] at hv
  exact hv

end SSA

namespace BlockContext

/-- Sufficient conditions on the local effects, before hiding allocations. -/
structure EffectRefines (xs ys : List IRNode) : Prop where
  effects : (effectiveEffectsNodes xs).Refines (effectiveEffectsNodes ys)
  speculation : specLe (effectiveSpecNodes xs) (effectiveSpecNodes ys) = true
  aliases : NoNewAliases xs ys

/-- The same SSA map controls aliases, exported slots and allocation identity. -/
theorem EffectRefines.redirect {ctx : BlockContext} {xs ys : List IRNode} {σ : SSAMap}
    (h : EffectRefines xs ys) (edges : (ctx.focus xs).forwarded = (ctx.focus ys).forwarded)
    (rows : (ctx.plug xs).body.returnRows = (ctx.plug ys).body.returnRows)
    (paths : SSA.Paths σ xs) (ports : SSA.Ports σ (ctx.plug xs) (ctx.plug ys)) :
    hostEffectsOK (ctx.plug xs) (redirectResults (ctx.plug ys) σ) false = true := by
  have escape := paths.escaping edges rows h.aliases
  simp only [hostEffectsOK, EffectMech.coversEffects, Bool.and_eq_true, Bool.false_or, List.all_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem]
  refine ⟨⟨⟨⟨EffectSet.Refines.exported rfl (h.effects.plug ctx) ports escape, ?_⟩, ports.1⟩, ?_⟩,
    paths.aliases edges rows h.aliases⟩
  · change specLe (effectiveSpecRegion (ctx.plug xs).body)
      (effectiveSpecRegion (redirectResults (ctx.plug ys) σ).body) = true
    rw [SSA.body, (SSA.regionEffects σ _).2.1]
    exact Speculatability.plug ctx h.speculation
  · intro v _
    by_cases hv : v ∈ (redirectResults (ctx.plug ys) σ).effectSummary.escapingVals
    · exact .inr (escape hv)
    · exact .inl hv

theorem effects_mono (ctx : BlockContext) {xs ys : List IRNode}
    (edges : (ctx.focus xs).forwarded = (ctx.focus ys).forwarded)
    (rows : (ctx.plug xs).body.returnRows = (ctx.plug ys).body.returnRows) (h : EffectRefines xs ys)
    (ports : SSA.Ports [] (ctx.plug xs) (ctx.plug ys)) :
    hostEffectsOK (ctx.plug xs) (ctx.plug ys) false = true :=
  h.redirect edges rows (σ := []) (by simp [SSA.Paths]) ports

theorem Wiring.retain {ctx : BlockContext} {xs ys : List IRNode} {inputs : List ValueId}
    (w : ctx.Wiring xs ys [] inputs) : ∀ v ∈ collectFreeCapturesBlocks [] (ctx.plug []).body.blocks,
    v ∈ ctx.scope inputs xs → v ∈ ctx.scope inputs ys := by
  intro v hv
  have used := SSA.capturesBlocks _ _ hv
  have nodes (a b : List IRNode) : collectUsedValsNodes (a ++ b) = collectUsedValsNodes a ++ collectUsedValsNodes b := by
    induction a <;> simp [collectUsedValsNodes, *, List.append_assoc]
  have blocks (a b : List IRBlock) : collectUsedValsBlocks (a ++ b) = collectUsedValsBlocks a ++ collectUsedValsBlocks b := by
    induction a with
    | nil => simp [collectUsedValsBlocks]
    | cons u _ ih => cases u; simp [collectUsedValsBlocks, ih, List.append_assoc]
  have live : v ∈ ctx.frameReads := by
    simp only [plug, List.append_nil, blocks, collectUsedValsBlocks, nodes, List.mem_append, frameReads, siblingReads, otherBlockReads] at used ⊢
    grind
  exact w.routes.top (fun _ _ h => h) v live

/-- The same local replacement preserves the intrinsic structural checks,
    three-valued contextual refinement and the driver's effect guard. -/
theorem substitution (ctx : BlockContext) {xs ys : List IRNode} {ts rs : List VarId}
    (rule : LocalRefines xs ys ts rs) (effect : EffectRefines xs ys) (wf : ctx.WellPlaced xs ys)
    (ports : SSA.Ports [] (ctx.plug xs) (ctx.plug ys))
    (links : (ctx.plug xs).delegation = (ctx.plug ys).delegation)
    (fresh : BoundaryContract.Hygienic ⟨ts, rs, nodesFormula ys⟩ (ctx.frame ys)
      (ctx.plug ys).extVars.tVars (ctx.plug ys).extVars.rVars)
    (captures : let inputs := ctx.host.boundary.operands.flatMap Prod.snd
                collectFreeCapturesNodes (ctx.scope inputs ys) ys ⊆ collectFreeCapturesNodes (ctx.scope inputs xs) xs)
    (source : checkCompositeWF (ctx.plug xs) = true) :
    checkCompositeWF (ctx.plug ys) = true ∧ (ctx.plug xs).ContextRefines (ctx.plug ys) ∧
      hostEffectsOK (ctx.plug xs) (ctx.plug ys) false = true := by
  refine ⟨wf.preserves source ?_, ctx.context_refines rule ⟨wf.forwarding, ctx.returnRows_eq wf.last, links, fresh, ?_, captures⟩,
    ctx.effects_mono wf.forwarding (ctx.returnRows_eq wf.last) effect ports⟩
  · rw [rule.defs.entries]
  · exact wf.wiring.retain

end BlockContext

/-- Canonicalization on either side preserves the same two implications. -/
theorem CompositeDef.ContextRefines.derived {a b : CompositeDef} (h : a.ContextRefines b)
    (m n : Nat) (o : ExtOracle) (ρ : Env) :
    let x := (deriveComposite a m).schema.formula
    let y := (deriveComposite b n).schema.formula
    (x.ExistsAccepts a.extVars o ρ → y.ExistsAccepts b.extVars o ρ) ∧
    (y.AllReject b.extVars o ρ → x.AllReject a.extVars o ρ) := by
  simp only [composite_inline_accepts_equiv, composite_inline_rejects_equiv]
  exact ⟨h.accepts o ρ, h.rejects o ρ⟩

end Essence
