module

public import Essence.Morphism.CFGEquiv
import all Essence.Morphism.Continuation
import all Essence.Query
import all Essence.Unify.Canonical
import all Essence.Morphism.Rewrite
import all Essence.IR.Effects
import all Essence.IR.EffectProjection

/-! Relate alias paths in a derived use and its actual continuation splice. -/

public section

namespace Essence.Inline

variable {m : SSAMap} {p tag : String} {r piece : IRRegion} {br : OpSchema}
  {x y : ValueId} {ctx : BlockContext} {n : IRNode} {d host : CompositeDef} {k : Nat}

private theorem destination {a b : ValueId} (h : (a, b) ∈ successorEscapeEdges r) :
    ∃ src ∈ r.blocks, ∃ dst ∈ r.blocks, dst.id ∈ blockSuccIds src ∧ a ∈ dst.args := by
  obtain ⟨src, hs, h⟩ := List.mem_flatMap.mp h
  obtain ⟨⟨bid, vs⟩, he, pair⟩ := List.mem_flatMap.mp h
  have ha := SuccessorFlow.destination pair
  cases found : r.blocks.find? (·.id == bid) with
  | none => simp [found] at ha
  | some dst =>
    have eq : dst.id = bid := by simpa using List.find?_some found
    have succ : blockSuccIds src = src.forwarded.map Prod.fst := blockSuccIds_forwarded src
    exact ⟨src, hs, dst, List.mem_of_find?_eq_some found,
      by rw [succ]; exact List.mem_map.mpr ⟨_, he, eq.symm⟩, by simpa [found] using ha⟩

private theorem arg_defined {bs : List IRBlock} {b : IRBlock} (mem : b ∈ bs) (arg : x ∈ b.args) :
    x ∈ blocksAllDefined bs := by
  induction bs with
  | nil => contradiction
  | cons a bs ih =>
    cases a
    rcases List.mem_cons.mp mem with rfl | h <;> simp [blocksAllDefined, *]

private theorem mappedOrigins (m : SSAMap) (p : String) (n : IRNode) :
    let f := mapHygienicVal m p
    (rename m p n).regionOrigins = n.regionOrigins.map (Prod.map f f) := by
  have regs (rs) : remapRegionsHygienic m p rs = rs.map (remapRegionHygienic m p) := by
    induction rs <;> simp [remapRegionsHygienic, *]
  dsimp only
  rw [IRNode.regionOrigins, IRNode.regionOrigins, ← RegionRouting.origins_map]
  simp only [IRNode.transferTable, ← TransferTable.ofBindings_map, rename, regs, List.map_map,
    Function.comp_def, renamedFlowBindings, ← List.map_flatten]

private theorem target_defined (n : IRNode) (h : (x, y) ∈ n.regionOrigins) :
    x ∈ nodeAllResults n ++ regionsAllDefined n.regions := by
  have target := n.schema.mechanisms.flow.routing.destination n.transferTable h
  simp only [IRNode.transferTable, TransferTable.ofBindings, List.flatten_cons, List.mem_append] at target
  rw [List.mem_append]
  refine target.imp id ?_
  generalize n.regions = rs
  induction rs with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons, List.flatten_cons, List.mem_append, regionsAllDefined]
    apply Or.imp _ ih
    simp only [IRRegion.flowBindings, regionAllDefined]
    cases r.blocks with
    | nil => simp
    | cons b bs => exact fun mem => arg_defined (by simp) mem

/-- Each backward edge starts at a definition. Track both endpoints
    through the same renaming, including edges inside child regions. -/
private def Mapped (m : SSAMap) (p : String) (defs : List ValueId)
    (es out : List (ValueId × ValueId)) : Prop :=
  out = es.map (Prod.map (mapHygienicVal m p) (mapHygienicVal m p)) ∧
    ∀ a b, (a, b) ∈ es → a ∈ defs

variable (m p) in
mutual
private theorem mapRegion (r : IRRegion) : Mapped m p (regionAllDefined r)
    (collectEscapeEdgesRegion r) (collectEscapeEdgesRegion (remapRegionHygienic m p r)) := by
  obtain ⟨eq, defs⟩ := mapBlocks r.blocks
  rw [Mapped, collectEscapeEdgesRegion, collectEscapeEdgesRegion, regionAllDefined, successorEscapeEdges, renamedEdges,
    List.map_append]
  refine ⟨by rw [remapRegionHygienic]; exact congrArg (_ ++ ·) eq, ?_⟩
  intro a b h
  rcases List.mem_append.mp h with e | e
  · obtain ⟨_, _, _, mem, _, arg⟩ := destination e
    exact arg_defined mem arg
  · exact defs _ _ e
termination_by sizeOf r

private theorem mapBlocks (bs : List IRBlock) : Mapped m p (blocksAllDefined bs)
    (collectEscapeEdgesBlocks bs) (collectEscapeEdgesBlocks (remapBlocksHygienic m p bs)) := by
  cases bs with
  | nil => simp [Mapped, remapBlocksHygienic, collectEscapeEdgesBlocks]
  | cons b bs =>
    cases b with | mk bid args ns =>
    obtain ⟨eq, defs⟩ := mapNodes ns
    obtain ⟨tail, rest⟩ := mapBlocks bs
    simp only [Mapped, remapBlocksHygienic, collectEscapeEdgesBlocks, blocksAllDefined,
      eq, tail, List.map_append, List.mem_append, true_and]
    grind
termination_by sizeOf bs

private theorem mapNodes (ns : List IRNode) : Mapped m p (nodesAllDefined ns)
    (collectEscapeEdgesNodes ns) (collectEscapeEdgesNodes (remapNodesHygienic m p ns)) := by
  cases ns with
  | nil => simp [Mapped, remapNodesHygienic, collectEscapeEdgesNodes]
  | cons n ns =>
    have := n.sizeOf_regions_lt
    obtain ⟨eq, defs⟩ := mapChildren n.regions
    obtain ⟨tail, rest⟩ := mapNodes ns
    have links : instantiateAliases (rename m p n) =
        (instantiateAliases n).map (Prod.map (mapHygienicVal m p) (mapHygienicVal m p)) :=
      instantiateAliases_map _ _ rfl rfl rfl
    rw [renamedNodes, List.map_cons, ← renamedNodes]
    simp only [Mapped, collectEscapeEdgesNodes, nodesAllDefined, List.map_append, links,
      mappedOrigins]
    simp only [show (rename m p n).regions = remapRegionsHygienic m p n.regions from rfl,
      eq, tail, List.mem_append, true_and]
    rintro a b (((edge | edge) | edge) | edge)
    · exact .inl (.inl (instantiateAliases_result edge))
    · exact .inl (List.mem_append.mp (target_defined n edge))
    · exact .inl (.inr (defs _ _ edge))
    · exact .inr (rest _ _ edge)
termination_by sizeOf ns
decreasing_by all_goals (subst_vars; simp_wf; omega)

private theorem mapChildren (rs : List IRRegion) : Mapped m p (regionsAllDefined rs)
    (collectEscapeEdgesRegions rs) (collectEscapeEdgesRegions (remapRegionsHygienic m p rs)) := by
  cases rs with
  | nil => simp [Mapped, remapRegionsHygienic, collectEscapeEdgesRegions]
  | cons r rs =>
    obtain ⟨eq, defs⟩ := mapRegion r
    obtain ⟨tail, rest⟩ := mapChildren rs
    simp only [Mapped, remapRegionsHygienic, collectEscapeEdgesRegions, regionsAllDefined,
      eq, tail, List.map_append, List.mem_append, true_and]
    grind
termination_by sizeOf rs
end

/-- A definition with unambiguous inputs cannot use an input as the
    destination of a backward edge. Entry arguments have no predecessors. -/
private theorem unbound (p : String) (unique : d.unambiguousInputs = true)
    (entry : entryBlockHasNoPreds d.body = true)
    (bind : bindValGroups [] (d.boundary.operands.map Prod.snd) n.operandVals = some m)
    (edge : (x, y) ∈ collectEscapeEdgesRegion d.body) : m.lookup x = none := by
  by_contra h
  have input : x ∈ d.boundary.operands.flatMap Prod.snd := by
    simpa only [List.flatMap_def] using inputKey bind h
  rw [collectEscapeEdgesRegion] at edge
  cases bs : d.body.blocks with
  | nil => simp [successorEscapeEdges, successorEdges, successorFacts, bs, collectEscapeEdgesBlocks] at edge
  | cons b rest =>
    simp only [CompositeDef.unambiguousInputs, bs, List.all_eq_true, Bool.and_eq_true] at unique
    have free : x ∉ nodesAllDefined b.nodes ++ blocksAllDefined rest := by
      simpa using (unique _ input).2
    apply free
    rcases List.mem_append.mp edge with cfg | nodes
    · obtain ⟨src, hs, dst, hd, succ, arg⟩ := destination cfg
      rw [bs] at hd
      rcases List.mem_cons.mp hd with rfl | mem
      · exact False.elim (entry_not_target bs entry hs succ)
      · exact List.mem_append_right _ (arg_defined mem arg)
    · rw [bs] at nodes
      cases b with | mk bid args ns =>
      rw [collectEscapeEdgesBlocks] at nodes
      exact (List.mem_append.mp nodes).elim
        (fun e => List.mem_append_left _ ((mapNodes m p ns).2 _ _ e))
        (fun e => List.mem_append_right _ ((mapBlocks m p rest).2 _ _ e))

/-- Each split edge starts at a continuation argument or a renamed
    definition. The original nodes include nested aliases and yields. -/
theorem splitCFG_escape_edges (kind : r.kind = .ssaCFG) (many : r.blocks.length > 1)
    (entry : entryBlockHasNoPreds r = true)
    {results : List ValueId}
    (ok : splitCFG br tag (remapRegionHygienic m (tag ++ "_body") r) results = .ok piece) :
    let f := mapHygienicVal m (tag ++ "_body")
    (x, y) ∈ collectEscapeEdgesRegion piece ↔
      (∃ a b, (a, b) ∈ collectEscapeEdgesRegion r ∧ f a = x ∧ f b = y) ∨
      ∃ row ∈ r.returnRows, ∃ v, (x, v) ∈ results.zip row ∧ f v = y := by
  have cfg := (splitCFG_connections .escape kind many entry ok).2
  simp only [collectEscapeEdgesRegion, successorEscapeEdges, splitCFG_blocks ok, List.mem_append, cfg,
    remapRegionHygienic, (mapBlocks m (tag ++ "_body") r.blocks).1,
    List.zip_map_right, List.mem_map, Prod.exists, Prod.map, Prod.mk.injEq, id_eq]
  grind

/-- A caller value cannot be the image of an unbound private name. -/
def Outside (m : SSAMap) (tag : String) (v : ValueId) : Prop :=
  ∀ a, m.lookup a = none → mapHygienicVal m (tag ++ "_body") a ≠ v

/-- Disjoint SSA names at the caller observations and the ends of frame
    edges. These conditions refer only to the original caller and renaming. -/
structure SeparateValues (ctx : BlockContext) (n : IRNode) (m : SSAMap) (tag : String) : Prop where
  inputs : ∀ v ∈ ctx.host.boundary.operands.flatMap Prod.snd, Outside m tag v
  outputs : ∀ v ∈ ctx.host.boundary.results.flatMap Prod.snd ++ (ctx.plug [n]).body.returnRows.flatten,
    Outside m tag v
  frame : ∀ a b, (a, b) ∈ successorEscapeEdges (ctx.plug [n]).body ∨
    (a, b) ∈ collectEscapeEdgesBlocks (ctx.plug []).body.blocks → Outside m tag a ∧ Outside m tag b

/-- Structural data of a split at a derived use. Escape paths do not
    depend on formula witnesses, flat bodies or resolved symbol hooks. -/
structure CFGUse (n : IRNode) (d : CompositeDef) (k : Nat) (m : SSAMap) (br : OpSchema)
    (tag : String) (piece : IRRegion) : Prop where
  decl : n.schema.Presents d k
  shape : checkNodeSegments_L3 n = true
  regions : n.regions = []
  inputs : n.operandVals.map List.length = d.boundary.operands.map (·.2.length)
  outputs : n.resultVals.map List.length = d.boundary.results.map (·.2.length)
  bind : bindValGroups [] (d.boundary.operands.map Prod.snd) n.operandVals = some m
  kind : d.body.kind = .ssaCFG
  many : d.body.blocks.length > 1
  entry : entryBlockHasNoPreds d.body = true
  split : splitCFG br tag (remapRegionHygienic m (tag ++ "_body") d.body) (nodeAllResults n) = .ok piece
  results : ∀ v ∈ nodeAllResults n, Outside m tag v
  bound : ∀ a b, m.lookup a = none → m.lookup b ≠ some (mapHygienicVal m (tag ++ "_body") a)

theorem CFGExpansion.use (s : CFGExpansion ctx n d k m br tag piece host) : CFGUse n d k m br tag piece := by
  refine ⟨s.decl, s.shape, s.leaf.regions, s.inputs, s.outputs, s.bind, s.kind, s.many, s.entry,
    s.split, ?_, s.fresh.bound⟩
  intro v hv a free eq
  apply s.fresh.privateSSA _ free
  rw [eq]
  exact List.mem_append_right _ (List.mem_append_right _ (List.mem_map.mpr ⟨_, hv, rfl⟩))

/-- Each exported position occurs at that index on some exit. Different
    positions may use different exits. -/
def Represented (d : CompositeDef) : Prop :=
  ∀ (i : Nat) v, (d.boundary.results.flatMap Prod.snd)[i]? = some v → ∃ row ∈ d.body.returnRows, row[i]? = some v

theorem CFGExpansion.represented (s : CFGExpansion ctx n d k m br tag piece host) : Represented d :=
  fun _ _ h => ⟨_, s.representative, h⟩

namespace CFGUse

variable (s : CFGUse n d k m br tag piece)
include s

private theorem call_iff :
    (x, y) ∈ collectEscapeEdgesNodes [n] ↔
      ∃ row ∈ d.boundary.results.flatMap Prod.snd :: d.body.returnRows,
        ∃ r, (x, r) ∈ (nodeAllResults n).zip row ∧
          ∃ v ∈ d.boundary.operands.flatMap Prod.snd, mapHygienicVal m (tag ++ "_body") v = y ∧
            Escapes (collectEscapeEdgesRegion d.body) [r] v := by
  have args : n.operandVals.flatten =
      (d.boundary.operands.flatMap Prod.snd).map (mapHygienicVal m (tag ++ "_body")) := by
    rw [List.flatMap_def, List.map_flatten, inputOrder s.bind (by simpa [Function.comp_def] using s.inputs.symm)]
  have pair (vs : List ValueId) (f : ValueId → ValueId) (v) :
      (y, v) ∈ (vs.map f).zip vs ↔ v ∈ vs ∧ f v = y := by
    induction vs <;> simp [*]; grind
  have same : collectEscapeEdgesNodes [n] = instantiateAliases n := by
    have route : n.schema.mechanisms.flow.routing = .positional := by rw [s.decl.flow]; rfl
    simp [collectEscapeEdgesNodes, s.regions, collectEscapeEdgesRegions, IRNode.regionOrigins,
      route, RegionRouting.origins, IRNode.transferTable, TransferTable.ofBindings]
  rw [same, IRNode.aliases_iff s.decl s.shape s.inputs s.outputs, args]
  simp only [pair, and_assoc]

/-- A path may traverse many private definitions. Reconstruct its original
    source up to the first shared input, then resume at the caller. -/
theorem cover (unique : d.unambiguousInputs = true) (start : Outside m tag x) (stop : Outside m tag y)
    (h : Escapes (collectEscapeEdgesRegion piece) [x] y) :
    Escapes (collectEscapeEdgesNodes [n]) [x] y := by
  let f := mapHygienicVal m (tag ++ "_body")
  let old := collectEscapeEdgesNodes [n]
  let via (w : ValueId) := ∃ u, Escapes old [x] u ∧ ∃ row ∈ d.body.returnRows,
    ∃ r, (u, r) ∈ (nodeAllResults n).zip row ∧ ∃ a, f a = w ∧ Escapes (collectEscapeEdgesRegion d.body) [r] a
  have close {w} (out : Outside m tag w) (path : x = w ∨ via w) : Escapes old [x] w := by
    rcases path with rfl | ⟨u, prev, row, hr, r, pair, a, eq, trace⟩
    · exact .seed (by simp)
    have input : a ∈ d.boundary.operands.flatMap Prod.snd := by
      simpa only [List.flatMap_def] using inputKey s.bind (fun free => out _ free eq)
    exact .step (s.call_iff.mpr ⟨row, .tail _ hr, r, pair, a, input, eq, trace⟩) prev
  apply close stop
  clear stop
  induction h with
  | seed hx => exact .inl (List.mem_singleton.mp hx).symm
  | @step u w he _ ih =>
    right
    rcases (splitCFG_escape_edges s.kind s.many s.entry s.split).mp he with
      ⟨a, b, e, rfl, rfl⟩ | ⟨row, hr, v, pair, rfl⟩
    · have privateA := unbound (tag ++ "_body") unique s.entry s.bind e
      rcases ih with eq | ⟨z, prev, row, hr, v, pair, c, eq, path⟩
      · exact False.elim (start _ privateA eq.symm)
      have same : c = a := by
        cases bound : m.lookup c with
        | none => exact (mapHygienicVal_private _ bound privateA).mp eq
        | some val =>
          exact False.elim (s.bound a c privateA (by rw [← eq]; simp [f, mapHygienicVal, bound]))
      subst c
      exact ⟨z, prev, row, hr, v, pair, b, rfl, .step e path⟩
    · have out := s.results u (List.of_mem_zip pair).1
      exact ⟨u, close out ih, row, hr, v, pair, v, rfl, .seed (by simp)⟩

/-- Even a boundary with extra conservative aliases covers all visible
    escapes after insertion. Recovering old paths requires exit evidence. -/
theorem no_new_escapes (splice : CFGSplice ctx n piece host) (unique : d.unambiguousInputs = true)
    (sep : SeparateValues ctx n m tag) (seen : Outside m tag y) (h : y ∈ host.effectSummary.escapingVals) :
    y ∈ (ctx.plug [n]).effectSummary.escapingVals :=
  splice.escaping _ sep.outputs sep.frame (fun _ _ => s.cover unique) seen h

variable (represented : Represented d)
include represented

private theorem expand (h : (x, y) ∈ collectEscapeEdgesNodes [n]) :
    Escapes (collectEscapeEdgesRegion piece) [x] y := by
  obtain ⟨row, hr, v, hv, a, input, rfl, path⟩ := s.call_iff.mp h
  have exit : ∃ actual ∈ d.body.returnRows, (x, v) ∈ (nodeAllResults n).zip actual := by
    rcases List.mem_cons.mp hr with rfl | mem
    · obtain ⟨i, eq⟩ := List.mem_iff_getElem?.mp hv
      obtain ⟨hx, ev⟩ := List.getElem?_zip_eq_some.mp eq
      obtain ⟨actual, mem, atPos⟩ := represented i v ev
      exact ⟨actual, mem, List.mem_iff_getElem?.mpr ⟨i, List.getElem?_zip_eq_some.mpr ⟨hx, atPos⟩⟩⟩
    · exact ⟨row, mem, hv⟩
  clear h input hr hv row
  obtain ⟨row, hr, hv⟩ := exit
  induction path with
  | seed mem =>
    exact .step ((splitCFG_escape_edges s.kind s.many s.entry s.split).mpr
      (.inr ⟨_, hr, v, hv, by rw [List.mem_singleton.mp mem]⟩)) (.seed (by simp))
  | step e _ ih =>
    exact .step ((splitCFG_escape_edges s.kind s.many s.entry s.split).mpr
      (.inl ⟨_, _, e, rfl, rfl⟩)) ih

variable (splice : CFGSplice ctx n piece host)
include splice

/-- Recover any original path, or collapse each private segment of an
    expanded path into the alias of the corresponding call result. -/
theorem paths_iff (unique : d.unambiguousInputs = true) (sep : SeparateValues ctx n m tag)
    {seeds : List ValueId} (starts : ∀ v ∈ seeds, Outside m tag v) (seen : Outside m tag y) :
    Escapes (collectEscapeEdgesRegion host.body) seeds y ↔
      Escapes (collectEscapeEdgesRegion (ctx.plug [n]).body) seeds y := by
  refine ⟨splice.paths _ starts sep.frame (fun _ _ => s.cover unique) seen, ?_⟩
  intro path
  clear seen
  induction path with
  | seed h => exact .seed h
  | step e _ ih =>
    rcases (ctx.escape_edges _ _).mp e with call | frame
    · exact ih.follow (s.expand represented call) (fun edge h => (splice.escape_edges edge).mpr (.inr (.inr h)))
    · exact .step ((splice.escape_edges _).mpr (or_assoc.mp (.inl frame))) ih

theorem escaping_iff (unique : d.unambiguousInputs = true) (sep : SeparateValues ctx n m tag)
    (seen : Outside m tag y) :
    y ∈ host.effectSummary.escapingVals ↔ y ∈ (ctx.plug [n]).effectSummary.escapingVals := by
  simp only [CompositeDef.effectSummary, List.mem_eraseDups, mem_computeEscapingValues_iff,
    splice.boundary, splice.returns]
  exact s.paths_iff represented splice unique sep sep.outputs seen

private theorem aliases (unique : d.unambiguousInputs = true) (sep : SeparateValues ctx n m tag)
    (b : CompositeBoundary) (ops : b.operands.flatMap Prod.snd = ctx.host.boundary.operands.flatMap Prod.snd)
    (res : b.results.flatMap Prod.snd = ctx.host.boundary.results.flatMap Prod.snd) :
    boundaryAliases b (collectEscapeEdgesRegion host.body) host.body.returnRows =
      boundaryAliases b (collectEscapeEdgesRegion (ctx.plug [n]).body) (ctx.plug [n]).body.returnRows := by
  rw [splice.returns]
  apply List.flatMap_congr
  rintro ⟨r, i⟩ hr
  have starts : ∀ v ∈ r.2 ++ (ctx.plug [n]).body.returnRows.flatMap (b.resultSlice i), Outside m tag v := by
    intro v hv
    apply sep.outputs
    rw [← res]
    rcases List.mem_append.mp hv with h | h
    · exact List.mem_append_left _ (List.mem_flatMap.mpr
        ⟨r, List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hr), h⟩)
    · obtain ⟨row, mem, slice⟩ := List.mem_flatMap.mp h
      exact List.mem_append_right _ (List.mem_flatten.mpr
        ⟨row, mem, List.mem_of_mem_drop (List.mem_of_mem_take slice)⟩)
  apply List.filterMap_congr rfl
  rintro ⟨a, j⟩ ha
  have seen (v) (hv : v ∈ a.2) : Outside m tag v := by
    apply sep.inputs
    rw [← ops]
    exact List.mem_flatMap.mpr ⟨a, List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp ha), hv⟩
  dsimp only
  congr 1
  apply propext
  simp only [List.any_eq_true, List.contains_iff_mem, mem_computeEscapingValues_iff]
  exact exists_congr fun v => and_congr_right fun hv => s.paths_iff represented splice unique sep starts (seen v hv)

/-- The caller publishes identical slot and element alias lists. Exact
    forwarding requires additional evidence about providers. -/
theorem aliasing (unique : d.unambiguousInputs = true) (sep : SeparateValues ctx n m tag) :
    host.effectSummary.effect.aliasing = (ctx.plug [n]).effectSummary.effect.aliasing ∧
    host.effectSummary.effect.elementAliases = (ctx.plug [n]).effectSummary.effect.elementAliases := by
  have slots := s.aliases represented splice unique sep ctx.host.boundary rfl rfl
  have elems := s.aliases represented splice unique sep ctx.host.boundary.elements
    (by simp [CompositeBoundary.elements, List.flatMap_assoc, List.flatMap_map])
    (by simp [CompositeBoundary.elements, List.flatMap_assoc, List.flatMap_map])
  have same : (ctx.plug [n]).boundary = ctx.host.boundary := rfl
  constructor
  · simpa only [CompositeDef.effectSummary, splice.boundary, same] using slots
  · simp only [CompositeDef.effectSummary, EffectMech.elementAliases, CompositeDef.elementBindings,
      splice.boundary, same]
    split <;> simp [elems]

end CFGUse
end Essence.Inline
