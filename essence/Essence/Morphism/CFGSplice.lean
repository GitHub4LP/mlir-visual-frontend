module

public import Essence.Morphism.Continuation
public import Essence.Dominance
import all Essence.Dominance
import all Essence.Morphism.Continuation
import all Essence.Effects.Summary

/-! Composition of a split CFG with its caller at a single use. -/

@[expose] public section

namespace Essence.Inline
open CFG

/-- One insertion with all other nodes and blocks held fixed. -/
def insertAt (ctx : BlockContext) (piece : IRRegion) : Except Failure CompositeDef := do
  let (done, tail) ← insertPiece ctx.preBlocks.toArray ⟨ctx.blockId, ctx.blockArgs, ctx.preNodes⟩ piece
  let blocks := done.toList ++ [{tail with nodes := tail.nodes ++ ctx.postNodes}] ++ ctx.postBlocks
  return { ctx.host with body := { ctx.host.body with blocks } }

private theorem cursor (done : Array IRBlock) (cur : IRBlock) (bs : List IRBlock) (last : IRBlock) :
    (bs ++ [last]).foldl (fun s b => (s.1.push s.2, b)) (done, cur) =
      ((done.toList ++ cur :: bs).toArray, last) := by
  induction bs generalizing done cur with
  | nil => simp; apply Array.toList_inj.mp; simp
  | cons b bs ih => simp only [List.cons_append, List.foldl_cons, ih]; simp

/-- Neither fragment may intercept a branch of the other after insertion. -/
def SeparateTargets (a b : IRRegion) : Prop :=
  ∀ dst vs, (dst, vs) ∈ a.blocks.flatMap IRBlock.forwarded → ∀ t ∈ b.blocks, t.id ≠ dst

/-- A single expansion before a retained caller suffix, with disjoint targets. -/
structure CFGSplice (ctx : BlockContext) (n : IRNode) (piece : IRRegion) (host : CompositeDef) : Prop where
  split : ∃ br tag m r, splitCFG br tag (remapRegionHygienic m (tag ++ "_body") r)
    (nodeAllResults n) = .ok piece
  insert : insertAt ctx piece = .ok host
  suffix : ctx.postNodes ≠ []
  outer : SeparateTargets (ctx.plug [n]).body piece
  inner : SeparateTargets piece (ctx.plug [n]).body

variable {n : IRNode} {ctx : BlockContext} {piece : IRRegion} {host : CompositeDef}

theorem CFGSplice.layout (s : CFGSplice ctx n piece host) :
    ∃ tag enter mid,
      piece.blocks = ⟨tag, [], [enter]⟩ :: mid ++ [⟨tag ++ "_join", nodeAllResults n, []⟩] ∧
      enter.schema.mechanisms.placement.returnLike = false ∧ mid.filterMap IRBlock.returned? = [] ∧
      (∀ vs, (tag, vs) ∉ wires piece.blocks) ∧
      host = { ctx.host with body.blocks := ctx.preBlocks ++
        (⟨ctx.blockId, ctx.blockArgs, ctx.preNodes ++ [enter]⟩ :: mid) ++
        [⟨tag ++ "_join", nodeAllResults n, ctx.postNodes⟩] ++ ctx.postBlocks } := by
  obtain ⟨br, tag, m, r, cut⟩ := s.split
  obtain ⟨enter, mid, blocks, no, closed, start⟩ := splitCFG_layout cut
  refine ⟨tag, enter, mid, blocks, no, closed, start, ?_⟩
  have applied := s.insert
  simp only [insertAt, insertPiece, blocks, List.cons_append, cursor, bind, Except.bind, pure,
      Except.pure, List.nil_append, Except.ok.injEq] at applied
  simpa using applied.symm

theorem CFGSplice.boundary (s : CFGSplice ctx n piece host) : host.boundary = ctx.host.boundary := by
  obtain ⟨_, _, _, _, _, _, _, out⟩ := s.layout
  rw [out]

theorem callerLast (s : CFGSplice ctx n piece host) (tag : String) :
    blockTerminator? (ctx.focus [n]) = blockTerminator? ⟨tag, nodeAllResults n, ctx.postNodes⟩ := by
  simp only [blockTerminator?, BlockContext.focus, List.getLast?_append]
  cases h : ctx.postNodes.getLast? with
  | none => exact False.elim (s.suffix (by simpa using h))
  | some _ => rfl

private theorem absent {a b : IRRegion} {dst vs} (sep : SeparateTargets a b)
    (h : (dst, vs) ∈ wires a.blocks) : (ports b.blocks).lookup dst = none := by
  simp [List.lookup_eq_none_iff, ports]
  exact fun t ht => (sep dst vs h t ht).symm

/-- Fusing the first block and resuming at the join changes neither side's
    branch bindings. This includes branches into and out of the caller block. -/
theorem CFGSplice.connections (s : CFGSplice ctx n piece host)
    {project : SuccessorFlow → List ValueId → List α} (e : α) :
    e ∈ successorFacts host.body project ↔ e ∈ successorFacts (ctx.plug [n]).body project ∨
      e ∈ successorFacts piece project := by
  obtain ⟨tag, enter, mid, blocks, _, _, start, out⟩ := s.layout
  let join : IRBlock := ⟨tag ++ "_join", nodeAllResults n, ctx.postNodes⟩
  let tail : IRBlock := ⟨tag ++ "_join", nodeAllResults n, []⟩
  let front : IRBlock := ⟨ctx.blockId, ctx.blockArgs, ctx.preNodes ++ [enter]⟩
  let first : IRBlock := ⟨tag, [], [enter]⟩
  have old : (ctx.focus [n]).forwarded = join.forwarded := by
    unfold IRBlock.forwarded; rw [callerLast s join.id]
  have new : front.forwarded = first.forwarded := by
    simp [front, first, IRBlock.forwarded, blockTerminator?]
  have nil : tail.forwarded = [] := rfl
  have w (a) : a ∈ wires host.body.blocks ↔ a ∈ wires (ctx.plug [n]).body.blocks ∨
      a ∈ wires piece.blocks := by
    rw [out, blocks]
    unfold BlockContext.focus at old
    unfold front first at new
    unfold tail at nil
    simp only [BlockContext.plug, wires, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.mem_append, old, new, nil]
    grind
  have outer (dst vs) (h : (dst, vs) ∈ wires (ctx.plug [n]).body.blocks) :
      (ports host.body.blocks).lookup dst = (ports (ctx.plug [n]).body.blocks).lookup dst := by
    have avoid := absent s.outer h
    rw [blocks] at avoid
    simp only [ports, List.map_append, List.map_cons, List.map_nil, List.lookup_cons,
      List.lookup_append] at avoid
    rw [out]
    simp only [ports, BlockContext.plug, List.map_append, List.map_cons, List.map_nil,
      List.lookup_append, List.lookup_cons, List.lookup_nil]
    grind [Option.or]
  have inner (dst vs) (h : (dst, vs) ∈ wires piece.blocks) :
      (ports host.body.blocks).lookup dst = (ports piece.blocks).lookup dst := by
    have no : dst ≠ tag := fun eq => start vs (eq ▸ h)
    have avoid := absent s.inner h
    rw [out, blocks]
    simp only [ports, BlockContext.plug, List.map_append, List.map_cons, List.map_nil, List.lookup_append,
      List.lookup_cons, List.lookup_nil] at avoid ⊢
    grind [Option.or]
  rw [edges, edges, edges]
  constructor
  · rintro ⟨dst, vs, hw, hv⟩
    rcases (w _).mp hw with ho | hi
    · exact .inl ⟨_, _, ho, by rwa [outer _ _ ho] at hv⟩
    · exact .inr ⟨_, _, hi, by rwa [inner _ _ hi] at hv⟩
  · rintro (⟨dst, vs, ho, hv⟩ | ⟨dst, vs, hi, hv⟩)
    · exact ⟨_, _, (w _).mpr (.inl ho), by rwa [outer _ _ ho]⟩
    · exact ⟨_, _, (w _).mpr (.inr hi), by rwa [inner _ _ hi]⟩

/-- Moving the suffix preserves the caller's return tuples, including their
    order among sibling exits. Routed callee exits no longer count as returns. -/
theorem CFGSplice.returns (s : CFGSplice ctx n piece host) :
    host.body.returnRows = (ctx.plug [n]).body.returnRows := by
  obtain ⟨tag, enter, mid, _, no, closed, _, out⟩ := s.layout
  have last : (ctx.focus [n]).returned? =
      (IRBlock.mk (tag ++ "_join") (nodeAllResults n) ctx.postNodes).returned? := by
    unfold IRBlock.returned?; rw [callerLast s (tag ++ "_join")]
  have first : (IRBlock.mk ctx.blockId ctx.blockArgs (ctx.preNodes ++ [enter])).returned? = none := by
    simp [IRBlock.returned?, blockTerminator?, guard, no]
  rw [out]
  unfold BlockContext.focus at last
  simp only [IRRegion.returnRows, BlockContext.plug, List.filterMap_append, List.filterMap_cons,
    List.filterMap_nil, first, last, closed, List.append_nil]

/-- Escape paths can cross the call boundary repeatedly. The composed edge
    relation contains exactly the caller frame and the inserted fragment. -/
theorem CFGSplice.escape_edges (s : CFGSplice ctx n piece host) (e : ValueId × ValueId) :
    e ∈ collectEscapeEdgesRegion host.body ↔
      e ∈ successorEscapeEdges (ctx.plug [n]).body ∨
      e ∈ collectEscapeEdgesBlocks (ctx.plug []).body.blocks ∨ e ∈ collectEscapeEdgesRegion piece := by
  obtain ⟨tag, enter, mid, blocks, _, _, _, out⟩ := s.layout
  simp only [collectEscapeEdgesRegion, successorEscapeEdges, successorEdges, List.mem_append, s.connections]
  rw [out, blocks]
  simp only [BlockContext.plug, List.append_nil, BlockContext.escapeBlocks_append, collectEscapeEdgesBlocks,
    BlockContext.escapeNodes_append, List.mem_append, collectEscapeEdgesNodes]
  grind

/-- The surviving frame takes its delegates from the actual output. The
    inserted owners are absent until the piece has replaced the call. -/
def callerFrame (ctx : BlockContext) (n : IRNode) (host : CompositeDef) : Formula :=
  ((blocksFormula (ctx.plug []).body.blocks).append (ctx.plug [n]).body.forwardingFormula).append
    host.bindingFormula

theorem CFGSplice.factor (s : CFGSplice ctx n piece host)
    (strict : Bool) (o : ExtOracle) (ρ : Env) :
    Holds strict o ρ (compositeInlinedFormula host) ↔
      Holds strict o ρ (callerFrame ctx n host) ∧ Holds strict o ρ (regionFormula piece) := by
  obtain ⟨tag, enter, mid, blocks, _, _, _, out⟩ := s.layout
  have params (v : ValueId) : v ∈ host.body.continuationArgs ↔
      v ∈ (ctx.plug [n]).body.continuationArgs ∨ v ∈ piece.continuationArgs := by
    rw [out]
    cases h : ctx.preBlocks <;>
      simp [IRRegion.continuationArgs, BlockContext.plug, blocks, h] <;> grind
  have forward : Holds strict o ρ host.body.forwardingFormula ↔
      Holds strict o ρ (ctx.plug [n]).body.forwardingFormula ∧ Holds strict o ρ piece.forwardingFormula := by
    simp only [holdsForwarding]
    simp only [checksHold, IRRegion.forwardingFormula, successorEdges,
      satCore, List.forall_mem_append, List.forall_mem_map, params, s.connections, or_imp, forall_and]
    grind
  have ns : Holds strict o ρ (blocksFormula host.body.blocks) ↔
      Holds strict o ρ (blocksFormula (ctx.plug []).body.blocks) ∧ Holds strict o ρ (blocksFormula piece.blocks) := by
    rw [out, blocks]
    simp only [BlockContext.plug, List.append_nil, BlockContext.blocks_append, blocksFormula,
      BlockContext.nodes_append, nodesFormula, Holds.append]
    grind
  simp only [compositeInlinedFormula, regionFormula, callerFrame, Holds.append, forward, ns]
  grind

#print axioms CFGSplice.factor

/-- At one assignment, expansion factors into the original frame and the
    complete split fragment. This keeps every inserted branch constraint. -/
theorem CFGSplice.formula (s : CFGSplice ctx n piece host)
    (defs : bindSymbolTableDefs ctx.host.boundary.isSymbolTable host.body =
      bindSymbolTableDefs ctx.host.boundary.isSymbolTable (ctx.plug [n]).body)
    (links : host.delegation.formula = (ctx.plug [n]).delegation.formula)
    (strict : Bool) (o : ExtOracle) (ρ : Env) :
    Holds strict o ρ (compositeInlinedFormula host) ↔
      Holds strict o ρ (ctx.frame [n]) ∧ Holds strict o ρ (regionFormula piece) := by
  have same : host.bindingFormula = (ctx.plug [n]).bindingFormula := by
    have source : (ctx.plug [n]).boundary = ctx.host.boundary := rfl
    simp only [CompositeDef.bindingFormula, s.returns, s.boundary, source, defs, links]
  simpa only [callerFrame, same, BlockContext.frame] using s.factor strict o ρ

/-- Project paths onto the frame for any visible seeds, including a single
    result slot. A path may cross the fragment boundary repeatedly. -/
theorem CFGSplice.paths (s : CFGSplice ctx n piece host) (visible : ValueId → Prop)
    {inputs : List ValueId} (outputs : ∀ x ∈ inputs, visible x)
    (frame : ∀ x y, (x, y) ∈ successorEscapeEdges (ctx.plug [n]).body ∨
      (x, y) ∈ collectEscapeEdgesBlocks (ctx.plug []).body.blocks → visible x ∧ visible y)
    (summary : ∀ x y, visible x → visible y → Escapes (collectEscapeEdgesRegion piece) [x] y →
      Escapes (collectEscapeEdgesNodes [n]) [x] y)
    {v : ValueId} (seen : visible v)
    (esc : Escapes (collectEscapeEdgesRegion host.body) inputs v) :
    Escapes (collectEscapeEdgesRegion (ctx.plug [n]).body) inputs v := by
  let old := collectEscapeEdgesRegion (ctx.plug [n]).body
  let inner := collectEscapeEdgesRegion piece
  have follow {x y} (hx : Escapes old inputs x) (vx : visible x) (vy : visible y)
      (path : Escapes inner [x] y) : Escapes old inputs y :=
    hx.follow (summary x y vx vy path) (fun e he => (ctx.escape_edges _ e).mpr (.inl he))
  have cut {y} (path : Escapes (collectEscapeEdgesRegion host.body) inputs y) :
      ∃ x, visible x ∧ Escapes old inputs x ∧ Escapes inner [x] y := by
    induction path with
    | seed h => exact ⟨_, outputs _ h, .seed h, .seed (by simp)⟩
    | @step u w he _ ih =>
      obtain ⟨x, vx, before, localPath⟩ := ih
      rw [s.escape_edges, ← or_assoc] at he
      rcases he with outer | inside
      · obtain ⟨vu, vw⟩ := frame u w outer
        exact ⟨w, vw, .step ((ctx.escape_edges _ _).mpr (.inr outer))
          (follow before vx vu localPath), .seed (by simp)⟩
      · exact ⟨x, vx, before, .step inside localPath⟩
  obtain ⟨_, vx, before, path⟩ := cut esc
  exact follow before vx seen path

/-- A fragment may contain arbitrarily many private values. Summarizing only
    paths between visible endpoints suffices even when control flow cycles
    through the caller. The observation set includes the frame and exports. -/
theorem CFGSplice.escaping (s : CFGSplice ctx n piece host) (visible : ValueId → Prop)
    (outputs : ∀ x ∈ ctx.host.boundary.results.flatMap Prod.snd ++ (ctx.plug [n]).body.returnRows.flatten,
      visible x)
    (frame : ∀ x y, (x, y) ∈ successorEscapeEdges (ctx.plug [n]).body ∨
      (x, y) ∈ collectEscapeEdgesBlocks (ctx.plug []).body.blocks → visible x ∧ visible y)
    (summary : ∀ x y, visible x → visible y → Escapes (collectEscapeEdgesRegion piece) [x] y →
      Escapes (collectEscapeEdgesNodes [n]) [x] y)
    {v : ValueId} (seen : visible v) (esc : v ∈ host.effectSummary.escapingVals) :
    v ∈ (ctx.plug [n]).effectSummary.escapingVals := by
  simp only [CompositeDef.effectSummary, List.mem_eraseDups, mem_computeEscapingValues_iff,
    s.boundary, s.returns] at esc ⊢
  exact s.paths visible outputs frame summary seen esc

/-- Every path into a fresh body block or the continuation passes through
    the original call block. A loop may cross that block more than once. -/
theorem CFGSplice.dominates (s : CFGSplice ctx n piece host)
    (fresh : ∀ b ∈ (ctx.plug [n]).body.blocks, ∀ t ∈ piece.blocks, b.id ≠ t.id)
    (target : IRBlock) (ht : target ∈ piece.blocks) :
    BlockDominatesInSSACFG host.body ctx.blockId target.id := by
  obtain ⟨tag, enter, mid, blocks, _, _, _, out⟩ := s.layout
  let inside (x : BlockId) := ∃ b ∈ piece.blocks, b.id = x
  have gate (x y) (edge : CFGEdge host.body x y) (hy : inside y) :
      x = ctx.blockId ∨ inside x := by
    obtain ⟨b, hb, rfl, he⟩ := edge
    have outer (old : b ∈ (ctx.plug [n]).body.blocks) : False := by
      have succ : blockSuccIds b = b.forwarded.map Prod.fst := blockSuccIds_forwarded b
      rw [succ] at he
      obtain ⟨⟨dst, vs⟩, mem, rfl⟩ := List.mem_map.mp he
      obtain ⟨t, ht, eq⟩ := hy
      exact s.outer dst vs (List.mem_flatMap.mpr ⟨_, old, mem⟩) t ht eq
    rw [out] at hb
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with ((pre | first | rest) | last) | post
    · exact False.elim (outer (List.mem_append_left _ (List.mem_append_left _ pre)))
    · exact .inl (by rw [first])
    · exact .inr ⟨b, by rw [blocks]; exact List.mem_append_left _ (List.mem_cons_of_mem _ rest), rfl⟩
    · subst b
      exact .inr ⟨⟨tag ++ "_join", nodeAllResults n, []⟩, by simp [blocks], rfl⟩
    · exact False.elim (outer (List.mem_append_right _ post))
  have passes {a b p} (path : CFGPath host.body a b p) (start : ¬inside a) (endAt : inside b) :
      ctx.blockId ∈ p := by
    induction path with
    | single => contradiction
    | snoc prev edge _ ih =>
      apply List.mem_append_left
      rcases gate _ _ edge endAt with eq | h
      · rw [← eq]; exact prev.dst_mem
      · exact ih h
  intro entry path first walk
  apply passes walk _ ⟨_, ht, rfl⟩
  rintro ⟨b, hb, he⟩
  rw [out] at first
  cases pre : ctx.preBlocks with
  | nil =>
    simp [pre] at first
    exact fresh (ctx.focus [n]) (by simp [BlockContext.plug, BlockContext.focus]) b hb
      ((congrArg IRBlock.id first).trans he.symm)
  | cons a as =>
    simp [pre] at first
    exact fresh entry (by simp [BlockContext.plug, pre, first]) b hb he.symm

end Essence.Inline
