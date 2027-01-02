module

public import Essence.Morphism.CFGSplice
public import Essence.Morphism.Block.Dominance
import all Essence.Dominance
import all Essence.Morphism.Continuation
import all Essence.Morphism.CFGSplice

/-! Dominance through a block split. Only the continuation has the old successors. -/

namespace Essence.Inline.CFGSplice

private abbrev Has (r : IRRegion) (x : BlockId) := ∃ b ∈ r.blocks, b.id = x

private def First (r : IRRegion) (x : BlockId) := ∃ b, r.blocks.head? = some b ∧ b.id = x

private theorem notFirst {r : IRRegion} {d x : BlockId} (h : BlockDominatesInSSACFG r d x)
    (ne : d ≠ x) : ¬First r x := by
  rintro ⟨b, hb, rfl⟩
  exact ne (List.mem_singleton.mp (h b _ hb (.single ⟨_, List.mem_of_head? hb, rfl⟩)))

/-- Project a path through a block expansion. Each old edge leaves its source
    at finish. A path reaching that point must have visited the source first.
    The entry can itself be fused with an enclosing block. -/
private theorem transfer {a b : IRRegion} (finish : BlockId → BlockId)
    (first : ∀ x, Has a x → First b x → First a x)
    (pred : ∀ x, Has a x → ¬First a x → ∀ y, CFGEdge b y x →
      ∃ z, CFGEdge a z x ∧ finish z = y)
    (passes : ∀ z, Has a z → ¬First a z → BlockDominatesInSSACFG b z (finish z))
    {d x : BlockId} (hx : Has a x) (ne : d ≠ x) (h : BlockDominatesInSSACFG a d x) :
    BlockDominatesInSSACFG b (finish d) x := by
  intro entry path head walk
  suffices aux : ∀ y p, CFGPath b entry.id y p → ∀ t ∈ p, Has a t → d ≠ t →
      BlockDominatesInSSACFG a d t → finish d ∈ p from aux _ _ walk _ walk.dst_mem hx ne h
  intro y p hp
  induction hp with
  | single =>
    intro t ht ha dn dom
    rw [List.mem_singleton] at ht
    exact False.elim (notFirst dom dn (first _ ha ⟨entry, head, ht.symm⟩))
  | @snoc mid dst p prev edge _ ih =>
    intro t ht ha dn dom
    apply List.mem_append_left
    rcases List.mem_append.mp ht with old | last
    · exact ih t old ha dn dom
    rw [List.mem_singleton] at last
    subst t
    obtain ⟨z, ez, rfl⟩ := pred dst ha (notFirst dom dn) mid edge
    by_cases eq : d = z
    · rw [eq]; exact prev.dst_mem
    have hz : Has a z := by obtain ⟨q, hq, rfl, _⟩ := ez; exact ⟨q, hq, rfl⟩
    have dz : BlockDominatesInSSACFG a d z := by
      intro e q start steps
      exact (List.mem_append.mp (dom e _ start (.snoc steps ez ha))).resolve_right
        (fun mem => dn (List.mem_singleton.mp mem))
    exact ih z (passes z hz (notFirst dz eq) entry p head prev) hz eq dz

variable {ctx : BlockContext} {n enter : IRNode} {piece : IRRegion} {host : CompositeDef}
  {tag : String} {mid : List IRBlock}

private abbrev old (ctx : BlockContext) (n : IRNode) := (ctx.plug [n]).body
private abbrev joinId (tag : String) := tag ++ "_join"
private abbrev front (ctx : BlockContext) (e : IRNode) : IRBlock :=
  ⟨ctx.blockId, ctx.blockArgs, ctx.preNodes ++ [e]⟩
private abbrev tail (ctx : BlockContext) (n : IRNode) (tag : String) : IRBlock :=
  ⟨joinId tag, nodeAllResults n, ctx.postNodes⟩

private structure Cut (ctx : BlockContext) (n : IRNode) (piece : IRRegion) (host : CompositeDef)
    (tag : String) (enter : IRNode) (mid : List IRBlock) : Prop where
  splice : CFGSplice ctx n piece host
  fresh : ∀ b ∈ (old ctx n).blocks, ∀ t ∈ piece.blocks, b.id ≠ t.id
  caller : ((old ctx n).blocks.map IRBlock.id).Nodup
  ids : (piece.blocks.map IRBlock.id).Nodup
  blocks : piece.blocks = ⟨tag, [], [enter]⟩ :: mid ++ [⟨joinId tag, nodeAllResults n, []⟩]
  out : host.body.blocks = ctx.preBlocks ++ (front ctx enter :: mid) ++ [tail ctx n tag] ++ ctx.postBlocks

private theorem separate {a b : IRRegion} {x y : BlockId} (sep : SeparateTargets a b)
    (e : CFGEdge a x y) (hb : Has b y) : False := by
  obtain ⟨src, hs, _, edge⟩ := e
  obtain ⟨dst, hd, rfl⟩ := hb
  have eq := blockSuccIds_forwarded src
  rw [eq] at edge
  obtain ⟨⟨k, vs⟩, h, he⟩ := List.mem_map.mp edge
  exact sep k vs (List.mem_flatMap.mpr ⟨_, hs, h⟩) dst hd he.symm

/-! Connect pointwise scopes to the executable direct and nested use checks. -/

private abbrev Defines (b : IRBlock) (v : ValueId) := v ∈ b.args ++ nodesDirectResults b.nodes

private theorem origin {bs : List IRBlock} {v k} : k ∈ SSA.origins bs v ↔
    ∃ b ∈ bs, b.id = k ∧ Defines b v := by
  simp only [SSA.origins, List.mem_map, List.mem_filter, List.contains_iff_mem, Defines]
  grind

private theorem defined {bs : List IRBlock} {v k} (h : k ∈ SSA.origins bs v) : v ∈ blocksAllDefined bs := by
  obtain ⟨b, hb, bid, defn⟩ := origin.mp h
  induction bs with
  | nil => contradiction
  | cons a rest ih =>
    cases a
    rw [blocksAllDefined, List.mem_append]
    rcases List.mem_cons.mp hb with rfl | mem
    · left; exact List.mem_append.mpr ((List.mem_append.mp defn).imp id SSA.mem_direct)
    · exact .inr (ih (origin.mpr ⟨_, mem, bid, defn⟩) mem)

private theorem unique {bs : List IRBlock} {v k} (nd : (blocksAllDefined bs).Nodup)
    (h : k ∈ SSA.origins bs v) : (SSA.origins bs v).head? = some k := by
  induction bs with
  | nil => simp [SSA.origins] at h
  | cons b bs ih =>
    cases b with | mk bid args ns =>
    rw [blocksAllDefined] at nd
    by_cases yes : v ∈ args ++ nodesDirectResults ns
    · have notTail : k ∉ SSA.origins bs v := fun inTail =>
        nd.disjoint ((List.mem_append.mpr ((List.mem_append.mp yes).imp id SSA.mem_direct))) (defined inTail)
      simp [SSA.origins] at notTail
      simp [SSA.origins] at h ⊢
      grind
    · simp only [SSA.origins, List.filter_cons, List.contains_iff_mem, ite_eq_right yes] at h ⊢
      exact ih nd.of_append_right h

private abbrev Scope (r : IRRegion) (x : BlockId) (s : List ValueId) :=
  s ++ SSA.domDefs r (computeDominators r) x

private theorem scope_iff {r : IRRegion} {x s v} (ids : (r.blocks.map IRBlock.id).Nodup)
    (hx : Has r x) : v ∈ Scope r x s ↔ v ∈ s ∨ ∃ b ∈ r.blocks,
      Defines b v ∧ b.id ≠ x ∧ BlockDominatesInSSACFG r b.id x := by
  rw [List.mem_append, SSA.mem_domDefs]
  apply or_congr_right
  obtain ⟨t, ht, rfl⟩ := hx
  constructor
  · rintro ⟨k, h, ne, dom⟩
    obtain ⟨b, hb, rfl, defn⟩ := origin.mp h
    exact ⟨b, hb, defn, ne, computeDominators_sound r ids _ _ dom⟩
  · rintro ⟨b, hb, defn, ne, dom⟩
    exact ⟨_, origin.mpr ⟨_, hb, rfl, defn⟩, ne,
      (computeDominators_exact r ids _ (List.mem_map.mpr ⟨_, hb, rfl⟩) t ht).mpr dom⟩

private theorem inScope {r : IRRegion} {x s v} (h : SSA.visible s r (computeDominators r) x v = true) :
    v ∈ Scope r x s := by
  rw [SSA.visible_iff] at h
  rw [List.mem_append, SSA.mem_domDefs]
  exact h.imp_right fun ⟨k, mem, rest⟩ => ⟨k, List.mem_of_mem_head? (by simp [mem]), rest⟩

private abbrev Checks (r : IRRegion) (inputs : List ValueId) :=
  checkNodesDominanceL1 inputs r (computeDominators r)

/-- Direct reads use the first definition. Captures use the whole dominating
    scope, reset at isolation boundaries. Unique SSA names connect the two. -/
private theorem move {a b : IRRegion} {x y s t} (nd : (regionAllDefined b).Nodup)
    (supply : Scope a x s ⊆ Scope b y t) {i j u w} {ns : List IRNode}
    (ok : Checks a u x i s ns = true) : Checks b w y j t ns = true := by
  induction ns generalizing i j s t with
  | nil => simp [Checks, checkNodesDominanceL1]
  | cons n ns ih =>
    unfold Checks at ok ⊢
    rw [checkNodesDominanceL1, Bool.and_eq_true, Bool.and_eq_true] at ok ⊢
    obtain ⟨⟨direct, child⟩, rest⟩ := ok
    refine ⟨⟨List.all_eq_true.mpr ?_, ?_⟩, ih ?_ rest⟩
    · intro v hv
      have seen := supply (inScope (r := a) (x := x) (s := s) (v := v) (List.all_eq_true.mp direct v hv))
      rw [List.mem_append, SSA.mem_domDefs] at seen
      apply (SSA.visible_iff (s := t) (a := b) (computeDominators b) y v).mpr
      exact seen.imp_right fun ⟨_, mem, h⟩ => ⟨_, unique (by rwa [regionAllDefined] at nd) mem, h⟩
    · let iso := n.schema.mechanisms.placement.isolatedFromAbove
      have sub : (if iso then [] else Scope a x s) ⊆ (if iso then [] else Scope b y t) := by
        split <;> first | exact supply | exact List.Subset.refl _
      have good := SSA.regions n.regions (SSA.fixedNil _)
        (s := if iso then [] else Scope a x s) (t := if iso then [] else Scope b y t)
        (fun _ _ hv => sub hv) child
      rw [SSA.nilRegions] at good; exact good
    · intro v hv
      simp only [Scope, List.mem_append] at hv ⊢
      have step : v ∈ s ∨ v ∈ SSA.domDefs a (computeDominators a) x →
          v ∈ t ∨ v ∈ SSA.domDefs b (computeDominators b) y :=
        fun h => List.mem_append.mp (supply (List.mem_append.mpr h))
      grind

namespace Cut
variable (c : Cut ctx n piece host tag enter mid)
include c

private theorem disjoint {x y} (a : Has (old ctx n) x) (b : Has piece y) : x ≠ y := by
  obtain ⟨_, ha, rfl⟩ := a
  obtain ⟨_, hb, rfl⟩ := b
  exact c.fresh _ ha _ hb

private theorem head {x} (h : First host.body x) : First (old ctx n) x := by
  obtain ⟨b, hb, rfl⟩ := h
  rw [c.out] at hb
  cases pre : ctx.preBlocks with
  | nil =>
    simp [pre] at hb
    exact ⟨ctx.focus [n], by simp [old, BlockContext.plug, BlockContext.focus, pre], by rw [← hb]; rfl⟩
  | cons a as =>
    simp [pre] at hb
    exact ⟨b, by simp [old, BlockContext.plug, pre, hb], rfl⟩

private theorem sibling {b : IRBlock} (mem : b ∈ ctx.preBlocks ∨ b ∈ ctx.postBlocks) :
    b ∈ (old ctx n).blocks ∧ b.id ≠ ctx.blockId := by
  have h := c.caller
  simp only [old, BlockContext.plug, List.map_append, List.map_cons, List.map_nil, List.nodup_append] at h
  refine ⟨by simp [old, BlockContext.plug]; grind, ?_⟩
  rcases mem with p | p
  · exact h.1.2.2 _ (List.mem_map.mpr ⟨_, p, rfl⟩) _ (by simp)
  · exact (h.2.2 ctx.blockId (by simp) _ (List.mem_map.mpr ⟨_, p, rfl⟩)).symm

private theorem notTag {b} (inner : b ∈ mid) : b.id ≠ tag := by
  have h := c.ids
  rw [c.blocks, List.cons_append, List.map_cons, List.nodup_cons] at h
  exact fun eq => h.1 (List.mem_map.mpr ⟨_, List.mem_append_left _ inner, eq⟩)

private def leave (ctx : BlockContext) (tag x : BlockId) := if x = ctx.blockId then joinId tag else x
private def fuse (ctx : BlockContext) (tag x : BlockId) := if x = tag then ctx.blockId else x

/-- Classify each actual edge by the terminator that supplied it. -/
private theorem edges {x y} (e : CFGEdge host.body x y) :
    (∃ z, CFGEdge (old ctx n) z y ∧ leave ctx tag z = x) ∨
    (∃ z, CFGEdge piece z y ∧ fuse ctx tag z = x) := by
  obtain ⟨b, hb, rfl, he⟩ := e
  have other (m : b ∈ ctx.preBlocks ∨ b ∈ ctx.postBlocks) :
      ∃ z, CFGEdge (old ctx n) z y ∧ leave ctx tag z = b.id := by
    obtain ⟨mem, ne⟩ := c.sibling m
    exact ⟨_, ⟨_, mem, rfl, he⟩, by simp [leave, ne]⟩
  rw [c.out] at hb
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with ((pre | rfl | inner) | rfl) | post
  · exact .inl (other (.inl pre))
  · right
    refine ⟨tag, ⟨⟨tag, [], [enter]⟩, by simp [c.blocks], rfl, ?_⟩, by simp [fuse]⟩
    simpa [front, blockSuccIds, blockTerminator?] using he
  · have ne := c.notTag inner
    exact .inr ⟨_, ⟨b, by simp [c.blocks, inner], rfl, he⟩, by simp [fuse, ne]⟩
  · left
    refine ⟨ctx.blockId, ⟨ctx.focus [n], by simp [old, BlockContext.plug, BlockContext.focus], rfl, ?_⟩,
      by simp [leave]⟩
    unfold blockSuccIds; rw [callerLast c.splice (joinId tag)]; exact he
  · exact .inl (other (.inr post))

private theorem incoming {x y} (hx : Has (old ctx n) x) (e : CFGEdge host.body y x) :
    ∃ z, CFGEdge (old ctx n) z x ∧ leave ctx tag z = y := by
  rcases c.edges e with h | ⟨_, inside, _⟩
  · exact h
  · exact False.elim (separate c.splice.inner inside hx)

private theorem outer {d x} (hx : Has (old ctx n) x) (ne : d ≠ x)
    (h : BlockDominatesInSSACFG (old ctx n) d x) :
    BlockDominatesInSSACFG host.body (leave ctx tag d) x := by
  apply transfer _ (fun _ _ => c.head) (fun _ a _ _ => c.incoming a) _ hx ne h
  intro z _ _
  unfold leave
  split
  · subst z
    exact c.splice.dominates c.fresh ⟨joinId tag, nodeAllResults n, []⟩ (by simp [c.blocks])
  · exact .refl _ _

private theorem inner {d x} (hx : Has piece x) (ne : d ≠ x)
    (h : BlockDominatesInSSACFG piece d x) :
    BlockDominatesInSSACFG host.body (fuse ctx tag d) x := by
  apply transfer _ _ _ _ hx ne h
  · intro v hv first
    obtain ⟨_, he, rfl⟩ := c.head first
    exact False.elim (c.disjoint ⟨_, List.mem_of_head? he, rfl⟩ hv rfl)
  · intro v hv _ y e
    rcases c.edges e with ⟨_, outside, _⟩ | h
    · exact False.elim (separate c.splice.outer outside hv)
    · exact h
  · intro z _ notHead
    have neTag : z ≠ tag := fun eq => notHead ⟨⟨tag, [], [enter]⟩, by simp [c.blocks], eq.symm⟩
    rw [fuse, ite_eq_right neTag]; exact .refl _ _

private theorem entry (h : entryBlockHasNoPreds (old ctx n) = true) :
    entryBlockHasNoPreds host.body = true := by
  unfold entryBlockHasNoPreds at *
  cases out : host.body.blocks with
  | nil => rfl
  | cons b bs =>
    obtain ⟨a, ha, eq⟩ := c.head (x := b.id) ⟨b, by simp [out], rfl⟩
    have hx : Has (old ctx n) b.id := ⟨a, List.mem_of_head? ha, eq⟩
    obtain ⟨rest, hs⟩ := List.head?_eq_some_iff.mp ha
    simp [hs, eq] at h
    simp only [List.isEmpty_iff]
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro y hy
    obtain ⟨z, edge, _⟩ := c.incoming hx (cfgEdge_iff_mem_blockPreds.mpr hy)
    have hz := cfgEdge_iff_mem_blockPreds.mp edge
    rw [h] at hz; contradiction

private theorem hostIds : (host.body.blocks.map IRBlock.id).Nodup := by
  have both : ((old ctx n).blocks.map IRBlock.id ++ piece.blocks.map IRBlock.id).Nodup := by
    refine List.nodup_append.mpr ⟨c.caller, c.ids, ?_⟩
    intro a ha b hb
    exact c.disjoint (List.mem_map.mp ha) (List.mem_map.mp hb)
  rw [c.out]
  rw [c.blocks] at both
  simp only [old, BlockContext.plug, front, tail, List.map_append, List.map_cons, List.map_nil,
    List.append_assoc, List.cons_append, List.nil_append] at both ⊢
  simp only [List.nodup_append, List.nodup_cons, List.mem_append, List.mem_cons] at both ⊢
  grind

omit c in
private theorem call : Has (old ctx n) ctx.blockId :=
  ⟨ctx.focus [n], by simp [old, BlockContext.plug, BlockContext.focus], rfl⟩

private theorem join : Has piece (joinId tag) :=
  ⟨⟨joinId tag, nodeAllResults n, []⟩, by simp [c.blocks], rfl⟩

private theorem gate {x} (h : Has piece x) : BlockDominatesInSSACFG host.body ctx.blockId x := by
  obtain ⟨b, hb, rfl⟩ := h
  exact c.splice.dominates c.fresh b hb

private theorem frameBlock {b : IRBlock} (mem : b ∈ (old ctx n).blocks) (ne : b.id ≠ ctx.blockId) :
    b ∈ host.body.blocks := by
  rw [c.out]
  simp only [old, BlockContext.plug, List.mem_append, List.mem_singleton] at mem
  simp only [List.mem_append]; grind

/-- A caller read stays put or moves from the call block into the fragment.
    Only the split block can change the location of a defining operation. -/
private theorem carry {x y s t} (hx : Has (old ctx n) x) (hy : Has host.body y)
    (atUse : x = y ∨ x = ctx.blockId ∧ Has piece y) (locals : s ⊆ Scope host.body y t) :
    Scope (old ctx n) x s ⊆ Scope host.body y t := by
  intro v seen
  rcases (scope_iff c.caller hx).mp seen with here | ⟨b, mem, defn, ne, dom⟩
  · exact locals here
  apply (scope_iff c.hostIds hy).mpr
  right
  have lifted := c.outer hx ne dom
  by_cases same : b.id = ctx.blockId
  · have xy := atUse.resolve_right (fun h => ne (same.trans h.1.symm))
    subst y
    have focus : b = ctx.focus [n] := by
      simp only [old, BlockContext.plug, List.mem_append, List.mem_singleton] at mem
      rcases mem with (pre | eq) | post
      · exact False.elim ((c.sibling (.inl pre)).2 same)
      · exact eq
      · exact False.elim ((c.sibling (.inr post)).2 same)
    rw [leave, ite_eq_left same] at lifted
    have split : Defines (front ctx enter) v ∨ Defines (tail ctx n tag) v := by
      rw [focus] at defn
      simp only [Defines, BlockContext.focus, nodesDirectResults_append,
        nodesDirectResults, List.mem_append] at defn ⊢
      grind
    rcases split with pre | post
    · exact ⟨_, by simp [c.out], pre, fun eq => ne (same.trans eq), (c.gate c.join).trans lifted⟩
    · exact ⟨_, by simp [c.out], post, (c.disjoint hx c.join).symm, lifted⟩
  · rw [leave, ite_eq_right same] at lifted
    refine ⟨b, c.frameBlock mem same, defn, ?_⟩
    rcases atUse with rfl | ⟨rfl, inside⟩
    · exact ⟨ne, lifted⟩
    · exact ⟨c.disjoint ⟨_, mem, rfl⟩ inside, lifted.trans (c.gate inside)⟩

private abbrev before (ctx : BlockContext) (u : List ValueId) :=
  u ++ ctx.blockArgs ++ nodesDirectResults ctx.preNodes

/-- Earlier results and block arguments of the split block are now supplied
    by strict dominance, including at the continuation. -/
private theorem fromCall {x u extra} (inside : Has piece x) (dest : Has host.body x) :
    Scope (old ctx n) ctx.blockId (before ctx u) ⊆ Scope host.body x (u ++ extra) := by
  apply c.carry call dest (.inr ⟨rfl, inside⟩)
  intro v seen
  apply (scope_iff c.hostIds dest).mpr
  rcases List.mem_append.mp seen with h | h
  · rcases List.mem_append.mp h with h | h
    · exact .inl (List.mem_append_left _ h)
    · exact .inr ⟨front ctx enter, by simp [c.out], List.mem_append_left _ h,
        c.disjoint call inside, c.gate inside⟩
  · exact .inr ⟨front ctx enter, by simp [c.out], by simp [Defines, nodesDirectResults_append, h],
      c.disjoint call inside, c.gate inside⟩

private theorem inBody {b} (hb : b ∈ mid) : b ∈ piece.blocks ∧ b ∈ host.body.blocks :=
  ⟨by simp [c.blocks, hb], by simp [c.out, hb]⟩

/-- In the fragment, external names come only from actual call operands.
    Result names become continuation arguments. -/
private theorem bodyScope {u} (actual : nodeAllOperands n ⊆ Scope (old ctx n) ctx.blockId (before ctx u))
    {b} (hb : b ∈ mid) : Scope piece b.id (nodeAllOperands n ++ b.args) ⊆
      Scope host.body b.id (u ++ b.args) := by
  obtain ⟨p, q⟩ := c.inBody hb
  have hp : Has piece b.id := ⟨_, p, rfl⟩
  have hq : Has host.body b.id := ⟨_, q, rfl⟩
  intro v seen
  rcases (scope_iff c.ids hp).mp seen with here | ⟨src, mem, defn, ne, dom⟩
  · rcases List.mem_append.mp here with arg | arg
    · exact c.fromCall hp hq (actual arg)
    · exact List.mem_append_left _ (List.mem_append_right _ arg)
  have lifted := c.inner hp ne dom
  apply (scope_iff c.hostIds hq).mpr
  right
  rw [c.blocks] at mem
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with (rfl | inner) | rfl
  · simp only [fuse, ↓reduceIte] at lifted
    refine ⟨front ctx enter, by simp [c.out], ?_, c.disjoint call hp, lifted⟩
    simp [Defines, nodesDirectResults_append] at defn ⊢; exact .inr (.inr defn)
  · have diff := c.notTag inner
    rw [fuse, ite_eq_right diff] at lifted
    exact ⟨_, (c.inBody inner).2, defn, ne, lifted⟩
  · have diff : joinId tag ≠ tag := by simp [joinId]
    simp only [fuse, ite_eq_right diff] at lifted
    refine ⟨tail ctx n tag, by simp [c.out], ?_, ne, lifted⟩
    exact List.mem_append_left _ (by simpa [Defines, nodesDirectResults] using defn)

private abbrev Valid (r : IRRegion) (u : List ValueId) (b : IRBlock) :=
  Checks r u b.id 0 (u ++ b.args) b.nodes = true

omit c in
private theorem allBlocks {r u bs} :
    checkBlocksDominanceL1 u r (computeDominators r) bs = true ↔ ∀ b ∈ bs, Valid r u b := by
  induction bs with
  | nil => simp [checkBlocksDominanceL1]
  | cons b bs ih => cases b; simp [checkBlocksDominanceL1, ih, Valid, Checks]

private theorem startScope {u} (actual : nodeAllOperands n ⊆ Scope (old ctx n) ctx.blockId (before ctx u)) :
    Scope piece tag (nodeAllOperands n ++ []) ⊆ Scope host.body ctx.blockId (before ctx u) := by
  have h : First piece tag := ⟨⟨tag, [], [enter]⟩, by simp [c.blocks], rfl⟩
  intro v seen
  obtain ⟨b, hb, eq⟩ := h
  rcases (scope_iff c.ids ⟨_, List.mem_of_head? hb, eq⟩).mp seen with here | ⟨_, _, _, ne, dom⟩
  · exact c.carry call ⟨front ctx enter, by simp [c.out], rfl⟩ (.inl rfl)
      (List.subset_append_left _ _) (actual (by simpa using here))
  · exact False.elim (notFirst dom ne ⟨_, hb, eq⟩)

private theorem check {u} (nd : (regionAllDefined host.body).Nodup)
    (callerOK : ∀ b ∈ (old ctx n).blocks, Valid (old ctx n) u b)
    (pieceOK : ∀ b ∈ piece.blocks, Valid piece (nodeAllOperands n) b) :
    ∀ b ∈ host.body.blocks, Valid host.body u b := by
  have focus := callerOK (ctx.focus [n]) (by simp [old, BlockContext.plug, BlockContext.focus])
  unfold Valid Checks BlockContext.focus at focus
  simp only [checkNodesDominanceL1_append, Bool.and_eq_true] at focus
  obtain ⟨⟨pre, use⟩, post⟩ := focus
  have actual : nodeAllOperands n ⊆ Scope (old ctx n) ctx.blockId (before ctx u) := by
    rw [checkNodesDominanceL1, Bool.and_eq_true, Bool.and_eq_true] at use
    intro v hv
    exact inScope (List.all_eq_true.mp use.1.1 _ hv)
  intro b hb
  have other (m : b ∈ ctx.preBlocks ∨ b ∈ ctx.postBlocks) : Valid host.body u b :=
    move nd (c.carry ⟨_, (c.sibling m).1, rfl⟩ ⟨_, hb, rfl⟩ (.inl rfl)
      (List.subset_append_left _ _)) (callerOK b (c.sibling m).1)
  rw [c.out] at hb
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with ((beforeBlocks | rfl | middle) | rfl) | afterBlocks
  · exact other (.inl beforeBlocks)
  · unfold Valid Checks front
    rw [checkNodesDominanceL1_append, Bool.and_eq_true]
    refine ⟨move nd (c.carry call ⟨front ctx enter, by simp [c.out], rfl⟩ (.inl rfl)
      (List.subset_append_left _ _)) pre, ?_⟩
    exact move nd (c.startScope actual) (pieceOK ⟨tag, [], [enter]⟩ (by simp [c.blocks]))
  · exact move nd (c.bodyScope actual middle) (pieceOK _ (c.inBody middle).1)
  · have dest : Has host.body (joinId tag) := ⟨tail ctx n tag, by simp [c.out], rfl⟩
    refine move nd ?_ post
    intro v seen
    have point : v ∈ Scope (old ctx n) ctx.blockId (before ctx u) ∨ v ∈ nodeAllResults n := by
      simp only [Scope, before, nodesDirectResults_append, nodesDirectResults, List.mem_append] at seen ⊢
      grind
    exact point.elim (fun h => c.fromCall c.join dest h)
      (fun h => List.mem_append_left _ (List.mem_append_right _ h))
  · exact other (.inr afterBlocks)

end Cut

/-- Compose L1 checks at a single CFG insertion. The split fragment is checked
    in isolation with only the actual operands in scope. No reachability,
    post-splice dominance or nested-capture check is assumed. -/
public theorem dominance (s : CFGSplice ctx n piece host) {inputs : List ValueId}
    (kind : ctx.host.body.kind = .ssaCFG) (cfg : piece.kind = .ssaCFG)
    (fresh : ∀ b ∈ (ctx.plug [n]).body.blocks, ∀ t ∈ piece.blocks, b.id ≠ t.id)
    (ids : ((ctx.plug [n]).body.blocks.map IRBlock.id).Nodup)
    (inner : (piece.blocks.map IRBlock.id).Nodup) (names : (regionAllDefined host.body).Nodup)
    (caller : checkRegionWF_L1 inputs (ctx.plug [n]).body = true)
    (fragment : checkRegionWF_L1 (nodeAllOperands n) piece = true) :
    checkRegionWF_L1 inputs host.body = true := by
  obtain ⟨tag, enter, mid, blocks, _, _, _, out⟩ := s.layout
  have c : Cut ctx n piece host tag enter mid := ⟨s, fresh, ids, inner, blocks, by rw [out]⟩
  have oldKind : (ctx.plug [n]).body.kind = .ssaCFG := kind
  have hostKind : host.body.kind = .ssaCFG := by rw [out]; exact kind
  rw [checkRegionWF_L1, oldKind, Bool.and_eq_true] at caller
  rw [checkRegionWF_L1, cfg, Bool.and_eq_true] at fragment
  rw [checkRegionWF_L1, hostKind, Bool.and_eq_true, Cut.allBlocks]
  exact ⟨c.entry caller.1, c.check names (Cut.allBlocks.mp caller.2) (Cut.allBlocks.mp fragment.2)⟩

end Essence.Inline.CFGSplice
