import Mathlib.Order.Lattice
import Mathlib.Data.Finset.Card
import Essence.IR
import Essence.Verdict

/-!
# MLIR Essence — Propositional CFG Path Dominance, Completeness & Cross-Region Hierarchy (`Essence.Dominance`)

CompCertSSA / MLIR Language Reference / VeIR-inspired propositional CFG dominance theory
on our pure functional `IRRegion` / `IRBlock` representation, powered by Mathlib's order
and finite-set libraries:

- Propositional `CFGEdge`, `CFGPath`, `LocallyReachable`, `BlockDominatesInSSACFG`,
  and `BlockDominatesInRegion` (`ssaCFG` vs `graphRegion`);
- Mathlib `Preorder` on `BlockDominatesInSSACFG` and `LinearOrder`/`BoundedOrder`
  lattice structure on `Speculatability` (`⊓ = Speculatability.meet`, `⊤ = .always`, `⊥ = .never`);
- Cyclic loop elimination (`CFGPath.toSimple_bounded`);
- Both **soundness** (`computeDominators_sound`) and **completeness** (`computeDominators_complete`,
  `computeDominators_iff`) of the executable iterative dataflow solver `computeDominators`;
- Hierarchical cross-region dominance (`NestedInRegion`, `DominatesAcrossRegions`) respecting
  `IsolatedFromAbove` boundaries.
-/

namespace Essence

-- ============================================================================
-- 1. Mathlib Order/Lattice Structure on `Speculatability`
-- ============================================================================

/-- Rank embedding of the 4-element `Speculatability` chain:
    `never (0) < conditional (1) < recursive (2) < always (3)`. -/
def Speculatability.rank : Speculatability → Nat
  | .never       => 0
  | .conditional => 1
  | .recursive   => 2
  | .always      => 3

private theorem Speculatability.rank_injective : Function.Injective Speculatability.rank := by
  intro a b h
  cases a <;> cases b <;> simp [Speculatability.rank] at h ⊢

instance : LinearOrder Speculatability :=
  LinearOrder.lift' Speculatability.rank Speculatability.rank_injective

instance : BoundedOrder Speculatability where
  top := .always
  bot := .never
  le_top a := by cases a <;> decide
  bot_le a := by cases a <;> decide

/-- `Speculatability.meet` coincides identically with Mathlib's lattice infimum `⊓`. -/
theorem Speculatability.meet_eq_inf (a b : Speculatability) :
    Speculatability.meet a b = a ⊓ b := by
  cases a <;> cases b <;> rfl

-- ============================================================================
-- 2. Propositional CFG Edges, Paths, Reachability & Dominance
-- ============================================================================

/-- A directed CFG edge `u → v` inside `r`: block `u` exists in `r` and lists `v`
    as a terminator successor. -/
def CFGEdge (r : IRRegion) (u v : BlockId) : Prop :=
  ∃ b ∈ r.blocks, b.id = u ∧ v ∈ blockSuccIds b

/-- A nonempty CFG path in `r` from `src` to `dst`, witnessing the exact sequence
    of visited block IDs (in order from `src` to `dst`). Every block on the path
    exists in `r.blocks`. -/
inductive CFGPath (r : IRRegion) : BlockId → BlockId → List BlockId → Prop where
  | single {u : BlockId}
      (hu : ∃ b ∈ r.blocks, b.id = u) :
      CFGPath r u u [u]
  | snoc {src mid dst : BlockId} {path : List BlockId}
      (hpath : CFGPath r src mid path)
      (hedge : CFGEdge r mid dst)
      (hdst : ∃ b ∈ r.blocks, b.id = dst) :
      CFGPath r src dst (path ++ [dst])

/-- Local syntactic reachability of `bid` from the entry block of `r`. -/
def LocallyReachable (r : IRRegion) (bid : BlockId) : Prop :=
  ∃ entry path, r.blocks.head? = some entry ∧ CFGPath r entry.id bid path

/-- MLIR / CompCertSSA block dominance in an `ssaCFG` region:
    `dom` dominates `target` iff EVERY CFG path from the region's entry block to
    `target` passes through `dom`. Unreachable blocks are vacuously dominated by all blocks. -/
def BlockDominatesInSSACFG (r : IRRegion) (dom target : BlockId) : Prop :=
  ∀ entry path, r.blocks.head? = some entry → CFGPath r entry.id target path → dom ∈ path

/-- Unified region-level block dominance covering both `ssaCFG` and `graphRegion`
    (in a `graphRegion`, every block in `r` dominates every block in `r`). -/
def BlockDominatesInRegion (r : IRRegion) (dom target : BlockId) : Prop :=
  match r.kind with
  | .ssaCFG      => BlockDominatesInSSACFG r dom target
  | .graphRegion => (∃ b ∈ r.blocks, b.id = dom) ∧ (∃ b ∈ r.blocks, b.id = target)

-- ============================================================================
-- 3. Fundamental CFGPath Lemmas & Algebraic Dominance Laws
-- ============================================================================

theorem CFGPath.src_mem {r : IRRegion} {src dst : BlockId} {path : List BlockId}
    (hp : CFGPath r src dst path) : src ∈ path := by
  induction hp with
  | single _ => simp
  | snoc _ _ _ ih => exact List.mem_append_left _ ih

theorem CFGPath.dst_mem {r : IRRegion} {src dst : BlockId} {path : List BlockId}
    (hp : CFGPath r src dst path) : dst ∈ path := by
  induction hp with
  | single _ => simp
  | snoc _ _ _ _ => simp

theorem CFGPath.all_in_blocks {r : IRRegion} {src dst : BlockId} {path : List BlockId}
    (hp : CFGPath r src dst path) :
    ∀ x ∈ path, x ∈ r.blocks.map (·.id) := by
  induction hp with
  | single hu =>
      intro x hx
      simp only [List.mem_singleton] at hx
      subst hx
      rcases hu with ⟨b, hb, rfl⟩
      exact List.mem_map_of_mem (f := (·.id)) hb
  | snoc _ _ hdst ih =>
      intro x hx
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with h1 | rfl
      · exact ih x h1
      · rcases hdst with ⟨b, hb, rfl⟩
        exact List.mem_map_of_mem (f := (·.id)) hb

/-- Any node `x ∈ path` splits a `CFGPath r src dst path` into a prefix `CFGPath r src x pre`
    whose nodes are a subset of `path`. -/
theorem CFGPath.split_prefix {r : IRRegion} {src dst x : BlockId} {path : List BlockId}
    (hp : CFGPath r src dst path) (hx : x ∈ path) :
    ∃ pre, CFGPath r src x pre ∧ ∀ y ∈ pre, y ∈ path := by
  induction hp with
  | single hu =>
      simp only [List.mem_singleton] at hx
      subst hx
      exact ⟨[x], .single hu, fun _ hy => hy⟩
  | snoc hpath hedge hdst ih =>
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with h1 | rfl
      · obtain ⟨pre, hpre, hsub⟩ := ih h1
        exact ⟨pre, hpre, fun y hy => List.mem_append_left _ (hsub y hy)⟩
      · exact ⟨_, .snoc hpath hedge hdst, fun _ hy => hy⟩

/-- **Dominance Reflexivity**: Every block dominates itself in an `ssaCFG` region. -/
theorem BlockDominatesInSSACFG.refl (r : IRRegion) (b : BlockId) :
    BlockDominatesInSSACFG r b b := by
  intro _ _ _ hp
  exact hp.dst_mem

/-- **Dominance Transitivity**: If `a` dominates `b` and `b` dominates `c`, then `a` dominates `c`. -/
theorem BlockDominatesInSSACFG.trans {r : IRRegion} {a b c : BlockId}
    (hab : BlockDominatesInSSACFG r a b) (hbc : BlockDominatesInSSACFG r b c) :
    BlockDominatesInSSACFG r a c := by
  intro entry path hentry hp
  have hb : b ∈ path := hbc entry path hentry hp
  obtain ⟨pre, hpre, hsub⟩ := hp.split_prefix hb
  exact hsub a (hab entry pre hentry hpre)

/-- Mathlib `Preorder` witness for `BlockDominatesInSSACFG r`. -/
@[instance_reducible]
def ssaCFGDomPreorder (r : IRRegion) : Preorder BlockId where
  le := BlockDominatesInSSACFG r
  lt := fun a b => BlockDominatesInSSACFG r a b ∧ ¬ BlockDominatesInSSACFG r b a
  le_refl := BlockDominatesInSSACFG.refl r
  le_trans _ _ _ := BlockDominatesInSSACFG.trans
  lt_iff_le_not_ge _ _ := Iff.rfl

/-- **Entry Block Dominance**: The entry block dominates every block in an `ssaCFG` region. -/
theorem BlockDominatesInSSACFG.entry_dom {r : IRRegion} {entry : IRBlock}
    (hentry : r.blocks.head? = some entry) (target : BlockId) :
    BlockDominatesInSSACFG r entry.id target := by
  intro e path he hp
  rw [hentry] at he
  injection he with heq
  subst heq
  exact hp.src_mem

/-- **Unreachable Block Dominance**: Any unreachable block is vacuously dominated by every block. -/
theorem BlockDominatesInSSACFG.unreachable_dom {r : IRRegion} {target : BlockId}
    (hunreach : ¬ LocallyReachable r target) (dom : BlockId) :
    BlockDominatesInSSACFG r dom target := by
  intro entry path hentry hp
  exact False.elim (hunreach ⟨entry, path, hentry, hp⟩)

-- ============================================================================
-- 4. Loop Elimination (`CFGPath.toSimple`) & Mathlib `Finset` Length Bound
-- ============================================================================

/-- Every `CFGPath` (even in a cyclic CFG with arbitrary backedges) contains a duplicate-free
    (`Nodup`) simple subpath between the same endpoints using a subset of its vertices. -/
theorem CFGPath.toSimple {r : IRRegion} {src dst : BlockId} {path : List BlockId}
    (hp : CFGPath r src dst path) :
    ∃ path', CFGPath r src dst path' ∧ path'.Nodup ∧ (∀ y ∈ path', y ∈ path) := by
  induction hp with
  | single hu =>
      exact ⟨_, .single hu, by simp, fun _ hy => hy⟩
  | snoc hpath hedge hdst ih =>
      rename_i mid dst' p
      obtain ⟨p', hp', hnodup, hsub⟩ := ih
      by_cases hmem : dst' ∈ p'
      · have hsplit : ∀ {s d x : BlockId} {q : List BlockId},
            CFGPath r s d q → q.Nodup → x ∈ q →
            ∃ pre, CFGPath r s x pre ∧ pre.Nodup ∧ ∀ y ∈ pre, y ∈ q := by
          intro s d x q hq hqnd hxq
          induction hq with
          | single hu =>
              simp only [List.mem_singleton] at hxq; subst hxq
              exact ⟨[x], .single hu, hqnd, fun _ hy => hy⟩
          | snoc hq1 he1 hd1 ihq =>
              have hq1nd := (List.nodup_append.mp hqnd).1
              simp only [List.mem_append, List.mem_singleton] at hxq
              rcases hxq with h1 | rfl
              · obtain ⟨pre, hpre, hprend, hps⟩ := ihq hq1nd h1
                exact ⟨pre, hpre, hprend, fun y hy => List.mem_append_left _ (hps y hy)⟩
              · exact ⟨_, .snoc hq1 he1 hd1, hqnd, fun _ hy => hy⟩
        obtain ⟨pre, hpre, hprend, hpreSub⟩ := hsplit hp' hnodup hmem
        exact ⟨pre, hpre, hprend, fun y hy => List.mem_append_left _ (hsub y (hpreSub y hy))⟩
      · refine ⟨p' ++ [dst'], .snoc hp' hedge hdst, ?_, ?_⟩
        · rw [List.nodup_append]
          refine ⟨hnodup, by simp, ?_⟩
          intro a ha b hb
          simp only [List.mem_singleton] at hb
          subst hb
          intro heq; subst heq; exact hmem ha
        · intro y hy
          simp only [List.mem_append, List.mem_singleton] at hy ⊢
          rcases hy with h1 | rfl
          · exact Or.inl (hsub y h1)
          · exact Or.inr rfl

/-- Every `CFGPath` has a simple subpath of length `≤ r.blocks.length`
    (proved directly via Mathlib `Finset.card_le_card`). -/
theorem CFGPath.toSimple_bounded {r : IRRegion} {src dst : BlockId} {path : List BlockId}
    (hp : CFGPath r src dst path) :
    ∃ path', CFGPath r src dst path' ∧ path'.length ≤ r.blocks.length ∧ (∀ y ∈ path', y ∈ path) := by
  obtain ⟨p', hp', hnd, hsub⟩ := hp.toSimple
  have hcard : p'.toFinset.card ≤ (r.blocks.map (·.id)).toFinset.card :=
    Finset.card_le_card fun x hx =>
      List.mem_toFinset.mpr (hp'.all_in_blocks x (List.mem_toFinset.mp hx))
  have hlen1 : p'.toFinset.card = p'.length := List.toFinset_card_of_nodup hnd
  have hlen2 : (r.blocks.map (·.id)).toFinset.card ≤ (r.blocks.map (·.id)).length :=
    List.toFinset_card_le _
  rw [List.length_map] at hlen2
  exact ⟨p', hp', by omega, hsub⟩

-- ============================================================================
-- 5. Soundness & Completeness of Executable Iterative Dataflow `computeDominators`
-- ============================================================================

private theorem mem_listInter_iff {a b : List BlockId} {x : BlockId} :
    x ∈ listInter a b ↔ x ∈ a ∧ x ∈ b := by
  simp [listInter]

private theorem mem_listUnion_iff {a b : List BlockId} {x : BlockId} :
    x ∈ listUnion a b ↔ x ∈ a ∨ x ∈ b := by
  simp only [listUnion, List.mem_append, List.mem_filter, Bool.not_eq_true']
  by_cases ha : x ∈ a
  · simp [ha]
  · have hfa : a.contains x = false := by
      cases hc : a.contains x
      · rfl
      · exact False.elim (ha (List.contains_iff_mem.mp hc))
    simp only [ha, hfa, Bool.false_eq_true, false_or, and_true]

private theorem mem_foldl_listInter_iff (doms : List (BlockId × List BlockId))
    (ps : List BlockId) (acc : List BlockId) (x : BlockId) :
    x ∈ ps.foldl (fun a p => listInter a (lookupDom doms p)) acc ↔
      x ∈ acc ∧ ∀ p ∈ ps, x ∈ lookupDom doms p := by
  induction ps generalizing acc with
  | nil => simp
  | cons p rest ih =>
      simp only [List.foldl_cons, ih, mem_listInter_iff, List.mem_cons]
      constructor
      · rintro ⟨⟨ha, hp⟩, hrest⟩
        refine ⟨ha, fun q hq => ?_⟩
        rcases hq with rfl | hq
        · exact hp
        · exact hrest q hq
      · rintro ⟨ha, hall⟩
        exact ⟨⟨ha, hall p (Or.inl rfl)⟩, fun q hq => hall q (Or.inr hq)⟩

private theorem lookupDom_map_unique (blks : List IRBlock) (hnd : (blks.map (·.id)).Nodup)
    (f : IRBlock → List BlockId) {b : IRBlock} (hb : b ∈ blks) :
    lookupDom (blks.map fun blk => (blk.id, f blk)) b.id = f b := by
  unfold lookupDom
  induction blks with
  | nil => cases hb
  | cons hd tl ih =>
      simp only [List.map_cons, List.nodup_cons] at hnd
      rcases hnd with ⟨hhd_not_tl, htl_nd⟩
      simp only [List.mem_cons] at hb
      simp only [List.map_cons, List.find?_cons]
      rcases hb with rfl | hmem_tl
      · simp
      · have hne : hd.id ≠ b.id := by
          intro heq
          apply hhd_not_tl
          rw [heq]
          exact List.mem_map_of_mem (f := (·.id)) hmem_tl
        have hbeq : (hd.id == b.id) = false := beq_false_of_ne hne
        simp only [hbeq]
        exact ih htl_nd hmem_tl

private theorem cfgEdge_iff_mem_blockPreds {r : IRRegion} {u v : BlockId} :
    CFGEdge r u v ↔ u ∈ blockPreds r v := by
  unfold CFGEdge blockPreds
  simp only [List.mem_map, List.mem_filter, List.contains_iff_mem]
  constructor
  · rintro ⟨b, hb, rfl, hsucc⟩; exact ⟨b, ⟨hb, hsucc⟩, rfl⟩
  · rintro ⟨b, ⟨hb, hsucc⟩, rfl⟩; exact ⟨b, hb, rfl, hsucc⟩

private def domStepVal (r : IRRegion) (entryId : BlockId)
    (doms : List (BlockId × List BlockId)) (b : IRBlock) : List BlockId :=
  if b.id == entryId then [entryId]
  else match blockPreds r b.id with
    | [] => [b.id]
    | p0 :: prest =>
        listUnion [b.id]
          (prest.foldl (fun acc p => listInter acc (lookupDom doms p)) (lookupDom doms p0))

private theorem domStep_eq_map_val (r : IRRegion) (entryId : BlockId)
    (doms : List (BlockId × List BlockId)) :
    domStep r entryId doms = r.blocks.map fun b => (b.id, domStepVal r entryId doms b) := by
  unfold domStep domStepVal
  congr 1
  funext b
  dsimp only
  split
  · rfl
  · cases blockPreds r b.id <;> rfl

/-- Soundness invariant at step `k`: every `dom` in `lookupDom doms b` appears on every
    `CFGPath` from `entry` to `b` of length `≤ k + 1`. -/
private def DomSoundUpTo (r : IRRegion) (entryId : BlockId) (k : Nat)
    (doms : List (BlockId × List BlockId)) : Prop :=
  ∀ b path, CFGPath r entryId b path → path.length ≤ k + 1 →
    ∀ a, a ∈ lookupDom doms b → a ∈ path

private theorem domSoundUpTo_init {r : IRRegion} (hnd : (r.blocks.map (·.id)).Nodup)
    {entry : IRBlock} (hentry : r.blocks.head? = some entry) :
    let allIds := r.blocks.map (·.id)
    let init := r.blocks.map fun b =>
      (b.id, if b.id == entry.id then [entry.id] else allIds)
    DomSoundUpTo r entry.id 0 init := by
  intro allIds init b path hp hlen a ha
  cases hp with
  | single hu =>
      have hentry_mem : entry ∈ r.blocks := List.mem_of_head? hentry
      have hlook := lookupDom_map_unique r.blocks hnd
        (fun blk => if blk.id == entry.id then [entry.id] else allIds) hentry_mem
      simp only [beq_self_eq_true, ↓reduceIte] at hlook
      rw [hlook] at ha
      exact ha
  | snoc hpath _ _ =>
      cases hpath <;> simp at hlen

private theorem domSoundUpTo_step {r : IRRegion} (hnd : (r.blocks.map (·.id)).Nodup)
    {entry : IRBlock} (hentry : r.blocks.head? = some entry)
    {k : Nat} {doms : List (BlockId × List BlockId)}
    (hsound : DomSoundUpTo r entry.id k doms) :
    DomSoundUpTo r entry.id (k + 1) (domStep r entry.id doms) := by
  intro b path hp hlen a ha
  by_cases hbe : b = entry.id
  · subst hbe
    have hentry_mem : entry ∈ r.blocks := List.mem_of_head? hentry
    have hlook : lookupDom (domStep r entry.id doms) entry.id = [entry.id] := by
      rw [domStep_eq_map_val, lookupDom_map_unique r.blocks hnd (domStepVal r entry.id doms) hentry_mem]
      simp [domStepVal]
    rw [hlook] at ha
    simp only [List.mem_singleton] at ha
    subst ha
    exact hp.src_mem
  · cases hp with
    | single _ => exact False.elim (hbe rfl)
    | snoc hpre hedge hdst =>
        rename_i mid pre
        rcases hdst with ⟨blk, hblk_mem, rfl⟩
        have hlook : lookupDom (domStep r entry.id doms) blk.id = domStepVal r entry.id doms blk := by
          rw [domStep_eq_map_val, lookupDom_map_unique r.blocks hnd (domStepVal r entry.id doms) hblk_mem]
        rw [hlook] at ha
        have hne_beq : (blk.id == entry.id) = false := beq_false_of_ne hbe
        simp only [domStepVal, hne_beq, Bool.false_eq_true, ↓reduceIte] at ha
        have hmid_pred : mid ∈ blockPreds r blk.id := cfgEdge_iff_mem_blockPreds.mp hedge
        cases hps : blockPreds r blk.id with
        | nil => rw [hps] at hmid_pred; cases hmid_pred
        | cons p0 prest =>
            rw [hps] at ha hmid_pred
            rw [mem_listUnion_iff] at ha
            rcases ha with hself | hcommon
            · simp only [List.mem_singleton] at hself; subst hself; simp
            · rw [mem_foldl_listInter_iff] at hcommon
              have ha_mid : a ∈ lookupDom doms mid := by
                simp only [List.mem_cons] at hmid_pred
                rcases hmid_pred with rfl | hrest
                · exact hcommon.1
                · exact hcommon.2 mid hrest
              have hpre_len : pre.length ≤ k + 1 := by
                simp only [List.length_append, List.length_singleton] at hlen; omega
              exact List.mem_append_left _ (hsound mid pre hpre hpre_len a ha_mid)

private theorem domIter_sound {r : IRRegion} (hnd : (r.blocks.map (·.id)).Nodup)
    {entry : IRBlock} (hentry : r.blocks.head? = some entry) :
    ∀ (m k : Nat) (doms : List (BlockId × List BlockId)),
      DomSoundUpTo r entry.id k doms →
      DomSoundUpTo r entry.id (k + m) (domIter r entry.id m doms)
  | 0, k, doms, hs => hs
  | m + 1, k, doms, hs => by
      simp only [domIter]
      have hres := domIter_sound hnd hentry m (k + 1) (domStep r entry.id doms)
        (domSoundUpTo_step hnd hentry hs)
      have heq : k + 1 + m = k + (m + 1) := by omega
      rw [heq] at hres
      exact hres

/-- **Core Metatheorem (`computeDominators_sound`)**:
    For ANY `IRRegion` with unique block IDs (including arbitrary cyclic CFGs with backedges),
    whenever the executable iterative dataflow solver `computeDominators r` reports
    `blockDominates (computeDominators r) a b = true`, `a` mathematically dominates `b` along
    EVERY CFG path from the region's entry block (`BlockDominatesInSSACFG r a b`). -/
theorem computeDominators_sound (r : IRRegion) (hnd : (r.blocks.map (·.id)).Nodup)
    (a b : BlockId) (hdom : blockDominates (computeDominators r) a b = true) :
    BlockDominatesInSSACFG r a b := by
  intro entry path hentry hp
  cases hblks : r.blocks with
  | nil => rw [hblks] at hentry; cases hentry
  | cons e0 rest =>
      rw [hblks] at hentry
      simp only [List.head?_cons, Option.some.injEq] at hentry
      subst hentry
      have hinit := domSoundUpTo_init hnd (entry := e0) (by simp [hblks])
      have hiter := domIter_sound hnd (entry := e0) (by simp [hblks]) (r.blocks.length + 1) 0 _ hinit
      have hdom_mem : a ∈ lookupDom (computeDominators r) b :=
        List.contains_iff_mem.mp hdom
      have hcomp_eq : computeDominators r =
          domIter r e0.id (r.blocks.length + 1)
            (r.blocks.map fun blk => (blk.id, if blk.id == e0.id then [e0.id] else r.blocks.map (·.id))) := by
        unfold computeDominators
        simp [hblks]
      rw [hcomp_eq] at hdom_mem
      obtain ⟨p', hp', hlen', hsub⟩ := hp.toSimple_bounded
      have hlen_bound : p'.length ≤ 0 + (r.blocks.length + 1) + 1 := by omega
      exact hsub a (hiter b p' hp' hlen_bound a hdom_mem)

/-- Completeness invariant: every mathematical dominator `a ∈ r.blocks.map (·.id)` of any
    block `b ∈ r.blocks` is preserved in `lookupDom doms b.id`. -/
private def DomComplete (r : IRRegion) (doms : List (BlockId × List BlockId)) : Prop :=
  ∀ b ∈ r.blocks, ∀ a ∈ r.blocks.map (·.id),
    BlockDominatesInSSACFG r a b.id → a ∈ lookupDom doms b.id

private theorem domComplete_init {r : IRRegion} (hnd : (r.blocks.map (·.id)).Nodup)
    {entry : IRBlock} (hentry : r.blocks.head? = some entry) :
    let allIds := r.blocks.map (·.id)
    let init := r.blocks.map fun b =>
      (b.id, if b.id == entry.id then [entry.id] else allIds)
    DomComplete r init := by
  intro allIds init b hb a ha hdom
  have hlook := lookupDom_map_unique r.blocks hnd
    (fun blk => if blk.id == entry.id then [entry.id] else allIds) hb
  rw [hlook]
  by_cases hbe : b.id = entry.id
  · simp only [hbe, beq_self_eq_true, ↓reduceIte, List.mem_singleton]
    have hpath : CFGPath r entry.id entry.id [entry.id] :=
      .single ⟨entry, List.mem_of_head? hentry, rfl⟩
    have := hdom entry [entry.id] hentry (hbe ▸ hpath)
    simpa [hbe] using this
  · have hne : (b.id == entry.id) = false := beq_false_of_ne hbe
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    exact ha

private theorem domComplete_step {r : IRRegion} (hnd : (r.blocks.map (·.id)).Nodup)
    {entry : IRBlock} (hentry : r.blocks.head? = some entry)
    (hreach : ∀ blk ∈ r.blocks, LocallyReachable r blk.id)
    {doms : List (BlockId × List BlockId)} (hcomp : DomComplete r doms) :
    DomComplete r (domStep r entry.id doms) := by
  intro b hb a ha hdom
  rw [domStep_eq_map_val, lookupDom_map_unique r.blocks hnd (domStepVal r entry.id doms) hb]
  by_cases hbe : b.id = entry.id
  · simp only [domStepVal, hbe, beq_self_eq_true, ↓reduceIte, List.mem_singleton]
    have hpath : CFGPath r entry.id entry.id [entry.id] :=
      .single ⟨entry, List.mem_of_head? hentry, rfl⟩
    have := hdom entry [entry.id] hentry (hbe ▸ hpath)
    simpa [hbe] using this
  · have hne : (b.id == entry.id) = false := beq_false_of_ne hbe
    simp only [domStepVal, hne, Bool.false_eq_true, ↓reduceIte]
    -- Since `b` is reachable and `b.id ≠ entry.id`, `blockPreds r b.id` is nonempty
    obtain ⟨e', p, he', hp⟩ := hreach b hb
    rw [hentry] at he'; injection he' with heq; subst heq
    have hpred_nonempty : ∃ u, u ∈ blockPreds r b.id := by
      generalize b.id = bid at hbe hp ⊢
      cases hp with
      | single _ => exact False.elim (hbe rfl)
      | snoc _ hedge _ => exact ⟨_, cfgEdge_iff_mem_blockPreds.mp hedge⟩
    cases hps : blockPreds r b.id with
    | nil =>
        rcases hpred_nonempty with ⟨u, hu⟩
        rw [hps] at hu; cases hu
    | cons p0 prest =>
        rw [mem_listUnion_iff]
        by_cases hab : a = b.id
        · exact Or.inl (by simp [hab])
        · right
          rw [mem_foldl_listInter_iff]
          have hpred_dom : ∀ q ∈ blockPreds r b.id, a ∈ lookupDom doms q := by
            intro q hq
            have hedge : CFGEdge r q b.id := cfgEdge_iff_mem_blockPreds.mpr hq
            rcases hedge with ⟨qBlk, hqMem, rfl, hqSucc⟩
            apply hcomp qBlk hqMem a ha
            intro e2 path2 he2 hp2
            have hp_ext : CFGPath r e2.id b.id (path2 ++ [b.id]) :=
              .snoc hp2 ⟨qBlk, hqMem, rfl, hqSucc⟩ ⟨b, hb, rfl⟩
            have hmem := hdom e2 (path2 ++ [b.id]) he2 hp_ext
            simp only [List.mem_append, List.mem_singleton] at hmem
            rcases hmem with h1 | h2
            · exact h1
            · exact False.elim (hab h2)
          refine ⟨hpred_dom p0 (by simp [hps]), fun q hq => hpred_dom q (by simp [hps, hq])⟩

private theorem domIter_complete {r : IRRegion} (hnd : (r.blocks.map (·.id)).Nodup)
    {entry : IRBlock} (hentry : r.blocks.head? = some entry)
    (hreach : ∀ blk ∈ r.blocks, LocallyReachable r blk.id) :
    ∀ (m : Nat) (doms : List (BlockId × List BlockId)),
      DomComplete r doms → DomComplete r (domIter r entry.id m doms)
  | 0, _, hc => hc
  | m + 1, doms, hc =>
      domIter_complete hnd hentry hreach m (domStep r entry.id doms)
        (domComplete_step hnd hentry hreach hc)

/-- **Core Metatheorem (`computeDominators_complete`)**:
    On any `IRRegion` with unique block IDs whose blocks are all locally reachable from entry,
    `computeDominators` is **complete**: every mathematical dominator `a` of `b` is found by
    `blockDominates (computeDominators r) a b.id = true`. -/
theorem computeDominators_complete (r : IRRegion) (hnd : (r.blocks.map (·.id)).Nodup)
    (hreach : ∀ blk ∈ r.blocks, LocallyReachable r blk.id)
    (a : BlockId) (ha : a ∈ r.blocks.map (·.id))
    (b : IRBlock) (hb : b ∈ r.blocks)
    (hdom : BlockDominatesInSSACFG r a b.id) :
    blockDominates (computeDominators r) a b.id = true := by
  cases hblks : r.blocks with
  | nil => rw [hblks] at hb; cases hb
  | cons e0 rest =>
      have hinit := domComplete_init hnd (entry := e0) (by simp [hblks])
      have hiter := domIter_complete hnd (entry := e0) (by simp [hblks]) hreach
        (r.blocks.length + 1) _ hinit
      have hcomp_eq : computeDominators r =
          domIter r e0.id (r.blocks.length + 1)
            (r.blocks.map fun blk => (blk.id, if blk.id == e0.id then [e0.id] else r.blocks.map (·.id))) := by
        unfold computeDominators
        simp [hblks]
      unfold blockDominates
      rw [hcomp_eq, List.contains_iff_mem]
      exact hiter b hb a ha hdom

/-- **Soundness & Completeness Characterization (`computeDominators_iff`)**:
    On any reachable `IRRegion` with unique block IDs, the executable iterative dataflow
    solver `computeDominators r` decides `BlockDominatesInSSACFG r` **exactly**. -/
theorem computeDominators_iff (r : IRRegion) (hnd : (r.blocks.map (·.id)).Nodup)
    (hreach : ∀ blk ∈ r.blocks, LocallyReachable r blk.id)
    (a : BlockId) (ha : a ∈ r.blocks.map (·.id))
    (b : IRBlock) (hb : b ∈ r.blocks) :
    blockDominates (computeDominators r) a b.id = true ↔ BlockDominatesInSSACFG r a b.id :=
  ⟨computeDominators_sound r hnd a b.id, computeDominators_complete r hnd hreach a ha b hb⟩

/-- **Unified Region Dominance Soundness (`blockDominates_region_sound`)**:
    Bridges `computeDominators` directly to `BlockDominatesInRegion` for both `ssaCFG` and
    `graphRegion`. -/
theorem blockDominates_region_sound (r : IRRegion) (hnd : (r.blocks.map (·.id)).Nodup)
    (a b : BlockId)
    (ha : ∃ blk ∈ r.blocks, blk.id = a) (hb : ∃ blk ∈ r.blocks, blk.id = b)
    (hdom : r.kind = .ssaCFG → blockDominates (computeDominators r) a b = true) :
    BlockDominatesInRegion r a b := by
  unfold BlockDominatesInRegion
  cases hk : r.kind with
  | ssaCFG => exact computeDominators_sound r hnd a b (hdom hk)
  | graphRegion => exact ⟨ha, hb⟩

-- ============================================================================
-- 6. Cross-Region Hierarchical Dominance (Respecting `IsolatedFromAbove`)
-- ============================================================================

/-- Direct non-isolated nesting step: `childReg` is directly owned by an operation `n`
    in block `parentBlk` of `parentReg`, and `n` is NOT `IsolatedFromAbove`. -/
def DirectNonIsolatedChild (parentReg : IRRegion) (parentBlk : BlockId) (childReg : IRRegion) : Prop :=
  ∃ blk ∈ parentReg.blocks, blk.id = parentBlk ∧
    ∃ n ∈ blk.nodes, n.schema.mechanisms.placement.isolatedFromAbove = false ∧
      childReg ∈ n.regions

/-- Reflexive-transitive non-isolated ancestor relation from `(ancReg, ancBlk)` down to
    a nested region `targetReg`. An `IsolatedFromAbove` op breaks this chain. -/
inductive AccessibleDescendantRegion : IRRegion → BlockId → IRRegion → Prop where
  | direct {r : IRRegion} {b : BlockId} {child : IRRegion}
      (h : DirectNonIsolatedChild r b child) :
      AccessibleDescendantRegion r b child
  | step {r mid child : IRRegion} {b midBlk : BlockId}
      (h1 : DirectNonIsolatedChild r b mid)
      (h2 : AccessibleDescendantRegion mid midBlk child) :
      AccessibleDescendantRegion r b child

/-- MLIR / CompCertSSA / VeIR cross-region hierarchical dominance:
    `(domReg, domBlk)` dominates `(targetReg, targetBlk)` iff EITHER:
    1. They lie in the same region and `BlockDominatesInRegion domReg domBlk targetBlk`, OR
    2. `domBlk` dominates some ancestor block `ancBlk` in `domReg` from which `targetReg`
       is nested without crossing any `IsolatedFromAbove` boundary. -/
inductive DominatesAcrossRegions : IRRegion → BlockId → IRRegion → BlockId → Prop where
  | sameRegion {r : IRRegion} {dom target : BlockId}
      (h : BlockDominatesInRegion r dom target) :
      DominatesAcrossRegions r dom r target
  | nested {domReg targetReg : IRRegion} {dom anc target : BlockId}
      (hdom : BlockDominatesInRegion domReg dom anc)
      (hdesc : AccessibleDescendantRegion domReg anc targetReg)
      (htarget : ∃ blk ∈ targetReg.blocks, blk.id = target) :
      DominatesAcrossRegions domReg dom targetReg target

/-- **Cross-Region Dominance Reflexivity**: Every block in a region dominates itself. -/
theorem DominatesAcrossRegions.refl {r : IRRegion} {b : BlockId}
    (hb : ∃ blk ∈ r.blocks, blk.id = b) :
    DominatesAcrossRegions r b r b := by
  apply DominatesAcrossRegions.sameRegion
  unfold BlockDominatesInRegion
  cases r.kind with
  | ssaCFG => exact BlockDominatesInSSACFG.refl r b
  | graphRegion => exact ⟨hb, hb⟩

/-- **Cross-Region Dominance Transitivity from Outer Region**:
    If `a` dominates `b` in `domReg` (`ssaCFG`) and `(domReg, b)` dominates `(targetReg, c)`
    across regions, then `(domReg, a)` dominates `(targetReg, c)`. -/
theorem DominatesAcrossRegions.trans_ssaCFG_left {domReg targetReg : IRRegion}
    (hk : domReg.kind = .ssaCFG) {a b c : BlockId}
    (hab : BlockDominatesInSSACFG domReg a b)
    (hbc : DominatesAcrossRegions domReg b targetReg c) :
    DominatesAcrossRegions domReg a targetReg c := by
  cases hbc with
  | sameRegion h =>
      apply DominatesAcrossRegions.sameRegion
      unfold BlockDominatesInRegion at h ⊢
      rw [hk] at h ⊢
      exact BlockDominatesInSSACFG.trans hab h
  | nested hdom hdesc htarget =>
      apply DominatesAcrossRegions.nested _ hdesc htarget
      unfold BlockDominatesInRegion at hdom ⊢
      rw [hk] at hdom ⊢
      exact BlockDominatesInSSACFG.trans hab hdom

-- ============================================================================
-- 7. Multi-Exit Block Boundary Output Visibility (Three-Valued Judgment)
-- ============================================================================

/-- Propositional multi-exit boundary output visibility:
    `r` has at least one exit block, and `defBlk` dominates EVERY exit block of `r`. -/
def BoundaryOutputVisibleAtAllExits (r : IRRegion) (defBlk : BlockId) : Prop :=
  (∃ eb ∈ r.blocks, isExitBlock eb = true) ∧
  ∀ eb ∈ r.blocks, isExitBlock eb = true → BlockDominatesInRegion r defBlk eb.id

theorem checkBoundaryOutputVisibility_no_exit_unknown (r : IRRegion) (defBlk : BlockId)
    (h : exitBlocks r = []) :
    checkBoundaryOutputVisibility r defBlk = .unknown := by
  simp [checkBoundaryOutputVisibility, h]

/-- **Soundness of Multi-Exit Boundary Output Visibility**:
    Under unique block IDs, whenever `checkBoundaryOutputVisibility r defBlk = .accept`,
    `r` has at least one exit block and `defBlk` propositionally dominates every exit
    block of `r`. -/
theorem checkBoundaryOutputVisibility_accept_sound (r : IRRegion)
    (hnd : (r.blocks.map (·.id)).Nodup) (defBlk : BlockId)
    (h : checkBoundaryOutputVisibility r defBlk = .accept) :
    BoundaryOutputVisibleAtAllExits r defBlk := by
  unfold checkBoundaryOutputVisibility at h
  dsimp only at h
  cases hex : exitBlocks r with
  | nil =>
      rw [hex] at h
      cases h
  | cons e0 es =>
      rw [hex] at h
      dsimp only at h
      cases hhasDef : r.blocks.any (fun b => b.id == defBlk) with
      | false =>
          simp [hhasDef] at h
      | true =>
          have ha : ∃ blk ∈ r.blocks, blk.id = defBlk := by
            rcases List.any_eq_true.mp hhasDef with ⟨blk, hblk, heq⟩
            exact ⟨blk, hblk, beq_iff_eq.mp heq⟩
          constructor
          · have he0 : e0 ∈ exitBlocks r := by rw [hex]; simp
            simp only [exitBlocks, List.mem_filter] at he0
            exact ⟨e0, he0.1, he0.2⟩
          · intro eb heb hexit
            apply blockDominates_region_sound r hnd defBlk eb.id ha ⟨eb, heb, rfl⟩
            intro hkind
            simp only [hhasDef, hkind, Bool.true_and] at h
            cases hall : (e0 :: es).all (fun eb => blockDominates (computeDominators r) defBlk eb.id) with
            | false => simp [hall] at h
            | true =>
                have hmem : eb ∈ e0 :: es := by
                  rw [← hex]
                  simp [exitBlocks, heb, hexit]
                exact List.all_eq_true.mp hall eb hmem

-- Axiom audit for Essence.Dominance (strictly [propext, Classical.choice, Quot.sound])
#print axioms Speculatability.meet_eq_inf
#print axioms BlockDominatesInSSACFG.refl
#print axioms BlockDominatesInSSACFG.trans
#print axioms BlockDominatesInSSACFG.entry_dom
#print axioms BlockDominatesInSSACFG.unreachable_dom
#print axioms CFGPath.toSimple_bounded
#print axioms computeDominators_sound
#print axioms computeDominators_complete
#print axioms computeDominators_iff
#print axioms blockDominates_region_sound
#print axioms DominatesAcrossRegions.refl
#print axioms DominatesAcrossRegions.trans_ssaCFG_left
#print axioms checkBoundaryOutputVisibility_no_exit_unknown
#print axioms checkBoundaryOutputVisibility_accept_sound

end Essence
