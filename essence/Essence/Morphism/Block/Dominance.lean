module

public import Essence.Morphism.Block.Context

/-! Track surviving reads, their definitions and dominance across a replacement. -/

public section

namespace Essence

theorem nodesDirectResults_append (xs ys : List IRNode) :
    nodesDirectResults (xs ++ ys) = nodesDirectResults xs ++ nodesDirectResults ys := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp [nodesDirectResults, ih, List.append_assoc]

private theorem plug_blockPreds_eq (ctx : BlockContext) (lhsNodes rhsNodes : List IRNode)
    (hterm :
      blockTerminator? ⟨ctx.blockId, ctx.blockArgs, ctx.preNodes ++ lhsNodes ++ ctx.postNodes⟩ =
      blockTerminator? ⟨ctx.blockId, ctx.blockArgs, ctx.preNodes ++ rhsNodes ++ ctx.postNodes⟩)
    (bid : BlockId) :
    blockPreds (ctx.plug lhsNodes).body bid = blockPreds (ctx.plug rhsNodes).body bid := by
  have hsucc :
      blockSuccIds ⟨ctx.blockId, ctx.blockArgs, ctx.preNodes ++ lhsNodes ++ ctx.postNodes⟩ =
      blockSuccIds ⟨ctx.blockId, ctx.blockArgs, ctx.preNodes ++ rhsNodes ++ ctx.postNodes⟩ := by
    unfold blockSuccIds; rw [hterm]
  unfold blockPreds
  simp only [BlockContext.plug, List.filter_append, List.filter_cons,
    List.map_append, hsucc]
  cases ((blockSuccIds ⟨ctx.blockId, ctx.blockArgs, ctx.preNodes ++ rhsNodes ++ ctx.postNodes⟩).contains bid) <;>
    simp

theorem plug_entryBlockHasNoPreds_eq (ctx : BlockContext) (lhsNodes rhsNodes : List IRNode)
    (hterm :
      blockTerminator? ⟨ctx.blockId, ctx.blockArgs, ctx.preNodes ++ lhsNodes ++ ctx.postNodes⟩ =
      blockTerminator? ⟨ctx.blockId, ctx.blockArgs, ctx.preNodes ++ rhsNodes ++ ctx.postNodes⟩) :
    entryBlockHasNoPreds (ctx.plug lhsNodes).body =
    entryBlockHasNoPreds (ctx.plug rhsNodes).body := by
  let rL := (ctx.plug lhsNodes).body
  let rR := (ctx.plug rhsNodes).body
  have hpred : ∀ bid, blockPreds rL bid = blockPreds rR bid :=
    plug_blockPreds_eq ctx lhsNodes rhsNodes hterm
  change entryBlockHasNoPreds rL = entryBlockHasNoPreds rR
  unfold entryBlockHasNoPreds
  cases hpre : ctx.preBlocks with
  | nil =>
      have hL : rL.blocks = ⟨ctx.blockId, ctx.blockArgs, ctx.preNodes ++ lhsNodes ++ ctx.postNodes⟩ :: ctx.postBlocks := by
        simp [rL, BlockContext.plug, hpre]
      have hR : rR.blocks = ⟨ctx.blockId, ctx.blockArgs, ctx.preNodes ++ rhsNodes ++ ctx.postNodes⟩ :: ctx.postBlocks := by
        simp [rR, BlockContext.plug, hpre]
      rw [hL, hR]
      simp only []
      exact congrArg List.isEmpty (hpred ctx.blockId)
  | cons b0 rest =>
      have hL : rL.blocks = b0 :: (rest ++ [⟨ctx.blockId, ctx.blockArgs, ctx.preNodes ++ lhsNodes ++ ctx.postNodes⟩] ++ ctx.postBlocks) := by
        simp [rL, BlockContext.plug, hpre]
      have hR : rR.blocks = b0 :: (rest ++ [⟨ctx.blockId, ctx.blockArgs, ctx.preNodes ++ rhsNodes ++ ctx.postNodes⟩] ++ ctx.postBlocks) := by
        simp [rR, BlockContext.plug, hpre]
      rw [hL, hR]
      simp only []
      exact congrArg List.isEmpty (hpred b0.id)

theorem plug_computeDominators_eq (ctx : BlockContext) (lhsNodes rhsNodes : List IRNode)
    (hterm :
      blockTerminator? ⟨ctx.blockId, ctx.blockArgs, ctx.preNodes ++ lhsNodes ++ ctx.postNodes⟩ =
      blockTerminator? ⟨ctx.blockId, ctx.blockArgs, ctx.preNodes ++ rhsNodes ++ ctx.postNodes⟩) :
    computeDominators (ctx.plug lhsNodes).body =
    computeDominators (ctx.plug rhsNodes).body := by
  let rL := (ctx.plug lhsNodes).body
  let rR := (ctx.plug rhsNodes).body
  have hpred : ∀ bid, blockPreds rL bid = blockPreds rR bid :=
    plug_blockPreds_eq ctx lhsNodes rhsNodes hterm
  have hblksL_eq : rL.blocks =
      ctx.preBlocks ++ [⟨ctx.blockId, ctx.blockArgs, ctx.preNodes ++ lhsNodes ++ ctx.postNodes⟩] ++ ctx.postBlocks := rfl
  have hblksR_eq : rR.blocks =
      ctx.preBlocks ++ [⟨ctx.blockId, ctx.blockArgs, ctx.preNodes ++ rhsNodes ++ ctx.postNodes⟩] ++ ctx.postBlocks := rfl
  have hstep : ∀ entryId doms, domStep rL entryId doms = domStep rR entryId doms := by
    intro entryId doms
    unfold domStep
    rw [hblksL_eq, hblksR_eq]
    simp only [hpred, List.map_append, List.map_cons, List.map_nil]
  have hiter : ∀ entryId k d, domIter rL entryId k d = domIter rR entryId k d := by
    intro entryId k
    induction k with
    | zero => intro d; rfl
    | succ k ih =>
        intro d
        simp only [domIter, hstep, ih]
  have hlen : rL.blocks.length = rR.blocks.length := by
    simp [rL, rR, BlockContext.plug]
  have hids : rL.blocks.map (·.id) = rR.blocks.map (·.id) := by
    simp [rL, rR, BlockContext.plug]
  have hinit : ∀ entryId,
      rL.blocks.map (fun b => (b.id, if b.id == entryId then [entryId] else rL.blocks.map (·.id))) =
      rR.blocks.map (fun b => (b.id, if b.id == entryId then [entryId] else rR.blocks.map (·.id))) := by
    intro entryId
    rw [hids, hblksL_eq, hblksR_eq]
    simp only [List.map_append, List.map_cons, List.map_nil]
  change computeDominators rL = computeDominators rR
  unfold computeDominators
  cases hpre : ctx.preBlocks with
  | nil =>
      have hblksL : rL.blocks = ⟨ctx.blockId, ctx.blockArgs, ctx.preNodes ++ lhsNodes ++ ctx.postNodes⟩ :: ctx.postBlocks := by
        simp [rL, BlockContext.plug, hpre]
      have hblksR : rR.blocks = ⟨ctx.blockId, ctx.blockArgs, ctx.preNodes ++ rhsNodes ++ ctx.postNodes⟩ :: ctx.postBlocks := by
        simp [rR, BlockContext.plug, hpre]
      rw [hblksL, hblksR]
      simp only []
      rw [← hblksL, ← hblksR, hlen, hinit ctx.blockId]
      exact hiter ctx.blockId _ _
  | cons b0 rest =>
      have hblksL : rL.blocks = b0 :: (rest ++ [⟨ctx.blockId, ctx.blockArgs, ctx.preNodes ++ lhsNodes ++ ctx.postNodes⟩] ++ ctx.postBlocks) := by
        simp [rL, BlockContext.plug, hpre]
      have hblksR : rR.blocks = b0 :: (rest ++ [⟨ctx.blockId, ctx.blockArgs, ctx.preNodes ++ rhsNodes ++ ctx.postNodes⟩] ++ ctx.postBlocks) := by
        simp [rR, BlockContext.plug, hpre]
      rw [hblksL, hblksR]
      simp only []
      rw [← hblksL, ← hblksR, hlen, hinit b0.id]
      exact hiter b0.id _ _

theorem checkBlocksDominanceL1_append
    (outerInScope : List ValueId) (r : IRRegion) (doms : List (BlockId × List BlockId))
    (bs₁ bs₂ : List IRBlock) :
    checkBlocksDominanceL1 outerInScope r doms (bs₁ ++ bs₂) =
      (checkBlocksDominanceL1 outerInScope r doms bs₁ &&
       checkBlocksDominanceL1 outerInScope r doms bs₂) := by
  induction bs₁ with
  | nil => simp [checkBlocksDominanceL1]
  | cons b rest ih =>
      cases b
      simp only [List.cons_append, checkBlocksDominanceL1, ih, Bool.and_assoc]

theorem checkNodesDominanceL1_append
    (outerInScope : List ValueId) (r : IRRegion) (doms : List (BlockId × List BlockId))
    (bid : BlockId) :
    ∀ (xs ys : List IRNode) (idx : Nat) (s : List ValueId),
      checkNodesDominanceL1 outerInScope r doms bid idx s (xs ++ ys) =
        (checkNodesDominanceL1 outerInScope r doms bid idx s xs &&
         checkNodesDominanceL1 outerInScope r doms bid (idx + xs.length) (s ++ nodesDirectResults xs) ys)
  | [], ys, idx, s => by simp [checkNodesDominanceL1, nodesDirectResults]
  | x :: rest, ys, idx, s => by
      simp only [List.cons_append, checkNodesDominanceL1, nodesDirectResults, List.length_cons]
      have ih := checkNodesDominanceL1_append outerInScope r doms bid rest ys (idx + 1) (s ++ nodeAllResults x)
      have hidx : idx + 1 + rest.length = idx + (rest.length + 1) := by omega
      rw [ih, hidx, List.append_assoc]
      simp only [Bool.and_assoc]

theorem checkBlocksChildrenL1_append (inScope : List ValueId) (bs₁ bs₂ : List IRBlock) :
    checkBlocksChildrenL1 inScope (bs₁ ++ bs₂) =
      (checkBlocksChildrenL1 inScope bs₁ && checkBlocksChildrenL1 inScope bs₂) := by
  induction bs₁ with
  | nil => simp [checkBlocksChildrenL1]
  | cons b rest ih =>
      cases b
      simp only [List.cons_append, checkBlocksChildrenL1, ih, Bool.and_assoc]

theorem checkNodesChildrenL1_append (inScope : List ValueId) (xs ys : List IRNode) :
    checkNodesChildrenL1 inScope (xs ++ ys) =
      (checkNodesChildrenL1 inScope xs && checkNodesChildrenL1 inScope ys) := by
  induction xs with
  | nil => simp [checkNodesChildrenL1]
  | cons x rest ih =>
      simp only [List.cons_append, checkNodesChildrenL1, ih, Bool.and_assoc]

namespace BlockContext

/-- Providers for the frame. Check the replacement itself locally. -/
structure Wiring (ctx : BlockContext) (xs ys : List IRNode) (σ : SSAMap) (inputs : List ValueId) : Prop where
  fixed : SSA.Fixed σ (inputs ++ ctx.blockArgs ++ blocksAllDefined ctx.preBlocks ++
    nodesAllDefined ctx.preNodes ++ nodesAllDefined ctx.postNodes ++ blocksAllDefined ctx.postBlocks)
  routes : SSA.Routes σ ctx.frameReads (ctx.plug xs).body (ctx.plug ys).body inputs
  suffix : ctx.host.body.kind = .ssaCFG →
    SSA.Supplies σ (collectUsedValsNodes ctx.postNodes)
      (inputs ++ ctx.blockArgs ++ nodesDirectResults (ctx.preNodes ++ xs))
      (inputs ++ ctx.blockArgs ++ nodesDirectResults (ctx.preNodes ++ ys))

variable {ctx : BlockContext} {xs ys : List IRNode} {inputs : List ValueId} {σ : SSAMap}

instance : Decidable (ctx.Wiring xs ys σ inputs) :=
  decidable_of_iff (_ ∧ _ ∧ _) ⟨fun h => ⟨h.1, h.2.1, h.2.2⟩, fun h => ⟨h.fixed, h.routes, h.suffix⟩⟩

theorem origins_eq {v : ValueId}
    (same : (nodesDirectResults xs).contains v = (nodesDirectResults ys).contains v) :
    SSA.origins (ctx.plug xs).body.blocks v = SSA.origins (ctx.plug ys).body.blocks v := by
  simp only [SSA.origins, plug, List.filter_append, List.filter_cons, nodesDirectResults_append,
    List.contains_append, same, List.map_append]
  split <;> rfl

/-- Unread private results can disappear or be introduced without a redirect. -/
theorem Wiring.of_reads (same : ∀ v ∈ ctx.frameReads,
    (nodesDirectResults xs).contains v = (nodesDirectResults ys).contains v) : ctx.Wiring xs ys [] inputs := by
  refine ⟨SSA.fixedNil _, fun v hv _ => .inr (origins_eq (same v hv)), ?_⟩
  intro _ v hv hm
  change v ∈ _
  have he := same v (by simp [frameReads, siblingReads, hv])
  rw [← List.contains_iff_mem] at hm ⊢
  simpa only [nodesDirectResults_append, List.contains_append, he] using hm

theorem Wiring.dominance (wire : ctx.Wiring xs ys σ inputs)
    (last : ctx.host.body.kind = .ssaCFG → blockTerminator? (ctx.focus xs) = blockTerminator? (ctx.focus ys))
    (source : checkRegionWF_L1 inputs (ctx.plug xs).body = true)
    (site : let r := substValsRegion σ (ctx.plug ys).body
            let ns := substValsNodes σ ys
            match ctx.host.body.kind with
            | .ssaCFG => checkNodesDominanceL1 inputs r (computeDominators r) ctx.blockId ctx.preNodes.length
                (inputs ++ ctx.blockArgs ++ nodesDirectResults ctx.preNodes) ns = true
            | .graphRegion => checkNodesChildrenL1 (inputs ++ regionTopLevelDefined r) ns = true) :
    checkRegionWF_L1 inputs (substValsRegion σ (ctx.plug ys).body) = true := by
  let a := (ctx.plug xs).body
  let b := (ctx.plug ys).body
  let c := substValsRegion σ b
  obtain ⟨f, after⟩ := wire.fixed.split
  obtain ⟨f, tail⟩ := f.split
  obtain ⟨f, head⟩ := f.split
  obtain ⟨f, before⟩ := f.split
  have supply (u) : SSA.Supplies σ u inputs inputs := fun v _ h => by rw [f.split.1 v h]; exact h
  have routes : SSA.Routes σ (collectUsedValsBlocks ctx.preBlocks ++ collectUsedValsNodes ctx.preNodes ++
      collectUsedValsNodes ctx.postNodes ++ collectUsedValsBlocks ctx.postBlocks ++
      ctx.host.boundary.results.flatMap Prod.snd) a c inputs := by
    intro v hv hm
    have live : v ∈ ctx.frameReads := by
      simp only [frameReads, siblingReads, otherBlockReads, List.mem_append] at hv ⊢
      grind
    simpa only [c, b, substValsRegion, SSA.origins_subst] using wire.routes v live hm
  have ea : a.blocks = ctx.preBlocks ++ [ctx.focus xs] ++ ctx.postBlocks := rfl
  have ec : c.blocks = substValsBlocks σ ctx.preBlocks ++
      [⟨ctx.blockId, ctx.blockArgs, substValsNodes σ ctx.preNodes ++ substValsNodes σ ys ++
        substValsNodes σ ctx.postNodes⟩] ++ substValsBlocks σ ctx.postBlocks := by
    simp [c, b, substValsRegion, SSA.blocks, SSA.block, SSA.nodes, plug]
  have ek : c.kind = ctx.host.body.kind := by simp [c, b, substValsRegion, plug]
  have ak : a.kind = ctx.host.body.kind := rfl
  change checkRegionWF_L1 inputs a = true at source
  change checkRegionWF_L1 inputs c = true
  rw [checkRegionWF_L1, ak] at source
  rw [checkRegionWF_L1, ek]
  cases hk : ctx.host.body.kind <;> simp only [hk] at site source
  case graphRegion =>
    have all := (routes.top (supply _)).split.1
    rw [ea] at source
    rw [ec]
    simp only [focus, checkBlocksChildrenL1_append, checkBlocksChildrenL1, checkNodesChildrenL1_append,
      Bool.and_true, Bool.and_eq_true] at source ⊢
    rcases source with ⟨⟨pre, ⟨start, _⟩, finish⟩, post⟩
    exact ⟨⟨SSA.graphBlocks _ before all.split.1.split.1.split.1 pre,
      ⟨SSA.graphNodes _ head all.split.1.split.1.split.2 start, site⟩,
      SSA.graphNodes _ tail all.split.1.split.2 finish⟩, SSA.graphBlocks _ after all.split.2 post⟩
  case ssaCFG =>
    have he : entryBlockHasNoPreds a = entryBlockHasNoPreds c := by
      rw [SSA.entry]; exact plug_entryBlockHasNoPreds_eq ctx xs ys (last hk)
    have hd : computeDominators a = computeDominators c := by
      rw [SSA.doms]; exact plug_computeDominators_eq ctx xs ys (last hk)
    rw [he, hd, ea] at source
    rw [ec]
    simp only [focus, checkBlocksDominanceL1_append, checkBlocksDominanceL1, checkNodesDominanceL1_append,
      Bool.and_true, Bool.and_eq_true, Nat.zero_add, SSA.direct] at source ⊢
    rcases source with ⟨entry, ⟨pre, ⟨start, _⟩, finish⟩, post⟩
    have all := routes.split.1
    have len : (substValsNodes σ ctx.preNodes).length = ctx.preNodes.length := by simp [SSA.nodes]
    rw [len, nodesDirectResults_append, SSA.direct, SSA.direct, ← nodesDirectResults_append]
    exact ⟨entry, ⟨SSA.cfgBlocks _ before (supply _) all.split.1.split.1.split.1 _ pre,
      ⟨SSA.cfgNodes _ head ((supply _).extend f.split.2) (all.split.1.split.1.split.2.weaken _) _ _ _ _ _ _ start, site⟩,
      SSA.cfgNodes _ tail (wire.suffix hk) ((all.split.1.split.2.weaken _).weaken _) _ _ _ _ _ _ finish⟩,
      SSA.cfgBlocks _ after (supply _) all.split.2 _ post⟩

end BlockContext

theorem plug_regionTopLevelDefined_contains_eq (ctx : BlockContext) (lhsNodes rhsNodes : List IRNode)
    (hdefs : ∀ v, (nodesDirectResults lhsNodes).contains v = (nodesDirectResults rhsNodes).contains v) :
    ∀ v, (regionTopLevelDefined (ctx.plug lhsNodes).body).contains v =
         (regionTopLevelDefined (ctx.plug rhsNodes).body).contains v := by
  intro v
  rw [Bool.eq_iff_iff]
  simp only [List.contains_iff_mem, SSA.mem_top, BlockContext.origins_eq (ctx := ctx) (hdefs v)]

/-- **Constructive Multi-Block `ssaCFG` L1 Dominance Preservation (`context_plug_preserves_L1_ssaCFG`)**:
    In ANY arbitrary multi-block `ssaCFG` `BlockContext` `C[·]` (including cyclic CFGs with
    arbitrary `preBlocks`/`postBlocks`), substituting locally L1-valid `rhsNodes` that preserve
    the block terminator and direct SSA results constructively preserves `checkRegionWF_L1`
    on `C[rhsNodes]` — with ZERO reliance on a runtime WF guard or congruence hypothesis. -/
theorem context_plug_preserves_L1_ssaCFG (ctx : BlockContext)
    (outerInScope : List ValueId) (lhsNodes rhsNodes : List IRNode)
    (hkind : ctx.host.body.kind = .ssaCFG)
    (hlhs : checkRegionWF_L1 outerInScope (ctx.plug lhsNodes).body = true)
    (hrhs : checkNodesDominanceL1 outerInScope (ctx.plug rhsNodes).body
              (computeDominators (ctx.plug rhsNodes).body) ctx.blockId ctx.preNodes.length
              (outerInScope ++ ctx.blockArgs ++ nodesDirectResults ctx.preNodes) rhsNodes = true)
    (hdefs : ∀ v, (nodesDirectResults lhsNodes).contains v = (nodesDirectResults rhsNodes).contains v)
    (hterm :
      blockTerminator? ⟨ctx.blockId, ctx.blockArgs, ctx.preNodes ++ lhsNodes ++ ctx.postNodes⟩ =
      blockTerminator? ⟨ctx.blockId, ctx.blockArgs, ctx.preNodes ++ rhsNodes ++ ctx.postNodes⟩) :
    checkRegionWF_L1 outerInScope (ctx.plug rhsNodes).body = true := by
  have wiring : ctx.Wiring lhsNodes rhsNodes [] outerInScope := .of_reads (fun v _ => hdefs v)
  simpa only [SSA.nilRegion] using wiring.dominance (fun _ => hterm) hlhs
    (by simpa only [SSA.nilRegion, SSA.nilNodes, hkind] using hrhs)

/-- **Constructive Multi-Block `graphRegion` L1 Preservation (`context_plug_preserves_L1_graphRegion`)**:
    In ANY multi-block `graphRegion` `BlockContext` `C[·]`, substituting locally L1-valid
    `rhsNodes` preserving direct SSA results constructively preserves `checkRegionWF_L1`. -/
theorem context_plug_preserves_L1_graphRegion (ctx : BlockContext)
    (outerInScope : List ValueId) (lhsNodes rhsNodes : List IRNode)
    (hkind : ctx.host.body.kind = .graphRegion)
    (hlhs : checkRegionWF_L1 outerInScope (ctx.plug lhsNodes).body = true)
    (hrhs : checkNodesChildrenL1
              (outerInScope ++ regionTopLevelDefined (ctx.plug rhsNodes).body) rhsNodes = true)
    (hdefs : ∀ v, (nodesDirectResults lhsNodes).contains v = (nodesDirectResults rhsNodes).contains v) :
    checkRegionWF_L1 outerInScope (ctx.plug rhsNodes).body = true := by
  have wiring : ctx.Wiring lhsNodes rhsNodes [] outerInScope := .of_reads (fun v _ => hdefs v)
  simpa only [SSA.nilRegion] using wiring.dominance (fun h => by simp [hkind] at h) hlhs
    (by simpa only [SSA.nilRegion, SSA.nilNodes, hkind] using hrhs)

/-- **Unified Constructive Multi-Block L1 Preservation (`context_plug_preserves_L1`)**:
    Works uniformly for BOTH `ssaCFG` and `graphRegion` regions of arbitrary block count. -/
theorem context_plug_preserves_L1 (ctx : BlockContext)
    (outerInScope : List ValueId) (lhsNodes rhsNodes : List IRNode)
    (hlhs : checkRegionWF_L1 outerInScope (ctx.plug lhsNodes).body = true)
    (hrhs_local :
      match ctx.host.body.kind with
      | .ssaCFG =>
          checkNodesDominanceL1 outerInScope (ctx.plug rhsNodes).body
            (computeDominators (ctx.plug rhsNodes).body) ctx.blockId ctx.preNodes.length
            (outerInScope ++ ctx.blockArgs ++ nodesDirectResults ctx.preNodes) rhsNodes = true
      | .graphRegion =>
          checkNodesChildrenL1
            (outerInScope ++ regionTopLevelDefined (ctx.plug rhsNodes).body) rhsNodes = true)
    (hdefs : ∀ v, (nodesDirectResults lhsNodes).contains v = (nodesDirectResults rhsNodes).contains v)
    (hterm :
      blockTerminator? ⟨ctx.blockId, ctx.blockArgs, ctx.preNodes ++ lhsNodes ++ ctx.postNodes⟩ =
      blockTerminator? ⟨ctx.blockId, ctx.blockArgs, ctx.preNodes ++ rhsNodes ++ ctx.postNodes⟩) :
    checkRegionWF_L1 outerInScope (ctx.plug rhsNodes).body = true := by
  cases hk : ctx.host.body.kind with
  | ssaCFG =>
      rw [hk] at hrhs_local
      exact context_plug_preserves_L1_ssaCFG ctx outerInScope lhsNodes rhsNodes hk hlhs hrhs_local hdefs hterm
  | graphRegion =>
      rw [hk] at hrhs_local
      exact context_plug_preserves_L1_graphRegion ctx outerInScope lhsNodes rhsNodes hk hlhs hrhs_local hdefs

/-- **Constructive Single-Block L1 Dominance Preservation (`context_plug_preserves_L1_singleBlock`)**:
    Direct specialization of `context_plug_preserves_L1_ssaCFG` retained for API compatibility. -/
theorem context_plug_preserves_L1_singleBlock (ctx : BlockContext)
    (outerInScope : List ValueId) (lhsNodes rhsNodes : List IRNode)
    (_hpre_empty : ctx.preBlocks = []) (_hpost_empty : ctx.postBlocks = [])
    (hkind : ctx.host.body.kind = .ssaCFG)
    (_hreg_congr : ∀ inS₁ inS₂, (∀ v, inS₁.contains v = inS₂.contains v) →
      ∀ reg, checkRegionWF_L1 inS₁ reg = checkRegionWF_L1 inS₂ reg)
    (hlhs : checkRegionWF_L1 outerInScope (ctx.plug lhsNodes).body = true)
    (hrhs : checkNodesDominanceL1 outerInScope (ctx.plug rhsNodes).body
              (computeDominators (ctx.plug rhsNodes).body) ctx.blockId ctx.preNodes.length
              (outerInScope ++ ctx.blockArgs ++ nodesDirectResults ctx.preNodes) rhsNodes = true)
    (hdefs : ∀ v, (nodesDirectResults lhsNodes).contains v = (nodesDirectResults rhsNodes).contains v)
    (hterm :
      blockTerminator? ⟨ctx.blockId, ctx.blockArgs, ctx.preNodes ++ lhsNodes ++ ctx.postNodes⟩ =
      blockTerminator? ⟨ctx.blockId, ctx.blockArgs, ctx.preNodes ++ rhsNodes ++ ctx.postNodes⟩) :
    checkRegionWF_L1 outerInScope (ctx.plug rhsNodes).body = true :=
  context_plug_preserves_L1_ssaCFG ctx outerInScope lhsNodes rhsNodes hkind hlhs hrhs hdefs hterm

end Essence
