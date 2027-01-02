module

public import Essence.Morphism.SSA
public import Essence.IR.Formula

/-! A block with a hole, its untouched bindings, reads and free captures. -/

public section

namespace Essence

/-- An arbitrary outer MLIR `CompositeDef` with a single contiguous node-list hole `[·]`
    inside one block: `preBlocks ++ [⟨bid, bargs, preNodes ++ [·] ++ postNodes⟩] ++ postBlocks`. -/
structure BlockContext where
  host       : CompositeDef
  preBlocks  : List IRBlock
  blockId    : BlockId
  blockArgs  : List ValueId
  preNodes   : List IRNode
  postNodes  : List IRNode
  postBlocks : List IRBlock
  deriving Repr

/-- Plug a node sequence `hole` into `BlockContext` to obtain `C[hole]`. -/
@[expose] def BlockContext.plug (ctx : BlockContext) (hole : List IRNode) : CompositeDef :=
  let blk : IRBlock :=
    { id := ctx.blockId, args := ctx.blockArgs, nodes := ctx.preNodes ++ hole ++ ctx.postNodes }
  { ctx.host with
    body := { ctx.host.body with blocks := ctx.preBlocks ++ [blk] ++ ctx.postBlocks } }

/-- All SSA values defined at the top level of a node list. -/
@[expose] def nodesTopLevelDefined (ns : List IRNode) : List ValueId :=
  ns.foldl (fun acc n => acc ++ nodeAllResults n) []

-- Capture of a given SSA value depends only on that value's scope membership.
mutual
private theorem capture_region {s t : List ValueId} {v : ValueId} (h : v ∈ s → v ∈ t) (r : IRRegion) :
    v ∈ collectFreeCapturesRegion t r → v ∈ collectFreeCapturesRegion s r := by
  unfold collectFreeCapturesRegion
  apply capture_blocks
  simp only [List.mem_append]
  exact Or.imp h id
termination_by sizeOf r

private theorem capture_blocks {s t : List ValueId} {v : ValueId} (h : v ∈ s → v ∈ t) :
    ∀ bs, v ∈ collectFreeCapturesBlocks t bs → v ∈ collectFreeCapturesBlocks s bs
  | [], hv => by simp [collectFreeCapturesBlocks] at hv
  | ⟨_, _, ns⟩ :: bs, hv => by
    simp only [collectFreeCapturesBlocks, List.mem_append] at hv ⊢
    exact hv.imp (capture_nodes h ns) (capture_blocks h bs)
termination_by bs => sizeOf bs

private theorem capture_nodes {s t : List ValueId} {v : ValueId} (h : v ∈ s → v ∈ t) :
    ∀ ns, v ∈ collectFreeCapturesNodes t ns → v ∈ collectFreeCapturesNodes s ns
  | [], hv => by simp [collectFreeCapturesNodes] at hv
  | n :: ns, hv => by
    have := n.sizeOf_regions_lt
    simp only [collectFreeCapturesNodes, List.mem_union_iff, List.mem_filter, Bool.not_eq_true',
      ← Bool.not_eq_true, List.contains_iff_mem] at hv ⊢
    refine hv.imp (Or.imp (fun ⟨a, b⟩ => ⟨a, mt h b⟩) (capture_regions ?_ n.regions)) (capture_nodes h ns)
    split <;> first | exact id | exact h
termination_by ns => sizeOf ns

private theorem capture_regions {s t : List ValueId} {v : ValueId} (h : v ∈ s → v ∈ t) :
    ∀ rs, v ∈ collectFreeCapturesRegions t rs → v ∈ collectFreeCapturesRegions s rs
  | [], hv => by simp [collectFreeCapturesRegions] at hv
  | r :: rs, hv => by
    simp only [collectFreeCapturesRegions, List.mem_union_iff] at hv ⊢
    exact hv.imp (capture_region h r) (capture_regions h rs)
termination_by rs => sizeOf rs
end

namespace BlockContext

@[expose] def scope (ctx : BlockContext) (inputs : List ValueId) (ns : List IRNode) :=
  inputs ++ regionTopLevelDefined (ctx.plug ns).body

@[expose] def focus (ctx : BlockContext) (ns : List IRNode) : IRBlock :=
  ⟨ctx.blockId, ctx.blockArgs, ctx.preNodes ++ ns ++ ctx.postNodes⟩

/-- The untouched constraints include all siblings, CFG forwarding, symbol
    definitions and delegated links. -/
@[expose] def frame (ctx : BlockContext) (ns : List IRNode) : Formula :=
  let c := ctx.plug ns
  ((blocksFormula (ctx.plug []).body.blocks).append c.body.forwardingFormula).append c.bindingFormula

@[expose] def siblingReads (before after : List IRNode) (outer : List ValueId) : List ValueId :=
  collectUsedValsNodes before ++ collectUsedValsNodes after ++ outer

@[expose] def otherBlockReads (before after : List IRBlock) (outer : List ValueId) : List ValueId :=
  collectUsedValsBlocks before ++ collectUsedValsBlocks after ++ outer

/-- Use the greedy driver's read set, including nested uses, CFG edges and exports. -/
@[expose] def frameReads (ctx : BlockContext) : List ValueId :=
  siblingReads ctx.preNodes ctx.postNodes (otherBlockReads ctx.preBlocks ctx.postBlocks
    (ctx.host.boundary.results.flatMap Prod.snd))

private theorem split_captures (ctx : BlockContext) (s : List ValueId) (ns : List IRNode) (v : ValueId) :
    v ∈ collectFreeCapturesBlocks s (ctx.plug ns).body.blocks ↔
      v ∈ collectFreeCapturesNodes s ns ∨ v ∈ collectFreeCapturesBlocks s (ctx.plug []).body.blocks := by
  have nodes (a b : List IRNode) : v ∈ collectFreeCapturesNodes s (a ++ b) ↔
      v ∈ collectFreeCapturesNodes s a ∨ v ∈ collectFreeCapturesNodes s b := by
    induction a <;> simp [collectFreeCapturesNodes, List.mem_union_iff, *, or_assoc]
  have blocks (a b : List IRBlock) : v ∈ collectFreeCapturesBlocks s (a ++ b) ↔
      v ∈ collectFreeCapturesBlocks s a ∨ v ∈ collectFreeCapturesBlocks s b := by
    induction a with
    | nil => simp [collectFreeCapturesBlocks]
    | cons u _ ih => cases u; simp [collectFreeCapturesBlocks, ih, or_assoc]
  simp only [plug, List.append_nil, blocks, collectFreeCapturesBlocks, nodes]
  grind

/-- Private SSA definitions may disappear. Only names read by the untouched
    blocks and siblings have to remain bound. -/
theorem captures_mono (ctx : BlockContext) (inputs : List ValueId) (xs ys : List IRNode)
    (retain : ∀ v ∈ collectFreeCapturesBlocks [] (ctx.plug []).body.blocks,
      v ∈ ctx.scope inputs xs → v ∈ ctx.scope inputs ys)
    (uses : collectFreeCapturesNodes (ctx.scope inputs ys) ys ⊆
      collectFreeCapturesNodes (ctx.scope inputs xs) xs) :
    collectFreeCapturesRegion inputs (ctx.plug ys).body ⊆ collectFreeCapturesRegion inputs (ctx.plug xs).body := by
  intro v hv
  unfold collectFreeCapturesRegion at hv ⊢
  rw [ctx.split_captures] at hv ⊢
  exact hv.imp (fun h => uses h) fun h => capture_blocks
    (retain v (capture_blocks (fun hn => False.elim (List.not_mem_nil hn)) _ h)) _ h

end BlockContext

end Essence
