module

public import Essence.IR.Definitions

/-! CFG predecessors, free captures, dominance and visibility at all exits. -/

@[expose] public section

namespace Essence

def blockTerminator? (b : IRBlock) : Option IRNode := b.nodes.getLast?

def blockSuccIds (b : IRBlock) : List BlockId :=
  match blockTerminator? b with
  | none   => []
  | some t => t.successors.map Prod.fst

def blockPreds (r : IRRegion) (bid : BlockId) : List BlockId :=
  (r.blocks.filter fun b => (blockSuccIds b).contains bid).map (·.id)

/-- L1(a): Entry block of an `ssaCFG` region must have 0 CFG predecessors. -/
def entryBlockHasNoPreds (r : IRRegion) : Bool :=
  match r.blocks with
  | []       => true
  | entry :: _ => (blockPreds r entry.id).isEmpty

def lookupDom (doms : List (BlockId × List BlockId)) (b : BlockId) : List BlockId :=
  match doms.find? (fun p => p.1 == b) with
  | some (_, ds) => ds
  | none => []

def domStep (r : IRRegion) (entryId : BlockId)
    (doms : List (BlockId × List BlockId)) : List (BlockId × List BlockId) :=
  r.blocks.map fun b =>
    if b.id == entryId then
      (b.id, [entryId])
    else
      let ps := blockPreds r b.id
      match ps with
      -- The empty predecessor intersection is top. A dead predecessor must
      -- not remove dominators from a reachable join.
      | [] => (b.id, r.blocks.map (·.id))
      | p0 :: prest =>
          let common := prest.foldl (fun acc p => acc ∩ lookupDom doms p) (lookupDom doms p0)
          (b.id, [b.id] ∪ common)

/-- Iterative dataflow dominator fixed-point loop (`k` steps of `domStep`). -/
def domIter (r : IRRegion) (entryId : BlockId) :
    Nat → List (BlockId × List BlockId) → List (BlockId × List BlockId)
  | 0, d     => d
  | n + 1, d => domIter r entryId n (domStep r entryId d)

/-- Iterative dataflow dominator map (bounded by `|blocks| + 1` iterations). -/
def computeDominators (r : IRRegion) : List (BlockId × List BlockId) :=
  match r.blocks with
  | [] => []
  | entry :: _ =>
      let allIds := r.blocks.map (·.id)
      let init := r.blocks.map fun b =>
        (b.id, if b.id == entry.id then [entry.id] else allIds)
      domIter r entry.id (r.blocks.length + 1) init

def blockDominates (doms : List (BlockId × List BlockId)) (a b : BlockId) : Bool :=
  (lookupDom doms b).contains a

def nodeAllOperands (n : IRNode) : List ValueId :=
  n.operandVals.flatten ++ (n.successors.map (·.2.values)).flatten

def regionTopLevelDefined (r : IRRegion) : List ValueId :=
  r.blocks.foldl (fun acc b =>
    acc ++ b.args ++ b.nodes.foldl (fun a2 n => a2 ++ nodeAllResults n) []) []

mutual
/-- Collect all SSA values referenced inside `r` that are NOT defined in `r` or in `inScope`. -/
def collectFreeCapturesRegion (inScope : List ValueId) (r : IRRegion) : List ValueId :=
  let locallyDef := inScope ++ regionTopLevelDefined r
  collectFreeCapturesBlocks locallyDef r.blocks
termination_by sizeOf r

def collectFreeCapturesBlocks (inScope : List ValueId) : List IRBlock → List ValueId
  | [] => []
  | ⟨_, _, nodes⟩ :: bs =>
      collectFreeCapturesNodes inScope nodes ++ collectFreeCapturesBlocks inScope bs
termination_by bs => sizeOf bs

def collectFreeCapturesNodes (inScope : List ValueId) : List IRNode → List ValueId
  | [] => []
  | n :: ns =>
      have := n.sizeOf_regions_lt
      let directFree := (nodeAllOperands n).filter (fun v => !inScope.contains v)
      let childScope := if n.schema.mechanisms.placement.isolatedFromAbove then [] else inScope
      let childFree := collectFreeCapturesRegions childScope n.regions
      (directFree ∪ childFree) ∪ collectFreeCapturesNodes inScope ns
termination_by ns => sizeOf ns

def collectFreeCapturesRegions (inScope : List ValueId) : List IRRegion → List ValueId
  | [] => []
  | r :: rs =>
      collectFreeCapturesRegion inScope r ∪ collectFreeCapturesRegions inScope rs
termination_by rs => sizeOf rs
end

/-- Helper for `findDefInRegion`: locate value `v` among block `bid`'s nodes starting at `idx`. -/
def findDefInBlockNodes (bid : BlockId) (v : ValueId) : Nat → List IRNode → Option (BlockId × Option Nat)
  | _, [] => none
  | idx, n :: ns =>
      if (nodeAllResults n).contains v then some (bid, some idx)
      else findDefInBlockNodes bid v (idx + 1) ns

/-- Value-definition position inside a single region: `(blockId, opIndex?)` where `none` = block arg. -/
def findDefInRegion (r : IRRegion) (v : ValueId) : Option (BlockId × Option Nat) :=
  r.blocks.findSome? fun b =>
    if b.args.contains v then some (b.id, none)
    else findDefInBlockNodes b.id v 0 b.nodes

/-- Shared by the Boolean check and the diagnostic traversal. -/
def operandDominates (r : IRRegion) (doms : List (BlockId × List BlockId))
    (bid : BlockId) (blockSoFar : List ValueId) (v : ValueId) : Bool :=
  if blockSoFar.contains v then true
  else
    match findDefInRegion r v with
    | none => false
    | some (defBid, _) => defBid != bid && blockDominates doms defBid bid

def nestedScope (r : IRRegion) (doms : List (BlockId × List BlockId))
    (bid : BlockId) (blockSoFar : List ValueId) (n : IRNode) : List ValueId :=
  if n.schema.mechanisms.placement.isolatedFromAbove then []
  else
    let domBlockDefs :=
      r.blocks.foldl (fun acc b2 =>
        if b2.id != bid && blockDominates doms b2.id bid then
          acc ++ b2.args ++ b2.nodes.foldl (fun a2 m => a2 ++ nodeAllResults m) []
        else acc) []
    blockSoFar ++ domBlockDefs

-- L1(b)-(c): Check intra-region dominance & `IsolatedFromAbove` capture legality.
mutual
def checkRegionWF_L1 (outerInScope : List ValueId) (r : IRRegion) : Bool :=
  match r.kind with
  | .graphRegion =>
      let localScope := outerInScope ++ regionTopLevelDefined r
      checkBlocksChildrenL1 localScope r.blocks
  | .ssaCFG =>
      entryBlockHasNoPreds r &&
      let doms := computeDominators r
      checkBlocksDominanceL1 outerInScope r doms r.blocks
termination_by sizeOf r

def checkBlocksChildrenL1 (inScope : List ValueId) : List IRBlock → Bool
  | [] => true
  | ⟨_, _, nodes⟩ :: bs =>
      checkNodesChildrenL1 inScope nodes && checkBlocksChildrenL1 inScope bs
termination_by bs => sizeOf bs

def checkNodesChildrenL1 (inScope : List ValueId) : List IRNode → Bool
  | [] => true
  | n :: ns =>
      have := n.sizeOf_regions_lt
      let childScope := if n.schema.mechanisms.placement.isolatedFromAbove then [] else inScope
      let directOk := (nodeAllOperands n).all (fun v => inScope.contains v)
      directOk && checkRegionsWF_L1 childScope n.regions && checkNodesChildrenL1 inScope ns
termination_by ns => sizeOf ns

def checkBlocksDominanceL1 (outerInScope : List ValueId) (r : IRRegion)
    (doms : List (BlockId × List BlockId)) : List IRBlock → Bool
  | [] => true
  | ⟨bid, args, nodes⟩ :: bs =>
      checkNodesDominanceL1 outerInScope r doms bid 0 (outerInScope ++ args) nodes &&
      checkBlocksDominanceL1 outerInScope r doms bs
termination_by bs => sizeOf bs

def checkNodesDominanceL1 (outerInScope : List ValueId) (r : IRRegion)
    (doms : List (BlockId × List BlockId)) (bid : BlockId) (idx : Nat)
    (blockSoFar : List ValueId) : List IRNode → Bool
  | [] => true
  | n :: ns =>
      have := n.sizeOf_regions_lt
      let domOk := operandDominates r doms bid blockSoFar
      let opsOk := (nodeAllOperands n).all domOk
      let childScope := nestedScope r doms bid blockSoFar n
      opsOk &&
      checkRegionsWF_L1 childScope n.regions &&
      checkNodesDominanceL1 outerInScope r doms bid (idx + 1) (blockSoFar ++ nodeAllResults n) ns
termination_by ns => sizeOf ns

def checkRegionsWF_L1 (inScope : List ValueId) : List IRRegion → Bool
  | [] => true
  | r :: rs => checkRegionWF_L1 inScope r && checkRegionsWF_L1 inScope rs
termination_by rs => sizeOf rs
end

/-- A block in `r` is an exit block iff it has no outgoing CFG successor edges. -/
def isExitBlock (b : IRBlock) : Bool :=
  (blockSuccIds b).isEmpty

/-- All exit blocks of `r`. -/
def exitBlocks (r : IRRegion) : List IRBlock :=
  r.blocks.filter isExitBlock

/-- Executable three-valued check for boundary output visibility across all exits:
    - `.unknown` when `r` has NO exit block (nothing yields the boundary output);
    - `.accept` when `r` has at least one exit block, `defBlk` exists in `r`, and
      `defBlk` dominates every exit (trivially in `graphRegion`, via `computeDominators`
      in `ssaCFG`);
    - `.reject` otherwise. -/
def checkBoundaryOutputVisibility (r : IRRegion) (defBlk : BlockId) : Verdict :=
  let exits := exitBlocks r
  match exits with
  | [] => .unknown
  | _ :: _ =>
      let hasDef := r.blocks.any (fun b => b.id == defBlk)
      let doms := computeDominators r
      let domOk := match r.kind with
        | .ssaCFG      => exits.all (fun eb => blockDominates doms defBlk eb.id)
        | .graphRegion => true
      if hasDef && domOk then .accept else .reject

end Essence
