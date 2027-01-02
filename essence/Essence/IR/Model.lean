module

public import Essence.IR.Schema

/-! Occurrences, nested regions and definitions with an explicit graph boundary. -/

@[expose] public section

namespace Essence

mutual
structure IRNode where
  id               : NodeId
  schema           : OpSchema
  operandVals      : List (List ValueId)               := []
  resultVals       : List (List ValueId)               := []
  propTerms        : List (String × Option Term)       := []
  /-- Storage types for properties whose term carries just the payload. -/
  propTypes        : List (String × Term)              := []
  /-- Converted callable slots awaiting concrete type evidence. -/
  signatureDomains? : Option SignatureDomains := none
  regions          : List IRRegion                     := []
  successors       : List (BlockId × SuccessorArgs)     := []
  discardableAttrs : List (String × Term)              := []
  /-- Stable layout binding supplied by the host, independent of hygienic SSA names. -/
  layoutScope?     : Option String := none
  deriving Repr

structure IRBlock where
  id    : BlockId
  args  : List ValueId := []
  nodes : List IRNode  := []
  deriving Repr

structure IRRegion where
  id     : RegionId
  kind   : RegionKind := .ssaCFG
  blocks : List IRBlock := []
  deriving Repr
end

@[simp] theorem IRRegion.sizeOf_blocks_lt (r : IRRegion) : sizeOf r.blocks < sizeOf r := by
  cases r; simp; omega

@[simp] theorem IRBlock.sizeOf_nodes_lt (b : IRBlock) : sizeOf b.nodes < sizeOf b := by
  cases b; simp; omega

@[simp] theorem IRNode.sizeOf_regions_lt (n : IRNode) : sizeOf n.regions < sizeOf n := by
  cases n; simp; omega

/-- Explicit boundary interface of a composite Op. -/
structure CompositeBoundary where
  environment   : UseEnvironment := {}
  /-- Optional type evidence for concrete invocations. Generic signatures leave it empty. -/
  typePins      : List TypePin := []
  operands      : List (PortSlot × List ValueId)   := []
  results       : List (PortSlot × List ValueId)   := []
  properties    : List (PropertySlot × Option (NodeId × String)) := []
  regions       : List (RegionSlot × Option RegionId) := []
  successors    : List SuccessorSlot               := []
  /-- Exported index ↦ (owner node, declared successor slot name). -/
  successorBindings : List (Nat × NodeId × String) := []
  isSymbolTable : Bool                             := false
  symbolDef?    : Option (Visibility × String)     := none
  regionKind    : RegionKind                       := .ssaCFG
  enclosingOp?  : Option OpName                    := none
  /-- A retained owner binds the body. A placement supplied by a client stays free. -/
  bindsOwner    : Bool                             := false
  /-- The operation with its body removed. Its fields survive reattachment. -/
  owner?        : Option IRNode                    := none
  deriving Repr

structure CompositeDef where
  dialect  : DialectName
  name     : OpName
  boundary : CompositeBoundary
  body     : IRRegion
  deriving Repr

/-- Exact isomorphism: native Ops (`impl? = none`) and composite Ops (`impl? = some c`)
    share the exact same `OpSchema`. -/
structure OpDef where
  schema : OpSchema
  impl?  : Option CompositeDef := none
  deriving Repr

end Essence
