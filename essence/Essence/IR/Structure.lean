module

public import Essence.IR.ControlFlow
public import Essence.IR.BodySignature
public import Essence.IR.Layout

/-! Nesting, placement, terminators, unique definitions and intrinsic graph checks. -/

@[expose] public section

namespace Essence

def checkNodeRegionSlots_L3 (n : IRNode) : Bool :=
  let hasVariadicReg := n.schema.regions.any fun rs => rs.variadicity == .variadic
  let fixedCount := (n.schema.regions.filter fun rs => rs.variadicity == .single).length
  let regCountOk :=
    if n.schema.regions.isEmpty then n.regions.isEmpty
    else if hasVariadicReg then n.regions.length ≥ fixedCount
    else n.regions.length == n.schema.regions.length
  let singleBlkOk :=
    (n.schema.regions.zip n.regions).all fun (rslot, reg) =>
      !rslot.singleBlock || reg.blocks.length ≤ 1
  regCountOk && singleBlkOk && n.validBodyBinding

def checkNodeSegments_L3 (n : IRNode) : Bool :=
  n.schema.inputLayout.accepts (n.operandVals.map List.length) &&
    n.schema.outputLayout.accepts (n.resultVals.map List.length)

theorem checkNodeSegments_L3_groups (n : IRNode) :
    checkNodeSegments_L3 n ↔
      (n.operandVals.length = n.schema.operands.length ∧
        (n.schema.operands.zip n.operandVals).all fun (s, vs) => s.variadicity.validCount vs.length) ∧
      (n.resultVals.length = n.schema.results.length ∧
        (n.schema.results.zip n.resultVals).all fun (s, vs) => s.variadicity.validCount vs.length) ∧
      (n.schema.mechanisms.segment.sameVariadicOperandSize →
        PortLayout.uniform (PortLayout.variableSizes n.schema.inputLayout.kinds (n.operandVals.map List.length))) ∧
      (n.schema.mechanisms.segment.sameVariadicResultSize →
        PortLayout.uniform (PortLayout.variableSizes n.schema.outputLayout.kinds (n.resultVals.map List.length))) := by
  simp only [checkNodeSegments_L3, PortLayout.accepts, OpSchema.inputLayout, OpSchema.outputLayout,
    PortLayout.fits_groups, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
  grind

#print axioms checkNodeSegments_L3_groups

mutual
/-- Deep recursive L3 check across a region and all nested child regions. -/
def checkRegionSegments_L3_deep (r : IRRegion) : Bool :=
  checkBlocksSegments_L3_deep r.blocks
termination_by sizeOf r

def checkBlocksSegments_L3_deep : List IRBlock → Bool
  | [] => true
  | ⟨_, _, nodes⟩ :: bs => checkNodesSegments_L3_deep nodes && checkBlocksSegments_L3_deep bs
termination_by bs => sizeOf bs

def checkNodesSegments_L3_deep : List IRNode → Bool
  | [] => true
  | n :: ns =>
      have := n.sizeOf_regions_lt
      checkNodeSegments_L3 n && checkNodeRegionSlots_L3 n &&
      checkRegionsSegments_L3_deep n.regions && checkNodesSegments_L3_deep ns
termination_by ns => sizeOf ns

def checkRegionsSegments_L3_deep : List IRRegion → Bool
  | [] => true
  | r :: rs => checkRegionSegments_L3_deep r && checkRegionsSegments_L3_deep rs
termination_by rs => sizeOf rs
end

-- ---- Placement: Recursive `hasParent` & `hasAncestor` Structural Nesting ----

/-- The structural pass knows a prefix. Only a complete use site can refute
    a missing outer match. The full judgment is in the context requirements. -/
def checkNodePlacement (parent? : Option OpName) (ancestors : List OpName) (n : IRNode) : Bool :=
  n.schema.mechanisms.placement.tests.all fun q =>
    q.check (if q.first then parent?.toList else ancestors) false != .reject

mutual
/-- Deep recursive Placement (`HasParent` / `HasAncestor`) check across all nested regions. -/
def checkRegionPlacement_deep (parent? : Option OpName) (ancestors : List OpName) (r : IRRegion) : Bool :=
  checkBlocksPlacement_deep parent? ancestors r.blocks
termination_by sizeOf r

def checkBlocksPlacement_deep (parent? : Option OpName) (ancestors : List OpName) : List IRBlock → Bool
  | [] => true
  | ⟨_, _, nodes⟩ :: bs =>
      checkNodesPlacement_deep parent? ancestors nodes &&
      checkBlocksPlacement_deep parent? ancestors bs
termination_by bs => sizeOf bs

def checkNodesPlacement_deep (parent? : Option OpName) (ancestors : List OpName) : List IRNode → Bool
  | [] => true
  | n :: ns =>
      have := n.sizeOf_regions_lt
      let fn := n.schema.fullName
      checkNodePlacement parent? ancestors n &&
      checkRegionsPlacement_deep (some fn) (fn :: ancestors) n.regions &&
      checkNodesPlacement_deep parent? ancestors ns
termination_by ns => sizeOf ns

def checkRegionsPlacement_deep (parent? : Option OpName) (ancestors : List OpName) : List IRRegion → Bool
  | [] => true
  | r :: rs =>
      checkRegionPlacement_deep parent? ancestors r &&
      checkRegionsPlacement_deep parent? ancestors rs
termination_by rs => sizeOf rs
end

def checkRegionBranchTerminator_L4 (n : IRNode) : Bool :=
  if n.schema.mechanisms.flow.isRegionBranchTerminator then
    n.schema.mechanisms.placement.isTerminator &&
    n.resultVals.flatten.isEmpty &&
    n.successors.isEmpty
  else true

def checkSuccessors (r : IRRegion) (edges : List (BlockId × SuccessorArgs)) : Bool :=
  edges.all fun (targetBid, passArgs) =>
    match r.blocks.find? (fun b => b.id == targetBid) with
    | none => false
    | some targetBlk => passArgs.fits targetBlk.args.length

def checkBlockSuccessors_L4 (r : IRRegion) (last : IRNode) := checkSuccessors r last.successors

def checkNoMidBlockTerminators_L4 : List IRNode → Bool
  | [] => true
  | [_] => true
  | n :: ns => (!n.schema.mechanisms.placement.isTerminator && n.successors.isEmpty) &&
      checkNoMidBlockTerminators_L4 ns

/-- Every edge must belong to the block's last operation, regardless of
    registration. Only an SSA CFG needs the additional terminator checks. -/
def IRBlock.endValid (b : IRBlock) (k : RegionKind) (optional : Bool) :=
  k == .graphRegion || match blockTerminator? b with
  | none => optional
  | some n => (optional || n.schema.mechanisms.placement.isTerminator) &&
      checkRegionBranchTerminator_L4 n

def checkRegionTerminators_L4 (noTermAllowed : Bool) (r : IRRegion) : Bool :=
  r.blocks.all fun b =>
    checkNoMidBlockTerminators_L4 b.nodes &&
    (b.endValid r.kind noTermAllowed && checkSuccessors r b.transfers)

mutual
/-- Deep recursive L4 check across a region and all nested child regions. -/
def checkRegionTerminators_L4_deep (noTermAllowed : Bool) (r : IRRegion) : Bool :=
  checkRegionTerminators_L4 noTermAllowed r && checkBlocksTermChildren_L4 r.blocks
termination_by sizeOf r

def checkBlocksTermChildren_L4 : List IRBlock → Bool
  | [] => true
  | ⟨_, _, nodes⟩ :: bs => checkNodesTermChildren_L4 nodes && checkBlocksTermChildren_L4 bs
termination_by bs => sizeOf bs

def checkNodesTermChildren_L4 : List IRNode → Bool
  | [] => true
  | n :: ns =>
      have := n.sizeOf_regions_lt
      let childNoTerm := n.schema.mechanisms.placement.noTerminator
      checkRegionsTermChildren_L4 childNoTerm n.regions && checkNodesTermChildren_L4 ns
termination_by ns => sizeOf ns

def checkRegionsTermChildren_L4 (noTerm : Bool) : List IRRegion → Bool
  | [] => true
  | r :: rs =>
      checkRegionTerminators_L4_deep (noTerm || r.kind == .graphRegion) r &&
      checkRegionsTermChildren_L4 noTerm rs
termination_by rs => sizeOf rs
end

/-- Entry arguments may bind external inputs. Other definitions with the
    same spelling prevent using a name as evidence of direct forwarding. -/
def CompositeDef.unambiguousInputs (c : CompositeDef) : Bool :=
  match c.body.blocks with
  | [] => true
  | b :: bs =>
    let defs := nodesAllDefined b.nodes ++ blocksAllDefined bs
    (c.boundary.operands.flatMap Prod.snd).all fun v => b.args.count v ≤ 1 && !defs.contains v

/-- Value IDs denote IR identities throughout a graph, including nested
    regions. Boundary uses do not introduce new definitions. -/
def CompositeDef.uniqueSSA (c : CompositeDef) : Bool :=
  c.unambiguousInputs && decide (regionAllDefined c.body).Nodup

/-- SSA values and operation occurrences occupy independent namespaces. -/
def CompositeDef.uniqueBinders (c : CompositeDef) :=
  c.uniqueSSA && decide (regionAllDefined c.body .owners).Nodup

/-- Full deep recursive intrinsic structural well-formedness check across
    L1 (unique definitions, dominance and isolation), Placement (`HasParent`/`HasAncestor`),
    L3 (segments/`SingleBlock`), L4 (terminators/successors/`RegionBranchTerminator`),
    and L5 (recursive `SymbolTable` uniqueness). -/
def checkCompositeWF (c : CompositeDef) : Bool :=
  let boundInputs := c.boundary.operands.foldl (fun acc (_, vs) => acc ++ vs) []
  let initAnc := match c.boundary.enclosingOp? with | some p => [p] | none => []
  let l1 := checkRegionWF_L1 boundInputs c.body
  let l3 := checkRegionSegments_L3_deep c.body
  let pl := checkRegionPlacement_deep c.boundary.enclosingOp? initAnc c.body
  let l4 := checkRegionTerminators_L4_deep (c.boundary.regionKind == .graphRegion) c.body
  let l5 := checkRegionSymbols_L5_deep c.boundary.isSymbolTable c.body
  c.uniqueBinders && l1 && l3 && pl && l4 && l5

end Essence
