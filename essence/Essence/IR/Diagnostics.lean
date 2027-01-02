module

public import Essence.IR.Structure
public import Essence.IR.Outputs
public import Essence.IR.Positions
public import Essence.IR.Indexed
public import Essence.IR.Subdivision

/-! Detailed structural failures and their relationship to the intrinsic checks. -/

public section

namespace Essence

structure WFReport where
  wellFormed  : Bool
  verdict     : Verdict
  diagnostics : List WFDiagnostic
  environmentChecks : List (EnvironmentUse × Verdict) := []
  deriving DecidableEq, Repr

@[expose] def wfGuard (cond : Bool) (law : String) (nid : Option NodeId) (bid : Option BlockId)
    (msg : String) : List WFDiagnostic :=
  if cond then [] else [{ law := law, nodeId := nid, blockId := bid, message := msg }]

mutual
def diagRegionL1 (outerInScope : List ValueId) (r : IRRegion) : List WFDiagnostic :=
  match r.kind with
  | .graphRegion =>
      let localScope := outerInScope ++ regionTopLevelDefined r
      diagBlocksChildrenL1 localScope r.blocks
  | .ssaCFG =>
      let entryDiag := wfGuard (entryBlockHasNoPreds r) "L1" none (r.blocks.head?.map (·.id))
        s!"entry block of region '{r.id}' has incoming CFG predecessor(s)"
      let doms := computeDominators r
      entryDiag ++ diagBlocksDominanceL1 outerInScope r doms r.blocks
termination_by sizeOf r

private def diagBlocksChildrenL1 (inScope : List ValueId) : List IRBlock → List WFDiagnostic
  | [] => []
  | ⟨bid, _, nodes⟩ :: bs =>
      diagNodesChildrenL1 inScope bid nodes ++ diagBlocksChildrenL1 inScope bs
termination_by bs => sizeOf bs

private def diagNodesChildrenL1 (inScope : List ValueId) (bid : BlockId) :
    List IRNode → List WFDiagnostic
  | [] => []
  | n :: ns =>
      have := n.sizeOf_regions_lt
      let childScope := if n.schema.mechanisms.placement.isolatedFromAbove then [] else inScope
      let badOps := (nodeAllOperands n).filter (fun v => !inScope.contains v)
      let opDiags := badOps.map fun v =>
        { law := "L1", nodeId := some n.id, blockId := some bid,
          message := s!"operand '{v}' of '{n.schema.fullName}' is not in scope (GraphRegion / IsolatedFromAbove)" }
      opDiags ++ diagRegionsL1 childScope n.regions ++ diagNodesChildrenL1 inScope bid ns
termination_by ns => sizeOf ns

private def diagBlocksDominanceL1 (outerInScope : List ValueId) (r : IRRegion)
    (doms : List (BlockId × List BlockId)) : List IRBlock → List WFDiagnostic
  | [] => []
  | ⟨bid, args, nodes⟩ :: bs =>
      diagNodesDominanceL1 outerInScope r doms bid (outerInScope ++ args) nodes ++
      diagBlocksDominanceL1 outerInScope r doms bs
termination_by bs => sizeOf bs

private def diagNodesDominanceL1 (outerInScope : List ValueId) (r : IRRegion)
    (doms : List (BlockId × List BlockId)) (bid : BlockId)
    (blockSoFar : List ValueId) : List IRNode → List WFDiagnostic
  | [] => []
  | n :: ns =>
      have := n.sizeOf_regions_lt
      let domOk := operandDominates r doms bid blockSoFar
      let badOps := (nodeAllOperands n).filter (fun v => !domOk v)
      let opDiags := badOps.map fun v =>
        { law := "L1", nodeId := some n.id, blockId := some bid,
          message := s!"operand '{v}' of '{n.schema.fullName}' does not dominate this use" }
      let childScope := nestedScope r doms bid blockSoFar n
      opDiags ++ diagRegionsL1 childScope n.regions ++
      diagNodesDominanceL1 outerInScope r doms bid (blockSoFar ++ nodeAllResults n) ns
termination_by ns => sizeOf ns

private def diagRegionsL1 (inScope : List ValueId) : List IRRegion → List WFDiagnostic
  | [] => []
  | r :: rs => diagRegionL1 inScope r ++ diagRegionsL1 inScope rs
termination_by rs => sizeOf rs
end

private theorem operands_ok {α β : Type} (xs : List α) (p : α → Bool) (msg : α → β)
    (h : xs.all p = true) : ((xs.filter (fun x => !p x)).map msg) = [] := by
  simpa [List.filter_eq_nil_iff, List.all_eq_true] using h

mutual
private theorem diagRegionL1_empty_aux (s : List ValueId) (r : IRRegion) (h : checkRegionWF_L1 s r = true) :
    diagRegionL1 s r = [] := by
  rw [diagRegionL1]
  rw [checkRegionWF_L1] at h
  cases hk : r.kind <;> simp only [hk, Bool.and_eq_true] at h
  · simpa only [wfGuard, h.1, ↓reduceIte, List.nil_append] using
      diagDominance_empty s r (computeDominators r) r.blocks h.2
  · exact diagChildren_empty _ r.blocks h
termination_by sizeOf r

private theorem diagChildren_empty (s : List ValueId) (bs : List IRBlock)
    (h : checkBlocksChildrenL1 s bs = true) : diagBlocksChildrenL1 s bs = [] := by
  cases bs with
  | nil => rw [diagBlocksChildrenL1]
  | cons b bs =>
    cases b with | mk bid args ns =>
      rw [checkBlocksChildrenL1, Bool.and_eq_true] at h
      rw [diagBlocksChildrenL1, diagChildNodes_empty s bid ns h.1, diagChildren_empty s bs h.2]; rfl
termination_by sizeOf bs

private theorem diagChildNodes_empty (s : List ValueId) (bid : BlockId) (ns : List IRNode)
    (h : checkNodesChildrenL1 s ns = true) : diagNodesChildrenL1 s bid ns = [] := by
  cases ns with
  | nil => rw [diagNodesChildrenL1]
  | cons n ns =>
    have := n.sizeOf_regions_lt
    rw [checkNodesChildrenL1, Bool.and_eq_true, Bool.and_eq_true] at h
    rw [diagNodesChildrenL1]
    simp only [operands_ok _ _ _ h.1.1, diagRegionsL1_empty _ n.regions h.1.2,
      diagChildNodes_empty s bid ns h.2, List.append_nil]
termination_by sizeOf ns
decreasing_by all_goals subst_vars <;> simp_wf <;> omega

private theorem diagDominance_empty (s : List ValueId) (r : IRRegion) (d : List (BlockId × List BlockId))
    (bs : List IRBlock) (h : checkBlocksDominanceL1 s r d bs = true) : diagBlocksDominanceL1 s r d bs = [] := by
  cases bs with
  | nil => rw [diagBlocksDominanceL1]
  | cons b bs =>
    cases b with | mk bid args ns =>
      rw [checkBlocksDominanceL1, Bool.and_eq_true] at h
      rw [diagBlocksDominanceL1, diagNodesDominance_empty s r d bid 0 _ ns h.1,
        diagDominance_empty s r d bs h.2]; rfl
termination_by sizeOf bs

private theorem diagNodesDominance_empty (s : List ValueId) (r : IRRegion) (d : List (BlockId × List BlockId))
    (bid : BlockId) (i : Nat) (scope : List ValueId) (ns : List IRNode)
    (h : checkNodesDominanceL1 s r d bid i scope ns = true) : diagNodesDominanceL1 s r d bid scope ns = [] := by
  cases ns with
  | nil => rw [diagNodesDominanceL1]
  | cons n ns =>
    have := n.sizeOf_regions_lt
    rw [checkNodesDominanceL1, Bool.and_eq_true, Bool.and_eq_true] at h
    rw [diagNodesDominanceL1]
    simp only [operands_ok _ _ _ h.1.1, diagRegionsL1_empty _ n.regions h.1.2,
      diagNodesDominance_empty s r d bid (i+1) _ ns h.2, List.append_nil]
termination_by sizeOf ns
decreasing_by all_goals subst_vars <;> simp_wf <;> omega

private theorem diagRegionsL1_empty (s : List ValueId) (rs : List IRRegion) (h : checkRegionsWF_L1 s rs = true) :
    diagRegionsL1 s rs = [] := by
  cases rs with
  | nil => rw [diagRegionsL1]
  | cons r rs =>
    rw [checkRegionsWF_L1, Bool.and_eq_true] at h
    rw [diagRegionsL1, diagRegionL1_empty_aux s r h.1, diagRegionsL1_empty s rs h.2]; rfl
termination_by sizeOf rs
end

/-- The diagnostic path uses the same hierarchical dominance test as structural WF. -/
theorem diagRegionL1_empty (s : List ValueId) (r : IRRegion) (h : checkRegionWF_L1 s r = true) :
    diagRegionL1 s r = [] :=
  diagRegionL1_empty_aux s r h

def checkIndexingMapsDimConsistent (n : IRNode) : Bool :=
  match n.propTerms.find? (fun kv => kv.1 == "indexing_maps") with
  | some (_, some (.list ms)) =>
      let affineMaps := ms.filterMap fun t => match t with | .affine m => some m | _ => none
      match affineMaps with
      | [] => true
      | m0 :: rest => rest.all (fun m => m.numDims == m0.numDims)
  | _ => true

/-- A positional claim is specific to the grouping in which it was read. -/
def checkNodeInterfacesWF (bid : BlockId) (n : IRNode) : List WFDiagnostic :=
  let ifaces := n.schema.mechanisms.interfaces
  let fn := n.schema.fullName
  let totalOps := n.operandVals.foldl (fun a g => a + g.length) 0
  let partition := (n.operandVals.map List.length, n.resultVals.map List.length)
  let shape := n.schema.mechanisms.segment
  let valid := shape.observed?.all (· == partition) && shape.alignments.all fun columns =>
    (Rows.make columns ((partition.1 ++ partition.2).map List.range)).isSome
  let positions := wfGuard (valid && n.schema.mechanisms.flow.routing.valid n.transferTable)
    "Interface" (some n.id) (some bid) s!"Position evidence for '{fn}' uses a different grouping"
  let loopDiags :=
    if !ifaces.isLoopLike then []
    else
      let ok := !n.regions.isEmpty && n.regions.any (fun r => !r.blocks.isEmpty)
      wfGuard ok "Interface" (some n.id) (some bid)
        s!"LoopLikeOp '{fn}' must have a non-empty body region with at least one block"
  let branchDiags :=
    if !ifaces.isBranchOp then []
    else
      let ok := n.schema.mechanisms.placement.isTerminator && !n.successors.isEmpty
      wfGuard ok "Interface" (some n.id) (some bid)
        s!"BranchOp '{fn}' must be a terminator with at least one successor block"
  let ossDiags :=
    if !ifaces.isOffsetSizeStride then []
    else
      let getListLen (k : String) : Option Nat :=
        match n.propTerms.find? (fun kv => kv.1 == k) with
        | some (_, some (.list xs)) => some xs.length
        | _ => none
      let listsOk :=
        match getListLen "static_offsets", getListLen "static_sizes", getListLen "static_strides" with
        | some a, some b, some c => a == b && b == c
        | _, _, _ => true
      let ok := totalOps >= 1 && listsOk
      wfGuard ok "Interface" (some n.id) (some bid)
        s!"OffsetSizeAndStrideOp '{fn}' has mismatched static_offsets/sizes/strides or missing source operand"
  positions ++ loopDiags ++ branchDiags ++ ossDiags

mutual
def diagRegionStruct (parent? : Option OpName) (ancestors : List OpName)
    (noTermAllowed : Bool) (isSymTab : Bool) (symTab? : Option IRRegion) (r : IRRegion) :
    List WFDiagnostic :=
  let activeSymTab := if isSymTab then some r else symTab?
  let l5 :=
    if isSymTab then
      wfGuard (checkSymbolTableUnique_L5 r) "L5" none none
        s!"duplicate symbol definition in SymbolTable region '{r.id}'"
    else []
  let l4 := r.blocks.foldl (fun acc b =>
    let middle := wfGuard (checkNoMidBlockTerminators_L4 b.nodes) "L4" none (some b.id)
      s!"terminator or operation with successors appears before the end of block '{b.id}'"
    let ending := match r.kind, blockTerminator? b with
      | .graphRegion, _ => []
      | .ssaCFG, none => wfGuard noTermAllowed "L4" none (some b.id)
          s!"empty block '{b.id}' missing required terminator"
      | .ssaCFG, some last =>
          wfGuard (noTermAllowed || last.schema.mechanisms.placement.isTerminator)
            "L4" (some last.id) (some b.id)
            s!"last op '{last.schema.fullName}' in block '{b.id}' is not a terminator" ++
          wfGuard (checkRegionBranchTerminator_L4 last)
            "L4" (some last.id) (some b.id)
            s!"RegionBranchTerminator '{last.schema.fullName}' must terminate with no results or successors"
    let edges := wfGuard (checkSuccessors r b.transfers) "L4" ((blockTerminator? b).map (·.id)) (some b.id)
      s!"invalid successor target or mismatched block-arg count in block '{b.id}'"
    acc ++ middle ++ (ending ++ edges)) []
  l5 ++ l4 ++ diagBlocksStruct parent? ancestors activeSymTab r.blocks
termination_by sizeOf r

def diagBlocksStruct (parent? : Option OpName) (ancestors : List OpName)
    (symTab? : Option IRRegion) : List IRBlock → List WFDiagnostic
  | [] => []
  | ⟨bid, _, nodes⟩ :: bs =>
      diagNodesStruct parent? ancestors symTab? bid nodes ++
      diagBlocksStruct parent? ancestors symTab? bs
termination_by bs => sizeOf bs

def diagNodesStruct (parent? : Option OpName) (ancestors : List OpName)
    (symTab? : Option IRRegion) (bid : BlockId) : List IRNode → List WFDiagnostic
  | [] => []
  | n :: ns =>
      have := n.sizeOf_regions_lt
      let fn := n.schema.fullName
      let pDiags :=
        wfGuard (checkNodePlacement parent? ancestors n) "Placement" (some n.id) (some bid)
          s!"op '{fn}' violates HasParent/HasAncestor placement constraint (parent={repr parent?})"
      let segDiags :=
        wfGuard (n.schema.mechanisms.segment.subdivisions.all (·.valid n)) "L3" (some n.id) (some bid)
          s!"op '{fn}' has invalid subdivisions of an operand group" ++
        wfGuard n.indexedOK "L3" (some n.id) (some bid)
          s!"op '{fn}' has an invalid indexed field or annotation count" ++
        wfGuard (checkNodeSegments_L3 n) "L3" (some n.id) (some bid)
          s!"op '{fn}' violates operand/result slot arity or SameVariadicSize" ++
        wfGuard (checkNodeRegionSlots_L3 n) "L3" (some n.id) (some bid)
          s!"op '{fn}' violates region count or SingleBlock constraint"
      let flowOk :=
        n.schema.mechanisms.flow.regionBranches.all (fun e =>
          (match e.src with | .parent => true | .regionTerm idx _ => idx < n.regions.length) &&
          (match e.dst with | .parentExit => true | .regionEntry idx => idx < n.regions.length)) &&
        n.schema.mechanisms.flow.invocationBounds.all InvocationBounds.isValid
      let flowDiags :=
        wfGuard flowOk "L4" (some n.id) (some bid)
          s!"op '{fn}' has out-of-bounds RegionBranch edge or invalid InvocationBounds"
      let callDiags :=
        wfGuard (checkCallSiteInSymTable symTab? n) "L5" (some n.id) (some bid)
          (if n.schema.mechanisms.symbol.layoutOK n.operandVals.flatten.length n.resultVals.flatten.length then
            s!"symbol use in '{fn}' has an unexpected target or mismatched callee arity"
           else s!"invalid callee or forwarded positions in '{fn}'")
      let successorDiags :=
        wfGuard (n.schema.successors.isEmpty || !n.schema.successors.all (·.variadicity == .single) ||
          fixedSuccessors n) "L4" (some n.id) (some bid)
          s!"op '{fn}' has a different number of successors than declared"
      let aliasDiags :=
        wfGuard (aliasSlotsValid n) "L6" (some n.id) (some bid)
          s!"op '{fn}' has invalid alias or forwarding slots"
      let affineDiags :=
        wfGuard (checkIndexingMapsDimConsistent n) "L7" (some n.id) (some bid)
          s!"op '{fn}' has indexing_maps with inconsistent iteration-space numDims"
      let ifaceDiags := checkNodeInterfacesWF bid n
      let childNoTerm := n.schema.mechanisms.placement.noTerminator
      let childSymTab := n.schema.mechanisms.symbol.isSymbolTable
      pDiags ++ segDiags ++ flowDiags ++ callDiags ++ successorDiags ++ aliasDiags ++ affineDiags ++ ifaceDiags ++
      diagRegionsStruct (some fn) (fn :: ancestors) childNoTerm childSymTab symTab? n.regions ++
      diagNodesStruct parent? ancestors symTab? bid ns
termination_by ns => sizeOf ns

def diagRegionsStruct (parent? : Option OpName) (ancestors : List OpName)
    (noTerm : Bool) (isSymTab : Bool) (symTab? : Option IRRegion) : List IRRegion → List WFDiagnostic
  | [] => []
  | r :: rs =>
      diagRegionStruct parent? ancestors (noTerm || r.kind == .graphRegion) isSymTab symTab? r ++
      diagRegionsStruct parent? ancestors noTerm isSymTab symTab? rs
termination_by rs => sizeOf rs
end

private theorem foldDiagnostics {α : Type} (xs : List α) (f g : α → List WFDiagnostic)
    (acc : List WFDiagnostic) :
    xs.foldl (fun ds x => ds ++ f x ++ g x) acc = [] ↔
    acc = [] ∧ ∀ x ∈ xs, f x = [] ∧ g x = [] := by
  induction xs generalizing acc <;> simp [*, and_assoc]

theorem wfGuard_empty (c law nid bid msg) : wfGuard c law nid bid msg = [] ↔ c = true := by
  cases c <;> simp [wfGuard]

/-- Separate region invariants from node diagnostics in the active symbol scope. -/
theorem diagRegionStruct_iff (p anc nt sym tab r) :
    diagRegionStruct p anc nt sym tab r = [] ↔
    (if sym then checkSymbolTableUnique_L5 r else true) = true ∧ checkRegionTerminators_L4 nt r = true ∧
      diagBlocksStruct p anc (if sym then some r else tab) r.blocks = [] := by
  rw [diagRegionStruct]
  simp only [List.append_eq_nil_iff, and_assoc]
  apply and_congr
  · cases sym <;> simp [wfGuard_empty]
  apply and_congr_left'
  rw [checkRegionTerminators_L4, foldDiagnostics, and_iff_right rfl, List.all_eq_true]
  apply forall_congr'; intro b; apply forall_congr'; intro _
  cases r.kind <;> cases h : blockTerminator? b <;>
    simp [wfGuard_empty, IRBlock.endValid, h, and_assoc]

end Essence
