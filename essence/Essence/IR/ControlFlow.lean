module

public import Essence.IR.Dominance
public import Essence.IR.Rows

/-! A common account of successor arguments, return rows and region transfers. -/

@[expose] public section

namespace Essence

def IRBlock.transfers (b : IRBlock) :=
  ((blockTerminator? b).map (·.successors)).getD []

/-- Internally produced values have no explicit provider. Absent a stronger
    alias contract, conservatively retain all inputs for those positions. -/
structure SuccessorFlow extends SuccessorArgs where
  inputs : List ValueId := []
  hook : String := ""

def SuccessorFlow.map (s : SuccessorFlow) (f : ValueId → ValueId) : SuccessorFlow :=
  ⟨s.toSuccessorArgs.map f, s.inputs.map f, s.hook⟩

def IRBlock.forwarded (b : IRBlock) : List (BlockId × SuccessorFlow) :=
  match blockTerminator? b with
  | none => []
  | some t => t.successors.zipIdx.map fun ((bid, s), i) =>
    let hook := match s.mode with
      | .exact => ""
      | .compatible => s!"ir.BranchOpInterface.areTypesCompatible:{t.schema.fullName}"
      | .unresolved => s!"ir.BranchOpInterface.getSuccessorOperands:{t.schema.fullName}#{i}"
    (bid, ⟨s, if s.mode == .unresolved || s.produced != 0 then t.operandVals.flatten else [], hook⟩)

theorem IRBlock.transfers_forwarded (b : IRBlock) :
    b.transfers = b.forwarded.map (fun (target, flow) => (target, flow.toSuccessorArgs)) := by
  unfold transfers forwarded
  cases blockTerminator? b with
  | none => rfl
  | some n =>
    have idx (xs : List (BlockId × SuccessorArgs)) (i : Nat) :
        (xs.zipIdx i).map Prod.fst = xs := by induction xs generalizing i <;> simp [*]
    simp [Function.comp_def, idx]

#print axioms IRBlock.transfers_forwarded

theorem blockSuccIds_forwarded (b : IRBlock) : blockSuccIds b = b.forwarded.map Prod.fst := by
  unfold blockSuccIds IRBlock.forwarded
  cases blockTerminator? b with
  | none => rfl
  | some t =>
    have eq (xs : List (BlockId × SuccessorArgs)) (i : Nat) :
        (xs.zipIdx i).map (·.1.1) = xs.map Prod.fst := by induction xs generalizing i <;> simp [*]
    simp [Function.comp_def, eq]

inductive EdgeUse where
  | escape | equality
  deriving DecidableEq

def SuccessorFlow.pairs (s : SuccessorFlow) (use : EdgeUse) (args : List ValueId) :
    List (ValueId × ValueId) :=
  let explicit := (args.drop s.produced).zip s.values
  match use with
  | .equality => if s.mode == .exact then explicit else []
  | .escape => if s.mode == .unresolved then args.product s.inputs else
      (args.take s.produced).product s.inputs ++ explicit

theorem SuccessorFlow.pairs_map (s : SuccessorFlow) (use : EdgeUse) (args : List ValueId)
    (f g : ValueId → ValueId) :
    (s.map g).pairs use (args.map f) = (s.pairs use args).map (Prod.map f g) := by
  cases h : s.mode <;> cases use <;>
    simp [pairs, map, SuccessorArgs.map, h, ← List.map_drop, ← List.map_take, List.zip_map,
      List.product, List.map_flatMap, List.flatMap_map, Function.comp_def]

theorem SuccessorFlow.destination {s : SuccessorFlow} {use : EdgeUse} {args : List ValueId}
    {x y : ValueId} (h : (x, y) ∈ s.pairs use args) : x ∈ args := by
  have left {as bs : List ValueId} (mem : (x, y) ∈ as.product bs) : x ∈ as := by
    simp only [List.product, List.mem_flatMap, List.mem_map, Prod.mk.injEq] at mem
    grind
  cases use <;> simp only [pairs] at h <;> split at h
  · exact left h
  · rcases List.mem_append.mp h with a | b
    · exact List.mem_of_mem_take (left a)
    · exact List.mem_of_mem_drop (List.of_mem_zip b).1
  · exact List.mem_of_mem_drop (List.of_mem_zip h).1
  · contradiction

/-- Resolve every branch against the current destination, including after a splice. -/
def successorFacts (r : IRRegion) (project : SuccessorFlow → List ValueId → List α) : List α :=
  r.blocks.flatMap fun b => b.forwarded.flatMap fun (bid, s) =>
    project s (((r.blocks.find? (·.id == bid)).map (·.args)).getD [])

def successorEdges (r : IRRegion) (use : EdgeUse) := successorFacts r (·.pairs use)

abbrev successorEscapeEdges (r : IRRegion) := successorEdges r .escape

def IRBlock.returned? (b : IRBlock) : Option (List ValueId) := do
  let t ← blockTerminator? b
  guard (t.schema.mechanisms.placement.returnLike && t.successors.isEmpty)
  return t.operandVals.flatten

/-- Each top-level ReturnLike contributes a tuple, including empty returns.
    Ordinary graph outputs and nested region interfaces have their own bindings. -/
def IRRegion.returnRows (r : IRRegion) : List (List ValueId) :=
  if r.kind == .ssaCFG then r.blocks.filterMap IRBlock.returned? else []

/-- Each region exit contributes one group, including a zero-operand yield. -/
def IRRegion.yields (r : IRRegion) : List (List ValueId) :=
  r.blocks.filterMap fun b => do
    let t ← blockTerminator? b
    guard t.schema.mechanisms.flow.isRegionBranchTerminator
    return t.operandVals.flatten

def IRRegion.flowBindings (r : IRRegion) := (r.blocks.head?.map (·.args), r.yields)

def IRRegion.bodyRows (r : IRRegion) : BodyRows := (r.blocks.head?.map (·.args), r.returnRows)

def IRNode.transferTable (n : IRNode) : TransferTable ValueId ValueId :=
  .ofBindings n.operandVals.flatten n.resultVals.flatten (n.regions.map IRRegion.flowBindings)

def IRNode.regionOrigins (n : IRNode) :=
  n.schema.mechanisms.flow.routing.origins n.transferTable

def fixedSuccessors (n : IRNode) : Bool :=
  n.schema.successors.length == n.successors.length &&
    n.schema.successors.all (·.variadicity == .single)

end Essence
