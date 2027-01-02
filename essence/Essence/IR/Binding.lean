module

public import Essence.IR.Ports
public import Essence.IR.ControlFlow
public import Essence.IR.BodySignature

/-! Bind schema occurrences and collect their constraints through nested regions. -/

@[expose] public section

namespace Essence

def bindNodeProps (n : IRNode) : List Constraint :=
  (n.propertyBindings.prefixVars n.id).core

def fixedRegions (n : IRNode) : Bool :=
  n.schema.regions.length == n.regions.length && n.schema.regions.all (·.variadicity == .single)

def bindNodeSuccessors (n : IRNode) : List Constraint :=
  if !fixedSuccessors n then [] else
  (n.schema.successors.zip n.successors).flatMap fun (s, _, vs) =>
    if vs.mode == .unresolved then [] else bindValues (nsVar n.id s.argRange) vs.values

/-- A transfer and a type compatibility policy are independent inputs. -/
def IRNode.regionEqualities (n : IRNode) : List Constraint :=
  if n.regions.isEmpty then [] else
    match n.schema.mechanisms.flow.routing with
    | .observed p | .declared p => if p.exact then
        n.regionOrigins.map (fun e => .termEq (valTVar e.1) (valTVar e.2)) else []
    | _ => []

/-- Exact branch links constrain the full range. A compatibility check
    needs its own evidence and cannot be strengthened to type equality. -/
def bindNodeRegionBranches (n : IRNode) : List Constraint :=
  let edges := n.schema.mechanisms.flow.regionBranches.filterMap fun e =>
    if e.compatMode == .exact then
      some (Constraint.rangeEq (nsVar n.id e.srcRangeVar) (nsVar n.id e.dstRangeVar))
    else none
  if !fixedRegions n then edges else
  let regions := (n.schema.regions.zip (n.regions.map IRRegion.flowBindings)).flatMap fun (slot, args, exits) =>
    let entry := args.toList.flatMap (bindValues (nsVar n.id slot.entryArgRange))
    let rows := if n.schema.mechanisms.flow.routing == .positional then exits else [exits.flatten]
    entry ++ rows.flatMap (bindValues (nsVar n.id slot.yieldedRange))
  regions ++ edges

def pendingBindings (n : IRNode) : List OpaquePred :=
  let compat := n.schema.mechanisms.flow.regionBranches.filterMap fun e =>
    if e.compatMode == .exact then none else
      some (OpaquePred.mk "flow.compatShape" [] [] [e.srcRangeVar, e.dstRangeVar])
  let regions := if fixedRegions n then [] else
    [OpaquePred.mk "flow.regionGroups" [] []
      (n.schema.regions.flatMap fun r => [r.entryArgRange, r.yieldedRange])]
  let successors := if fixedSuccessors n then [] else
    [OpaquePred.mk "flow.successorGroups" [] [] (n.schema.successors.map fun s => s.argRange)]
  let properties := n.propertyBindings.opaques
  let routing := n.schema.mechanisms.flow.routing
  let routes := if n.schema.regions.isEmpty || !routing.needsEvidence then [] else
    [OpaquePred.mk s!"flow.routes:{n.schema.fullName}"
      (n.schema.properties.flatMap PropertySlot.variables) (routing.indices.map fun i => .const (Int.ofNat i))
      ((n.schema.operands ++ n.schema.results).map PortSlot.rangeVar ++
        n.schema.regions.flatMap fun r => [r.entryArgRange, r.yieldedRange])]
  (compat ++ regions ++ successors ++ properties ++ routes ++ n.schema.callChecks).map (OpaquePred.mapVars (nsVar n.id))

/-- Constraints contributed by the actual bindings, separate from the reusable schema. -/
def IRNode.bindingFormula (n : IRNode) (scope : List String) : Formula :=
  let opCs := (n.schema.operands.zip n.operandVals).foldl
    (fun acc (s, vs) => acc ++ bindPortSlot n.id s vs) []
  let resCs := (n.schema.results.zip n.resultVals).foldl
    (fun acc (s, vs) => acc ++ bindPortSlot n.id s vs) []
  let propCs := bindNodeProps n
  let rbCs := bindNodeRegionBranches n ++ bindNodeSuccessors n ++ n.regionEqualities ++
    attachBody n.bodySignature? (n.regions.map IRRegion.bodyRows)
  let symUseCs := bindNodeSymUses n scope ++ n.callBindings
  ⟨opCs ++ resCs ++ propCs ++ rbCs ++ symUseCs, pendingBindings n⟩

/-- Outside the child formulas, region substitution can affect the parent's
    constraints only through grouping, entry arguments and exit values. -/
theorem IRNode.bindingFormula_regions (n : IRNode) (s : List String) {xs ys : List IRRegion}
    (h : xs.map IRRegion.flowBindings = ys.map IRRegion.flowBindings)
    (rows : xs.map IRRegion.bodyRows = ys.map IRRegion.bodyRows) :
    ({ n with regions := xs } : IRNode).bindingFormula s = ({ n with regions := ys } : IRNode).bindingFormula s := by
  have len : xs.length = ys.length := by simpa using congrArg List.length h
  simp only [bindingFormula, bindNodeRegionBranches, pendingBindings, fixedRegions, regionEqualities,
    regionOrigins, transferTable, List.isEmpty_iff_length_eq_zero, len, h, rows]
  rfl

/-- Keep the two sides separate until the actual SSA bindings are known. -/
structure SuccessorCheck where
  id : String
  sources : List ValueId
  targets : List ValueId

def SuccessorCheck.map (c : SuccessorCheck) (f g : ValueId → ValueId) : SuccessorCheck :=
  ⟨c.id, c.sources.map g, c.targets.map f⟩

def SuccessorCheck.pred (c : SuccessorCheck) : OpaquePred :=
  ⟨c.id, (c.sources ++ c.targets).map valTVar, [], []⟩

def SuccessorFlow.checks (s : SuccessorFlow) (args : List ValueId) : List SuccessorCheck :=
  match s.mode with
  | .exact => []
  | .unresolved => [⟨s!"{s.hook}/{s.inputs.length}", s.inputs, args⟩]
  | .compatible => (s.values.zip (args.drop s.produced)).map fun (v, a) => ⟨s.hook, [v], [a]⟩

theorem SuccessorFlow.checks_map (s : SuccessorFlow) (args : List ValueId) (f g : ValueId → ValueId) :
    (s.map g).checks (args.map f) = (s.checks args).map (·.map f g) := by
  cases h : s.mode <;> simp [checks, h, map, SuccessorArgs.map, SuccessorCheck.map,
    ← List.map_drop, List.zip_map, Function.comp_def]

/-- Only an entry argument can designate the enclosing operation as its
    producer. This constraint includes unreachable blocks and produced prefixes. -/
def IRRegion.continuationArgs (r : IRRegion) := r.blocks.tail.flatMap IRBlock.args

def forwardableType := ValueAccess.structural.excluded

theorem forwardable_iff (ρ : Env) (t : Term) :
    satTermC ρ t forwardableType ↔ t.outside [ValueAccess.structural.head] := by
  simp [forwardableType, ValueAccess.excluded, TermConstraint.outside, satTermC, TermTest.eval]

def permitsTransfer (v : ValueId) := Constraint.termSat (valTVar v) forwardableType

def Transferable (ts : List Term) := ∀ t ∈ ts, t.outside [ValueAccess.structural.head]

theorem permitsTransfer_iff (ρ : Env) (xs : List ValueId) :
    satCore ρ (xs.map permitsTransfer) ↔ Transferable (xs.map (ρ.tVal ∘ valTVar)) := by
  simp [satCore, permitsTransfer, satConstraint, forwardable_iff, Transferable]

def IRRegion.forwardingFormula (r : IRRegion) : Formula :=
  ⟨(successorEdges r .equality).map forwardingEq ++ r.continuationArgs.map permitsTransfer,
    (successorFacts r SuccessorFlow.checks).map SuccessorCheck.pred⟩

#print axioms permitsTransfer_iff

mutual
/-- Flatten an entire nested IRRegion into its exact inlined `Formula`. -/
def regionFormula (r : IRRegion) (scope : List String := []) : Formula :=
  (blocksFormula r.blocks scope).append r.forwardingFormula
termination_by sizeOf r

def blocksFormula (bs : List IRBlock) (scope : List String := []) : Formula :=
  match bs with
  | [] => Formula.empty
  | ⟨_, _, nodes⟩ :: bs => Formula.append (nodesFormula nodes scope) (blocksFormula bs scope)
termination_by sizeOf bs

def nodesFormula (ns : List IRNode) (scope : List String := []) : Formula :=
  match ns with
  | [] => Formula.empty
  | n :: ns =>
      have := n.sizeOf_regions_lt
      let nodeBase := n.schema.formula.prefixVars n.id
      let table := if n.schema.mechanisms.symbol.isSymbolTable then some n.id else none
      let childF := regionsFormula scope table n.regions
      let thisF := Formula.append (Formula.append nodeBase (n.bindingFormula scope)) childF
      Formula.append thisF (nodesFormula ns scope)
termination_by sizeOf ns

def regionsFormula (scope : List String) (table : Option NodeId) : List IRRegion → Formula
  | [] => Formula.empty
  | r :: rs =>
      let localScope := childScope scope table r
      let defs := bindSymbolTableDefs table.isSome r localScope
      (Formula.append ⟨defs, []⟩ (regionFormula r localScope)).append (regionsFormula scope table rs)
termination_by rs => sizeOf rs
end

def IRNode.hasPendingChecks (n : IRNode) : Bool :=
  !n.schema.formula.opaques.isEmpty || !(pendingBindings n).isEmpty

theorem IRNode.hasPendingChecks_congr {a b : IRNode} (id : a.id = b.id) (schema : a.schema = b.schema)
    (terms : a.propTerms = b.propTerms) (types : a.propTypes = b.propTypes)
    (sig : a.signatureDomains? = b.signatureDomains?) (regs : a.regions.length = b.regions.length)
    (succ : a.successors.length = b.successors.length) :
    a.hasPendingChecks = b.hasPendingChecks := by
  simp only [hasPendingChecks, pendingBindings, propertyBindings, fixedRegions, fixedSuccessors,
    id, schema, terms, types, sig, regs, succ]
  rfl

/-- A branch requires a compatibility check only on values actually forwarded.
    Use the same calls as the formula, including in nested regions. -/
def regionHasOpaques (r : IRRegion) : Bool :=
  !r.forwardingFormula.opaques.isEmpty || r.blocks.any fun b => b.nodes.any fun n =>
    n.hasPendingChecks ||
      n.regions.any fun child => regionHasOpaques child
termination_by sizeOf r
decreasing_by
  have := r.sizeOf_blocks_lt
  have := b.sizeOf_nodes_lt
  have := n.sizeOf_regions_lt
  grind [→ List.sizeOf_lt_of_mem]

end Essence
