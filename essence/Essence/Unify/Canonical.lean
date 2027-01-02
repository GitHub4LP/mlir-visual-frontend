module

public import Essence.Composition.Bindings
public import Essence.Effects.Summary
public import Essence.IR.Formula
public import Essence.IR.Verify
public import Essence.Unify.Normalize
public import Essence.Unify.Projection
public import Essence.Constraints.Derive

/-! Derive one reusable schema and the evidence behind its projections. -/

public section

namespace Essence

@[expose] def detectInferableResults (b : CompositeBoundary) (cs : List Constraint) : List Nat :=
  let tab := TypeSource.derive cs (b.operands.filterMap fun p => p.1.elemVar?)
  b.results.zipIdx.filterMap fun ((slot, _), idx) => slot.elemVar?.bind fun rv =>
    if (tab.lookup rv).isSome then some idx else none

structure DerivedComposite where
  schema        : OpSchema
  unsat         : Bool
  wellFormed    : Bool
  wfVerdict     : Verdict
  wfDiagnostics : List WFDiagnostic := []
  environmentChecks : List (EnvironmentUse × Verdict) := []
  portDomains   : List PortProjection
  interPortEqs  : List InterPortEq
  intBounds     : List IntBoundProjection
  intOrders     : List IntOrderProjection
  localAllocs   : List ValueId
  escapingVals  : List ValueId
  deriving Repr

@[expose] def CompositeDef.symbolRequirements (c : CompositeDef) :=
  collectUnresolvedSymUsesRegion c.boundary.isSymbolTable c.body

/-- Clients of the formula include delayed signature checks. Their local
    parameters are live during elimination, but are not public ports. -/
@[expose] def CompositeDef.retainedVars (c : CompositeDef) :=
  c.extVars.append (SymbolUseSpec.support c.symbolRequirements)

/-- Master Composite Derivation (`deriveComposite`):
    1. Builds exact inlined formula (`compositeInlinedFormula c`);
    2. Canonicalizes with exact residual retention (`canonicalize`);
    3. Projects port domains, inter-port equalities, `IntVar` bounds & transitive orders;
    4. Synthesizes all orthogonal MLIR Mechanism families (Placement, Flow, Symbol,
       Effect+Escape+Speculatability+Pure, Segment, Algebraic, Interfaces). -/
@[expose] def deriveComposite (c : CompositeDef) (rounds : Nat := 8) : DerivedComposite :=
  let ext := c.extVars
  let inlined := compositeInlinedFormula c
  let canon := canonicalize c.retainedVars inlined rounds
  -- Family 1: Placement (`IsolatedFromAbove`)
  let boundInputs := c.boundary.operands.foldl (fun acc (_, vs) => acc ++ vs) []
  let freeCaps := collectFreeCapturesRegion boundInputs c.body
  let isIso := freeCaps.isEmpty
  -- Family 2: Flow
  let links := c.delegation
  let flowMech : FlowMech := { regionBranches := links.branches, invocationBounds := links.bounds }
  -- Family 3: Symbol Scoping (unresolved external symbol uses!)
  let unresolvedSyms := c.symbolRequirements
  let symMech : SymbolMech :=
    { isSymbolTable := c.boundary.isSymbolTable
      symbolDef?    := none
      symbolNameVar := none
      symbolUses    := unresolvedSyms }
  -- Family 4: Fine-grained Recursive Effects + Escape Closure + Speculatability + Pure
  let summary := c.effectSummary
  let effMech := summary.effect
  let netEffects := effMech.effects
  let localAllocs := summary.localAllocs
  let escapingVals := summary.escapingVals
  -- Family 5: Segment Layout
  let numVarOps := (c.boundary.operands.filter fun p => p.1.variadicity != .single).length
  let numVarRes := (c.boundary.results.filter fun p => p.1.variadicity != .single).length
  let segMech : SegmentMech :=
    { attrSizedOperandSegments := numVarOps > 1
      attrSizedResultSegments  := numVarRes > 1 }
  -- Family 6: Algebraic & Inference (`SameOperandsAndResultType`, `InferTypeOpInterface`)
  let allSingle :=
    c.boundary.operands.all (fun p => p.1.variadicity == .single && p.1.elemVar?.isSome) &&
    c.boundary.results.all (fun p => p.1.variadicity == .single && p.1.elemVar?.isSome) &&
    !c.boundary.operands.isEmpty && !c.boundary.results.isEmpty
  let singlePortVars :=
    c.boundary.operands.filterMap (fun p => p.1.elemVar?) ++
    c.boundary.results.filterMap (fun p => p.1.elemVar?)
  let sameType := allSingle && allVarsTermEq singlePortVars canon.formula.core
  let inferable := detectInferableResults c.boundary canon.formula.core
  let algMech : AlgebraicMech :=
    { sameOperandsAndResultType := sameType
      inferableResultSlots      := inferable }
  -- Family 7: keep derived facts distinct from interface declarations.
  let allResultsInferable :=
    !c.boundary.results.isEmpty && inferable.length == c.boundary.results.length
  let noExternalEffects := netEffects.isEmpty
  let dpsTailOps := c.boundary.operands.drop (c.boundary.operands.length - c.boundary.results.length)
  let trailingTypesEqual :=
    !c.boundary.results.isEmpty &&
    c.boundary.operands.length >= c.boundary.results.length &&
    (dpsTailOps.zip c.boundary.results).all fun (opP, resP) =>
      match opP.1.elemVar?, resP.1.elemVar? with
      | some ov, some rv => coreTermVarsEq canon.formula.core ov rv
      | _, _ => false
  let ifaceMech := InterfaceMech.withFacts {} { trailingTypesEqual, noExternalEffects, allResultsInferable }
  -- Port projections
  let opProjs := c.boundary.operands.filterMap fun (slot, _) =>
    slot.elemVar?.map fun v => ⟨slot.name, v, lookupPortDomain canon.formula.core v⟩
  let resProjs := c.boundary.results.filterMap fun (slot, _) =>
    slot.elemVar?.map fun v => ⟨slot.name, v, lookupPortDomain canon.formula.core v⟩
  let propProjs := c.boundary.properties.flatMap fun (pslot, _) =>
    pslot.variables.map fun v => ⟨pslot.name, v, lookupPortDomain canon.formula.core v⟩
  let derivedSchema : OpSchema :=
    { dialect    := c.dialect
      name       := c.name
      operands   := c.boundary.operands.map Prod.fst
      results    := c.boundary.results.map Prod.fst
      properties := c.boundary.properties.map Prod.fst
      regions    := c.boundary.regions.map Prod.fst
      successors := c.boundary.successors
      formula    := canon.formula
      dependencies := c.environmentUses
      protectedTypes := c.originTypes
      mechanisms :=
        { placement  := { isolatedFromAbove := isIso, isTerminator := !c.boundary.successors.isEmpty }
          flow       := flowMech
          symbol     := symMech
          effect     := effMech
          segment    := segMech
          algebraic  := algMech
          interfaces := ifaceMech } }
  let wfRep := diagnoseCompositeWF c
  { schema        := derivedSchema
    unsat         := canon.unsat
    wellFormed    := wfRep.wellFormed
    wfVerdict     := wfRep.verdict
    wfDiagnostics := wfRep.diagnostics
    environmentChecks := wfRep.environmentChecks
    portDomains   := opProjs ++ resProjs ++ propProjs
    interPortEqs  := extractInterPortEqs ext canon.formula.core
    intBounds     := extractIntBounds canon.diffEdges
    intOrders     := extractIntOrders canon.diffEdges
    localAllocs   := localAllocs
    escapingVals  := escapingVals }

end Essence
