module

public import Essence.IR.Dominance
public import Essence.IR.Names

/-! Boundary outputs must be present at every exit. Preserve unresolved visibility as explicit calls. -/

@[expose] public section

namespace Essence

structure WFDiagnostic where
  law     : String
  nodeId  : Option NodeId := none
  blockId : Option BlockId := none
  message : String
  deriving DecidableEq, Repr

/-- True iff block `b` terminates with an explicit boundary-yielding terminator
    (`ReturnLike` or `RegionBranchTerminator`) whose operand count matches `expectedArity`.
    In a multi-exit CFG where every exit yields its own branch values (e.g. `func.return`
    or `scf.yield`), each exit's operands are already dominance-checked at that exit by L1
    rather than requiring a single cross-exit dominating SSA definition. -/
def blockYieldsBoundary (b : IRBlock) (expectedArity : Nat) : Bool :=
  match blockTerminator? b with
  | some t =>
      (t.schema.mechanisms.placement.returnLike ||
       t.schema.mechanisms.flow.isRegionBranchTerminator) &&
      (nodeAllOperands t).length == expectedArity
  | none => false

structure BoundaryOutputReport where
  diagnostics : List WFDiagnostic := []
  pending : List ValueId := []

def BoundaryOutputReport.unresolved (r : BoundaryOutputReport) := !r.pending.isEmpty

/-- Every output must name a boundary input or a top-level definition.
    Per-exit yields need only local dominance, already checked by L1. -/
def checkBoundaryOutputs (c : CompositeDef) : BoundaryOutputReport :=
  let outputs := c.boundary.results.flatMap Prod.snd
  if outputs.isEmpty then {} else
  let inputs := c.boundary.operands.flatMap Prod.snd
  let exits := exitBlocks c.body
  let yielded := !exits.isEmpty && exits.all (fun b => blockYieldsBoundary b outputs.length)
  outputs.foldr (fun v acc =>
    if inputs.contains v then acc else
    match findDefInRegion c.body v with
    | none =>
      let diag : WFDiagnostic :=
        { law := "L1", message := s!"undefined boundary output '{v}'" }
      { acc with diagnostics := diag :: acc.diagnostics }
    | some (defBlk, _) =>
      if yielded then acc else
      match checkBoundaryOutputVisibility c.body defBlk with
      | .accept => acc
      | .unknown => { acc with pending := v :: acc.pending }
      | .reject =>
        let diag : WFDiagnostic :=
          { law := "L1", blockId := some defBlk,
            message := s!"boundary output '{v}' defined in '{defBlk}' does not dominate all exit blocks" }
        { acc with diagnostics := diag :: acc.diagnostics }) {}

/-- A definition's private visibility judgment depends on the public positions.
    Keep every affected occurrence, even when the same value is exported twice. -/
def BoundaryOutputReport.calls (r : BoundaryOutputReport) (c : CompositeDef) : List OpaquePred :=
  if r.pending.isEmpty then [] else
  let results := c.boundary.results
  let affected := (results.flatMap Prod.snd).zipIdx.filterMap fun (v, i) =>
    if r.pending.contains v then some (IntExpr.const (Int.ofNat i)) else none
  [⟨s!"boundary.visibility:{c.dialect.length}:{c.dialect}{c.name}",
    r.pending.map valTVar, affected, results.map (·.1.rangeVar)⟩]

end Essence
