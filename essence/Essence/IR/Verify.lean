module

public import Essence.IR.Delegation
public import Essence.IR.Requirements
public import Essence.IR.Diagnostics

/-! Combine intrinsic checks with the pending requirements at a use site. -/

public section

namespace Essence

def diagBoundaryOutputExits (c : CompositeDef) : List WFDiagnostic :=
  (checkBoundaryOutputs c).diagnostics

private def diagBinders (c : CompositeDef) : List WFDiagnostic :=
  let duplicate (d : Definitions) (kind : String) :=
    let defs := regionAllDefined c.body d
    match defs.find? (fun v => defs.count v > 1) with
    | none => []
    | some v => [({ law := "L1", message := s!"duplicate {kind} '{v}'" } : WFDiagnostic)]
  let inputs := wfGuard c.unambiguousInputs "L1" none none "a boundary input is redefined inside the body"
  inputs ++ duplicate .values "SSA definition" ++ duplicate .owners "node ID"

/-- Check a definition before substitution. Its caller supplies the scoped
    checks only after the graph has been placed in the host. -/
def diagnoseDefinitionWF (c : CompositeDef) (atSite := false)
    (site : UseEnvironment := c.boundary.site) : WFReport :=
  let boundInputs := c.boundary.operands.flatMap Prod.snd
  let initAnc := match c.boundary.enclosingOp? with | some p => [p] | none => []
  let boundary := checkBoundaryOutputs c
  let links := c.delegation
  let checks := if atSite then c.environmentUses.map fun q => (q, q.resolve site) else []
  let evidence := if atSite then site.check c.environmentUses else Verdict.accept
  let structural := checkCompositeWF c
  let diags :=
    wfGuard (evidence != .reject) "Environment" none none
      (if site.consistent c.environmentUses then "incompatible use-site environment"
       else "the required roles have no common immediate owner") ++
    (if structural then [] else diagBinders c) ++
    diagRegionL1 boundInputs c.body ++ boundary.diagnostics ++
    (links.errors.map fun msg => { law := "Boundary", message := msg }) ++
    diagRegionStruct c.boundary.enclosingOp? initAnc
      (c.boundary.regionKind == .graphRegion) c.boundary.isSymbolTable none c.body
  let wf := structural && diags.isEmpty
  let verdict := if !wf then Verdict.reject
                 else if boundary.unresolved || regionHasOpaques c.body || c.hasPendingSymbols ||
                   evidence != .accept ||
                   !links.formula.opaques.isEmpty then .unknown
                 else .accept
  { wellFormed := wf, verdict, diagnostics := diags, environmentChecks := checks }

@[expose] def diagnoseCompositeWF (c : CompositeDef) : WFReport :=
  diagnoseDefinitionWF c true

@[expose] def checkCompositeWFVerdict (c : CompositeDef) : Verdict :=
  (diagnoseCompositeWF c).verdict

end Essence
