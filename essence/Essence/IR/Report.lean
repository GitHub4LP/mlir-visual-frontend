module

public import Essence.IR.Slots
public import Essence.Environment

/-! The report shared by structural checks, drivers and codecs. -/

public section

namespace Essence

structure WFDiagnostic where
  law     : String
  nodeId  : Option NodeId := none
  blockId : Option BlockId := none
  message : String
  deriving DecidableEq, Repr

structure WFReport where
  wellFormed  : Bool
  verdict     : Verdict
  diagnostics : List WFDiagnostic
  environmentChecks : List (EnvironmentUse × Verdict) := []
  deriving DecidableEq, Repr

@[expose] def wfGuard (cond : Bool) (law : String) (nid : Option NodeId) (bid : Option BlockId)
    (msg : String) : List WFDiagnostic :=
  if cond then [] else [{ law := law, nodeId := nid, blockId := bid, message := msg }]

theorem wfGuard_empty (c law nid bid msg) : wfGuard c law nid bid msg = [] ↔ c = true := by
  cases c <;> simp [wfGuard]

end Essence
