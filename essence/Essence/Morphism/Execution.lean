module

public import Essence.IR.Report

/-! Progress and proof status for committed steps. -/

@[expose] public section

namespace Essence

/-- Evidence for a selected rule travels with its name, which need not be unique. -/
structure CheckedStep where
  name : String
  verdict : Verdict
  generatedTypes : List (ValueId × Term) := []

/-- Only committed candidates contribute to the path judgment. -/
structure ExecutionTrace where
  names : List String := []
  verdict : Verdict
  generatedTypes : List (ValueId × Term) := []

def ExecutionTrace.record (t : ExecutionTrace) (step : CheckedStep) (wf : WFReport) : ExecutionTrace :=
  { names := t.names ++ [step.name]
    generatedTypes := step.generatedTypes ++ t.generatedTypes
    verdict := Verdict.and t.verdict (Verdict.and step.verdict wf.verdict) }

theorem ExecutionTrace.record_accept_iff (t : ExecutionTrace) (step : CheckedStep) (wf : WFReport) :
    (t.record step wf).verdict = .accept ↔
      t.verdict = .accept ∧ step.verdict = .accept ∧ wf.verdict = .accept := by
  simp only [ExecutionTrace.record, Verdict.and_accept_iff]

/-- Six-state honest engine classification:
    - `converged`: certified fixed point / full target legality with zero cast residue;
    - `blocked`: initial WF failed, or remaining candidates all failed WF / legality;
    - `castResidue`: conversion finished with remaining `builtin.unrealized_conversion_cast`;
    - `partialProgress`: step budget exhausted after applying at least one certified step;
    - `fuelExhausted`: step budget exhausted before any step while candidates remained;
    - `skipped`: no applicable rules / DCE enabled (vacuous run is not convergence). -/
inductive EngineStatus where
  | converged
  | blocked
  | castResidue
  | partialProgress
  | fuelExhausted
  | skipped
  deriving DecidableEq, Repr

def EngineStatus.toString : EngineStatus → String
  | .converged       => "converged"
  | .blocked         => "blocked"
  | .castResidue     => "castResidue"
  | .partialProgress => "partialProgress"
  | .fuelExhausted   => "fuelExhausted"
  | .skipped         => "skipped"

end Essence
