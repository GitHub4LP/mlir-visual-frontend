module

public import Essence.Query.Wiring

/-! A partial wiring query retains the type at every requested position.
    All declaration occurrences share the same use-site environment. -/

@[expose] public section

namespace Essence

structure ConnectabilityReport where
  verdict : Verdict
  constraintVerdict : Verdict := .unknown
  mergedDomains : List TermConstraint := []
  hasOpaques : Bool := false
  pendingUses : List (NodeId × SymbolMech) := []
  pendingChecks : List (NodeId × List OpaquePred) := []
  witness? : Option BoundaryWitness := none
  environmentChecks : List (EnvironmentUse × Verdict) := []
  issue? : Option String := none
  deriving Repr

def ConnectabilityReport.connectable (r : ConnectabilityReport) := r.verdict != .reject
def ConnectabilityReport.mergedDomain (r : ConnectabilityReport) := r.mergedDomains.headD .any

namespace Connection

def check (p : Connection) (rounds : Nat) (env : UseEnvironment) : ConnectabilityReport :=
  let c := canonicalize p.ext p.formula rounds
  let result := c.formula.assess p.ext c.unsat (env.check p.requirements) p.pending
  { verdict := result.verdict, constraintVerdict := result.constraints, witness? := result.witness?,
    mergedDomains := p.ext.tVars.map (lookupPortDomain c.formula.core),
    hasOpaques := !c.formula.opaques.isEmpty,
    pendingUses := p.nodes.filterMap fun n =>
      if n.schema.pendingSymbols then some (n.id, n.schema.mechanisms.symbol) else none,
    pendingChecks := if result.witness?.isSome then [] else
      p.nodes.filterMap fun n =>
        if n.schema.formula.opaques.isEmpty then none else some (n.id, n.schema.formula.opaques),
    environmentChecks := p.requirements.map fun q => (q, q.resolve env) }

variable {p : Connection} {rounds : Nat} {env : UseEnvironment} {w : BoundaryWitness}

theorem witness (found : (p.check rounds env).witness? = some w) :
    p.formula.Realizes p.ext w :=
  canonicalize_witness p.ext p.formula rounds (Formula.assess_witness found)

/-- Every wire observation belongs to a single simultaneous assignment.
    Even an open certificate fixes that assignment before consulting hooks. -/
theorem witness_models (found : (p.check rounds env).witness? = some w) :
    ∃ a, ∀ o, w.approved o → Wiring.Models p.nodes p.edges true o a w.values.1 := by
  obtain ⟨ρ, obs, ok⟩ := Formula.realizes_iff.mp (witness found)
  refine ⟨Wiring.localEnv ρ, fun o yes => ?_⟩
  have eq : Wiring.readings ρ p.edges = w.values.1 := congrArg Prod.fst obs
  rw [← eq]
  exact Wiring.extract (strict := true) (ok o yes)

theorem accepted (ok : (p.check rounds env).verdict = .accept) :
    (∀ q ∈ p.requirements, q.resolve env = .accept) ∧ p.pending = false ∧
    ∃ w, (p.check rounds env).witness? = some w ∧ w.requests = [] ∧
      ∃ a, ∀ o, Wiring.Models p.nodes p.edges true o a w.values.1 := by
  obtain ⟨checked, pending, w, hw, empty⟩ := Formula.assess_accept ok
  obtain ⟨a, all⟩ := witness_models (p := p) (rounds := rounds) (env := env) hw
  exact ⟨(UseEnvironment.check_accept_iff ..).mp checked, pending, w, hw, empty, a,
    fun o => all o (by simp [BoundaryWitness.approved, empty])⟩

/-- Rejection at a compatible site rules out even a still-possible joint
    assignment. This covers any arity and any mixture of slot kinds. -/
theorem rejected (no : (p.check rounds env).verdict = .reject)
    (site : env.check p.requirements ≠ .reject) :
    ∀ strict o a ts, ¬Wiring.Models p.nodes p.edges strict o a ts := by
  have conflict : (canonicalize p.ext p.formula rounds).unsat := by
    simp only [check, Formula.assess_eq, Formula.feasibility, Verdict.and_reject_iff] at no
    grind
  intro strict o a ts model
  have core := model.assemble.1.core
  let ρ := Wiring.assemble a ts
  let oracle := OracleCall.permit (p.formula.calls ρ)
  exact canonicalize_unsat_orig_no_accept _ _ _ conflict oracle ρ
    ((p.formula.permit_iff ..).mpr ⟨core, List.Subset.refl _⟩)

#print axioms witness_models
#print axioms accepted
#print axioms rejected

end Connection

open Wiring

def checkWiring (ns : List Occurrence) (ls : List Link) (rounds : Nat := 8) (env : UseEnvironment := {}) :
    ConnectabilityReport :=
  match Connection.prepare ns ls with
  | .ok p => p.check rounds env
  | .error reason => { verdict := .reject, issue? := some reason }

def pair (src dst : OpSchema) : List Occurrence :=
  [⟨"src", src, {}⟩, ⟨"dst", dst, {}⟩]

def firstLink (i j : Nat) : Link := (⟨"src", i, 0⟩, ⟨"dst", j, 0⟩)

/-- The original query asks for the first element of the two given groups. -/
def checkPortConnectable (src : OpSchema) (i : Nat) (dst : OpSchema) (j : Nat)
    (rounds : Nat := 8) (env : UseEnvironment := {}) : ConnectabilityReport :=
  checkWiring (pair src dst) [firstLink i j] rounds env

theorem checkWiring_accept {ns ls rounds env} (ok : (checkWiring ns ls rounds env).verdict = .accept) :
    ∃ p, Connection.prepare ns ls = .ok p ∧
      p.nodes = ns ∧ (∀ q ∈ p.requirements, q.resolve env = .accept) ∧
      ∃ w, (checkWiring ns ls rounds env).witness? = some w ∧ w.requests = [] ∧
        ∃ a, ∀ o, Wiring.Models ns p.edges true o a w.values.1 := by
  unfold checkWiring at ok ⊢
  split at ok <;> try contradiction
  rename_i p prepare
  have same := (Connection.prepared prepare).1
  obtain ⟨site, _, w, hw, closed, models⟩ := Connection.accepted ok
  rw [prepare]
  exact ⟨p, rfl, same, site, w, hw, closed, by rw [← same]; exact models⟩

theorem checkWiring_accept_no_opaques {ns ls rounds env}
    (ok : (checkWiring ns ls rounds env).verdict = .accept) :
    (checkWiring ns ls rounds env).hasOpaques = false := by
  unfold checkWiring at ok ⊢
  split at ok <;> try contradiction
  simp only [Connection.check, Formula.assess_eq, Verdict.and_accept_iff,
    Formula.feasibility] at ok ⊢
  have model := ok.1
  split at model <;> try contradiction
  split at model <;> simp_all

theorem checkPortConnectable_verdict_reject_iff (src dst : OpSchema) (i j rounds : Nat)
    (env : UseEnvironment := {}) :
    (checkPortConnectable src i dst j rounds env).verdict = .reject ↔
    (checkPortConnectable src i dst j rounds env).connectable = false := by
  simp [ConnectabilityReport.connectable]

theorem checkPortConnectable_environment (src dst : OpSchema) (i j rounds : Nat) (env : UseEnvironment)
    (h : (checkPortConnectable src i dst j rounds env).verdict = .accept) :
    ∀ q ∈ src.requirements ++ dst.requirements, q.resolve env = .accept := by
  obtain ⟨_, _, same, checks, _⟩ := checkWiring_accept h
  simpa [Connection.requirements, same, pair] using checks

#print axioms checkWiring_accept
#print axioms checkWiring_accept_no_opaques
#print axioms checkPortConnectable_verdict_reject_iff
#print axioms checkPortConnectable_environment
#print axioms canonicalize_modelVerdict_accept

end Essence
