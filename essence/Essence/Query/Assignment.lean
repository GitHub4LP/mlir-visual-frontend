module

public import Essence.Unify.Feasibility
public import Essence.Contract
public import Essence.Constraints.Widths
public import Essence.Constraints.Ports

/-! Restrict a declaration at any subset of its public variables. A
    reported assignment has one extension to all the private coordinates. -/

@[expose] public section

namespace Essence

def Assignment.publicFor (a : Assignment) (b : BoundaryContract) : Bool :=
  a.terms.all (b.terms.contains ·.1) && a.ranges.all (b.ranges.contains ·.1)

theorem Assignment.realizes_iff (a : Assignment) (f : Formula) (e : ExtVars) (w : BoundaryWitness) :
    (a.restrict f).Realizes (e.mapVars original) w ↔
      ∃ ρ, a.Holds ρ ∧ e.read ρ = w.values ∧ ∀ o, w.approved o → f.Accepts o ρ := by
  rw [Formula.realizes_iff]
  constructor
  · rintro ⟨σ, obs, ok⟩
    have pin := ((a.restrict_accepts ..).mp (ok (OracleCall.permit w.requests)
        (fun q h => (OracleCall.approved ..).mpr h))).2
    exact ⟨σ.pull original, ((a.constraints_iff σ).mp pin).1,
      by simpa [ExtVars.read, ExtVars.mapVars, Env.pull, Function.comp_def] using obs,
      fun o h => ((a.restrict_accepts ..).mp (ok o h)).1⟩
  · rintro ⟨ρ, fixed, obs, ok⟩
    refine ⟨extend ρ, ?_, fun o h => ?_⟩
    · change (e.mapVars original).read (extend ρ) = _
      have eq (η) : (e.mapVars original).read η = e.read (η.pull original) := by
        simp [ExtVars.mapVars, ExtVars.read, Env.pull, Function.comp_def]
      rw [eq, pull_extend, obs]
    · rw [restrict_accepts, pull_extend]
      exact ⟨ok o h, extend_holds fixed⟩

namespace BoundaryContract

theorem solve_reject {b : BoundaryContract} {a rounds}
    (no : (b.solve a rounds).modelVerdict = .reject) :
    ∀ ρ, a.Holds ρ → ¬satCore ρ b.formula.core := by
  have conflict : (b.solve a rounds).unsat := by
    unfold CanonicalResult.modelVerdict Formula.feasibility at no
    split at no <;> first | assumption | split at no <;> contradiction
  intro ρ bound core
  have yes : b.formula.Accepts (OracleCall.permit (b.formula.calls ρ)) ρ :=
    (b.formula.permit_iff ..).mpr ⟨core, List.Subset.refl _⟩
  apply canonicalize_unsat_orig_no_accept _ _ _ conflict _ (Assignment.extend ρ)
  rw [Assignment.restrict_accepts, Assignment.pull_extend]
  exact ⟨yes, Assignment.extend_holds bound⟩

theorem solve_witness {b : BoundaryContract} {a rounds w}
    (found : (b.solve a rounds).formula.boundaryWitness? (b.visible.mapVars Assignment.original) = some w) :
    ∃ ρ, a.Holds ρ ∧ b.visible.read ρ = w.values ∧ ∀ o, w.approved o → b.formula.Accepts o ρ :=
  (a.realizes_iff ..).mp (canonicalize_witness _ _ _ found)

#print axioms Assignment.realizes_iff
#print axioms solve_reject
#print axioms solve_witness

end BoundaryContract

def OpSchema.pendingSymbols (s : OpSchema) :=
  !s.mechanisms.symbol.symbolUses.isEmpty || s.mechanisms.symbol.invocation?.isSome

/-- The result describes a declaration's boundary. Concrete placements
    and attached regions or callees may impose further obligations. -/
def OpSchema.instantiate (s : OpSchema) (a : Assignment) (site : UseEnvironment)
    (rounds : Nat := 8) : Feasibility :=
  let b := s.withPortLaws.withWidths.contract
  let c := b.solve a rounds
  c.formula.assess (b.visible.mapVars Assignment.original) c.unsat (site.check s.requirements) s.pendingSymbols

theorem OpSchema.instantiate_witness {s : OpSchema} {a site rounds w}
    (found : (s.instantiate a site rounds).witness? = some w) :
    let b := s.withPortLaws.withWidths.contract
    ∃ ρ, a.Holds ρ ∧ b.visible.read ρ = w.values ∧ ∀ o, w.approved o → b.formula.Accepts o ρ := by
  intro b
  exact BoundaryContract.solve_witness (b := b) (a := a) (rounds := rounds)
    (Formula.assess_witness found)

theorem OpSchema.instantiate_accept {s : OpSchema} {a site rounds}
    (ok : (s.instantiate a site rounds).verdict = .accept) :
    let b := s.withPortLaws.withWidths.contract
    (∀ q ∈ s.requirements, q.resolve site = .accept) ∧
      ∃ ρ, s.sized ρ ∧ a.Holds ρ ∧ ∀ o, b.formula.Accepts o ρ := by
  obtain ⟨checks, _, w, hw, empty⟩ := Formula.assess_accept ok
  obtain ⟨ρ, holds, _, accepts⟩ := instantiate_witness (s := s) (a := a) (site := site)
    (rounds := rounds) hw
  have accept (o) := accepts o (by simp [BoundaryWitness.approved, empty])
  have valid := s.withPortLaws.withWidths_sound ρ (accept (OracleCall.permit [])).1
  exact ⟨(UseEnvironment.check_accept_iff ..).mp checks, ρ, valid.2, holds, accept⟩

#print axioms OpSchema.instantiate_witness
#print axioms OpSchema.instantiate_accept

end Essence
