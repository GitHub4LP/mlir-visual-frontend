module

public import Essence.Composition.Witness
public import Essence.Constraints.Calls

/-! A finite set of requests suffices to describe a conditional instance.
    One assignment must work for every oracle honoring those requests. -/

@[expose] public section

namespace Essence

structure BoundaryWitness where
  values : ExtVars.Values
  requests : List OracleCall
  deriving DecidableEq, Repr

def BoundaryWitness.approved (w : BoundaryWitness) (o : ExtOracle) :=
  ∀ q ∈ w.requests, OracleCall.answer o q = some true

namespace Formula

def boundaryWitness (f : Formula) (e : ExtVars) (ρ : Env) : BoundaryWitness :=
  ⟨e.read ρ, f.calls ρ⟩

/-- A certificate may include redundant requests. The public readings
    must be exact, with all private choices made simultaneously. -/
def Realizes (f : Formula) (e : ExtVars) (w : BoundaryWitness) : Prop :=
  ∃ ρ, e.read ρ = w.values ∧ satCore ρ f.core ∧ f.calls ρ ⊆ w.requests

variable {f g : Formula} {e : ExtVars} {ρ : Env} {w : BoundaryWitness}

theorem realizes_witness (e : ExtVars) (h : satCore ρ f.core) :
    f.Realizes e (f.boundaryWitness e ρ) :=
  ⟨ρ, rfl, h, List.Subset.refl _⟩

theorem realizes_iff :
    f.Realizes e w ↔
      ∃ σ, e.read σ = w.values ∧ ∀ o, w.approved o → f.Accepts o σ := by
  apply exists_congr fun σ => and_congr Iff.rfl ?_
  constructor
  · rintro ⟨core, sub⟩ o ok
    exact (accepts_iff_calls ..).mpr ⟨core, fun q h => ok q (sub h)⟩
  · intro h
    exact (f.permit_iff ..).mp (h (OracleCall.permit w.requests)
      fun q hq => (OracleCall.approved ..).mpr hq)

theorem Realizes.unconditional (h : f.Realizes e w) (closed : w.requests = []) :
    ∃ ρ, e.read ρ = w.values ∧ ∀ o, f.Accepts o ρ := by
  obtain ⟨ρ, obs, all⟩ := realizes_iff.mp h
  exact ⟨ρ, obs, fun o => all o (by simp [BoundaryWitness.approved, closed])⟩

/-- Hiding or renaming private variables cannot create a new premise. -/
theorem Presents.realizes {p} (h : f.Presents g e p) (ok : g.Realizes (e.mapVars p) w) :
    f.Realizes e w := by
  obtain ⟨σ, obs, core, sub⟩ := ok
  let o := OracleCall.permit w.requests
  obtain ⟨η, keep, yes⟩ := (h o σ).1.mp
    ⟨σ, Env.agreeOnExt_refl _ _, (g.permit_iff ..).mpr ⟨core, sub⟩⟩
  refine ⟨η, (ExtVars.read_eq.mpr keep).symm.trans ?_, (f.permit_iff ..).mp yes⟩
  simpa [ExtVars.read, ExtVars.mapVars, Env.pull, Function.comp_def] using obs

/-- A presentation also transports examples to the view when its
    public coordinate map has a left inverse on the retained names. -/
theorem Presents.realizes_iff {p} (h : f.Presents g e p) (q : VarId → VarId)
    (inv : ∀ v ∈ e.names, q (p v) = v) :
    f.Realizes e w ↔ g.Realizes (e.mapVars p) w := by
  refine ⟨?_, h.realizes⟩
  rintro ⟨ρ, obs, core, sub⟩
  have back : Env.agreeOnExt e ((ρ.pull q).pull p) ρ := by
    refine ⟨?_, ?_, ?_⟩ <;> intro v hv <;> simp [Env.pull, inv v (by simp [ExtVars.names, hv])]
  obtain ⟨σ, keep, ok⟩ := (h (OracleCall.permit w.requests) (ρ.pull q)).1.mpr
    ⟨ρ, back, (f.permit_iff ..).mpr ⟨core, sub⟩⟩
  refine ⟨σ, (ExtVars.read_eq.mpr keep).symm.trans ?_, (g.permit_iff ..).mp ok⟩
  simpa [ExtVars.read, ExtVars.mapVars, Env.pull, Function.comp_def] using
    (ExtVars.read_eq.mpr back).trans obs

theorem ExtEquiv.realizes (h : ExtEquiv e f g) (ok : g.Realizes e w) : f.Realizes e w :=
  (presents_id.mpr h).realizes (by simpa using ok)

private theorem witness_transfer (h : ∀ w, f.Realizes e w → g.Realizes e w)
    {strict o} (ok : Holds strict o ρ f) :
    ∃ σ, Env.agreeOnExt e ρ σ ∧ Holds strict o σ g := by
  obtain ⟨σ, obs, core, sub⟩ := h _ (realizes_witness e ok.core)
  have step := (transfer_iff_calls f g ρ σ).mpr (fun _ => ⟨core, sub⟩) o
  refine ⟨σ, ExtVars.read_eq.mp obs.symm, ?_⟩
  cases strict
  · exact mt step.2 ok
  · exact step.1 ok

/-- Equality of conditional instances characterizes both positive and
    negative observations, even when an oracle leaves calls unanswered. -/
theorem extEquiv_iff_realizes :
    ExtEquiv e f g ↔ ∀ w, f.Realizes e w ↔ g.Realizes e w := by
  constructor
  · exact fun h _ => ⟨h.symm.realizes, h.realizes⟩
  · intro h
    apply extEquiv_iff_witnesses.mpr
    intro strict o ρ
    have lift {a b : Formula} (fwd : ∀ w, a.Realizes e w → b.Realizes e w)
        (w : ∃ σ, Env.agreeOnExt e ρ σ ∧ Holds strict o σ a) :
        ∃ σ, Env.agreeOnExt e ρ σ ∧ Holds strict o σ b := by
      obtain ⟨σ, keep, ok⟩ := w
      obtain ⟨τ, same, yes⟩ := witness_transfer fwd ok
      exact ⟨τ, ExtVars.read_eq.mp ((ExtVars.read_eq.mpr keep).trans (ExtVars.read_eq.mpr same)), yes⟩
    exact ⟨lift fun w => (h w).mp, lift fun w => (h w).mpr⟩

#print axioms realizes_iff
#print axioms Realizes.unconditional
#print axioms Presents.realizes
#print axioms Presents.realizes_iff
#print axioms extEquiv_iff_realizes

end Formula
end Essence
