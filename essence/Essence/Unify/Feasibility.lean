module

public import Essence.Composition.Realization
public import Essence.Unify.Witness
public import Essence.Unify.Normalize

/-! Search supplies an example of a joint assignment. Absence of a
    checked example is inconclusive unless normalization proved a conflict. -/

@[expose] public section

namespace Essence

def Formula.boundaryWitness? (f : Formula) (e : ExtVars) :=
  (Concrete.findModel? [] f.core).map (f.boundaryWitness e)

theorem Formula.witness_sound {f : Formula} {e w} (h : f.boundaryWitness? e = some w) :
    f.Realizes e w := by
  obtain ⟨ρ, ok, rfl⟩ := Option.map_eq_some_iff.mp h
  exact realizes_witness e (Concrete.findModel_sound ok).2

/-- The same verdict is used with or without a request to print the witness. -/
def Formula.feasibility (f : Formula) (refuted : Bool) : Verdict :=
  if refuted then .reject
  else if f.opaques.isEmpty && Concrete.hasModel [] f.core then .accept
  else .unknown

theorem Formula.feasibility_accept_iff (f : Formula) (e : ExtVars) (refuted : Bool) :
    f.feasibility refuted = .accept ↔
      refuted = false ∧ ∃ w, f.boundaryWitness? e = some w ∧ w.requests = [] := by
  cases refuted <;> cases h : Concrete.findModel? [] f.core <;>
    simp [feasibility, boundaryWitness?, Concrete.hasModel, h, boundaryWitness, calls]

/-- Report one checked proposal, keeping the site and symbol requirements
    distinct from satisfiability. A blocked site has no usable witness. -/
structure Feasibility where
  constraints : Verdict
  verdict : Verdict
  witness? : Option BoundaryWitness
  deriving Repr

def Formula.assess (f : Formula) (e : ExtVars) (refuted : Bool) (site : Verdict) (pending : Bool) : Feasibility :=
  if refuted then ⟨.reject, .reject, none⟩ else
  let candidate := Concrete.findModel? [] f.core
  let constraints := if f.opaques.isEmpty && candidate.isSome then Verdict.accept else .unknown
  let verdict := Verdict.and constraints (site.and (if pending then .unknown else .accept))
  ⟨constraints, verdict, if verdict == .reject then none else candidate.map (f.boundaryWitness e)⟩

theorem Formula.assess_eq (f : Formula) (e : ExtVars) (refuted : Bool) (site : Verdict) (pending : Bool) :
    f.assess e refuted site pending =
      let constraints := f.feasibility refuted
      let verdict := Verdict.and constraints (site.and (if pending then .unknown else .accept))
      ⟨constraints, verdict, if verdict == .reject then none else f.boundaryWitness? e⟩ := by
  cases refuted <;> rfl

theorem Formula.assess_witness {f : Formula} {e refuted site pending w}
    (h : (f.assess e refuted site pending).witness? = some w) :
    f.boundaryWitness? e = some w := by
  rw [assess_eq] at h
  dsimp only at h
  by_cases bad : (f.feasibility refuted).and (site.and (if pending then .unknown else .accept)) = .reject
  · simp [bad] at h
  · simpa [bad] using h

theorem Formula.assess_accept {f : Formula} {e refuted site pending}
    (h : (f.assess e refuted site pending).verdict = .accept) :
    site = .accept ∧ pending = false ∧
      ∃ w, (f.assess e refuted site pending).witness? = some w ∧ w.requests = [] := by
  rw [assess_eq] at h ⊢
  dsimp only at h ⊢
  rw [h]
  simp only [Verdict.and_accept_iff] at h
  obtain ⟨good, ready, closed⟩ := h
  have no : pending = false := by cases pending <;> simp_all
  exact ⟨ready, no, (f.feasibility_accept_iff e refuted |>.mp good).2⟩

#print axioms Formula.assess_witness
#print axioms Formula.assess_accept

def CanonicalResult.modelVerdict (c : CanonicalResult) : Verdict :=
  c.formula.feasibility c.unsat

theorem canonicalize_witness (ext : ExtVars) (φ : Formula) (rounds : Nat) {w : BoundaryWitness}
    (h : (canonicalize ext φ rounds).formula.boundaryWitness? ext = some w) : φ.Realizes ext w :=
  (canonicalize_extEquiv ext φ rounds).realizes (Formula.witness_sound h)

/-- Acceptance gives one witness chosen independently of the oracle. -/
theorem canonicalize_accept_witness (ext : ExtVars) (φ : Formula) (rounds : Nat)
    (h : (canonicalize ext φ rounds).modelVerdict = .accept) :
    ∃ w, (canonicalize ext φ rounds).formula.boundaryWitness? ext = some w ∧
      w.requests = [] ∧ φ.Realizes ext w := by
  obtain ⟨_, w, found, empty⟩ := (Formula.feasibility_accept_iff _ ext _).mp h
  exact ⟨w, found, empty, canonicalize_witness ext φ rounds found⟩

theorem canonicalize_modelVerdict_accept (ext : ExtVars) (φ : Formula) (rounds : Nat)
    (h : (canonicalize ext φ rounds).modelVerdict = .accept) :
    ∀ 𝒪, ∃ ρ, φ.Accepts 𝒪 ρ := by
  obtain ⟨_, _, empty, ok⟩ := canonicalize_accept_witness ext φ rounds h
  obtain ⟨ρ, _, all⟩ := ok.unconditional empty
  exact fun o => ⟨ρ, all o⟩

#print axioms Formula.feasibility_accept_iff
#print axioms canonicalize_witness
#print axioms canonicalize_accept_witness

end Essence
