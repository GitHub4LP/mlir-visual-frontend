module

public import Essence.Unify.Feasibility
public import Essence.Unify.Declaration
public import Essence.Contract
import Essence.MetaTheory.Principal

/-! A joint decision for a graph and its public declaration. A trial
    assignment witnesses existence, never uniqueness or runtime behavior. -/

@[expose] public section

namespace Essence

def DerivedComposite.ports (d : DerivedComposite) : ExtVars :=
  d.schema.contract.visible

/-- An unresolved symbol still needs a table in the enclosing graph. -/
def DerivedComposite.assess (d : DerivedComposite) :=
  d.schema.formula.assess d.ports d.unsat d.wfVerdict (!d.schema.mechanisms.symbol.symbolUses.isEmpty)

theorem derived_ports (c : CompositeDef) (k : Nat) :
    (deriveComposite c k).ports = c.extVars := by
  have same := c.derived_contractOn k c.symbolRequirements
  exact congrArg (fun b : BoundaryContract => ExtVars.mk b.terms [] b.ranges) same

/-- Recover private choices inside the original graph. All reported
    values and all verifier arguments belong to the same assignment. -/
theorem derived_witness {c : CompositeDef} {k : Nat} {w : BoundaryWitness}
    (found : (deriveComposite c k).assess.witness? = some w) :
    (compositeInlinedFormula c).Realizes c.extVars w := by
  have h := Formula.assess_witness found
  rw [derived_ports] at h
  exact (composite_inline_extEquiv c k).realizes (Formula.witness_sound h)

/-- Publication preserves the whole family of conditional instances,
    including signature reads deferred until later composition. -/
theorem published_realizes (c : CompositeDef) (k : Nat) (wf : (diagnoseCompositeWF c).wellFormed)
    (w : BoundaryWitness) :
    let d := deriveComposite c k
    (compositeInlinedFormula c).Realizes c.retainedVars w ↔
      d.declaration.formula.Realizes (c.retainedVars.mapVars d.exportName) w := by
  intro d
  apply (derive_declaration c k wf).realizes_iff (VarId.restore d.names)
  intro v hv
  apply VarId.restore_export
  have mem : v ∈ d.publicSchema.names := retained_names c k hv
  simp [DerivedComposite.names, mem]

theorem constructible_witness {c : CompositeDef} {k : Nat}
    (ok : (deriveComposite c k).assess.verdict = .accept) :
    let d := deriveComposite c k
    d.wfVerdict = .accept ∧ c.symbolRequirements = [] ∧
    ∃ w, d.assess.witness? = some w ∧ w.requests = [] ∧
      ∃ ρ, c.extVars.read ρ = w.values ∧ ∀ o, (compositeInlinedFormula c).Accepts o ρ := by
  obtain ⟨site, closed, w, hw, no⟩ := Formula.assess_accept ok
  simp only [Bool.not_eq_false', List.isEmpty_iff] at closed
  exact ⟨site, closed, w, hw, no, (derived_witness hw).unconditional no⟩

theorem constructibility_reject_iff (d : DerivedComposite) :
    d.assess.verdict = .reject ↔ d.wfVerdict = .reject ∨ d.unsat = true := by
  simp only [DerivedComposite.assess, Formula.assess_eq, Verdict.and_reject_iff, Formula.feasibility]
  grind

#print axioms published_realizes
#print axioms derived_ports
#print axioms derived_witness
#print axioms constructible_witness
#print axioms constructibility_reject_iff

end Essence
