module

public import Essence.Constraints.Ports
public import Essence.Unify.Canonical
import all Essence.IR.Delegation
import Essence.MetaTheory.Principal
import Essence.MetaTheory.Scope

/-! Publishing the explicit scalar and range laws is conservative. Every
    assignment of the canonical core already satisfies them. -/

@[expose] public section

namespace Essence

/-- The names in a schema contract are exactly those retained by derivation. -/
theorem CompositeDef.derived_contractOn (c : CompositeDef) (rounds : Nat) (uses : List SymbolUseSpec) :
    (deriveComposite c rounds).schema.contractOn uses =
      ⟨c.boundary.extVars.tVars ++ uses.filterMap (·.sigVar?), c.extVars.rVars,
        (deriveComposite c rounds).schema.formula⟩ := by
  have regions (rs : List (RegionSlot × Option RegionId)) (acc : List VarId) :
      rs.foldl (fun xs r => xs ++ [r.1.entryArgRange, r.1.yieldedRange]) acc =
        acc ++ rs.flatMap (fun r => [r.1.entryArgRange, r.1.yieldedRange]) := by
    induction rs generalizing acc with
    | nil => simp
    | cons r rs ih => simp [ih]
  simp only [OpSchema.contractOn, deriveComposite, extVars,
    CompositeBoundary.extVars, regions, List.nil_append, List.filterMap_append,
    List.filterMap_map, List.map_append, List.map_map, List.flatMap_map, Function.comp_def]
  <;> rfl

def DerivedComposite.publicSchema (d : DerivedComposite) := d.schema.withPortLaws

theorem CompositeDef.valid_ports {c : CompositeDef} (wf : (diagnoseCompositeWF c).wellFormed) :
    c.boundary.validPorts := by
  apply Classical.byContradiction
  intro bad
  have h := diagnoseCompositeWF_bad_binding c (by simp [delegation, bad])
  rw [diagnoseCompositeWF_verdict_reject_iff, wf] at h
  contradiction

private theorem core_witness {c : CompositeDef} {k : Nat} {ρ : Env}
    (h : satCore ρ (deriveComposite c k).schema.formula.core) :
    ∃ σ, Env.agreeOnExt c.extVars ρ σ ∧ satCore σ (boundaryBindings c.boundary) := by
  let o : ExtOracle := fun _ _ _ _ => some true
  have yes (ps : List OpaquePred) : evalOpaques o ρ ps = some true := by
    induction ps <;> simp [evalOpaques, OpaquePred.eval, o, *]
  obtain ⟨σ, agree, sat, _⟩ := (composite_inline_accepts_equiv c k o ρ).mp
    ⟨ρ, Env.agreeOnExt_refl .., h, yes _⟩
  simp only [compositeInlinedFormula, Formula.append, CompositeDef.bindingFormula, satCore_append] at sat
  exact ⟨σ, agree, sat.2.1.1⟩

private theorem port_laws {c : CompositeDef} {ρ σ : Env}
    (agree : Env.agreeOnExt c.extVars ρ σ) (sizes : c.boundary.validPorts)
    (h : satCore σ (boundaryBindings c.boundary)) (g : PortSlot × List ValueId)
    (hg : g ∈ c.boundary.operands ++ c.boundary.results) : satCore ρ g.1.laws := by
  have size := List.all_eq_true.mp (CompositeBoundary.validCounts sizes) g hg
  have bind : satCore σ (g.1.bind id g.2) := by
    simp only [boundaryBindings, satCore_append, satCore_foldBindings] at h
    exact (List.forall_mem_append.mpr ⟨h.1.1.2, h.1.2.2⟩) g hg
  have r : ρ.rVal g.1.rangeVar = σ.rVal g.1.rangeVar := by
    apply agree.2.2
    simp only [CompositeDef.extVars, CompositeBoundary.extVars, List.mem_append, List.mem_map]
    rcases List.mem_append.mp hg with a | b
    · exact .inl (.inl (.inl ⟨g, a, rfl⟩))
    · exact .inl (.inl (.inr ⟨g, b, rfl⟩))
  have t (v : VarId) (hv : g.1.elemVar? = some v) : ρ.tVal v = σ.tVal v := by
    apply agree.1
    simp only [CompositeDef.extVars, CompositeBoundary.extVars, List.mem_append, List.mem_filterMap]
    rcases List.mem_append.mp hg with a | b
    · exact .inl (.inl (.inl ⟨g, a, hv⟩))
    · exact .inl (.inl (.inr ⟨g, b, hv⟩))
  cases k : g.1.variadicity with
  | single =>
    obtain ⟨v, eq⟩ := List.length_eq_one_iff.mp (by simpa [k, PortVariadicity.validCount] using size)
    cases a : g.1.elemVar? with
    | none =>
      simp [PortSlot.laws, k, a, PortSlot.bind, eq, bindValues, satCore, satConstraint,
        IntExpr.eval, r] at bind ⊢
      exact bind.1
    | some w =>
      have tw := t w a
      simp [PortSlot.laws, k, a, PortSlot.bind, eq, bindValues, satCore, satConstraint,
        IntExpr.eval, r, tw] at bind ⊢
      grind
  | _ => simp [k, PortSlot.laws, satCore]

theorem derive_public_core (c : CompositeDef) (k : Nat) (ρ : Env)
    (wf : (diagnoseCompositeWF c).wellFormed) :
    satCore ρ (deriveComposite c k).publicSchema.formula.core ↔
      satCore ρ (deriveComposite c k).schema.formula.core := by
  rw [DerivedComposite.publicSchema, OpSchema.withPortLaws_iff]
  refine and_iff_left_of_imp fun h => ?_
  obtain ⟨σ, same, bound⟩ := core_witness h
  change ∀ p ∈ c.boundary.operands.map Prod.fst ++ c.boundary.results.map Prod.fst, _
  rw [← List.map_append, List.forall_mem_map]
  exact port_laws same (CompositeDef.valid_ports wf) bound

theorem derive_retained_formula (c : CompositeDef) (k : Nat) (wf : (diagnoseCompositeWF c).wellFormed) :
    Formula.ExtEquiv c.retainedVars (compositeInlinedFormula c) (deriveComposite c k).publicSchema.formula :=
  (canonicalize_extEquiv c.retainedVars (compositeInlinedFormula c) k).trans
    (Formula.ExtEquiv.of_satCore_iff (fun ρ => (derive_public_core c k ρ wf).symm) rfl)

theorem derive_public_formula (c : CompositeDef) (k : Nat) (wf : (diagnoseCompositeWF c).wellFormed) :
    Formula.ExtEquiv c.extVars (compositeInlinedFormula c) (deriveComposite c k).publicSchema.formula :=
  (derive_retained_formula c k wf).hide

#print axioms CompositeDef.valid_ports
#print axioms derive_public_core
#print axioms derive_retained_formula
#print axioms derive_public_formula

end Essence
