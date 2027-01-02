module

public import Essence.Composition.Inference
public import Essence.Composition.Wiring
public import Essence.Composition.WiringLaws

/-! Composition of static assignments and guarantees. -/

@[expose] public section

namespace Essence

#print axioms Env.join_iff
#print axioms Formula.joint_append
#print axioms Formula.ExtEquiv.joint_eq
#print axioms Formula.derived_joint
#print axioms Formula.commit_of_determined
#print axioms derived_inference_commit

namespace Wiring

def aligned (a : NodeId → Env) (t : Term) (e : Edge) :=
  e.1.read a = some t ∧ e.2.read a = some t

theorem aligned_models (ns xs strict o a ts) :
    Models ns xs strict o a ts ↔
      (∀ n ∈ ns, n.bindings.Holds (a n.id) ∧ Holds strict o (a n.id) n.contract.formula) ∧
        List.Forall₂ (aligned a) ts xs :=
  and_congr Iff.rfl (aligned_iff (R := aligned a))

/-- Combining two sets of wires keeps one fixed assignment per declaration. -/
theorem models_append (ns xs ys strict o a ts) :
    Models ns (xs ++ ys) strict o a ts ↔
      ∃ us vs, ts = us ++ vs ∧ Models ns xs strict o a us ∧ Models ns ys strict o a vs := by
  simp only [aligned_models, aligned_append]
  constructor
  · rintro ⟨ok, us, vs, rfl, left, right⟩
    exact ⟨us, vs, rfl, ⟨ok, left⟩, ok, right⟩
  · rintro ⟨us, vs, rfl, ⟨ok, left⟩, _, right⟩
    exact ⟨ok, us, vs, rfl, left, right⟩

#print axioms models_append

end Wiring

namespace Composition

#print axioms Joint.comp_assoc
#print axioms Joint.identity_comp
#print axioms Joint.comp_identity
#print axioms Joint.Preserves.comp
#print axioms Joint.commit_comp_iff
#print axioms Choice.requires_mono
#print axioms Choice.requires_comp
#print axioms Choice.precondition_comp
#print axioms Choice.comp_assoc
#print axioms Choice.identity_comp
#print axioms Choice.comp_identity
#print axioms Choice.preserves_iff
#print axioms Choice.Preserves.comp

end Composition
end Essence
