import Essence.Composition.Inference

/-! Composition of static assignments and guarantees. -/

namespace Essence

#print axioms Env.join_iff
#print axioms Formula.joint_append
#print axioms Formula.ExtEquiv.joint_eq
#print axioms Formula.derived_joint
#print axioms Formula.commit_of_determined
#print axioms derived_inference_commit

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
