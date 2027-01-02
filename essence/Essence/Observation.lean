module

public import Essence.Observation.Causes
public import Essence.Observation.Export
public import Essence.Observation.Transport
public import Essence.Observation.Body

/-! Symbolic observations with explicit local premises. -/

public section

namespace Essence.Observation

#print axioms Contract.eval_comp
#print axioms Contract.comp_assoc
#print axioms Contract.Transports.comp
#print axioms Evidence.valid_discharge
#print axioms Alternative.enabled_subst
#print axioms Laws.holds_extend
#print axioms Laws.holds_add_guarded
#print axioms Laws.holds_add
#print axioms Laws.transport_sound
#print axioms Laws.explain_sound
#print axioms Laws.proves_sound
#print axioms Contract.explain_sound
#print axioms Contract.publish_sound
#print axioms Contract.corresponds_sound
#print axioms Contract.free_iff
#print axioms Wiring.bind_sound
#print axioms Summary.derive_sound
#print axioms Summary.instantiate_preserves
#print axioms Library.declare_preserves
#print axioms Library.define_sound
#print axioms Preserves.derive
#print axioms Summary.derive_congr
#print axioms Library.provide_sound
#print axioms Summary.instance_positions
#print axioms Summary.constraints_exact
#print axioms Rewire.check_accept
#print axioms Rewire.check_reject
#print axioms Rewire.PreservesAt.comp
#print axioms Rewire.sound
#print axioms Rewire.verdict_accept
#print axioms Rewire.Transfers.joint

end Essence.Observation
