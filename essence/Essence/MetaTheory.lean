module

public import Essence.Effects.Visibility
public import Essence.Formation
public import Essence.Unify
public import Essence.MetaTheory.Principal
public import Essence.MetaTheory.Scope
public import Essence.MetaTheory.Flow
public import Essence.MetaTheory.Aliasing
public import Essence.MetaTheory.Effects
public import Essence.MetaTheory.Signature

/-! Public metatheorems and their axiom audit. -/

public section

namespace Essence

#print axioms composite_inline_accepts_equiv
#print axioms composite_inline_rejects_equiv
#print axioms composite_inline_unknown_equiv
#print axioms principal_unsat_sound
#print axioms principal_signature_maximal
#print axioms synth_isolatedFromAbove_iff
#print axioms pending_symbol_no_fallback
#print axioms pending_symbol_wf_unknown
#print axioms synth_symbol_scoping_sound
#print axioms mem_computeEscapingValues_iff
#print axioms forwardingEq_iff
#print axioms returnBindings_iff
#print axioms mem_boundaryAliases_iff
#print axioms synth_alias_escape
#print axioms forwardingOrigin_path
#print axioms closeForwarding_sound
#print axioms CompositeDef.forwarding_subset
#print axioms CompositeDef.escaping_origin
#print axioms synth_element_forwarding
#print axioms synth_forwarding
#print axioms synth_effects_unknown_preserved
#print axioms synth_effects_escaping_preserved
#print axioms synth_effects_all_local_noMemEffect
#print axioms synth_pure_iff
#print axioms synth_sameOperandsAndResultType_sound
#print axioms synth_inferableResultSlot_at
#print axioms synth_inferableResultSlots_functional
#print axioms wellformedness_implies_L1_L3_L4_L5
#print axioms checkCompositeWF_uniqueSSA
#print axioms checkCompositeWF_uniqueOwners
#print axioms synth_delegated_bindings
#print axioms diagnoseCompositeWF_bad_binding
#print axioms diagnoseCompositeWF_sound
#print axioms diagnoseCompositeWF_verdict_accept_iff
#print axioms diagnoseCompositeWF_environment
#print axioms diagnoseCompositeWF_verdict_reject_iff
#print axioms diagnoseCompositeWF_verdict_unknown_iff
#print axioms lookupSymbolPath_nested_private_hidden
#print axioms derived_node_preserves_L3
#print axioms synth_interface_declarations_unknown
#print axioms synth_bufferizable_no_external_effects
#print axioms synth_destinationStyle_sound
#print axioms synth_inferShapedType_sound

end Essence
