module

public import Essence.Query.Assignment
public import Essence.Query.Connection
public import Essence.Query.Construction
public import Essence.Query.Refinement

/-! Public query API and theorem audit. -/

public section

namespace Essence

#print axioms portDomainRefines_sound
#print axioms portDomainRefines_termWitness_sound
#print axioms jointPortCheck_sound
#print axioms coreImpliesTermEq_sound
#print axioms checkSchemaRefinement_pure_sound
#print axioms checkSchemaRefinement_effects_sound
#print axioms checkSchemaRefinement_symbols
#print axioms checkSchemaRefinement_dependencies
#print axioms checkSchemaRefinement_aliases
#print axioms checkSchemaRefinement_bindings
#print axioms checkSchemaRefinement_forwarding
#print axioms checkSchemaRefinement_escape
#print axioms checkSchemaRefinement_iso_sound
#print axioms checkSchemaRefinement_crossPortEq_sound
#print axioms Formula.verdict_accept_iff
#print axioms Formula.verdict_reject_iff
#print axioms Formula.verdict_append
#print axioms Formula.refines3_of_core_and_opaques
#print axioms BoundaryContract.coreEntails_on
#print axioms BoundaryContract.fillGroups_entails
#print axioms BoundaryContract.compare_open
#print axioms BoundaryContract.check_accept
#print axioms BoundaryContract.check_reject
#print axioms checkSchemaRefinement_core_sound
#print axioms checkSchemaRefinement_signature
#print axioms checkSchemaRefinement_verdict_accept_sound
#print axioms checkSchemaRefinement_verdict_reject_iff
#print axioms incompatibleResidues_sound

end Essence
