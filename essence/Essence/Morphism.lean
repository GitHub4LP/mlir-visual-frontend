import Essence.Morphism.Core
import Essence.Morphism.Rewrite
import Essence.Morphism.Legality
import Essence.Morphism.Convert

/-!
# MLIR Essence — Unified `Graph ⇄ Graph` Morphism Algebra (`Morphism.lean`)

Thin umbrella module re-exporting:
- `Essence.Morphism.Core`: `PropTransform`, `GraphRewrite`, `TypeConverter`, `GraphMorphism` algebra
- `Essence.Morphism.Rewrite`: hygienic remapping, nested-region/DAG matcher, `runGreedyRewrites` + DCE
- `Essence.Morphism.Legality`: value-domain inference, `DynamicallyLegal`, cast cancellation, morphism splicing
- `Essence.Morphism.Convert`: `1:1`/`1:N` function/module/`scf`/`cf` conversion and transactional `runDialectConversion`

All metatheorems depend solely on standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

namespace Essence

-- Axiom audit for Morphism.lean (all must depend ONLY on [propext, Classical.choice, Quot.sound])
#print axioms checkGraphRewrite_sound
#print axioms checkGraphRewrite_verdict_accept_sound
#print axioms checkGraphRewrite_verdict_reject_iff
#print axioms checkGraphRewrite_mutual_equiv
#print axioms dce_pure_subgraph_sound
#print axioms nomem_conditional_not_pure
#print axioms isolatedFromAbove_zero_external_captures
#print axioms TypeConverter.convertTypes_id
#print axioms TypeConverter.compose_id_left
#print axioms TypeConverter.compose_id_right
#print axioms TypeConverter.compose_assoc
#print axioms TypeConverter.convertTypes_compose
#print axioms cancelEdgeCastPair_full_coverage
#print axioms full_conversion_eliminates_all_casts
#print axioms partial_conversion_preserves_boundary_cast
#print axioms graphMorphism_id_reduces_to_rewrite
#print axioms checkGraphMorphism_sound
#print axioms checkGraphMorphism_verdict_reject_iff
#print axioms checkGraphMorphism_verdict_accept_valid
#print axioms checkGraphMorphism_effects_sound
#print axioms checkGraphMorphism_targetDomains_sound
#print axioms ExecutionTrace.record_accept_iff
#print axioms applyGraphRewrite_sound
#print axioms runGreedyRewrites_sound
#print axioms runGreedyRewrites_converged_no_matches
#print axioms TypeConverterSpec.induceBoundary_id
#print axioms BoundaryMorphism.toTau_identity_relEquiv
#print axioms runDialectConversion_sound
#print axioms isNodeEffectivelyPure_iff
#print axioms matchSingleNode_extends
#print axioms matchNodeSubseq_only_skips_pure
#print axioms inferHostValueDomains_sound
#print axioms evalDynamicPred_sound
#print axioms evalDynamicPredVerdict_sound
#print axioms fullConv_closed_world_sound
#print axioms satisfiesModeContract_sound
#print axioms domainAgreementVerdict_sound
#print axioms callSiteCoConvVerdictNode_accept_sound
#print axioms successorCoConvVerdictBlock_accept_sound
#print axioms checkCoConversionObligations_accept_iff
#print axioms checkCoConversionObligations_reject_iff
#print axioms matchTypeConversion_sound
#print axioms runDialectConversion_transactional_sound
#print axioms runDialectConversion_wf_preserved
#print axioms applyPropTransforms_sound
#print axioms applyPropTransform_composeAffine_sound
#print axioms convertModuleCallables_sound
#print axioms convertModuleCallablesMany_sound
#print axioms convertValGroupsManyByRules_groups_len
#print axioms convertOneCfgBlockInList_preserves_blocks_len
#print axioms context_plug_preserves_pure
#print axioms context_plug_preserves_isolatedFromAbove
#print axioms context_plug_refines_mechanisms
#print axioms context_plug_derive_accepts_mono
#print axioms context_plug_preserves_L3_deep
#print axioms context_plug_preserves_placement_deep
#print axioms context_plug_preserves_L4_deep
#print axioms context_plug_preserves_L3_placement_L4
#print axioms checkRegionWF_L1_scope_congr
#print axioms context_plug_preserves_L1_ssaCFG
#print axioms context_plug_preserves_L1_graphRegion
#print axioms context_plug_preserves_L1
#print axioms context_plug_preserves_L1_singleBlock
#print axioms context_plug_preserves_L5_deep
#print axioms context_plug_preserves_checkCompositeWF
#print axioms castRoundTripLegal_sound
#print axioms isDeadPureEligible_false_of_token
#print axioms runGreedyRewrites_status_converged_iff
#print axioms runGreedyRewrites_blocked_not_converged
#print axioms runDialectConversion_status_converged_sound


end Essence
