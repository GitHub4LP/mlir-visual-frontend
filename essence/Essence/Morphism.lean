module

public import Essence.Morphism.Core
public import Essence.Morphism.Signature
public import Essence.Morphism.DRR
public import Essence.Morphism.Rewrite
public import Essence.Morphism.Abstraction
public import Essence.Morphism.Nesting
public import Essence.Morphism.Diagnostics
public import Essence.Morphism.Legality
public import Essence.Morphism.Inline
public import Essence.Morphism.Specialization
public import Essence.Morphism.CFGEquiv
public import Essence.Morphism.CFGEscape
public import Essence.Morphism.CFGDominance
public import Essence.Morphism.Convert
public import Essence.Morphism.Routing

/-!
# MLIR Essence — Unified `Graph ⇄ Graph` Morphism Algebra (`Morphism.lean`)

Thin umbrella module re-exporting:
- `Essence.Morphism.Core`: `PropTransform`, `GraphRewrite`, `TypeConverter`, `GraphMorphism` algebra
- `Essence.Morphism.DRR`: guarded lowering of declarative patterns to root rewrites
- `Essence.Morphism.Rewrite`: hygienic remapping, nested-region/DAG matcher, `runGreedyRewrites` + DCE
- `Essence.Morphism.{Instantiation,Abstraction,Substitution,Nesting}`: schema use and nested substitution
- `Essence.Morphism.{SSA,Port,Aliasing,Redirect}`: simultaneous use redirection, constraints and effect targets
- `Essence.Morphism.{Visibility,Diagnostics}`: output visibility and WF preservation
- `Essence.Morphism.{Properties,Occurrence,Specialization}`: property binding and contextual reuse
- `Essence.Morphism.{Binding,Renaming,Splice}`: physical bindings and single-block formula equivalence
- `Essence.Morphism.{Exit,Continuation,CFGSplice,CFGEquiv,CFGEscape,CFGDominance}`: exit obligations and multi-block equivalence
- `Essence.Morphism.Inline`: recursive expansion of graph definitions and concrete type recovery
- `Essence.Morphism.Legality`: value-domain inference, `DynamicallyLegal`, cast cancellation, morphism splicing
- `Essence.Morphism.Transfer`: ordered signature providers and typed cast redirects
- `Essence.Morphism.Convert`: `1:1`/`1:N` function/module/`scf`/`cf` conversion and transactional `runDialectConversion`

All metatheorems depend solely on standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

public section

namespace Essence

/-- Compose the formula guarantees of two checked rules. The same assignment
    to the middle graph witnesses both links, even when the rules observe
    different ports. This does not assert that a driver can find either step. -/
theorem checkGraphMorphism_compose (a b : GraphMorphism)
    (mid : a.rhs = b.lhs) (rounds : a.rounds = b.rounds)
    (ha : (checkGraphMorphism a).verdict = .accept)
    (hb : (checkGraphMorphism b).verdict = .accept) :
    (deriveComposite a.lhs a.rounds).schema.formula.Transfers
      (deriveComposite b.rhs b.rounds).schema.formula (Relation.Comp a.agrees b.agrees) id := by
  have first := checkGraphMorphism_transfers a ha
  rw [mid, rounds] at first
  rw [rounds]
  exact first.comp (checkGraphMorphism_transfers b hb) fun _ σ _ r s => ⟨σ, r, s⟩

-- Axiom audit for Morphism.lean (all must depend ONLY on [propext, Classical.choice, Quot.sound])
#print axioms inferIntermediateTypes_fresh
#print axioms mapHygienicVal_private
#print axioms instantiateAliases_map
#print axioms IRNode.aliases_iff
#print axioms Inline.inputKey
#print axioms Inline.realizes
#print axioms Inline.splice_values
#print axioms Inline.Realizes.splice_formula
#print axioms Inline.bindResults_normalized
#print axioms Inline.Renaming.formula
#print axioms Inline.Renaming.flat_formula
#print axioms Inline.Realizes.push
#print axioms Inline.Fresh.push
#print axioms Inline.pull
#print axioms Inline.checkTransfer_sound
#print axioms Inline.checkExits_restore
#print axioms Inline.checkExits_equiv
#print axioms Inline.cfgExits_equiv
#print axioms Inline.splitCFG_connections
#print axioms Inline.splitCFG_checks
#print axioms Inline.splitCFG_forwarding
#print axioms Inline.splitCFG_types
#print axioms Inline.splitCFG_layout
#print axioms Inline.splitCFG_nodes
#print axioms Inline.splitCFG_blocks
#print axioms Inline.splitCFG_escape_edges
#print axioms Inline.CFGSplice.connections
#print axioms Inline.CFGSplice.returns
#print axioms Inline.CFGSplice.escape_edges
#print axioms Inline.CFGSplice.paths
#print axioms Inline.CFGSplice.escaping
#print axioms Inline.CFGSplice.formula
#print axioms Inline.CFGSplice.dominates
#print axioms Inline.CFGSplice.dominance
#print axioms Inline.trim_sound
#print axioms Inline.Splice.equiv
#print axioms Inline.CFGExpansion.parts
#print axioms Inline.CFGExpansion.frame_equiv
#print axioms Inline.CFGExpansion.equiv
#print axioms Inline.CFGExpansion.use
#print axioms Inline.CFGExpansion.represented
#print axioms Inline.CFGUse.cover
#print axioms Inline.CFGUse.no_new_escapes
#print axioms Inline.CFGUse.paths_iff
#print axioms Inline.CFGUse.escaping_iff
#print axioms Inline.CFGUse.aliasing
#print axioms Inline.inferTypes_forced
#print axioms Inline.run_checked
#print axioms Inline.run_core_equiv
#print axioms Inline.run_context_equiv
#print axioms Inline.run_preserves_mechanisms
#print axioms DRR.compile_sound
#print axioms CompositeDef.instanceUnsat_sound
#print axioms CompositeDef.passesConstraints_spec
#print axioms Concrete.checkAt_sound
#print axioms Concrete.checkMatch_sound
#print axioms RewriteGuard.verdict_accept_iff
#print axioms rewriteRootAt_preserves_context
#print axioms redirectResults_boundary
#print axioms SSA.redirectResults_ssa
#print axioms SSA.doms
#print axioms SSA.region
#print axioms SSA.shape
#print axioms SSA.lookup
#print axioms SSA.dependencies
#print axioms SSA.closed
#print axioms SSA.typed
#print axioms SSA.yields
#print axioms SSA.successors
#print axioms SSA.formula
#print axioms SSA.linked_append
#print axioms SSA.regionEffects
#print axioms SSA.Paths.escape
#print axioms SSA.Paths.aliases
#print axioms SSA.Paths.escaping
#print axioms diagRegionL1_empty
#print axioms diagRegionStruct_iff
#print axioms checkGraphRewrite_core_sound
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
#print axioms Formula.Transfers.comp
#print axioms Formula.Transfers.restrict
#print axioms BoundaryContract.entails_iff_transfers
#print axioms BoundaryContract.projectPrivate_entails
#print axioms checkGraphMorphism_core_sound
#print axioms checkGraphMorphism_transfers
#print axioms checkGraphMorphism_signature
#print axioms checkGraphMorphism_compose
#print axioms checkGraphMorphism_sound
#print axioms checkGraphMorphism_tau
#print axioms checkGraphMorphism_verdict_reject_iff
#print axioms checkGraphMorphism_verdict_accept_valid
#print axioms checkGraphMorphism_effects_sound
#print axioms checkGraphMorphism_targetDomains_sound
#print axioms ExecutionTrace.record_accept_iff
#print axioms environment_abstraction
#print axioms Formula.congr_support
#print axioms BoundaryContract.Entails.attach
#print axioms BoundaryContract.Entails.frame
#print axioms BoundaryContract.Entails.prefixed
#print axioms BoundaryContract.Hygienic.join
#print axioms Env.under_surjective
#print axioms Formula.prefixVars_spec
#print axioms CompositeDef.derived_contractOn
#print axioms IRNode.bound_groups
#print axioms IRNode.BoundTo.elements
#print axioms BlockContext.abstraction
#print axioms IRNode.instantiate
#print axioms IRNode.bindingFormula_regions
#print axioms BlockContext.LocalRefines.of_schema
#print axioms BlockContext.SameDefinitions.of_eq
#print axioms BlockContext.qualified_eq
#print axioms RegionContext.lift
#print axioms RegionContext.captures
#print axioms RegionContext.effects
#print axioms CompositeDef.delegation_empty
#print axioms BlockContext.forwarding_eq
#print axioms BlockContext.split_formula
#print axioms BlockContext.captures_mono
#print axioms BlockContext.lookup_eq
#print axioms BlockContext.symbols_mono
#print axioms BlockContext.LocalRefines.redirect
#print axioms BlockContext.EffectRefines.redirect
#print axioms BlockContext.redirected_substitution
#print axioms BlockContext.bypass
#print axioms BlockContext.context_refines
#print axioms BlockContext.escapes_mono
#print axioms BlockContext.effects_mono
#print axioms BlockContext.Wiring.of_reads
#print axioms BlockContext.Wiring.dominance
#print axioms BlockContext.Wiring.retain
#print axioms BlockContext.WellPlaced.redirect
#print axioms BlockContext.WellPlaced.outputs
#print axioms BlockContext.WellPlaced.diagnose
#print axioms BlockContext.diagnosed_substitution
#print axioms BlockContext.WellPlaced.preserves
#print axioms BlockContext.substitution
#print axioms CompositeDef.ContextRefines.derived
#print axioms BlockContext.environment_mono
#print axioms BlockContext.environment_refines
#print axioms CompositeDef.ContextRefines.environment
#print axioms CompositeDef.ContextRefines.refl
#print axioms CompositeDef.ContextRefines.trans
#print axioms CompositeDef.contextRefines_of_entails
#print axioms CompositeDef.contextVerdict_sound
#print axioms applyGraphRewrite_sound
#print axioms applyGraphRewrite_context
#print axioms runGreedyRewrites_sound
#print axioms runGreedyRewrites_no_new_contradiction
#print axioms runGreedyRewrites_context
#print axioms runGreedyRewrites_effects
#print axioms runGreedyRewrites_converged_no_matches
#print axioms TypeConverterSpec.induceBoundary_id
#print axioms BoundaryMorphism.toTau_identity_relEquiv
#print axioms runDialectConversion_sound
#print axioms runDialectConversion_contract
#print axioms isNodeEffectivelyPure_iff
#print axioms OpSchema.matchesDeclaration_sound
#print axioms matchSingleNode_checked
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
#print axioms matchTypeConversionMany_sound
#print axioms runDialectConversion_transactional_sound
#print axioms runDialectConversion_wf_preserved
#print axioms applyPropTransforms_sound
#print axioms applyPropTransform_composeAffine_sound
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
#print axioms castRedirectVerdict_accept_sound
#print axioms CastRedirects.resolve_append
#print axioms castContext_check_sound
#print axioms runDialectConversion_redirects
#print axioms runDialectConversion_signature
#print axioms isDeadPureEligible_iff
#print axioms BlockContext.Wiring.of_dead
#print axioms BlockContext.erase_dead
#print axioms runGreedyRewrites_status_converged_iff
#print axioms runGreedyRewrites_blocked_not_converged
#print axioms runDialectConversion_status_converged_sound


end Essence
