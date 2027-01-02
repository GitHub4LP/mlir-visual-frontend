# Lean theorem index

These proofs concern the supplied model. Audit them with `#print axioms` under the [verification rules](REQUIREMENTS.md). Check [import fidelity](MODEL_AUDIT.md) independently. Runtime equivalence is outside scope.

## Composition

[`Formula.ExtEquiv.of_update`](../essence/Essence/Constraints/Elimination.lean) preserves boundary acceptance and rejection under an assignment update that preserves public values, fixes every core solution and commutes with both judgments. Equalities entailed by the core justify eliminating hidden terms, ranges and integers.

The [symbolic observation audit](../essence/Essence/Observation.lean) covers substitution and relational transport. `Wiring.bind_sound` compares derived terms with direct evaluation of the same SSA wiring. `Contract.corresponds_sound` checks output equations under local premises. `Contract.free_iff` gives completeness without extra equations.

`Contract.explain_sound` proves the returned conditions sufficient. `Evidence.valid_discharge` requires evidence for each removed premise. `Contract.publish_sound` justifies adding the conditional equation to a local theory under its symbol binding.

`Laws.transport_sound` lowers a tuple law to equations under the same premises. `Library.define_sound` identifies the provider at a new use. `Preserves.derive` carries earlier successful derivations through environment extension.

[`Publication.publish_sound` and `reuse`](../essence/Essence/Observation/Publication.lean) check round-trip identity and compare local definition with loading its export. When the caller's other bindings agree, both yield the same summary or failure and the same dependencies at re-export. This assumes successful binding in each library. It does not prove expansion equivalence.

[`Rewire.verdict_accept`](../essence/Essence/Observation/Rewire.lean) combines type transfer with the selected equations. `PreservesAt.comp` composes the judgments. [`Rewire.Transfers.joint`](../essence/Essence/Observation/Transport.lean) lifts the result to the accepted and possible tuples of the instantiated schemas before canonicalization.

[`TermProjection`](../essence/Essence/Constraints/Projection.lean) pairs each field selection with a proof of its inverse image. [`Selection.common_iff_pairwise`](../essence/Essence/Constraints/Selection.lean) relates sharing to equality for functional reads. [`Formula.accepts_sharing` and `rejects_sharing`](../essence/Essence/Constraints/Shared.lean) characterize hiding the witness for every oracle. [`Formula.anchor_exact`](../essence/Essence/Constraints/Quantify.lean) characterizes when comparisons against the first selection preserve both judgments.

[`PositionBinding.facts_iff` and `lift_exact`](../essence/Essence/Constraints/Positions.lean) relate a fixed partition to its position variables and check when ordered selections factor through whole groups. This law concerns the observed partition. Reuse at other sizes retains a method premise. `projected_iff` characterizes the slot projection of a supplied storage bound.

[`Rows.positions_complete`](../essence/Essence/Term/Partition.lean) accounts for the ordered selection. [`align_iff`, `atIndex_exact` and `make_map`](../essence/Essence/Term/Rows.lean) give column lengths, cells and commutation with value substitution. [`exposeRows_iff`](../essence/Essence/Constraints/Rows.lean) preserves all assignments when replacing grouped relations by their rows.

[`GroupRelation.joint_iff`](../essence/Essence/Constraints/Agreement.lean) constructs the common partial observation for symmetric pairwise checks. [`append_iff` and `conflictsWithGroups_sound`](../essence/Essence/Constraints/Groups.lean) cover concatenation and refutation with incomplete assignments. [`equalities_sound`](../essence/Essence/Constraints/Consequences.lean) derives exact equalities when the projections act as identity.

[`determinesReplacement_sound` and `uniformOnSource_sound`](../essence/Essence/Contract/Determination.lean) transfer result facts to a deterministic replacement on the admitted source inputs. [`coversRelation_sound`](../essence/Essence/Contract/Relations.lean) reuses comparisons under proved argument equalities.

[`fieldsOrSelf_iff`](../essence/Essence/Constraints/Fields.lean) specifies the open identity branch. [`atLeast_iff`](../essence/Essence/Constraints/Arity.lean) characterizes a minimum count after hiding the length variables.

[`TermTest.compare_iff`](../essence/Essence/Term/Constraint.lean) specifies a local measurement. [`satTermC_intersectAll`](../essence/Essence/Unify/Conjunction.lean) and [`normalize_iff`](../essence/Essence/Unify/Refine.lean) preserve satisfaction inside a branch. A [builder](../essence/Essence/Contract/Builder.lean) reconstructs hidden terms under retained field requirements. [`pickDom_iff`](../essence/Essence/Morphism/Legality.lean) combines requirements on one value.

[`PropertySlot.links_iff` and `pins_iff`](../essence/Essence/Property.lean) describe delegation and concrete field bindings. [`source_sound`](../essence/Essence/Constraints/Sources.lean) justifies result expressions over the supplied bindings. [`commit_inferredTerms`](../essence/Essence/Composition/Inference.lean) allows that result tuple to be fixed before composition.

[`Formula.compareOn_accept`](../essence/Essence/Contract/Projection.lean) certifies agreement on visible bindings. [`ExtEquiv.atOccurrence`](../essence/Essence/Morphism/Occurrence.lean) transports this agreement through a prefix and an independent frame. [`Specialization.splice`](../essence/Essence/Morphism/Specialization.lean) and [`Specialization.cfg`](../essence/Essence/Morphism/CFGEquiv.lean) apply it after binding properties. Both use [`Relay.Across.holds`](../essence/Essence/Morphism/Frame.lean) to preserve the caller's remaining obligations.

[`Binding.transport_comp`](../essence/Essence/Composition/Delegation.lean) composes partial changes of target while preserving the public slot order. [`specializeProperties_transport`](../essence/Essence/Morphism/Properties.lean) proves that restricting the definition to the exposed fields preserves every forwarding result. [`Renaming.forward_link`](../essence/Essence/Morphism/Specialization.lean) relates the two link equations under the actual call binding and a fresh copy of the owner.

The [axiom audit](../essence/Essence/Composition.lean) lists the proofs behind the [composition laws](FOUNDATIONS.md). `Formula.derived_joint` factors a derived signature through the shared bindings. `Joint.Preserves.comp` and `Choice.Preserves.comp` lift distinct replacement conditions through a sequence. `Joint.commit_comp_iff` characterizes safe early commitment. `derived_inference_commit` applies it to reported result types.

---

[Path tests](../essence/Essence/Scope.lean) characterize both decisions over all completions. [`UseEnvironment.completion_iff` and `check_bind`](../essence/Essence/Environment/Completion.lean) use a common suffix across all queries. `CompositeDef.environment_at_site` relates checking the original body to checking its free requirements. `sitePremises_sound` checks schema refinement with the listed assumptions added to the source.

[Region transfers](../essence/Essence/Flow/Routing.lean) preserve arity and commute with separate maps on uses and definitions. [`expand_read` and `expand_sound`](../essence/Essence/Flow/Expansion.lean) transport selections through ordered splits with equal widths per pair. [`routed_types` and `routed_domains`](../essence/Essence/Morphism/Routing.lean) relate precise edges to type equations and domain inclusion. Native route discovery remains a separate assumption.

[`checkGraphRewrite_site_viable`](../essence/Essence/Morphism/RewriteContract.lean) requires both complete graphs to pass formation without a detected contradiction before a rule can carry placement premises. [`sitePremises_sound`](../essence/Essence/Morphism/Template.lean) checks refinement under those premises.

[`Exposure.compose`](../essence/Essence/Effects/Exposure.lean) composes finite reachability relations. [`CompositeDef.reuse_visibility`](../essence/Essence/Effects/Visibility.lean) equates a query on exported positions with reaching the local target from those positions. Ownership needs separate agreement across exits.

[`derive_formation`](../essence/Essence/Formation.lean) recovers formation from intrinsic validity and a schema under any site environment. [`derive_providers`](../essence/Essence/Unify/Providers.lean) preserves the ordered calls' providers. [`OpaquePred.witness_iff`](../essence/Essence/Constraints/Realization.lean) quantifies typed arguments without changing existing reads.

[`Formula.mapVars_spec`](../essence/Essence/Constraints/Renaming.lean) transports core and oracle reads along any variable map. [`VarId.export_inj`](../essence/Essence/Constraints/Names.lean) separates all names in scope. [`derive_declaration` and `expected_map`](../essence/Essence/Unify/Declaration.lean) recover the formula and deferred signature tests under one assignment.

[`derive_public_core`](../essence/Essence/Unify/Publication.lean) proves that publishing port laws preserves every core assignment for well-formed definitions. [`Summary.recover`](../essence/Essence/Observation/Summary.lean) recovers the original external formula semantics and site verdict from an observation entry.

[`Wiring.bind_perm`](../essence/Essence/Observation/Wiring.lean) preserves result expressions and pending reads under any node permutation with fixed providers and field bindings. [`bind_evidence`](../essence/Essence/Observation/Causes.lean) computes the least sets of known positions and propagated obligations. [`feedback_iff`](../essence/Essence/Observation/Feedback.lean) identifies reachable cycles.

[`Wiring.known_output`](../essence/Essence/Observation/Completion.lean) fixes every known result under arbitrary assignments to unmodeled positions. [`Rewire.PreservesAt.agree`](../essence/Essence/Observation/Rewire.lean) equates actual selected results for independent completions on both sides.

[`TypeSource.compose`](../essence/Essence/Constraints/Substitution.lean) preserves partial evaluation. [`Summary.realize`](../essence/Essence/Observation/Body.lean) recovers the grouped body witness and its interpreted outputs from a possible or accepted summary assignment. [`Rewire.joint_assignment`](../essence/Essence/Observation/Joint.lean) uses one target witness for formula transfer and selected results under the stated laws and premises.

[`Pattern.match_iff`](../essence/Essence/Observation/Pattern.lean) characterizes exact instances when the left side binds all variables. [`compile_iff`](../essence/Essence/Observation/Declaration.lean) relates each clause to evaluating its declared calls. [`Clause.apply_sound`](../essence/Essence/Observation/Equations.lean) substitutes into both the equation and its premises.

## Proof-Depth Legend

| Tag | Meaning |
| --- | --- |
| **Core Metatheorem** | Proves a universal semantic, algebraic, or compositional law over arbitrary dialects/graphs without appealing to a runtime WF guard. |
| **Driver Guard Theorem** | Proves that an executable driver (`applyGraphRewrite`, `runGreedyRewrites`, `runDialectConversion`) only commits states certified by its kernel checker / transactional rollback. |
| **Structural Helper** | Proves a foundational combinator, roundtrip, registry isolation, or structural-length invariant used by higher layers. |

---

## 1. `Essence/MetaTheory.lean` — Derivation, Inlining Equivalence & Mechanism Synthesis

| # | Theorem | Depth | What It Proves (Model-Internal) |
| --- | --- | --- | --- |
| 1 | `composite_inline_accepts_equiv` | Core Metatheorem | 3-valued `ExistsAccepts` equivalence between a composite op's derived principal schema and its fully inlined body. |
| 2 | `composite_inline_rejects_equiv` | Core Metatheorem | 3-valued `AllReject` equivalence between derived principal schema and inlined body. |
| 3 | `composite_inline_unknown_equiv` | Core Metatheorem | 3-valued `Unknown` (opaque boundary) equivalence between derived principal schema and inlined body. |
| 4 | `principal_unsat_sound` | Core Metatheorem | Whenever `deriveComposite` flags `unsat = true`, no oracle and no environment satisfies the inlined body. |
| 5 | `principal_signature_maximal` | Core Metatheorem | Every model of the inlined body satisfies every projected port domain, inter-port equality, `IntVar` bound, and transitive order. |
| 6 | `synth_isolatedFromAbove_iff` | Core Metatheorem | Synthesized `IsolatedFromAbove = true` iff the body has zero free external captures. |
| 7 | `synth_symbol_scoping_sound` | Core Metatheorem | Synthesized `SymbolMech` faithfully propagates `isSymbolTable` and exact unresolved symbol uses. |
| 7a | `pending_symbol_no_fallback` / `pending_symbol_wf_unknown` | Core Metatheorem | An enclosing table cannot discharge an inner pending lookup. For a structurally valid host this forces unknown WF. |
| 8 | `synth_effects_unknown_preserved` / `synth_effects_escaping_preserved` | Core Metatheorem | Unknown effects stay unknown. Every effect on an escaping or nonlocal provider survives boundary projection. |
| 8a | `mem_computeEscapingValues_iff` / `mem_boundaryAliases_iff` | Core Metatheorem | Escape closure equals backward reachability. Slot aliases start at the boundary and corresponding positions of every return. |
| 8a.0 | `CompositeBoundary.pins_iff` / `typeEvidence_sound` / `CompositeDef.types_at_exits` | Core Metatheorem | Concrete types follow from satisfied boundary requirements. Output constraints apply at the same position on every return. |
| 8a.1 | `forwardingEq_iff` / `returnBindings_iff` | Core Metatheorem | Each return must have the same ordered list of types as the boundary, including its length. |
| 8b | `synth_alias_escape` | Core Metatheorem | A derived path propagates escape through the corresponding positions or fallback slots under arbitrary host edges. |
| 8c | `forwardingOrigin_path` / `closeForwarding_sound` / `CompositeDef.forwarding_subset` / `.escaping_origin` / `synth_forwarding` / `synth_element_forwarding` | Core Metatheorem | A newly resolved block argument has a common reachable provider across incoming edges. Exact slot and element bindings trace escape paths and agree across all returns. |
| 9 | `synth_effects_all_local_noMemEffect` | Core Metatheorem | If all body effects target non-escaping local allocations, net effects simplify to `.known []`. |
| 10 | `synth_pure_iff` | Core Metatheorem | Synthesized `Pure = true` iff net effects are empty and effective speculatability is `.always`. |
| 11 | `synth_sameOperandsAndResultType_sound` | Core Metatheorem | The derived `sameOperandsAndResultType` flag implies exact equality of all single operand and result types in every model. |
| 12 | `synth_inferableResultSlot_at` / `synth_inferableResultSlots_functional` | Core Metatheorem | Each reported index selects an actual result whose type agrees across models with the same operand types. |
| 13 | `wellformedness_implies_L1_L3_L4_L5` / `checkCompositeWF_uniqueSSA` / `checkCompositeWF_uniqueOwners` | Core Metatheorem | Structural WF implies unique node IDs and SSA definitions across nested regions, unambiguous input bindings, dominance, isolation, placement, L3 segments, L4 terminators and L5 symbols. |
| 14 | `diagnoseCompositeWF_sound` | Core Metatheorem | A true `wellFormed` implies `checkCompositeWF` and empty diagnostics. |
| 14b | `diagnoseCompositeWF_verdict_accept_iff` / `diagnoseCompositeWF_verdict_reject_iff` / `diagnoseCompositeWF_verdict_unknown_iff` | Core Metatheorem | Failed modeled checks reject. Unresolved visibility, delegated links and opaque obligations prevent acceptance. |
| 14c | `synth_delegated_bindings` / `diagnoseCompositeWF_bad_binding` | Core Metatheorem | A single internal witness realizes every projected property and range equality. A binding resolution error rejects WF. |
| 14d | `diagnoseCompositeWF_environment` | Core Metatheorem | Accepted WF discharges every static environment requirement at the use site. |
| 15 | `lookupSymbolPath_nested_private_hidden` | Core Metatheorem | Nested private symbols in inner symbol tables are invisible to outer symbol lookups (L3 visibility law). |
| 16 | `derived_node_preserves_L3` | Core Metatheorem | Replacing a composite body with a single derived-schema node preserves L3 symbol-scoping soundness. |
| 17 | `synth_bufferizable_no_external_effects` | Core Metatheorem | Synthesized `isBufferizable = true` implies zero escaping external memory effects. |
| 18 | `synth_destinationStyle_sound` | Core Metatheorem | Synthesized `isDestinationStyle = true` implies tail operand ports equal result ports in every model. |
| 19 | `synth_inferShapedType_sound` | Core Metatheorem | The compatibility flag implies a nonempty result list with as many inferred slots as results. |
| 19a | `synth_interface_declarations_unknown` | Core Metatheorem | The three synthesis flags confer no positive declaration evidence. |

---

## 2. `Essence/Query.lean` — Subsumption, Refinement & Port Connectability

| # | Theorem | Depth | What It Proves (Model-Internal) |
| --- | --- | --- | --- |
| 20 | `termCSubsumes_sound` / `termCSubsumes_fixed_iff` | Core Metatheorem | Inclusion holds in every environment. The check is complete for an inhabited source with a recovered fixed value and a closed target. |
| 21 | `portDomainRefines_sound` | Core Metatheorem | Witness-producing `portDomainRefines` implies semantic domain containment under all models of `core`. |
| 22 | `portDomainRefines_termWitness_sound` | Core Metatheorem | Term-variable witness substitution in `portDomainRefines` preserves `satTermC` for all models. |
| 22a | `jointPortCheck_sound` | Core Metatheorem | One environment satisfies every successful port check simultaneously and respects the certified integer bounds. |
| 23 | `Equations.linked_iff` / `coreImpliesTermEq_sound` | Core Metatheorem | The executable closure computes Mathlib's `Relation.EqvGen` on explicit equations. Linked terms agree in every model. |
| 24 | `checkSchemaRefinement_pure_sound` | Core Metatheorem | Schema refinement `s₂ ⊑ s₁` preserves or strengthens `Pure`. |
| 25 | `checkSchemaRefinement_effects_sound` | Core Metatheorem | The claimed effect set covers the implementation's effects. |
| 25a | `checkSchemaRefinement_aliases` / `checkSchemaRefinement_escape` / `checkSchemaRefinement_bindings` / `checkSchemaRefinement_forwarding` | Core Metatheorem | Refinement retains promised forwarding and cannot add possible aliases. At equal SSA bindings, replacement cannot expand escape through arbitrary surrounding edges. |
| 25b | `checkSchemaRefinement_symbols` | Core Metatheorem | Refinement introduces no new symbol requirement, including scope, operation and signature. |
| 25c | `checkSchemaRefinement_dependencies` | Core Metatheorem | Refinement introduces no new interface or layout requirement. |
| 26 | `checkSchemaRefinement_iso_sound` | Core Metatheorem | Schema refinement `s₂ ⊑ s₁` preserves or strengthens `IsolatedFromAbove`. |
| 27 | `checkSchemaRefinement_crossPortEq_sound` | Core Metatheorem | Every cross-port equality required by refined schema `s₂` holds in every model of `s₁`. |
| 28 | `Wiring.models_iff` / `Wiring.models_append` | Core Metatheorem | The formula has exactly the joint solutions of the occurrences and links. Concatenating links retains one assignment per occurrence. |
| 29 | `Connection.prepared` / `Connection.rejected` | Core Metatheorem | Preparation resolves each endpoint in order and requires one source per operand position. At an admissible site, rejection of a prepared question excludes every joint solution. |
| 29a | `Wiring.chooseShapes_sound` / `Wiring.assembleGraph_sound` / `Wiring.Incidence.check_iff` | Core Metatheorem | Chosen widths use one checked model. The emitted graph realizes the input partition, requested links and ordered outputs. |
| 29b | `readTerm_of_eq` / `IRNode.readField_sound` / `SymbolUseSpec.map_read` | Core Metatheorem | A forced value propagates through explicit equations. Deferred reads retain their meaning through renaming. |
| 29c | `Schedule.linearize_iff` / `Inline.sequence_preserves` | Core Metatheorem | A linearization exists exactly when the readiness and fixed-order conditions admit a permutation. The node formula preserves acceptance and non-rejection at a fixed scope. |
| 29d | `bindRows_iff` / `BodySignature.specialize` / `ModuleSignature.realize_sound` | Core Metatheorem | A known field specializes the shared signature equations. A realized tuple satisfies the target domains and every supplied row. |
| 29e | `Enclose.Convention.transfer_sound` / `Enclose.bound_iff` | Driver Guard Theorem | The inserted return carries the entire tuple without effects. The symbol check reads back the chosen name and ordered signature across all returns. |
| 29f | `TermPath.equalities_sound` / `Inline.solve_forced` / `Enclose.Member.read_forced` | Core Metatheorem | Coincident projections imply equality. Every SSA type recovered from the joint normalized formula holds in each original model. |
| 29g | `Enclose.run_checked` / `link_sound` / `Report.Checked.model` | Driver Guard Theorem | A returned table passes structural and direct call checks. Acceptance gives one model of the assembled program for all oracles. |
| 29h | `Enclose.attach_identity` / `tableBody_attach` | Structural Helper | Reattaching a region under a fresh node ID preserves the owner's optional symbol name, visibility and operation name. |
| 29i | `Enclose.bindFields_other` | Core Metatheorem | Rebinding the exposed fields leaves every other property and storage type unchanged. |
| 29j | `Wiring.assembleNested_sound` / `realized_iff` / `Body.matches_iff` | Driver Guard Theorem | The placed tree realizes the incidence, child membership and ordered returns. Structural validation and the native validity of the routing premise are separate. |
| 29k | `PortLayout.extent_iff` / `requireExtent_iff` / `Wiring.entryPin_iff` | Core Metatheorem | A demanded flat index needs enough total width. A typed block argument reads a particular entry position. |
| 29l | `Wiring.Jump.forward_sound` | Core Metatheorem | A selected successor group is exactly the recorded flat operand slice. Its target, compatibility mode and produced prefix are preserved. |
| 29m | `sumOf_iff` / `Aggregate.fact_sound` / `Subdivision.requires_iff` | Core Metatheorem | Summation needs one measured value per member. Encoded counts sum to the outer width. |
| 29n | `Rows.resegment_read` / `Subdivision.image_read` / `updated_fields` / `resize_values` | Core Metatheorem | Transport preserves the concatenation of the images in each subdivision and the flat operand sequence. |
| 30 | `Formula.verdict_accept_iff` / `Formula.verdict_reject_iff` / `Formula.verdict_append` / `Formula.refines3_of_core_and_opaques` | Core Metatheorem | Exact three-valued `Formula.verdict` characterization and compositional `Verdict.Refines3` refinement from core entailment + opaque containment. |
| 30a | `Formula.transfer_iff_calls` / `BoundaryContract.entails_iff_calls` | Core Metatheorem | Universal oracle transfer is equivalent to core implication and inclusion of actual requests under the same witness. |
| 30b | `rangeTuples_sound` / `BoundaryContract.assumptions_iff` / `sameCall_sound` / `compare_open` | Core Metatheorem | Joint assumptions preserve assignments. Reconstructed ranges and proved equal arguments preserve calls. Adding unmatched requests as premises suffices for the proposed transfer. |
| 31 | `checkSchemaRefinement_verdict_accept_sound` / `checkSchemaRefinement_verdict_reject_iff` | Core Metatheorem | Acceptance implies refinement and boundary entailment. Rejection requires a structural violation or a refuted contract. |
| 31a | `BoundaryContract.check_accept` / `BoundaryContract.check_reject` | Core Metatheorem | At equal boundary observations, acceptance transfers forward and rejection backward for every opaque oracle. A negative check refutes this implication. |
| 31b | `checkSchemaRefinement_core_sound` / `BoundaryContract.coreEntails_on` | Core Metatheorem | Core models transfer at identical ports, ranges and retained named signatures. The shared signature observation permits projection, repetition and permutation. |
| 31c | `BoundaryContract.fillGroups_entails` | Structural Helper | Constructing a private range from its length and ordered terms preserves all original obligations, including repeated reads and opaque dependencies. |
| 31d | `Formula.Transfers.comp` / `Formula.Transfers.restrict` / `BoundaryContract.entails_iff_transfers` | Core Metatheorem | Transfers compose through one shared assignment and specialize to families of oracle interpretations. Equality of observations recovers ordinary implication. |
| 31e | `BoundaryContract.projectPrivate_entails` | Structural Helper | Eliminated private terms and groups can be reconstructed from the remaining assignment. |
| 31f | `PortSlot.laws_iff` / `laws_of_binding` / `OpSchema.withPortLaws_iff` / `withPortLaws_idem` | Core Metatheorem | Declaration elaboration enforces singleton size and agreement of scalar and range views. Legal wiring entails these equations. Repeating elaboration preserves the schema. |
| 31f.1 | `PortLayout.split_iff` / `OpSchema.withWidths_iff` / `lengthFacts_sound` | Core Metatheorem | Certified groups preserve order and multiplicity. Width clauses express legal partitions with private integer witnesses. An indexed read implies a strict lower bound on length. |
| 31g | `SlotGroup.decode` / `checkSchemaRefinement_signature` / `SignatureRefines.trans` | Core Metatheorem | One witness preserves the ordered slot observations and retained signatures through successive refinements. |
| 32 | `checkPortConnectable_verdict_reject_iff` / `checkWiring_accept_no_opaques` | Core Metatheorem | Rejection rules out compatibility. Acceptance leaves no opaque predicates. |
| 32a | `canonicalize_modelVerdict_accept` / `checkWiring_accept` | Core Metatheorem | An accepted model check supplies a model of the original formula for every oracle. All wire types are witnessed together. |
| 32b | `incompatibleResidues_sound` | Core Metatheorem | Inconsistent integer residues rule out a model of the equality. |
| 32b.1 | `Formula.extEquiv_iff_realizes` / `published_realizes` | Core Metatheorem | Conditional instances characterize formula observations and survive publication, including deferred reads. |
| 32b.2 | `constructible_witness` / `Connection.witness_models` / `OpSchema.instantiate_witness` | Core Metatheorem | A reported example extends to one common model under its stated requests. |
| 32b.3 | `BoundaryContract.counterexample_sound` / `solve_reject` | Core Metatheorem | A checked source observation refutes refinement when no assignment of the target can realize all the same public values. |
| 32c | `checkPortConnectable_environment` | Core Metatheorem | Both endpoints of an accepted connection satisfy their static requirements in one environment. |

---

## 3. `Essence/Environment.lean` and `Essence/Interface.lean` — Open Registries & Family 7 OpInterface Contracts

| # | Theorem | Depth | What It Proves (Model-Internal) |
| --- | --- | --- | --- |
| 30 | `builtinTensor_shaped_roundtrip` | Structural Helper | Builtin `tensor` roundtrips cleanly through `ShapedTypeCodec`. |
| 31 | `builtinMemRef_shaped_roundtrip` | Structural Helper | Builtin `memref` roundtrips cleanly through `ShapedTypeCodec`. |
| 32 | `builtinVector_shaped_roundtrip` | Structural Helper | Builtin `vector` roundtrips cleanly through `ShapedTypeCodec`. |
| 33 | `shapedRegistry_register_preserves_other` | Structural Helper | Registering a new shaped-type codec does not disturb existing dialect codecs. |
| 34 | `shapedRegistry_sameElementType_symm` | Core Metatheorem | `sameElementType` across open shaped-type codecs is symmetric. |
| 35 | `checkCallSiteMatchesCallee_sound` | Core Metatheorem | The exact-type check implies visible lookup and equal types. A call interface alone supplies no type equality. |
| 35a | `FunctionSig.requires_iff` / `Forwarded.bind_iff` / `SymbolMech.bindArguments_map` | Core Metatheorem | A signature reads the ordered input and output families in one assignment. Type-preserving renaming preserves each selected binding. |
| 36 | `checkCallSiteMatchesCallee_nested_private_rejected` | Core Metatheorem | Calls to nested private callables are rejected. |
| 37 | `checkNodeRegionBranchFlow_sound` | Core Metatheorem | The legacy checker covers its declared whole-range edges. See the position-based transfer laws above. |
| 38 | `checkDestinationStyle_sound` | Core Metatheorem | Valid `DestinationStyleOpInterface` check implies `inits` count matches results. |
| 39 | `checkInPlaceBufferizable_sound` | Core Metatheorem | Valid `BufferizableOpInterface` check implies destination-style + no conflicting aliasing. |
| 40 | `checkOffsetSizeStride_sound` | Core Metatheorem | Valid `OffsetSizeAndStrideOpInterface` check implies static/dynamic count consistency. |
| 41 | `checkLoopLikeContract_sound` | Core Metatheorem | Valid `LoopLikeOpInterface` check implies `iter_args`, region block args, and results match. |
| 42 | `checkBranchForwarding_sound` | Core Metatheorem | Valid `BranchOpInterface` check implies forwarded operand counts match successor block arg counts. |
| 43 | `valueBound_satisfiable_bounds_ordered` | Core Metatheorem | Satisfiable `ValueBoundsOpInterface` interval guarantees `lo ≤ hi`. |
| 44 | `interfaceRegistry_register_preserves_other` | Structural Helper | Registering a new OpInterface contract does not disturb existing contracts. |
| 45 | `dataLayout_valid_alignment_le` | Core Metatheorem | Valid `DataLayout` entry satisfies `abiAlign ≤ prefAlign`. |
| 45a | `OpInterfaces.method_accept_iff` / `OpInterfaces.register_other` | Core Metatheorem | A method requires a nonempty deciding tier with unanimous evidence. Unrelated registrations cannot affect the lookup. |
| 45b | `EnvironmentUse.unresolved_scope` / `UseEnvironment.check_mono` | Core Metatheorem | Missing layout scopes stay unknown. Removing requirements preserves acceptance forward and rejection backward. |

---

## 4. `Essence/Affine.lean` — L7 Affine Algebra

| # | Theorem | Depth | What It Proves (Model-Internal) |
| --- | --- | --- | --- |
| 46 | `IntExpr.eval_substMap` | Core Metatheorem | Simultaneous substitution commutes with integer-expression evaluation. |
| 47 | `affineMap_compose_eval` | Core Metatheorem | Composing two `AffineMap`s equals functional composition `(f ∘ g)(dims, syms)` for all integer inputs. |
| 48 | `affineMap_compose_results_len` | Structural Helper | `AffineMap.compose f g` preserves the result dimensionality of `f`. |
| 49 | `affineMap_eval_identity` | Core Metatheorem | Identity `AffineMap` evaluates to the identity vector on all inputs. |
| 50 | `checkIndexingMapsRankConsistent_sound` | Core Metatheorem | Valid indexing-map rank check implies every map's dim count matches the iteration-space rank. |

---

## 5. `Essence/Morphism.lean` — Unified `Graph ⇄ Graph` Algebra, Rewriting & Conversion

| # | Theorem | Depth | What It Proves (Model-Internal) |
| --- | --- | --- | --- |
| 51 | `checkGraphRewrite_sound` / `checkGraphRewrite_core_sound` | Core Metatheorem | A valid rewrite preserves structural WF, purity, isolation, cross-port equalities and all satisfiable boundary instances of the modeled core. |
| 52 | `checkGraphRewrite_mutual_equiv` | Core Metatheorem | Bidirectional valid rewrites imply identical `Pure` and `IsolatedFromAbove` status. |
| 53 | `dce_pure_subgraph_sound` | Core Metatheorem | The subgraph test requires an external-use flag of `false`, empty synthesized effects and unconditional speculation. See 99a for deletion in a host. |
| 54 | `nomem_conditional_not_pure` | Core Metatheorem | `NoMemoryEffect` + `ConditionallySpeculatable` is NOT `Pure` (cannot be blindly DCE'd/hoisted). |
| 55 | `isolatedFromAbove_zero_external_captures` | Core Metatheorem | `IsolatedFromAbove` composite has zero free external captures. |
| 56 | `TypeConverter.convertTypes_id` | Core Metatheorem | Identity `TypeConverter` acts as identity on type lists (functor identity law). |
| 57 | `TypeConverter.compose_id_left` | Core Metatheorem | Left identity law for `TypeConverter` composition. |
| 58 | `TypeConverter.compose_id_right` | Core Metatheorem | Right identity law for `TypeConverter` composition. |
| 59 | `TypeConverter.compose_assoc` | Core Metatheorem | Associativity law for `TypeConverter` composition (category law). |
| 60 | `TypeConverter.convertTypes_compose` | Core Metatheorem | Functoriality: `convertTypes (tc₂ ∘ tc₁) = convertTypes tc₂ ∘ convertTypes tc₁`. |
| 61 | `cancelEdgeCastPair_full_coverage` | Core Metatheorem | Under full conversion coverage, adjacent `UnrealizedConversionCast` bridges cancel pairwise. |
| 62 | `full_conversion_eliminates_all_casts` | Core Metatheorem | In the abstract edge model, converting both endpoints with the same converter leaves no residual pairs. |
| 63 | `partial_conversion_preserves_boundary_cast` | Core Metatheorem | Partial conversion retains the exact boundary cast where converted and unconverted regions meet. |
| 64 | `graphMorphism_id_reduces_to_rewrite` | Core Metatheorem | `GraphMorphism` with `τ = id` reduces exactly to `GraphRewrite`. |
| 65 | `checkGraphMorphism_sound` / `checkGraphMorphism_tau` | Core Metatheorem | Validity implies WF and isolation preservation, plus purity preservation without effect or speculation relaxations. Non-identity mappings account for all ports and declare each creation once. |
| 65a | `checkGraphMorphism_core_sound` / `checkGraphMorphism_transfers` / `checkGraphMorphism_compose` | Core Metatheorem | Valid rules transfer core models on the retained boundary. Accepted rules transfer both formula decisions for every oracle and compose at the same intermediate graph and derivation depth. |
| 65b | `checkGraphMorphism_signature` | Core Metatheorem | The witness for the retained ports also preserves every property, region and successor group. |
| 66 | `checkGraphMorphism_effects_sound` | Core Metatheorem | Valid `GraphMorphism` prevents introducing unauthorized escaping/unknown effects. |
| 67 | `checkGraphMorphism_targetDomains_sound` | Core Metatheorem | Valid `GraphMorphism` guarantees RHS ports lie semantically inside declared target domains in every model. |
| 68 | `applyGraphRewrite_sound` | Driver Guard Theorem | Successful splicing requires a valid rule, WF and consistent instance checks. The original host bounds the new effects, speculation and aliases. |
| 68a | `CompositeDef.instanceUnsat_sound` / `CompositeDef.passesConstraints_spec` | Driver Guard Theorem | A detected contradiction excludes every accepting model. The guard checks both generic and pinned constraints. |
| 68b | `CompositeDef.ContextRefines.refl` / `.trans` / `CompositeDef.contextRefines_of_entails` / `CompositeDef.contextVerdict_sound` | Core Metatheorem | Accepted host checks preserve capture and symbol bounds and transfer acceptance forward and universal rejection backward under the same external assignment and oracle. This relation is reflexive and transitive. |
| 68c | `applyGraphRewrite_context` | Driver Guard Theorem | A returned replacement on an accepted path refines its actual host after substitution. |
| 68d | `CompositeDef.ContextRefines.environment` | Core Metatheorem | Both decided directions transfer for any shared symbol resolver and use environment. |
| 68e | `environment_abstraction` / `BlockContext.environment_mono` / `BlockContext.environment_refines` | Core Metatheorem | A closed use preserves the definition's static demands. Local inclusion lifts through arbitrary sibling nodes and blocks. |
| 69 | `runGreedyRewrites_sound` / `runGreedyRewrites_no_new_contradiction` | Driver Guard Theorem | A run preserves structural WF and absence of detected contradictions. Rejected rules fail generic checking. |
| 69a | `runGreedyRewrites_effects` | Driver Guard Theorem | Any run stays within the original host's effect and speculation bounds. A path judged `accept` also stays within its alias bound. |
| 69b | `runGreedyRewrites_context` | Driver Guard Theorem | An accepted greedy path preserves the original host’s alias bound and contextual refinement across all committed steps. |
| 70 | `runDialectConversion_sound` | Driver Guard Theorem | Successful execution produces WF IR that passes the target policy. |
| 70a | `runDialectConversion_contract` | Driver Guard Theorem | Execution success excludes detected contradictions and rejected legality or co-conversion. An accepted output contract also yields a model for every oracle and positive WF, legality and co-conversion judgments. |
| 70a.0 | `IndexedField.preserved_sound` / `expand_slice` / `nonempty_preserved` | Core Metatheorem | Each indexed annotation follows its own image. The sequence of non-neutral payloads is unchanged. |
| 70a.1 | `SignaturePlan.pinImage_spec` / `changed_has_source` / `matchesBoundary.transport` | Core Metatheorem | Every changed position contributes its ordered target domains. Scoped parameters survive regrouping and cast redirection. |
| 70b | `runDialectConversion_signature` | Driver Guard Theorem | The driver checks the entry, every exit, ordered transfers and public groups after redirects. Acceptance also requires τ on flat positions. |
| 70c | `runDialectConversion_redirects` | Driver Guard Theorem | An accepted path or cast sequence preserves SSA types in every model of the pre-cancellation instance. Rollback restores the host and clears transfers and generated types. |
| 71 | `isNodeEffectivelyPure_iff` | Core Metatheorem | Recursive-purity predicate holds iff node + all nested regions are effect-free and `.always` speculatable. |
| 72 | `matchSingleNode_extends` | Structural Helper | Single-node pattern matching monotonically extends the SSA binding environment. |
| 72a | `OpSchema.matchesDeclaration_sound` / `matchSingleNode_checked` | Core Metatheorem | Matching checks the declaration and region count, preserves the contract, bounds aliases and extends the SSA bindings. |
| 73 | `matchNodeSubseq_only_skips_pure` | Core Metatheorem | Non-contiguous DAG pattern matcher skips ONLY recursively pure nodes (never reorders across side effects). |
| 74 | `inferHostValueDomains_sound` | Core Metatheorem | Value-domain inference over a host graph is sound for every derived port domain. |
| 75 | `evalDynamicPred_sound` | Core Metatheorem | `DynamicallyLegal` predicate evaluation is sound wrt inferred host value domains. |
| 76 | `fullConv_closed_world_sound` | Core Metatheorem | Under `mode = full`, every op in the output is explicitly legal (`Legal` or satisfied `DynamicallyLegal`). |
| 77 | `TypeConverterSpec.plan_sound` / `jointDomain_iff` | Core Metatheorem | Every replacement follows a declared rule covering the joint domain of that source position. |
| 78 | `runDialectConversion_transactional_sound` | Driver Guard Theorem | Atomic conversion either succeeds under the target policy or returns the original host with rollback recorded. |
| 79 | `runDialectConversion_wf_preserved` | Driver Guard Theorem | `runDialectConversion` unconditionally preserves global `checkCompositeWF` on success, partial conversion, or rollback. |
| 80 | `applyPropTransforms_sound` | Core Metatheorem | `PropTransform` list application preserves node-list length and updates only targeted property keys. |
| 81 | `applyPropTransform_composeAffine_sound` | Core Metatheorem | L7 `composeAffine` property transform produces an `AffineMap` semantically equal to `f ∘ g` on all integer inputs. |
| 82 | `runDialectConversion_module` / `runDialectConversion_covered` | Driver Guard Theorem | Committed changes preserve definition identity, visibility, exits and the selected positions of direct calls. Every declared use resolving to a changed definition has a direct action or a name-only check. |
| 83 | [`realized.read_exit` / `matchesBoundary.exports` / `select?_sound`](../essence/Essence/Morphism/SignatureEvidence.lean) | Core Metatheorem | Ordered selections survive expansion and redirection. Each public slice comes from the same source position in a representative row. |
| 84 | `convertValGroupsManyByRules_groups_len` | Structural Helper | `1:N` value-group conversion preserves the number of operand/result groups. |
| 85 | `convertOneCfgBlockInList_preserves_blocks_len` | Structural Helper | `1:N` CFG block/branch conversion preserves block count in the enclosing region. |
| 86 | `context_plug_preserves_pure` | Core Metatheorem | **Algebraic outer-context composition**: plugging a purity-preserving `lhsNodes ↦ rhsNodes` into *any* `BlockContext` `C[·]` algebraically preserves `Pure` in `deriveComposite` without any runtime WF guard. |
| 87 | `context_plug_preserves_isolatedFromAbove` | Core Metatheorem | **Algebraic outer-context composition**: plugging a capture-free, definition-preserving `lhsNodes ↦ rhsNodes` into *any* `BlockContext` `C[·]` algebraically preserves `IsolatedFromAbove` in `deriveComposite`. |
| 88 | `context_plug_refines_mechanisms` | Core Metatheorem | **Unified outer-context refinement composition**: combines Theorems 86 & 87 for arbitrary outer contexts `C[LHS] ↦ C[RHS]`. |
| 89 | `context_plug_derive_accepts_mono` | Core Metatheorem | Local formula implication preserves accepted boundary assignments when the splice preserves terminators, symbol definitions, delegated links and external variables. |
| 89a | `Formula.congr_support` / `BoundaryContract.Entails.frame` | Core Metatheorem | A replacement witness can use fresh names while preserving all frame reads, including opaque arguments, under every oracle. |
| 89b | `CompositeDef.delegation_empty` / `BlockContext.forwarding_eq` / `.split_formula` | Structural Helper | Closed boundaries with resolved outputs have no delegated links. A fixed forwarding list preserves CFG pairs. The host formula factors into the hole and frame for both decisions. |
| 89c | `BlockContext.captures_mono` / `.lookup_eq` / `.symbols_mono` | Core Metatheorem | Retaining bindings used by siblings bounds captures. Equal ordered entries, nested lookups and qualified signatures allow body edits while preserving symbol resolution. |
| 89d | `BlockContext.context_refines` / `CompositeDef.ContextRefines.derived` | Core Metatheorem | Local instantiated implication lifts through a hygienic block splice. Both directions of evidence survive independent canonicalization rounds. |
| 89e | `BlockContext.escapes_mono` / `.effects_mono` | Core Metatheorem | Local path coverage bounds host escape from arbitrary seeds. With raw effect inclusion, stable projections, retained allocations and speculation refinement, the host passes the effect guard. |
| 89f | `BlockContext.WellPlaced.preserves` / `.substitution` | Core Metatheorem | With no redirects, [local splice conditions](MODEL_AUDIT.md) imply structural WF, contextual refinement and the effect guard. Unread results may change. |
| 89g | `BoundaryContract.Entails.prefixed` / `.attach` / `IRNode.instantiate` / `BlockContext.LocalRefines.of_schema` | Core Metatheorem | A schema comparison and compatible actual bindings transfer both decisions under one oracle. Private witnesses may differ. Symbol and environment obligations remain separate. |
| 89g.1 | `Env.under_surjective` / `Formula.prefixVars_spec` / `BoundaryContract.Hygienic.join` / `CompositeDef.derived_contractOn` | Structural Helper | A hygienic use can join independent caller and definition witnesses that agree on the declared interface. |
| 89g.2 | [`OpSchema.Presents.published`](../essence/Essence/Morphism/Presentation.lean) / `IRNode.realize` / `IRNode.bound_groups` / `IRNode.BoundTo.elements` / `BlockContext.abstraction` | Core Metatheorem | For a matching declaration and legal, hygienic bindings, the host formula agrees with the joined witnesses on existential acceptance and universal rejection. Group types agree in order and select the definition’s element bindings. |
| 89h | `IRNode.bindingFormula_regions` / `RegionContext.lift` / `.captures` / `.effects` | Core Metatheorem | Each enclosing operation lifts the local rule, capture bound and effect bound under [explicit scope and flow conditions](MODEL_AUDIT.md). |
| 89i | `SSA.doms` / `.region` / `.shape` / `.lookup` / `.dependencies` | Core Metatheorem | Redirecting reads preserves CFG dominance, structural checks, symbol lookup and environment requirements. L1 requires fixed binders and available replacements. |
| 89j | `BlockContext.Wiring.of_reads` / `.dominance` / `.retain` / `WellPlaced.redirect` / `.outputs` | Core Metatheorem | Wiring and local placement preserve structural WF and output visibility under simultaneous redirection. With no redirects, wiring retains providers for sibling captures. |
| 89k | `diagRegionL1_empty` / `diagRegionStruct_iff` / `BlockContext.WellPlaced.diagnose` / `.diagnosed_substitution` | Core Metatheorem | Under local binding, dependency and diagnostic conditions, source acceptance implies target acceptance and target rejection implies source rejection. |
| 89l | `SSA.typed` / `.yields` / `.successors` / `.formula` / `.linked_append` / `BlockContext.LocalRefines.redirect` | Core Metatheorem | One witness for the redirect equations transfers both formula decisions across all reads, yields, CFG edges and exports under stable delegation. |
| 89m | `SSA.regionEffects` / `SSA.Paths.escape` / `.aliases` / `.escaping` / `BlockContext.EffectRefines.redirect` | Core Metatheorem | Source paths cover redirected escape and aliases. Raw effect transport and stable projections imply the strict host effect guard. |
| 89n | `SSA.closed` / `BlockContext.redirected_substitution` / `.bypass` | Core Metatheorem | L1 excludes free captures. The same map yields diagnostic, contextual and effect preservation under the [splice conditions](MODEL_AUDIT.md), including bypass of a pure node with live results. |
| 90 | `runGreedyRewrites_converged_no_matches` | Driver Guard Theorem | **Honest fixed-point convergence**: whenever `runGreedyRewrites` reports `converged = true`, zero matching certified rewrite or DCE candidates remain in `rep.host` (no false-positive convergence when a matched candidate fails global WF or fuel is exhausted). |
| 91 | `TypeConverterSpec.induceBoundary_id` | Core Metatheorem | **First-class `τ` identity law**: when `τ.rules = []` (`TypeConverterSpec.id`), `τ.induceBoundary` reduces identically to `BoundaryMorphism.identity`. |
| 92 | `context_plug_preserves_L3_deep` | Core Metatheorem | **Constructive L3 preservation**: plugging locally L3-valid `rhsNodes` into *any* outer `BlockContext` `C[·]` algebraically preserves deep recursive L3 segments without a runtime WF guard. |
| 93 | `context_plug_preserves_placement_deep` | Core Metatheorem | **Constructive Placement preservation**: plugging locally Placement-valid `rhsNodes` (`HasParent`/`HasAncestor`) into *any* outer `BlockContext` `C[·]` algebraically preserves deep Placement without a runtime WF guard. |
| 94 | `context_plug_preserves_L4_deep` | Core Metatheorem | **Constructive L4 preservation**: plugging terminator-preserving, mid-block-terminator-free `rhsNodes` into *any* outer `BlockContext` `C[·]` algebraically preserves deep L4 terminators and CFG successor arities. |
| 95 | `context_plug_preserves_L3_placement_L4` | Core Metatheorem | **Combined constructive structural WF**: unifies L3, Placement, and L4 preservation for arbitrary outer contexts `C[LHS] ↦ C[RHS]`. |
| 96 | `checkRegionWF_L1_scope_congr` / `context_plug_preserves_L1_ssaCFG` / `context_plug_preserves_L1_graphRegion` / `context_plug_preserves_L1` | Core Metatheorem | **Constructive multi-block L1 dominance preservation**: proves `checkRegionWF_L1` scope-membership congruence and algebraically preserves `checkRegionWF_L1` across arbitrary multi-block `ssaCFG` (including cyclic CFGs) and `graphRegion` contexts without any runtime WF guard. |
| 97 | `context_plug_preserves_L5_deep` / `context_plug_preserves_checkCompositeWF` | Core Metatheorem | Local checks preserve structural WF. Replacement definitions must be unique and disjoint from retained definitions and boundary inputs. |
| 98 | `castRoundTripLegal_sound` / `castRedirectVerdict_accept_sound` | Core Metatheorem | Round-trip legality compares declared domains. An accepted redirect separately entails every ordered endpoint type equation in every model of the checked core. |
| 98a | `castContext_check_sound` / `CastRedirects.resolve_append` | Core Metatheorem | Endpoint equalities lift from the canonical core to the original instance. Replaying concatenated redirects composes their actions in order. |
| 99 | `isDeadPureEligible_iff` / `OpSchema.withAccess_iff` | Core Metatheorem | Erasure requires an eligible operation and no retained result reads. Permissions constrain each selected occurrence. |
| 99a | `Producer.pending_sound` / `applyGraphRewrite_producers` | Driver Guard Theorem | A committed single-site rewrite preserves the defining occurrence of every protected read retained at the same site and position. |
| 99a | `BlockContext.Wiring.of_dead` / `.erase_dead` | Core Metatheorem | The driver’s deletion criterion supplies wiring and excludes symbol definitions. With matching region kinds and stable forwarding, effect projections and delegation, deletion preserves diagnostic WF, contextual refinement and the host effect guard. |
| 100 | `runGreedyRewrites_status_converged_iff` / `runGreedyRewrites_blocked_not_converged` | Driver Guard Theorem | **6-state honest rewrite status**: `status = .converged ↔ converged = true`; `.blocked`, `.skipped`, `.partialProgress`, and `.fuelExhausted` never report converged. |
| 101 | `runDialectConversion_status_converged_sound` | Driver Guard Theorem | Convergence guarantees execution success, no residual casts, deep WF and target policy compliance. The contract can remain unknown. |
| 102 | `checkGraphRewrite_verdict_accept_sound` / `checkGraphRewrite_verdict_reject_iff` | Core Metatheorem | Acceptance requires rule validity and full boundary entailment. Rejection requires a failed graph check or a negative refinement verdict. |
| 103 | `checkGraphMorphism_verdict_reject_iff` / `checkGraphMorphism_verdict_accept_valid` | Core Metatheorem | Acceptance requires validity. Identity boundaries inherit the rewrite verdict. Other boundaries use the conversion obligations. |
| 104 | `evalDynamicPredVerdict_sound` | Core Metatheorem | Three-valued `DynamicallyLegal` evaluation (via `meetTermC_spec` semantic disjointness): `.accept` proves satisfaction, `.reject` proves violation, and overlapping/unconstrained domains honestly yield `.unknown`. |
| 105 | `satisfiesModeContract_sound` | Core Metatheorem | Honest Partial vs Full Dialect Conversion mode contract: `.full` requires `.accept` legality and zero unrealized casts; `.partialConv` rejects explicit `.reject` illegality while tolerating `.unknown` boundaries. |
| 106 | `domainAgreementVerdict_sound` / `callSiteCoConvVerdictNode_accept_sound` / `successorCoConvVerdictBlock_accept_sound` / `checkCoConversionObligations_accept_iff` / `checkCoConversionObligations_reject_iff` | Core Metatheorem | Aggregate call, region and CFG verdicts. Accepted CFG edges resolve their targets, count produced arguments and satisfy domain inclusion for each forwarded pair. Unknown mappings and custom compatibility cannot certify inclusion. |
| 106a | `DRR.compile_sound` | Driver Guard Theorem | Successful lowering resolves every guard in order against the source bindings, excludes supplemental actions and native calls, and preserves benefit and root-only replacement. |
| 106b | `rewriteRootAt_preserves_context` / `redirectResults_boundary` / `SSA.redirectResults_ssa` | Core Metatheorem | Splicing preserves every node before and after the replaced root, including shared producers. One simultaneous substitution maps operands, nested reads, CFG arguments and exports while preserving inputs and definitions. |
| 106c | `Concrete.checkAt_sound` / `Concrete.checkMatch_sound` | Core Metatheorem | Both fragments admit core models agreeing on all selected SSA types. Full matching selects every participating value. Each redirect preserves its result type. |
| 106d | `RewriteGuard.verdict_accept_iff` | Core Metatheorem | A match satisfies the guard list exactly when every individual predicate evaluates to a known true result. |
| 106e | `TypeSource.build_sound` / `extract_sound` / `forced` / `determined` | Core Metatheorem | Assembly and projection preserve models for both constructors and ordered lists. `satTermC_product_reads` characterizes shared witnesses. Evaluating a derived expression on the public inputs recovers the same result in all models agreeing on those inputs. |
| 106f | `inferIntermediateTypes_fresh` | Core Metatheorem | Inferred type bindings cover the intermediate SSA definitions in order, without duplicates or shadowing existing type bindings. |
| 106f.1 | `TermConstraint.guard_includes` / `TermPath.merge_sound` / `paths_sound` | Core Metatheorem | A recovered read is defined and agrees with the bound term on every admitted branch. |
| 106f.1 | `mapHygienicVal_private` / `Inline.splice_values` | Core Metatheorem | At a fixed prefix, distinct unmapped IDs remain distinct. Recursive reads follow renaming then redirection. Definitions follow renaming alone. |
| 106f.2 | `Inline.realizes` / `Inline.Realizes.splice_formula` | Core Metatheorem | Under [local binding conditions](MODEL_AUDIT.md), single-block maps preserve group order, types and prior equations. Stable delegation and frame formulas reduce both expanded host judgments to the renamed nodes and frame. |
| 106f.3 | `Inline.bindResults_normalized` | Core Metatheorem | Fresh, distinct results preserve final providers when a later binding reroutes an earlier one. |
| 106f.4 | `Inline.Realizes.push` / `Inline.pull` / `Inline.Renaming.formula` | Core Metatheorem | Build private assignments in both directions. Renaming flat nodes preserves acceptance and rejection under the same opaque oracle. |
| 106f.5 | `Inline.Splice.equiv` | Core Metatheorem | [Open links](../essence/Essence/Morphism/Frame.lean) and SSA groups share a reconstructed assignment. Under the [single-block premises](MODEL_AUDIT.md), expansion preserves both boundary judgments. |
| 106f.6 | `Inline.checkTransfer_sound` / `Inline.trim_sound` | Driver Guard Theorem | Deleted returns forward the declared values and pass the exit checks. Checked transfers have empty effective effects, unconditional speculatability and no symbol or explicit provider dependencies. Placement is checked before removal. |
| 106f.7 | `Inline.checkExits_restore` / `Inline.cfgExits_equiv` | Core Metatheorem | A joint witness restores the removed exits for acceptance and non-rejection. Before branch insertion the retained formula agrees with the original at fixed boundary and exit types. |
| 106f.8 | `Inline.splitCFG_connections` / `Inline.splitCFG_checks` / `Inline.splitCFG_forwarding` | Core Metatheorem | Splitting a multi-block SSA CFG without entry predecessors adds the return links to both escape and equality relations. At matching SSA types, pending checks keep both arguments under renaming. At a bound call the equations recover the original CFG and return equations. |
| 106f.9 | `Inline.splitCFG_layout` / `Inline.CFGSplice.connections` / `.returns` / `.dominates` | Core Metatheorem | At a [separated insertion](MODEL_AUDIT.md), the suffix keeps its returns and the host gains exactly the fragment's successor facts, including unresolved checks. With fresh block IDs the call block dominates the body and continuation. |
| 106f.10 | `Inline.CFGSplice.factor` / `.formula` | Core Metatheorem | Separate the complete fragment from the caller with its final property bindings. Stable bindings recover the original frame. |
| 106f.11 | `Inline.CFGSplice.escape_edges` / `.escaping` | Core Metatheorem | Frame and fragment supply exactly the escape edges. Local path coverage between visible endpoints prevents new visible escapes, including across cycles. |
| 106f.12 | `Inline.Fresh.push` / `Inline.Renaming.flat_formula` | Core Metatheorem | Transport private witnesses through input substitution. Fixed successor ranges and pending flow predicates preserve their actual arguments under renaming. |
| 106f.13 | `Inline.splitCFG_types` / `splitCFG_arguments` / `canJoin_sound` | Core Metatheorem | The split adds exactly the continuation arguments. Their types must agree with all returns and admit forwarding. |
| 106f.13a | `Inline.dischargeIn_restore` / `CFGExpansion.parts` | Core Metatheorem | A joint witness restores deferred exits from the actual caller. The split isolates the new branch checks. |
| 106f.14 | `Inline.CFGExpansion.frame_equiv` / `Inline.checkExits_equiv` / `Inline.CFGExpansion.equiv` | Core Metatheorem | Under the [multi-block premises](MODEL_AUDIT.md), the original use and the frame without new branch nodes agree on both formula decisions. Joint recovery of branch witnesses extends this equivalence to the expanded host. |
| 106f.15 | `instantiateAliases_map` / `IRNode.aliases_iff` / `Inline.inputKey` | Core Metatheorem | Renaming preserves alias instantiation. Matching groups relate each alias to a path at the same result and input positions. Only formal inputs can be substituted. |
| 106f.16 | `Inline.splitCFG_blocks` / `Inline.splitCFG_escape_edges` / `Inline.CFGUse.cover` / `.no_new_escapes` | Core Metatheorem | The split contributes renamed edges and positional return links. With unambiguous inputs and [separate names](MODEL_AUDIT.md), every visible path through the fragment is covered by the call, including nested yields. |
| 106f.17 | `Inline.CFGExpansion.use` / `.represented` / `Inline.CFGSplice.paths` / `Inline.CFGUse.paths_iff` / `.escaping_iff` / `.aliasing` | Core Metatheorem | Exit evidence for each exported position suffices for both directions. The caller retains visible escape membership and identical slot and element alias lists. A representative tuple implies this evidence. |
| 106f.18 | `Inline.CFGSplice.dominance` | Core Metatheorem | Under the [splice and freshness conditions](MODEL_AUDIT.md), L1 on the caller and on the split fragment scoped to the actual operands implies L1 after insertion, including successor reads and nested captures. |
| 106g | `Inline.inferTypes_forced` | Core Metatheorem | Every recovered SSA type holds in every model of the instantiated constraint core, including the supplied type evidence. |
| 106h | `Inline.run_checked` | Driver Guard Theorem | A returned graph passes the forward and reverse rewrite checks and has unique SSA definitions. Concrete output has a type for every live value. |
| 106i | `Inline.run_preserves_mechanisms` / `Inline.run_core_equiv` | Driver Guard Theorem | Expansion preserves purity, isolation and exactly the boundary observations admitting a core model. Opaque obligations remain separate. |
| 106j | `Inline.run_context_equiv` | Driver Guard Theorem | An accepted expansion gives mutual contextual refinement between the submitted and returned hosts. |

---

## 6. `Essence/Dominance.lean` — CompCertSSA / MLIR CFG Path Dominance, Completeness, Cross-Region & Mathlib Lattice

| # | Theorem | Depth | What It Proves (Model-Internal) |
| --- | --- | --- | --- |
| 102 | `Speculatability.meet_eq_inf` | Core Metatheorem | `Speculatability.meet` coincides identically with Mathlib's `LinearOrder`/`BoundedOrder` lattice infimum `⊓` (`⊤ = .always`, `⊥ = .never`). |
| 103 | `BlockDominatesInSSACFG.refl` | Core Metatheorem | Every block dominates itself along all CFG paths in an `ssaCFG` region. |
| 104 | `BlockDominatesInSSACFG.trans` | Core Metatheorem | CFG path dominance in `ssaCFG` regions is transitive (forming a Mathlib `Preorder`). |
| 105 | `BlockDominatesInSSACFG.entry_dom` | Core Metatheorem | The region entry block dominates every block in an `ssaCFG` region. |
| 106 | `BlockDominatesInSSACFG.unreachable_dom` | Core Metatheorem | Every unreachable block is vacuously dominated by all blocks (matching MLIR / CompCertSSA / VeIR). |
| 107 | `CFGPath.toSimple_bounded` | Core Metatheorem | Every `CFGPath` (even in arbitrary cyclic CFGs with backedges) contains a `Nodup` simple subpath of length `≤ r.blocks.length` (via Mathlib `Finset.card_le_card`). |
| 108 | `computeDominators_sound` | Core Metatheorem | **Executable dataflow dominator soundness**: under unique block IDs, `blockDominates (computeDominators r) a b = true` implies mathematical `BlockDominatesInSSACFG r a b` along *every* CFG path from entry (including cyclic CFGs). |
| 108a | `computeDominators_exact` | Core Metatheorem | With unique block IDs, computed dominance between region blocks agrees with all paths from the entry, even with unreachable predecessors and cycles. |
| 109 | `computeDominators_complete` | Core Metatheorem | **Executable dataflow dominator completeness**: on reachable regions with unique block IDs, every mathematical dominator is found by `computeDominators`. |
| 110 | `computeDominators_iff` | Core Metatheorem | **Exact decision characterization**: on reachable regions with unique block IDs, `computeDominators` decides `BlockDominatesInSSACFG` iff. |
| 111 | `blockDominates_region_sound` | Core Metatheorem | Unified region-level dominance soundness bridging `computeDominators` to `BlockDominatesInRegion` for both `ssaCFG` and `graphRegion`. |
| 112 | `DominatesAcrossRegions.refl` | Core Metatheorem | Cross-region hierarchical dominance is reflexive for every block in a region. |
| 113 | `DominatesAcrossRegions.trans_ssaCFG_left` | Core Metatheorem | Cross-region hierarchical dominance composes transitively on the left with outer `ssaCFG` dominance (respecting `IsolatedFromAbove` barriers). |
| 114 | `checkBoundaryOutputVisibility_no_exit_unknown` / `checkBoundaryOutputVisibility_accept_sound` | Core Metatheorem | **Multi-exit boundary output visibility**: a region with zero exits yields `.unknown`, and `.accept` soundly implies the defining block dominates every exit block. |

---

## 7. `Essence/Verdict.lean` & `Essence/Tau.lean` — Three-Valued Kleene Logic, Two-Axis Exactness & First-Class Relational `τ`

| # | Theorem | Depth | What It Proves (Model-Internal) |
| --- | --- | --- | --- |
| 115 | `Verdict.and_comm` / `Verdict.and_assoc` / `Verdict.all_accept_iff` / `Verdict.all_reject_iff` | Core Metatheorem | Kleene three-valued conjunction algebraic laws and list-fold characterizations. |
| 115b | `Verdict.Refines3.refl` / `Verdict.Refines3.trans` / `Verdict.Refines3.and_mono` / `Verdict.Refines3.no_accept_of_reject` / `Verdict.Refines3.no_unknown_of_reject` | Core Metatheorem | Two-sided three-valued Kleene refinement preorder (`reject ≤ unknown ≤ accept` conservation laws) and monotonicity under conjunction. |
| 116 | `Verdict.consensus_conflict_unknown` | Core Metatheorem | Conflicting multi-channel claims (`accept` vs `reject`) always resolve to `.unknown` (never silently picked by order). |
| 117 | `Verdict.agree_accept_iff` / `Verdict.agree_reject_iff` | Core Metatheorem | Exact unanimity characterization over non-empty feasible binding sets. |
| 118 | `TwoAxisStatus.unknown_reason_fails_closed_on_declaration` / `TwoAxisStatus.overallTier_exact_iff` | Core Metatheorem | Unrecognized downgrade reasons fail closed onto the `declaration` axis; unqualified `.exact` holds iff BOTH `declarationExact` and `bodyModeled` hold. |
| 119 | `Tau.verdict_accept_iff` / `Tau.id_verdict_accept` / `BoundaryMorphism.toTau_identity_relEquiv` | Core Metatheorem | Exact semantic characterization of accepted relational boundary correspondences `τ` (`links`/`dropped`/`created`), with `BoundaryMorphism.identity.toTau` relationally equivalent to `Tau.id` and enforced inside `checkGraphMorphism`. |
| 120 | `Tau.compose_id_left` / `Tau.compose_id_right` / `Tau.compose_preserves_accept` / `Tau.compose_assoc` | Core Metatheorem | Relational composition of accepted boundary correspondences satisfies left/right identity, closure, and associativity up to `RelEquiv`. |
