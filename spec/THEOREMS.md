# Lean 4 Metatheorem Classification Index (`#print axioms` Audit)

> **Axiom Audit**: Every theorem below is audited by `#print axioms` (`0` `sorryAx`; all depend strictly on standard Lean 4 axioms `[propext, Classical.choice, Quot.sound]`).
>
> **Guarantee Scope (Tier 1 Only)**: Every theorem below proves a **model-internal** property of the Essence Lean 4 formalization (`Term`, `Constraint`, `IR`, `OpSchema`, `CompositeDef`, `GraphRewrite`, `TypeConverter`, `TypeConverterSpec`, `GraphMorphism`).
> - **Import fidelity** (ODS/IR → Essence JSON) is **not** a Lean theorem — it is audited by `ImportStatus` (`exact` / `opaque_boundary` / `fallback`) with live source-side vs. emitted inventory reconciliation (`silentDrops = unaccountedCount`, `reconciled`) and LLVM MLIR 22 C++ differential tests.
> - **Runtime program semantic equivalence** (e.g. bitvector/tensor value preservation) is **explicitly out of scope** (`spec/REQUIREMENTS.md` §2.4).

---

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
| 8 | `synth_effects_escaping_preserved` | Core Metatheorem | Local-effect elimination preserves unknown effects and all escaping/non-local memory effects. |
| 9 | `synth_effects_all_local_noMemEffect` | Core Metatheorem | If all body effects target non-escaping local allocations, net effects simplify to `.known []`. |
| 10 | `synth_pure_iff` | Core Metatheorem | Synthesized `Pure = true` iff net effects are empty and effective speculatability is `.always`. |
| 11 | `synth_sameOperandsAndResultType_sound` | Core Metatheorem | Synthesized `SameOperandsAndResultType` implies all single operand/result ports are equal in every model. |
| 12 | `synth_inferableResultSlots_functional` | Core Metatheorem | Every slot in `inferableResultSlots` is functionally determined by operands/properties in every model. |
| 13 | `wellformedness_implies_L1_L3_L4_L5` | Core Metatheorem | A true `checkCompositeWF` implies L1 (SSA/dominance), Placement, L3 (segments), L4 (CFG/terminators), and L5 (symbols). |
| 14 | `diagnoseCompositeWF_sound` | Core Metatheorem | A true `wellFormed` implies `checkCompositeWF` and empty diagnostics. |
| 14b | `diagnoseCompositeWF_verdict_accept_iff` / `diagnoseCompositeWF_verdict_reject_iff` / `diagnoseCompositeWF_verdict_unknown_iff` | Core Metatheorem | Failed modeled checks reject. Otherwise unresolved boundary visibility or a nested or top-level opaque predicate gives `unknown`. All other cases accept. |
| 15 | `lookupSymbolPath_nested_private_hidden` | Core Metatheorem | Nested private symbols in inner symbol tables are invisible to outer symbol lookups (L3 visibility law). |
| 16 | `derived_node_preserves_L3` | Core Metatheorem | Replacing a composite body with a single derived-schema node preserves L3 symbol-scoping soundness. |
| 17 | `synth_bufferizable_no_external_effects` | Core Metatheorem | Synthesized `isBufferizable = true` implies zero escaping external memory effects. |
| 18 | `synth_destinationStyle_sound` | Core Metatheorem | Synthesized `isDestinationStyle = true` implies tail operand ports equal result ports in every model. |
| 19 | `synth_inferShapedType_sound` | Core Metatheorem | Synthesized `isInferShapedType = true` implies all result slots are functionally inferable. |

---

## 2. `Essence/Query.lean` — Subsumption, Refinement & Port Connectability

| # | Theorem | Depth | What It Proves (Model-Internal) |
| --- | --- | --- | --- |
| 20 | `termCSubsumes_sound` | Core Metatheorem | Structural `TermConstraint` subsumption is semantically sound under all environments `ρ`. |
| 21 | `portDomainRefines_sound` | Core Metatheorem | Witness-producing `portDomainRefines` implies semantic domain containment under all models of `core`. |
| 22 | `portDomainRefines_termWitness_sound` | Core Metatheorem | Term-variable witness substitution in `portDomainRefines` preserves `satTermC` for all models. |
| 23 | `coreImpliesTermEq_sound` | Core Metatheorem | Syntactic `coreImpliesTermEq = true` implies semantic equality `ρ.tVal v₁ = ρ.tVal v₂` in every model. |
| 24 | `checkSchemaRefinement_pure_sound` | Core Metatheorem | Schema refinement `s₂ ⊑ s₁` preserves or strengthens `Pure`. |
| 25 | `checkSchemaRefinement_effects_sound` | Core Metatheorem | Schema refinement `s₂ ⊑ s₁` prevents introducing new escaping/unknown effects. |
| 26 | `checkSchemaRefinement_iso_sound` | Core Metatheorem | Schema refinement `s₂ ⊑ s₁` preserves or strengthens `IsolatedFromAbove`. |
| 27 | `checkSchemaRefinement_crossPortEq_sound` | Core Metatheorem | Every cross-port equality required by refined schema `s₂` holds in every model of `s₁`. |
| 28 | `checkPortConnectable_unsat_sound` | Core Metatheorem | When `checkPortConnectable` rejects two single ports, no model can connect them. |
| 29 | `checkPortConnectable_single_to_range_unsat_sound` | Core Metatheorem | When `checkPortConnectable` rejects a single-to-variadic connection, no model can connect them. |
| 30 | `Formula.verdict_accept_iff` / `Formula.verdict_reject_iff` / `Formula.verdict_append` / `Formula.refines3_of_core_and_opaques` | Core Metatheorem | Exact three-valued `Formula.verdict` characterization and compositional `Verdict.Refines3` refinement from core entailment + opaque containment. |
| 31 | `checkSchemaRefinement_verdict_accept_sound` / `checkSchemaRefinement_verdict_reject_iff` | Core Metatheorem | `.accept` implies `refines = true` and every opaque predicate in the derived formula occurs in the user formula. `.reject` iff `refines = false`. |
| 32 | `checkPortConnectable_verdict_reject_iff` / `checkPortConnectable_verdict_accept_no_opaques` | Core Metatheorem | Three-valued `ConnectabilityReport.verdict` soundness: `.reject` iff `connectable = false`; `.accept` guarantees zero unmodeled opaque predicates on the connection. |

---

## 3. `Essence/Interface.lean` — Open Registries & Family 7 OpInterface Contracts

| # | Theorem | Depth | What It Proves (Model-Internal) |
| --- | --- | --- | --- |
| 30 | `builtinTensor_shaped_roundtrip` | Structural Helper | Builtin `tensor` roundtrips cleanly through `ShapedTypeCodec`. |
| 31 | `builtinMemRef_shaped_roundtrip` | Structural Helper | Builtin `memref` roundtrips cleanly through `ShapedTypeCodec`. |
| 32 | `builtinVector_shaped_roundtrip` | Structural Helper | Builtin `vector` roundtrips cleanly through `ShapedTypeCodec`. |
| 33 | `shapedRegistry_register_preserves_other` | Structural Helper | Registering a new shaped-type codec does not disturb existing dialect codecs. |
| 34 | `shapedRegistry_sameElementType_symm` | Core Metatheorem | `sameElementType` across open shaped-type codecs is symmetric. |
| 35 | `checkCallSiteMatchesCallee_sound` | Core Metatheorem | Valid `CallOpInterface`/`CallableOpInterface` check implies exact signature match and public/reachable visibility. |
| 36 | `checkCallSiteMatchesCallee_nested_private_rejected` | Core Metatheorem | Calls to nested private callables are rejected. |
| 37 | `checkNodeRegionBranchFlow_sound` | Core Metatheorem | Valid `RegionBranchOpInterface` check implies arity/type consistency along all region-branch edges. |
| 38 | `checkDestinationStyle_sound` | Core Metatheorem | Valid `DestinationStyleOpInterface` check implies `inits` count matches results. |
| 39 | `checkInPlaceBufferizable_sound` | Core Metatheorem | Valid `BufferizableOpInterface` check implies destination-style + no conflicting aliasing. |
| 40 | `checkOffsetSizeStride_sound` | Core Metatheorem | Valid `OffsetSizeAndStrideOpInterface` check implies static/dynamic count consistency. |
| 41 | `checkLoopLikeContract_sound` | Core Metatheorem | Valid `LoopLikeOpInterface` check implies `iter_args`, region block args, and results match. |
| 42 | `checkBranchForwarding_sound` | Core Metatheorem | Valid `BranchOpInterface` check implies forwarded operand counts match successor block arg counts. |
| 43 | `valueBound_satisfiable_bounds_ordered` | Core Metatheorem | Satisfiable `ValueBoundsOpInterface` interval guarantees `lo ≤ hi`. |
| 44 | `interfaceRegistry_register_preserves_other` | Structural Helper | Registering a new OpInterface contract does not disturb existing contracts. |
| 45 | `dataLayout_valid_alignment_le` | Core Metatheorem | Valid `DataLayout` entry satisfies `abiAlign ≤ prefAlign`. |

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
| 51 | `checkGraphRewrite_sound` | Core Metatheorem | Valid `GraphRewrite` guarantees both sides WF, preserves/strengthens `Pure` & `IsolatedFromAbove`, and preserves cross-port equalities. |
| 52 | `checkGraphRewrite_mutual_equiv` | Core Metatheorem | Bidirectional valid rewrites imply identical `Pure` and `IsolatedFromAbove` status. |
| 53 | `dce_pure_subgraph_sound` | Core Metatheorem | Eliminating an unused `Pure` subgraph (`Pure ⟹ ∅`) is a sound special case of `GraphRewrite`. |
| 54 | `nomem_conditional_not_pure` | Core Metatheorem | `NoMemoryEffect` + `ConditionallySpeculatable` is NOT `Pure` (cannot be blindly DCE'd/hoisted). |
| 55 | `isolatedFromAbove_zero_external_captures` | Core Metatheorem | `IsolatedFromAbove` composite has zero free external captures. |
| 56 | `TypeConverter.convertTypes_id` | Core Metatheorem | Identity `TypeConverter` acts as identity on type lists (functor identity law). |
| 57 | `TypeConverter.compose_id_left` | Core Metatheorem | Left identity law for `TypeConverter` composition. |
| 58 | `TypeConverter.compose_id_right` | Core Metatheorem | Right identity law for `TypeConverter` composition. |
| 59 | `TypeConverter.compose_assoc` | Core Metatheorem | Associativity law for `TypeConverter` composition (category law). |
| 60 | `TypeConverter.convertTypes_compose` | Core Metatheorem | Functoriality: `convertTypes (tc₂ ∘ tc₁) = convertTypes tc₂ ∘ convertTypes tc₁`. |
| 61 | `cancelEdgeCastPair_full_coverage` | Core Metatheorem | Under full conversion coverage, adjacent `UnrealizedConversionCast` bridges cancel pairwise. |
| 62 | `full_conversion_eliminates_all_casts` | Core Metatheorem | Full conversion eliminates 100% of `UnrealizedConversionCast` bridges across all edges. |
| 63 | `partial_conversion_preserves_boundary_cast` | Core Metatheorem | Partial conversion retains the exact boundary cast where converted and unconverted regions meet. |
| 64 | `graphMorphism_id_reduces_to_rewrite` | Core Metatheorem | `GraphMorphism` with `τ = id` reduces exactly to `GraphRewrite`. |
| 65 | `checkGraphMorphism_sound` | Core Metatheorem | Valid `GraphMorphism` certifies WF and preserves/strengthens `Pure` and `IsolatedFromAbove`. |
| 66 | `checkGraphMorphism_effects_sound` | Core Metatheorem | Valid `GraphMorphism` prevents introducing unauthorized escaping/unknown effects. |
| 67 | `checkGraphMorphism_targetDomains_sound` | Core Metatheorem | Valid `GraphMorphism` guarantees RHS ports lie semantically inside declared target domains in every model. |
| 68 | `applyGraphRewrite_sound` | Driver Guard Theorem | Successful `applyGraphRewrite` commits only certified rules and WF host IR. |
| 69 | `runGreedyRewrites_sound` | Driver Guard Theorem | `runGreedyRewrites` preserves global `checkCompositeWF` and rejects only rules failing `checkGraphRewrite`. |
| 70 | `runDialectConversion_sound` | Driver Guard Theorem | Successful `runDialectConversion` produces WF IR with zero remaining illegal ops. |
| 71 | `isNodeEffectivelyPure_iff` | Core Metatheorem | Recursive-purity predicate holds iff node + all nested regions are effect-free and `.always` speculatable. |
| 72 | `matchSingleNode_extends` | Structural Helper | Single-node pattern matching monotonically extends the SSA binding environment. |
| 73 | `matchNodeSubseq_only_skips_pure` | Core Metatheorem | Non-contiguous DAG pattern matcher skips ONLY recursively pure nodes (never reorders across side effects). |
| 74 | `inferHostValueDomains_sound` | Core Metatheorem | Value-domain inference over a host graph is sound for every derived port domain. |
| 75 | `evalDynamicPred_sound` | Core Metatheorem | `DynamicallyLegal` predicate evaluation is sound wrt inferred host value domains. |
| 76 | `fullConv_closed_world_sound` | Core Metatheorem | Under `mode = full`, every op in the output is explicitly legal (`Legal` or satisfied `DynamicallyLegal`). |
| 77 | `matchTypeConversion_sound` | Core Metatheorem | `TypeConversionRule` matching is sound wrt domain subsumption. |
| 78 | `runDialectConversion_transactional_sound` | Driver Guard Theorem | Under `mode = full`, `runDialectConversion` either succeeds with 0 illegal ops & 0 casts, or atomically rolls back to original host. |
| 79 | `runDialectConversion_wf_preserved` | Driver Guard Theorem | `runDialectConversion` unconditionally preserves global `checkCompositeWF` on success, partial conversion, or rollback. |
| 80 | `applyPropTransforms_sound` | Core Metatheorem | `PropTransform` list application preserves node-list length and updates only targeted property keys. |
| 81 | `applyPropTransform_composeAffine_sound` | Core Metatheorem | L7 `composeAffine` property transform produces an `AffineMap` semantically equal to `f ∘ g` on all integer inputs. |
| 82 | `convertModuleCallables_sound` | Core Metatheorem | Module-level `1:1` Callable/Call co-conversion preserves module structure and rewrites matching callables/calls consistently. |
| 83 | `convertModuleCallablesMany_sound` | Core Metatheorem | Module-level `1:N` Callable/Call co-conversion preserves module structure and unpacks signatures consistently. |
| 84 | `convertValGroupsManyByRules_groups_len` | Structural Helper | `1:N` value-group conversion preserves the number of operand/result groups. |
| 85 | `convertOneCfgBlockInList_preserves_blocks_len` | Structural Helper | `1:N` CFG block/branch conversion preserves block count in the enclosing region. |
| 86 | `context_plug_preserves_pure` | Core Metatheorem | **Algebraic outer-context composition**: plugging a purity-preserving `lhsNodes ↦ rhsNodes` into *any* `BlockContext` `C[·]` algebraically preserves `Pure` in `deriveComposite` without any runtime WF guard. |
| 87 | `context_plug_preserves_isolatedFromAbove` | Core Metatheorem | **Algebraic outer-context composition**: plugging a capture-free, definition-preserving `lhsNodes ↦ rhsNodes` into *any* `BlockContext` `C[·]` algebraically preserves `IsolatedFromAbove` in `deriveComposite`. |
| 88 | `context_plug_refines_mechanisms` | Core Metatheorem | **Unified outer-context refinement composition**: combines Theorems 86 & 87 for arbitrary outer contexts `C[LHS] ↦ C[RHS]`. |
| 89 | `context_plug_derive_accepts_mono` | Core Metatheorem | **Semantic formula-layer outer-context refinement**: chaining with Theorem 1 (`composite_inline_accepts_equiv`), local 3-valued formula refinement `nodesFormula lhs ⊢ nodesFormula rhs` algebraically implies every boundary assignment accepted by `deriveComposite C[lhs]` is accepted by `deriveComposite C[rhs]` (without any runtime WF guard). |
| 90 | `runGreedyRewrites_converged_no_matches` | Driver Guard Theorem | **Honest fixed-point convergence**: whenever `runGreedyRewrites` reports `converged = true`, zero matching certified rewrite or DCE candidates remain in `rep.host` (no false-positive convergence when a matched candidate fails global WF or fuel is exhausted). |
| 91 | `TypeConverterSpec.induceBoundary_id` | Core Metatheorem | **First-class `τ` identity law**: when `τ.rules = []` (`TypeConverterSpec.id`), `τ.induceBoundary` reduces identically to `BoundaryMorphism.identity`. |
| 92 | `context_plug_preserves_L3_deep` | Core Metatheorem | **Constructive L3 preservation**: plugging locally L3-valid `rhsNodes` into *any* outer `BlockContext` `C[·]` algebraically preserves deep recursive L3 segments without a runtime WF guard. |
| 93 | `context_plug_preserves_placement_deep` | Core Metatheorem | **Constructive Placement preservation**: plugging locally Placement-valid `rhsNodes` (`HasParent`/`HasAncestor`) into *any* outer `BlockContext` `C[·]` algebraically preserves deep Placement without a runtime WF guard. |
| 94 | `context_plug_preserves_L4_deep` | Core Metatheorem | **Constructive L4 preservation**: plugging terminator-preserving, mid-block-terminator-free `rhsNodes` into *any* outer `BlockContext` `C[·]` algebraically preserves deep L4 terminators and CFG successor arities. |
| 95 | `context_plug_preserves_L3_placement_L4` | Core Metatheorem | **Combined constructive structural WF**: unifies L3, Placement, and L4 preservation for arbitrary outer contexts `C[LHS] ↦ C[RHS]`. |
| 96 | `checkRegionWF_L1_scope_congr` / `context_plug_preserves_L1_ssaCFG` / `context_plug_preserves_L1_graphRegion` / `context_plug_preserves_L1` | Core Metatheorem | **Constructive multi-block L1 dominance preservation**: proves `checkRegionWF_L1` scope-membership congruence and algebraically preserves `checkRegionWF_L1` across arbitrary multi-block `ssaCFG` (including cyclic CFGs) and `graphRegion` contexts without any runtime WF guard. |
| 97 | `context_plug_preserves_L5_deep` / `context_plug_preserves_checkCompositeWF` | Core Metatheorem | **Full constructive outer-context WF preservation**: preserves deep L5 `SymbolTable` uniqueness and unifies L1 + L3 + Placement + L4 + L5 into a single constructive `checkCompositeWF (ctx.plug rhsNodes) = true` metatheorem. |
| 98 | `castRoundTripLegal_sound` | Core Metatheorem | **Round-trip cast legality**: whenever `castRoundTripLegal c1 c2 = true`, every typed outer port of `c1` and `c2` is semantically domain-compatible (`d1 ⊑ d2 ∨ d2 ⊑ d1`), blocking disjoint type-changing cast cancellation. |
| 99 | `isDeadPureEligible_false_of_token` | Core Metatheorem | **MLIR Token discipline**: any operation producing a token result is never eligible for pure DCE or constant folding. |
| 100 | `runGreedyRewrites_status_converged_iff` / `runGreedyRewrites_blocked_not_converged` | Driver Guard Theorem | **6-state honest rewrite status**: `status = .converged ↔ converged = true`; `.blocked`, `.skipped`, `.partialProgress`, and `.fuelExhausted` never report converged. |
| 101 | `runDialectConversion_status_converged_sound` | Driver Guard Theorem | **6-state honest conversion status**: `status = .converged` guarantees `converted = true`, `castFree = true`, deep WF, and full target legality (cast residue can never report converged). |
| 102 | `checkGraphRewrite_verdict_accept_sound` / `checkGraphRewrite_verdict_reject_iff` | Core Metatheorem | `.accept` implies `valid = true` and every RHS opaque predicate occurs in the LHS formula. `.reject` iff `valid = false`. |
| 103 | `checkGraphMorphism_verdict_reject_iff` / `checkGraphMorphism_verdict_accept_valid` | Core Metatheorem | `.accept` implies `valid = true`. `.reject` iff `valid = false`. |
| 104 | `evalDynamicPredVerdict_sound` | Core Metatheorem | Three-valued `DynamicallyLegal` evaluation (via `meetTermC_spec` semantic disjointness): `.accept` proves satisfaction, `.reject` proves violation, and overlapping/unconstrained domains honestly yield `.unknown`. |
| 105 | `satisfiesModeContract_sound` | Core Metatheorem | Honest Partial vs Full Dialect Conversion mode contract: `.full` requires `.accept` legality and zero unrealized casts; `.partialConv` rejects explicit `.reject` illegality while tolerating `.unknown` boundaries. |
| 106 | `domainAgreementVerdict_sound` / `callSiteCoConvVerdictNode_accept_sound` / `successorCoConvVerdictBlock_accept_sound` / `checkCoConversionObligations_accept_iff` / `checkCoConversionObligations_reject_iff` | Core Metatheorem | Unified three-valued Co-Conversion Obligations across call-sites, region-branch/loop yields, and CFG successors: `.accept` certifies exact arity and semantic domain refinement across every synchronized boundary; `.reject` certifies definite arity or disjoint-domain violation. |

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
