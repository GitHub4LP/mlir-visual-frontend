# mlir-visual-frontend — MLIR Essence Metamodel

> **Requirements & Guardrails**: Read [`spec/REQUIREMENTS.md`](spec/REQUIREMENTS.md) first. This repository models the **essence of MLIR** (builtin & upstream dialects and above) in pure Lean 4 so MLIR ops, functions, and `Graph ⇄ Graph` transformations can be composed and reasoned about with mathematical confidence. It does **not** build UI/frontends, LLVM lowering/JIT, or per-op execution semantics.

A formally verified **MLIR Essence Metamodel** whose single source of truth is a pure **Lean 4 + Mathlib** kernel (`essence/`, 0 `sorryAx`), paired with a thin declarative **`eudsl-tblgen` → Essence** bridge (`bridge/`) that ingests real upstream LLVM MLIR `.td` dialects directly without duplicating any modeling or solving logic in Python.

## Core Design Principles (`spec/mlir-essence-v1.md`)

1. **Single Authoritative Lean 4 Kernel (No "Two Skins")**: All constraint canonicalization, principal-signature derivation, structural well-formedness checking (`L1–L8`), and 7-family mechanism synthesis live once in pure Lean 4 (`essence/Essence/`).
2. **Prove Universal Metatheorems Once (No Op-by-Op Verification)**: Instead of verifying operations one by one against ad-hoc test suites, four universal metatheorems are machine-checked once over all dialects, operations, and arbitrarily nested composite graphs.
3. **Unified Open Compile-Time Terms (`Term`)**: Builtin and dialect Types, Attributes, Properties, AffineMaps, and IntegerSets share one open parameterized representation `Term.ctor dialect name params`, eliminating hardcoded dialect enumerations.
4. **Seven Orthogonal Mechanism Families**: MLIR's C++ Traits and Interfaces collapse into 7 clean compositional families — **Placement**, **Flow**, **Symbol**, **Effect / Escape / Speculatability**, **Segment**, **Algebraic / Inference**, and **High-Level Interfaces** (`DestinationStyle`, `Bufferizable`, `InferShapedType`) — plus an explicit argument-bound **`OpaquePred`** 3-valued soundness boundary (`accept` / `reject` / `unknown`) for arbitrary C++ dialect verifiers.
5. **Exact Native/Composite Isomorphism (`OpDef = ⟨OpSchema, Option CompositeDef⟩`)**: Every derived composite operation produces the exact same `OpSchema` type as a native MLIR op imported from ODS, enabling arbitrary multi-level nesting (`builtin.module` → composite ops → native ops).

## Machine-Checked Universal Metatheorems (`MetaTheory.lean`, `Query.lean`, `Interface.lean`, `Affine.lean`, `Dominance.lean`, `Morphism.lean`)

Every `#print axioms` check depends solely on standard Lean axioms `[propext, Classical.choice, Quot.sound]` (zero `sorryAx`, zero custom axioms; full theorem-by-theorem proof-depth index in [`spec/THEOREMS.md`](spec/THEOREMS.md)):

1. **Theorem 1 — Composite/Inline Semantic Equivalence**: For every composite op, environment, and local opaque oracle, the derived signature agrees identically (`accepts`, `rejects`, and `unknown`) with the exact inlined body graph (`composite_inline_accepts_equiv`, `composite_inline_rejects_equiv`, `composite_inline_unknown_equiv`).
2. **Theorem 2 — Principal-Signature Soundness & Maximality**: Unsatisfiability (`principal_unsat_sound`), port-domain projections, inter-port equalities, transitive integer orders/bounds, and exact residual constraint retention are both sound and maximally precise (`principal_signature_maximal`).
3. **Theorem 3 — 7-Family Mechanism Synthesis Soundness**: Soundness/characterization of `IsolatedFromAbove` (`synth_isolatedFromAbove_iff`), multi-level `SymbolTable` scoping & nested private visibility isolation (`synth_symbol_scoping_sound`, `lookupSymbolPath_nested_private_hidden`), resource-scoped effect & aliasing escape conservation (`synth_effects_escaping_preserved`), local allocation elimination (`synth_effects_all_local_noMemEffect`), `Pure = NoMemoryEffect ∧ AlwaysSpeculatable` (`synth_pure_iff`), `SameOperandsAndResultType`, functional determinacy of reported result types (`synth_inferableResultSlot_at`), and Family 7 high-level interface synthesis (`synth_bufferizable_no_external_effects`, `synth_destinationStyle_sound`, `synth_inferShapedType_sound`).
4. **Theorem 4 — Deep Recursive Structural Laws & Diagnostics**: `diagnoseCompositeWF` / `checkCompositeWF` recursively enforces L1 (dominance & isolation), Placement (`HasParent` & `HasAncestor`), L3 (segment arity, `SameVariadic*Size`, `SingleBlock`), L4 (terminators, no mid-block terminators, successor block-arg counts, `RegionBranchTerminator`), and L5 (recursive `SymbolTable` uniqueness), with structured per-node/per-block diagnostics (`wellformedness_implies_L1_L3_L4_L5`, `diagnoseCompositeWF_sound`, `derived_node_preserves_L3`).
5. **Theorem 5 — Refinement and port connectability**. The boundary contract includes shared integer, term and range constraints. Generic refinement transfers the modeled core at unchanged boundary values. Full acceptance also preserves three-valued judgments for every opaque oracle. A positive connection verdict requires a common model of the original schemas and wire.
6. **First-Class Open Interfaces (`Essence/Interface.lean`)**: Open `ShapedTypeInterface` (`ExternalModel`), generic `InterfaceRegistry` (`DialectExtension` non-interference), `DataLayoutSpec` (`DLTI`), `Callable`/`Call` signature & private-visibility closure, `RegionBranch` flow closure, `DestinationStyleOpInterface` + `BufferizableOpInterface` in-place reuse safety, `OffsetSizeAndStrideOpInterface`, `LoopLikeOpInterface` + `BranchOpInterface`, and `InferShapedTypeOpInterface` / `ValueBoundsOpInterface`.
7. **Unified `Graph ⇄ Graph` Morphism Algebra & Executable Engines (`Essence/Morphism.lean`)**: Generalizes `Op ↔ Graph` into `GraphMorphism` driven by a single first-class `TypeConverterSpec` (`τ`, `TypeConverterSpec.induceBoundary_id`) spanning `checkGraphMorphism`, `runDialectConversion`, and `materializeBoundaryCast` (`1:1` same- or cross-type, `1:N`, `0:1` boundaries, reducing identically to `checkGraphRewrite` when `τ = id`: `graphMorphism_id_reduces_to_rewrite`, `checkGraphMorphism_sound`, `checkGraphMorphism_effects_sound`, `checkGraphMorphism_targetDomains_sound`), declarative L2/L7 property transformations (`PropTransform`: `.copy`, `.mapTable`, `.composeAffine`, `applyPropTransforms_sound`, `applyPropTransform_composeAffine_sound`), DCE (`dce_pure_subgraph_sound`, `nomem_conditional_not_pure`, `isNodeEffectivelyPure_iff`), parallel `IsolatedFromAbove` region independence (`isolatedFromAbove_zero_external_captures`), `UnrealizedConversionCast` cancellation (`full_conversion_eliminates_all_casts`, `partial_conversion_preserves_boundary_cast`), recursive nested-region & non-contiguous DAG pattern matching (`matchSingleNode_extends`, `matchNodeSubseq_only_skips_pure`), pure Lean 4 SSA value-domain inference (`inferHostValueDomains_sound`), declarative `DynamicallyLegal` predicates (`evalDynamicPred_sound`), closed-world Full vs Partial conversion (`fullConv_closed_world_sound`), declarative `TypeConversionRule` matching (`matchTypeConversion_sound`), and pure Lean 4 executable engines with WF-failure backtracking for single-site replacement (`applyGraphRewrite_sound`), nested-region fixed-point rewriting + recursive-purity DCE (`runGreedyRewrites_sound`, `runGreedyRewrites_converged_no_matches`), and cross-type dialect conversion with universal `1:1` and `1:N` type-unpacking across function/module/region-op/CFG boundaries (`convertCompositeBoundary`, `convertModuleCallables`, `convertModuleCallables_sound`, `convertModuleCallablesMany_sound`, `convertValGroupsManyByRules_groups_len`, `convertOneCfgBlockInList_preserves_blocks_len`), domain-specialized casts + boundary-synchronized inverse cast cancellation, and transactional atomic rollback (`runDialectConversion_sound`, `runDialectConversion_transactional_sound`, `runDialectConversion_wf_preserved`).
8. **L7 AffineMap & Index-Space Algebra (`Essence/Affine.lean`)**: Proved `IntExpr.eval_substMap`, `AffineMap` composition semantics (`affineMap_compose_eval`, `affineMap_eval_identity`, `affineMap_compose_results_len`), and `linalg`-style indexing-map rank consistency (`checkIndexingMapsRankConsistent_sound`).

## Scope of Formal Guarantees (What Is Proved vs. What Is Not)

> **Structural & constraint soundness is NOT program operational semantic equivalence.**

| Layer | Guarantee | Mechanism |
|---|---|---|
| **1. Model-Internal Metatheory** | **Machine-checked in Lean 4 + Mathlib** (0 `sorryAx`; see [`spec/THEOREMS.md`](spec/THEOREMS.md)) | Proves internal properties of the MLIR Essence calculus: canonicalization & principal-signature maximality (`MetaTheory.lean`), certified refinement & port connectability (`Query.lean`), interface laws (`Interface.lean`), `AffineMap` composition algebra (`Affine.lean`), three-valued Kleene `Verdict` + fail-closed two-axis exactness (`Verdict.lean`), relational boundary correspondence `Tau` with composition laws (`Tau.lean`), CompCertSSA/MLIR CFG path dominance, iterative dataflow `computeDominators` soundness & completeness, cross-region dominance, multi-exit boundary visibility, and Mathlib `Speculatability` lattice (`Dominance.lean`), plus `Graph ⇄ Graph` rewrite/conversion/DCE (with Token DCE guard)/round-trip-guarded cast-cancellation/first-class `TypeConverterSpec`/6-state honest `EngineStatus`/full constructive multi-block outer-context `checkCompositeWF` (L1+L3+Placement+L4+L5) + `Pure` + `IsolatedFromAbove` + semantic-formula refinement composition (`Morphism.lean`). |
| **2. ODS / IR Import Fidelity** | **Audited & differentially tested** (NOT a Lean theorem) | Thin Python bridge (`ods_to_essence.py`, `mlir_ir_bridge.py`) exhaustively classifies ODS types (including variadic/optional results), attributes, regions, `PredOpTrait`s, native/interface traits, C++ verifiers, semi-affine attributes, and unregistered ops via unified `ImportStatus` (`exact` / `opaque_boundary` / `fallback`) backed by live source-side vs. emitted inventory reconciliation (`silentDrops`, `reconciled`), cross-checked against upstream LLVM MLIR 22 C++ `Operation.verify()`. |
| **3. Program Operational Behavior** | **Explicitly out of scope** (`spec/REQUIREMENTS.md` §2.4) | This repository does **not** formalize runtime bitvector/tensor execution semantics. When a rewrite or dialect conversion passes `checkGraphRewrite` / `checkGraphMorphism`, the kernel certifies static type/constraint/effect/isolation/L1–L8 refinement — NOT that the rule author's RHS computes the same runtime numerical values as the LHS. |

## Repository Layout

- [`spec/REQUIREMENTS.md`](spec/REQUIREMENTS.md) — Non-negotiable requirements, scope boundaries, and `Graph ⇄ Graph` north star.
- [`spec/MODEL_AUDIT.md`](spec/MODEL_AUDIT.md) — Mechanism coverage, counterexamples and completion criteria.
- [`spec/THEOREMS.md`](spec/THEOREMS.md) — Classification index of `#print axioms`-audited theorems by proof depth (`Core Metatheorem` / `Driver Guard Theorem` / `Structural Helper`) and guarantee tier.
- [`spec/mlir-essence-v1.md`](spec/mlir-essence-v1.md) — Complete MLIR Essence v1 formal specification.
- [`essence/`](essence/) — Pure Lean 4 + Mathlib kernel & CLI:
  - `Essence/Term.lean` — Unified `Term`, 3-sort constraints (`TermVar`/`IntVar`/`RangeVar`), `OpaquePred`, 3-valued denotational semantics.
  - `Essence/Verdict.lean` — Three-valued Kleene `Verdict`, multi-channel `consensus`/`agree`, and fail-closed two-axis exactness (`declaration` vs `body`).
  - `Essence/IR.lean` — 7 Mechanism families, nested `IRNode`/`IRBlock`/`IRRegion`, `OpDef`, L1–L8 laws, and multi-exit boundary visibility diagnostics.
  - `Essence/Tau.lean` — First-class relational boundary correspondence `Tau` (`1:N`, `N:1`, explicit `dropped`/`created`, composition laws) fused with `BoundaryMorphism.toTau`.
  - `Essence/Dominance.lean` — CompCertSSA/MLIR propositional CFG path dominance (`CFGPath`, `BlockDominatesInSSACFG`, `BlockDominatesInRegion`), Mathlib `Preorder` & `Speculatability` `LinearOrder`/`BoundedOrder`, cyclic loop elimination (`CFGPath.toSimple_bounded`), soundness & completeness of `computeDominators` (`computeDominators_sound`, `computeDominators_complete`, `computeDominators_iff`), multi-exit boundary visibility proofs, and cross-region hierarchical dominance (`DominatesAcrossRegions`).
  - `Essence/Unify.lean` + `Essence/Unify/{Meet,Propagate,DiffLogic,Canonical}.lean` — Modularized certified canonicalizer (`Meet`: `ExtEquiv`, `simplifyTC`, `meetTermC`; `Propagate`: `implicationsOfTermC`, `unpackCore`, `mergeTermSats`, `propagateDerived`; `DiffLogic`: `IntVar` difference-logic closure, contradiction checking, exact variable elimination; `Canonical`: contextual `.var`-across-`anyOf` refinement `refineCoreWithDoms`, `canonicalize`, principal projections, `deriveComposite`).
  - `Essence/MetaTheory.lean` — Universal Metatheorems 1–4.
  - `Essence/Contract.lean`, `Essence/Unify/Witness.lean`, `Essence/Query.lean` — Boundary observations, checked model witnesses, schema refinement and port connectability.
  - `Essence/Environment.lean` — Open interface registrations and scoped layout requirements checked at each use.
  - `Essence/Interface.lean` — Open `ShapedTypeInterface`, `Callable`/`Call`, `RegionBranch`, `DestinationStyle`/`Bufferizable`/`OffsetSizeStride`, `LoopLike`/`Branch`, and `ValueBounds`.
  - `Essence/Affine.lean` — L7 `AffineMap` & `IntegerSet` evaluation, composition, and indexing-map rank consistency.
  - `Essence/Morphism.lean` + `Essence/Morphism/{SSA,Core,Port,Redirect,DRR,Instance,Context,Instantiation,Abstraction,Substitution,Nesting,Visibility,Diagnostics,Rewrite,Binding,Renaming,Exit,Continuation,CFGSplice,Splice,CFGEquiv,Inline,Legality,Convert}.lean` — Graph morphisms, declarative rules, instance evidence, [nested substitution](spec/MODEL_AUDIT.md), rewriting, inlining and dialect conversion.
  - `Essence/Examples.lean` — Executable cross-mechanism walkthroughs (`arith`, `tensor`, `scf`, `memref`, `func`, `builtin.module`).
  - `Essence/Json.lean` — Thin `Lean.Data.Json` wire codec (kept strictly outside the proof kernel).
  - `Essence/Main.lean` — `essence_cli` (`selftest | derive [--rounds N] | inline | check-wf | inspect-schemas | audit-import | refine | connectable | check-rewrite | check-morphism | apply-rewrite | greedy-rewrite | dialect-convert`).
- [`bridge/`](bridge/) — Thin declarative `eudsl-tblgen` + `mlir.ir` ↔ Essence JSON bridge (zero solver logic):
  - `ods_to_essence.py` — Structural TableGen `Pred` AST compiler translating high/mid-level upstream LLVM MLIR `.td` dialects (strictly above LLVM) plus zero-code arbitrary `.td` file ingestion, unified `ImportStatus` auditing (`audit_schema_import` / `audit_schemas_import`, zero silent constraint drops), and `EssenceKernel` CLI wrapper.
  - `mlir_ir_bridge.py` — Bidirectional real MLIR IR (`mlir.ir`) ↔ Essence JSON translator (`.mlir` → `CompositeDef` + unified `ImportStatus` via `parse_mlir_with_status` → Lean 4 `derive` → MLIR generic assembly round-trip).
  - `composite_lib.py` — Thin `CompositeLibrary` (`OpDef` registry, refinement-checked registration, cross-level connectability, hygienic recursive inlining to verifiable native MLIR).
  - `essence_session.py` — Thin declarative `EssenceSession` facade & CLI unifying `derive`, `check_wf`, `define_op`, `can_connect`, `inline_to_mlir`, `rewrite`, `convert`, and zero-code `.td` loading over real `.mlir` files.
  - `test_bridge.py`, `test_ir_bridge.py`, `test_query.py`, `test_mlir_oracle.py`, `test_composite_lib.py`, `test_morphism.py`, `test_drr.py`, `test_session.py` — Full integration suite including bidirectional differential oracle against real LLVM MLIR C++ `Operation.verify()`.
- [`scripts/check_all.sh`](scripts/check_all.sh) — End-to-end verification script.

## Reading query results

Use `verdict` for decisions. In a connection query, `accept` certifies at least one common instance. The compatibility bit `connectable` stays true until a conflict is proved. Opaque predicates or an inconclusive model search give `unknown`.

For refinement, `constraintVerdict` reports boundary implication separately from structural checks. A checked source model with no matching target disproves implication. An incomplete proof can prevent generic scheduling while leaving the verdict `unknown`. Single-site and greedy rewrites check the actual host after substitution. An accepted path preserves boundary acceptance under the same external assignment and oracle. Signature requirements follow symbols across reordering and deletion. A pending lookup with a `scope` belongs to its original table.

## Composite operations

`EssenceSession.define_op` registers a polymorphic schema and its graph. Lean binds every return by position, unions possible aliases and requires a common source for exact forwarding. Inlining joins CFG exits through a continuation. The [multi-block proof](spec/MODEL_AUDIT.md) separates the inserted branches’ constraints from the retained graph. It checks the actual host in both directions before returning it.

`session.library.inline_report(graph, value_types)` exposes `forward`, `reverse`, and `pathVerdict`. Omitting types requests symbolic expansion. Concrete expansion reuses the defining SSA types only when the call's boundary types match. Other calls need evidence from constants or proven type equalities. Missing evidence blocks emission. A retained opaque check can leave a successful expansion `unknown`. An unresolved [return removal](spec/MODEL_AUDIT.md) blocks expansion and reports the source. `session.inline_to_mlir` verifies the emitted IR with upstream MLIR by default.

## Declarative rewrites

With the relevant ODS schemas loaded in an `EssenceSession`, pass TableGen files directly to the existing greedy driver.

```python
from drr_to_essence import load_drr

rules = load_drr(["ArithCanonicalization.td", "ShapeCanonicalization.td"])
mlir_out, report = session.rewrite(mlir_text, rules)
```

`report["drr"]` separates declaration fidelity, compilation and graph checking. Lean matches fixed-arity, single-result operations in one block and replaces the root with one result DAG or a bound SSA value. Producers remain available to other users and ordinary DCE. Benefit orders candidates stably. Unsupported guards, native calls, supplemental actions and unresolved bindings stay unscheduled.

The result DAG is built in postorder. Each intermediate type must be fixed by the schema or provably equal to an operand type. Lean checks the complete replacement against concrete SSA types and reports `generatedTypes` only for committed steps. Integer property types travel with the node through `propTypes` so copies survive renaming.

Lean checks every supported guard on the matched values and attributes. These cover type equality, integer enum membership, optional attribute absence, positive scalar or element width ordering, and static shape. A false guard skips the match. An undecided guard blocks the candidate and allows backtracking.

For compiled rules, `guardCount` counts the guards. `check` and `mode` describe graph certification (`generic`, `per_match` or `rejected`). When only type obligations remain, `per_match` requires models of both cores with the same concrete SSA types and type-preserving redirects. Inspect `pathVerdict` separately from convergence.


## Quick Verification

```bash
bash scripts/check_all.sh
```

Or run the Lean 4 kernel directly:

```bash
cd essence && lake build && lake exe essence_cli selftest
```

*(Earlier prototype snapshots, including the prior Python `model/meta` + `formal/` sidecar architecture, are archived under tag `archive/legacy-v0`.)*
