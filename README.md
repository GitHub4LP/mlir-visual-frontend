# mlir-visual-frontend — MLIR Essence Metamodel

> **Requirements & Guardrails**: Read [`spec/REQUIREMENTS.md`](spec/REQUIREMENTS.md) first. This repository models the **essence of MLIR** (builtin & upstream dialects and above) in pure Lean 4 so MLIR ops, functions, and `Graph ⇄ Graph` transformations can be composed and reasoned about with mathematical confidence. It does **not** build UI/frontends, LLVM lowering/JIT, or per-op execution semantics.

A formally verified **MLIR Essence Metamodel** whose single source of truth is a pure **Lean 4** kernel (`essence/`, zero external dependencies, 0 `sorryAx`), paired with a thin declarative **`eudsl-tblgen` → Essence** bridge (`bridge/`) that ingests real upstream LLVM MLIR `.td` dialects directly without duplicating any modeling or solving logic in Python.

## Core Design Principles (`spec/mlir-essence-v1.md`)

1. **Single Authoritative Lean 4 Kernel (No "Two Skins")**: All constraint canonicalization, principal-signature derivation, structural well-formedness checking (`L1–L8`), and 7-family mechanism synthesis live once in pure Lean 4 (`essence/Essence/`).
2. **Prove Universal Metatheorems Once (No Op-by-Op Verification)**: Instead of verifying operations one by one against ad-hoc test suites, four universal metatheorems are machine-checked once over all dialects, operations, and arbitrarily nested composite graphs.
3. **Unified Open Compile-Time Terms (`Term`)**: Builtin and dialect Types, Attributes, Properties, AffineMaps, and IntegerSets share one open parameterized representation `Term.ctor dialect name params`, eliminating hardcoded dialect enumerations.
4. **Seven Orthogonal Mechanism Families**: MLIR's C++ Traits and Interfaces collapse into 7 clean compositional families — **Placement**, **Flow**, **Symbol**, **Effect / Escape / Speculatability**, **Segment**, **Algebraic / Inference**, and **High-Level Interfaces** (`DestinationStyle`, `Bufferizable`, `InferShapedType`) — plus an explicit argument-bound **`OpaquePred`** 3-valued soundness boundary (`accept` / `reject` / `unknown`) for arbitrary C++ dialect verifiers.
5. **Exact Native/Composite Isomorphism (`OpDef = ⟨OpSchema, Option CompositeDef⟩`)**: Every derived composite operation produces the exact same `OpSchema` type as a native MLIR op imported from ODS, enabling arbitrary multi-level nesting (`builtin.module` → composite ops → native ops).

## Machine-Checked Universal Metatheorems (`MetaTheory.lean`, `Query.lean`, `Interface.lean`, `Affine.lean`, `Morphism.lean`)

All **65 `#print axioms`** checks depend solely on standard Lean axioms `[propext, Classical.choice, Quot.sound]` (zero `sorryAx`, zero custom axioms):

1. **Theorem 1 — Composite/Inline Semantic Equivalence**: For every composite op, environment, and local opaque oracle, the derived signature agrees identically (`accepts`, `rejects`, and `unknown`) with the exact inlined body graph (`composite_inline_accepts_equiv`, `composite_inline_rejects_equiv`, `composite_inline_unknown_equiv`).
2. **Theorem 2 — Principal-Signature Soundness & Maximality**: Unsatisfiability (`principal_unsat_sound`), port-domain projections, inter-port equalities, transitive integer orders/bounds, and exact residual constraint retention are both sound and maximally precise (`principal_signature_maximal`).
3. **Theorem 3 — 7-Family Mechanism Synthesis Soundness**: Soundness/characterization of `IsolatedFromAbove` (`synth_isolatedFromAbove_iff`), multi-level `SymbolTable` scoping & nested private visibility isolation (`synth_symbol_scoping_sound`, `lookupSymbolPath_nested_private_hidden`), resource-scoped effect & aliasing escape conservation (`synth_effects_escaping_preserved`), local allocation elimination (`synth_effects_all_local_noMemEffect`), `Pure = NoMemoryEffect ∧ AlwaysSpeculatable` (`synth_pure_iff`), `SameOperandsAndResultType`, functional determinacy of `InferTypeOpInterface` (`synth_inferableResultSlots_functional`), and Family 7 high-level interface synthesis (`synth_bufferizable_no_external_effects`, `synth_destinationStyle_sound`, `synth_inferShapedType_sound`).
4. **Theorem 4 — Deep Recursive Structural Laws & Diagnostics**: `diagnoseCompositeWF` / `checkCompositeWF` recursively enforces L1 (dominance & isolation), Placement (`HasParent` & `HasAncestor`), L3 (segment arity, `SameVariadic*Size`, `SingleBlock`), L4 (terminators, no mid-block terminators, successor block-arg counts, `RegionBranchTerminator`), and L5 (recursive `SymbolTable` uniqueness), with structured per-node/per-block diagnostics (`wellformedness_implies_L1_L3_L4_L5`, `diagnoseCompositeWF_sound`, `derived_node_preserves_L3`).
5. **Theorem 5 — Certified Refinement & Port Connectability (`Essence/Query.lean`)**: Sound `TermConstraint` subsumption (`termCSubsumes_sound`), 6-family + cross-port relational schema refinement (`coreImpliesTermEq_sound`, `checkSchemaRefinement_pure_sound`, `checkSchemaRefinement_iso_sound`, `checkSchemaRefinement_crossPortEq_sound`), and zero-false-rejection single/variadic port connectability (`checkPortConnectable_unsat_sound`, `checkPortConnectable_single_to_range_unsat_sound`).
6. **First-Class Open Interfaces (`Essence/Interface.lean`)**: Open `ShapedTypeInterface` (`ExternalModel`), generic `InterfaceRegistry` (`DialectExtension` non-interference), `DataLayoutSpec` (`DLTI`), `Callable`/`Call` signature & private-visibility closure, `RegionBranch` flow closure, `DestinationStyleOpInterface` + `BufferizableOpInterface` in-place reuse safety, `OffsetSizeAndStrideOpInterface`, `LoopLikeOpInterface` + `BranchOpInterface`, and `InferShapedTypeOpInterface` / `ValueBoundsOpInterface` (16 `#print axioms` guards).
7. **Unified `Graph ⇄ Graph` Morphism Algebra & Executable Engines (`Essence/Morphism.lean`)**: Generalizes `Op ↔ Graph` into `GraphMorphism` (`1:1`, `1:N`, `0:1` boundaries via `BoundaryMorphism` / `TypeConverter`, reducing identically to `checkGraphRewrite` when `τ = id`: `graphMorphism_id_reduces_to_rewrite`, `checkGraphMorphism_sound`), DCE (`dce_pure_subgraph_sound`, `nomem_conditional_not_pure`), parallel `IsolatedFromAbove` region independence (`isolatedFromAbove_zero_external_captures`), `UnrealizedConversionCast` cancellation (`full_conversion_eliminates_all_casts`, `partial_conversion_preserves_boundary_cast`), and pure Lean 4 executable engines for single-site replacement (`applyGraphRewrite_sound`), nested-region fixed-point rewriting + DCE (`runGreedyRewrites_sound`), and full `1:1`/`1:N` dialect conversion with automatic cast cancellation (`runDialectConversion_sound`).
8. **L7 AffineMap & Index-Space Algebra (`Essence/Affine.lean`)**: Proved `IntExpr.eval_substMap`, `AffineMap` composition semantics (`affineMap_compose_eval`, `affineMap_eval_identity`, `affineMap_compose_results_len`), and `linalg`-style indexing-map rank consistency (`checkIndexingMapsRankConsistent_sound`).

## Repository Layout

- [`spec/REQUIREMENTS.md`](spec/REQUIREMENTS.md) — Non-negotiable requirements, scope boundaries, and `Graph ⇄ Graph` north star.
- [`spec/mlir-essence-v1.md`](spec/mlir-essence-v1.md) — Complete MLIR Essence v1 formal specification.
- [`essence/`](essence/) — Pure Lean 4 kernel & CLI (zero external dependencies):
  - `Essence/Term.lean` — Unified `Term`, 3-sort constraints (`TermVar`/`IntVar`/`RangeVar`), `OpaquePred`, 3-valued denotational semantics.
  - `Essence/IR.lean` — 7 Mechanism families, nested `IRNode`/`IRBlock`/`IRRegion`, `OpDef`, L1–L8 laws.
  - `Essence/Unify.lean` — Certified canonicalizer (`meetTermC`, `simplifyTC`, difference-logic closure, exact residual elimination), `deriveComposite`, 7-family mechanism synthesis.
  - `Essence/MetaTheory.lean` — Universal Metatheorems 1–4 and 19 `#print axioms` guards.
  - `Essence/Query.lean` — Formally sound cross-port schema refinement (`checkSchemaRefinement`) and single/variadic port connectability (`checkPortConnectable`) with 7 `#print axioms` guards.
  - `Essence/Interface.lean` — Open `ShapedTypeInterface`, generic `DialectExtension` (`InterfaceRegistry`), `DataLayoutSpec`, `Callable`/`Call`, `RegionBranch`, `DestinationStyle`/`Bufferizable`/`OffsetSizeStride`, `LoopLike`/`Branch`, and `ValueBounds` with 16 `#print axioms` guards.
  - `Essence/Affine.lean` — L7 `AffineMap` & `IntegerSet` evaluation, composition, and indexing-map rank consistency with 5 `#print axioms` guards.
  - `Essence/Morphism.lean` — Unified `Graph ⇄ Graph` algebra & executable engines (`GraphMorphism`, `GraphRewrite`, non-contiguous pure-skipping DAG subgraph matching, `applyGraphRewrite`, nested-region `runGreedyRewrites` + DCE, `runDialectConversion` with `1:1`/`1:N` `TypeConverter` + `ConversionTarget` + automatic `UnrealizedConversionCast` cancellation) with 18 `#print axioms` guards.
  - `Essence/Examples.lean` — 8 executable cross-mechanism walkthroughs (`arith`, `tensor`, `scf`, `memref`, `func`, `builtin.module`).
  - `Essence/Json.lean` — Thin `Lean.Data.Json` wire codec (kept strictly outside the proof kernel).
  - `Essence/Main.lean` — `essence_cli` (`selftest | derive [--rounds N] | check-wf | inspect-schemas | refine | connectable | check-rewrite | check-morphism | apply-rewrite | greedy-rewrite | dialect-convert`).
- [`bridge/`](bridge/) — Thin declarative `eudsl-tblgen` + `mlir.ir` ↔ Essence JSON bridge (zero solver logic):
  - `ods_to_essence.py` — Structural TableGen `Pred` AST compiler translating **25 high/mid-level upstream LLVM MLIR `.td` dialects (687 real ops, strictly above LLVM)** plus zero-code arbitrary `.td` file ingestion, and `EssenceKernel` CLI wrapper.
  - `mlir_ir_bridge.py` — Bidirectional real MLIR IR (`mlir.ir`) ↔ Essence JSON translator (`.mlir` → `CompositeDef` → Lean 4 `derive` → MLIR generic assembly round-trip).
  - `composite_lib.py` — Thin `CompositeLibrary` (`OpDef` registry, refinement-checked registration, cross-level connectability, hygienic recursive inlining to verifiable native MLIR).
  - `essence_session.py` — Thin declarative `EssenceSession` facade & CLI unifying `derive`, `check_wf`, `define_op`, `can_connect`, `inline_to_mlir`, `rewrite`, `convert`, and zero-code `.td` loading over real `.mlir` files.
  - `test_bridge.py`, `test_ir_bridge.py`, `test_query.py`, `test_mlir_oracle.py`, `test_composite_lib.py`, `test_morphism.py`, `test_session.py` — Full integration suite including bidirectional differential oracle against real LLVM MLIR C++ `Operation.verify()`.
- [`scripts/check_all.sh`](scripts/check_all.sh) — End-to-end verification script.

## Quick Verification

```bash
bash scripts/check_all.sh
```

Or run the Lean 4 kernel directly:

```bash
cd essence && lake build && lake exe essence_cli selftest
```

*(Earlier prototype snapshots, including the prior Python `model/meta` + `formal/` sidecar architecture, are preserved in git history up to commit `fa45b3c`.)*
