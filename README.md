# mlir-visual-frontend — MLIR Essence Metamodel

> **Requirements & Guardrails**: Read [`spec/REQUIREMENTS.md`](spec/REQUIREMENTS.md) first. This repository models the **essence of MLIR** (builtin & upstream dialects and above) in pure Lean 4 so MLIR ops, functions, and `Graph ⇄ Graph` transformations can be composed and reasoned about with mathematical confidence. It does **not** build UI/frontends, LLVM lowering/JIT, or per-op execution semantics.

A formally verified **MLIR Essence Metamodel** whose single source of truth is a pure **Lean 4 + Mathlib** kernel (`essence/`, 0 `sorryAx`), paired with a thin declarative **`eudsl-tblgen` → Essence** bridge (`bridge/`) that ingests real upstream LLVM MLIR `.td` dialects directly without duplicating any modeling or solving logic in Python.

## Core Design Principles (`spec/mlir-essence-v1.md`)

1. **Single Authoritative Lean 4 Kernel (No "Two Skins")**: All constraint canonicalization, principal-signature derivation, structural well-formedness checking (`L1–L8`), and 7-family mechanism synthesis live once in pure Lean 4 (`essence/Essence/`).
2. **Universal laws** cover arbitrary declarations and graphs under the hypotheses in the [theorem index](spec/THEOREMS.md).
3. **Unified Open Compile-Time Terms (`Term`)**: Builtin and dialect Types, Attributes, Properties, AffineMaps, and IntegerSets share one open parameterized representation `Term.ctor dialect name params`, eliminating hardcoded dialect enumerations.
4. **Mechanism families** organize placement, flow, symbols, effects, segments, inference and high-level interfaces. Argument-bound `OpaquePred` obligations retain unresolved native checks.
5. **Shared schema**. Native declarations and derived graphs use `OpSchema`. The [composition audit](spec/MODEL_AUDIT.md) states the conditions for replacing one with the other.

## Machine-Checked Universal Metatheorems (`MetaTheory.lean`, `Query.lean`, `Interface.lean`, `Affine.lean`, `Dominance.lean`, `Morphism.lean`)

Every `#print axioms` check depends solely on standard Lean axioms `[propext, Classical.choice, Quot.sound]` (zero `sorryAx`, zero custom axioms; full theorem-by-theorem proof-depth index in [`spec/THEOREMS.md`](spec/THEOREMS.md)):

1. **Composite formulas** preserve existential acceptance, universal rejection and uncertainty under the same external assignment and oracle. Physical splicing has additional hypotheses.
2. **Principal signatures** retain the residual constraints. Each accepting assignment has a witness satisfying the reported domains, equalities, orders and bounds (`principal_signature_maximal`). Precision of individual projections can vary.
3. **Theorem 3 — 7-Family Mechanism Synthesis Soundness**: Soundness/characterization of `IsolatedFromAbove` (`synth_isolatedFromAbove_iff`), multi-level `SymbolTable` scoping & nested private visibility isolation (`synth_symbol_scoping_sound`, `lookupSymbolPath_nested_private_hidden`), resource-scoped effect & aliasing escape conservation (`synth_effects_escaping_preserved`), local allocation elimination (`synth_effects_all_local_noMemEffect`), `Pure = NoMemoryEffect ∧ AlwaysSpeculatable` (`synth_pure_iff`), `SameOperandsAndResultType`, functional determinacy of reported result types (`synth_inferableResultSlot_at`), and Family 7 high-level interface synthesis (`synth_bufferizable_no_external_effects`, `synth_destinationStyle_sound`, `synth_inferShapedType_sound`).
4. **Theorem 4 — Deep Recursive Structural Laws & Diagnostics**: `diagnoseCompositeWF` / `checkCompositeWF` recursively enforces L1 (dominance & isolation), Placement (`HasParent` & `HasAncestor`), L3 (segment arity, `SameVariadic*Size`, `SingleBlock`), L4 (terminators, no mid-block terminators, successor block-arg counts, `RegionBranchTerminator`), and L5 (recursive `SymbolTable` uniqueness), with structured per-node/per-block diagnostics (`wellformedness_implies_L1_L3_L4_L5`, `diagnoseCompositeWF_sound`, `derived_node_preserves_L3`).
5. **Theorem 5 — Refinement and port connectability**. The boundary contract includes shared integer, term and range constraints. Generic refinement transfers the modeled core at unchanged boundary values. Full acceptance also preserves three-valued judgments for every opaque oracle. A positive connection verdict requires a common model of the original schemas and wire.
6. **First-Class Open Interfaces (`Essence/Interface.lean`)**: Open `ShapedTypeInterface` (`ExternalModel`), generic `InterfaceRegistry` (`DialectExtension` non-interference), `DataLayoutSpec` (`DLTI`), `Callable`/`Call` signature & private-visibility closure, `RegionBranch` flow closure, `DestinationStyleOpInterface` + `BufferizableOpInterface` in-place reuse safety, `OffsetSizeAndStrideOpInterface`, `LoopLikeOpInterface` + `BranchOpInterface`, and `InferShapedTypeOpInterface` / `ValueBoundsOpInterface`.
7. **Graph transformations**. Lean checks rewrite refinement, inlining and dialect conversion. The executable boundary maps each source port to zero or more targets. Independent target creation remains open. Execution, path evidence and the attempted output contract have separate results.
8. **L7 AffineMap & Index-Space Algebra (`Essence/Affine.lean`)**: Proved `IntExpr.eval_substMap`, `AffineMap` composition semantics (`affineMap_compose_eval`, `affineMap_eval_identity`, `affineMap_compose_results_len`), and `linalg`-style indexing-map rank consistency (`checkIndexingMapsRankConsistent_sound`).

## Scope of Formal Guarantees (What Is Proved vs. What Is Not)

> **Structural & constraint soundness is NOT program operational semantic equivalence.**

| Layer | Guarantee | Mechanism |
|---|---|---|
| **1. Model-internal laws** | [Lean proofs](spec/THEOREMS.md) | Theorems cover the submitted declarations, graph and assumptions. A driver guard establishes only the properties checked by that guard. |
| **2. ODS and IR fidelity** | [Import audit and differential tests](spec/MODEL_AUDIT.md) | `ImportStatus` separates declaration capture from modeled behavior. `reconciled` indicates a comparison ran. Zero detected differences apply only to the supplied inventory. Conflicting ODS loads fail before replacement. |
| **3. Runtime behavior** | Outside scope | Structural and constraint checks cannot establish that two programs compute the same values. |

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
  - `ods_to_essence.py` — TableGen declaration translation, source reconciliation (`audit_schema_import` and `audit_schemas_import`) and the `EssenceKernel` CLI wrapper.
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


## Conversion boundaries

`check_morphism` checks the full constraints jointly at all directly reused ports. Private values still need a witness. `valid` requires core implication. If only an instance can be checked, `canSpecialize` allows the driver to try concrete bindings. A successful instance leaves the generic verdict unresolved.

In a morphism's `boundary`, `createdOperands` and `createdResults` list zero-based RHS positions with no source. Source arities fill the remaining positions in order. For example, `operandArities: [2]` with `createdOperands: [1]` links one input to slots 0 and 2. Target domains cover the whole RHS.

The [driver](essence/Essence/Morphism/Legality.lean) splices single-block rules with one SSA value per port. Creation requires distinct RHS bindings and locally defined results. New results stay private. A new input uses a zero-input cast and keeps an `unknown` obligation until materialized.

`EssenceSession.convert` uses Lean's `generatedTypes` and ordered `convertedValues`. Each entry records the materialized `newVal` and its provider after cancellation (`finalVal`, null if eliminated without a surviving definition). Lean rechecks each `type_map` group before emission. Missing concrete types block emission.

`signatureVerdict` checks the entry and first return against the requested port mapping for single-value function slots. Null means the check did not apply or run. Inspect `castRedirects` and `pathVerdict` separately for provisional cancellations.

## Quick Verification

On Linux the full suite builds the [branch adapter](bridge/successors.cpp) with a C++20 compiler, Python headers and an `mlir-wheel` matching the exact `mlir-python-bindings` build. Run `python bridge/successors.py` to build it separately. Without the adapter, imports keep successor mappings unresolved and treat all branch operands as possible sources.

```bash
bash scripts/check_all.sh
```

Or run the Lean 4 kernel directly:

```bash
cd essence && lake build && lake exe essence_cli selftest
```

*(Earlier prototype snapshots, including the prior Python `model/meta` + `formal/` sidecar architecture, are archived under tag `archive/legacy-v0`.)*
