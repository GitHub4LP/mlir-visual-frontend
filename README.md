# mlir-visual-frontend — MLIR Essence Metamodel

A formally verified **MLIR Essence Metamodel** whose single source of truth is a pure **Lean 4** kernel (`essence/`, zero external dependencies, 0 `sorryAx`), paired with a thin declarative **`eudsl-tblgen` → Essence** bridge (`bridge/`) that ingests real upstream LLVM MLIR `.td` dialects directly without duplicating any modeling or solving logic in Python.

> **Scope Boundary**: Stops strictly at **MLIR builtin/upstream dialects and above** (`builtin`, `arith`, `tensor`, `scf`, `memref`, `func`, `cf`, `affine`, `linalg`, `vector`, plus arbitrary user/AI-defined composite ops). It does **not** implement UI/HCI, LLVM lowering, JIT codegen, or compiler-pass execution verification.

## Core Design Principles (`spec/mlir-essence-v1.md`)

1. **Single Authoritative Lean 4 Kernel (No "Two Skins")**: All constraint canonicalization, principal-signature derivation, structural well-formedness checking (`L1–L8`), and 6-family mechanism synthesis live once in pure Lean 4 (`essence/Essence/`).
2. **Prove Universal Metatheorems Once (No Op-by-Op Verification)**: Instead of verifying operations one by one against ad-hoc test suites, four universal metatheorems are machine-checked once over all dialects, operations, and arbitrarily nested composite graphs.
3. **Unified Open Compile-Time Terms (`Term`)**: Builtin and dialect Types, Attributes, Properties, AffineMaps, and IntegerSets share one open parameterized representation `Term.ctor dialect name params`, eliminating hardcoded dialect enumerations.
4. **Six Orthogonal Mechanism Families**: MLIR's C++ Traits and Interfaces collapse into 6 clean compositional families — **Placement**, **Flow**, **Symbol**, **Effect / Escape / Speculatability**, **Segment**, and **Algebraic / Inference** — plus an explicit argument-bound **`OpaquePred`** 3-valued soundness boundary (`accept` / `reject` / `unknown`) for arbitrary C++ dialect verifiers.
5. **Exact Native/Composite Isomorphism (`OpDef = ⟨OpSchema, Option CompositeDef⟩`)**: Every derived composite operation produces the exact same `OpSchema` type as a native MLIR op imported from ODS, enabling arbitrary multi-level nesting (`builtin.module` → composite ops → native ops).

## Machine-Checked Universal Metatheorems (`essence/Essence/MetaTheory.lean` & `Query.lean`)

All **23 `#print axioms`** checks depend solely on standard Lean axioms `[propext, Classical.choice, Quot.sound]` (zero `sorryAx`, zero custom axioms):

1. **Theorem 1 — Composite/Inline Semantic Equivalence**: For every composite op, environment, and local opaque oracle, the derived signature agrees identically (`accepts`, `rejects`, and `unknown`) with the exact inlined body graph (`composite_inline_accepts_equiv`, `composite_inline_rejects_equiv`, `composite_inline_unknown_equiv`).
2. **Theorem 2 — Principal-Signature Soundness & Maximality**: Unsatisfiability (`principal_unsat_sound`), port-domain projections, inter-port equalities, transitive integer orders/bounds, and exact residual constraint retention are both sound and maximally precise (`principal_signature_maximal`).
3. **Theorem 3 — 6-Family Mechanism Synthesis Soundness**: Soundness/characterization of `IsolatedFromAbove` (`synth_isolatedFromAbove_iff`), multi-level `SymbolTable` scoping & nested private visibility isolation (`synth_symbol_scoping_sound`, `lookupSymbolPath_nested_private_hidden`), resource-scoped effect & aliasing escape conservation (`synth_effects_escaping_preserved`), local allocation elimination (`synth_effects_all_local_noMemEffect`), `Pure = NoMemoryEffect ∧ AlwaysSpeculatable` (`synth_pure_iff`), `SameOperandsAndResultType`, and functional determinacy of `InferTypeOpInterface` (`synth_inferableResultSlots_functional`).
4. **Theorem 4 — Deep Recursive Structural Laws & Diagnostics**: `diagnoseCompositeWF` / `checkCompositeWF` recursively enforces L1 (dominance & isolation), Placement (`HasParent` & `HasAncestor`), L3 (segment arity, `SameVariadic*Size`, `SingleBlock`), L4 (terminators, no mid-block terminators, successor block-arg counts, `RegionBranchTerminator`), and L5 (recursive `SymbolTable` uniqueness), with structured per-node/per-block diagnostics (`wellformedness_implies_L1_L3_L4_L5`, `diagnoseCompositeWF_sound`, `derived_node_preserves_L3`).
5. **Theorem 5 — Certified Refinement & Port Connectability (`Essence/Query.lean`)**: Sound `TermConstraint` subsumption (`termCSubsumes_sound`), 6-family + cross-port relational schema refinement (`coreImpliesTermEq_sound`, `checkSchemaRefinement_pure_sound`, `checkSchemaRefinement_iso_sound`, `checkSchemaRefinement_crossPortEq_sound`), and zero-false-rejection single/variadic port connectability (`checkPortConnectable_unsat_sound`, `checkPortConnectable_single_to_range_unsat_sound`).

## Repository Layout

- [`spec/mlir-essence-v1.md`](spec/mlir-essence-v1.md) — Complete MLIR Essence v1 formal specification.
- [`essence/`](essence/) — Pure Lean 4 kernel & CLI (zero external dependencies):
  - `Essence/Term.lean` — Unified `Term`, 3-sort constraints (`TermVar`/`IntVar`/`RangeVar`), `OpaquePred`, 3-valued denotational semantics.
  - `Essence/IR.lean` — 6 Mechanism families, nested `IRNode`/`IRBlock`/`IRRegion`, `OpDef`, L1–L8 laws.
  - `Essence/Unify.lean` — Certified canonicalizer (`meetTermC`, `simplifyTC`, difference-logic closure, exact residual elimination), `deriveComposite`, 6-family mechanism synthesis.
  - `Essence/MetaTheory.lean` — Universal Metatheorems 1–4 and 16 `#print axioms` guards.
  - `Essence/Query.lean` — Formally sound cross-port schema refinement (`checkSchemaRefinement`) and single/variadic port connectability (`checkPortConnectable`) with 7 `#print axioms` guards.
  - `Essence/Examples.lean` — 8 executable cross-mechanism walkthroughs (`arith`, `tensor`, `scf`, `memref`, `func`, `builtin.module`).
  - `Essence/Json.lean` — Thin `Lean.Data.Json` wire codec (kept strictly outside the proof kernel).
  - `Essence/Main.lean` — `essence_cli` (`selftest | derive [--rounds N] | check-wf | inspect-schemas | refine | connectable`).
- [`bridge/`](bridge/) — Thin declarative `eudsl-tblgen` + `mlir.ir` ↔ Essence JSON bridge (zero solver logic):
  - `ods_to_essence.py` — Structural TableGen `Pred` AST compiler translating 10 upstream LLVM MLIR `.td` dialects (263 real ops) generically by ODS mechanism, plus `EssenceKernel` CLI wrapper.
  - `mlir_ir_bridge.py` — Bidirectional real MLIR IR (`mlir.ir`) ↔ Essence JSON translator (`.mlir` → `CompositeDef` → Lean 4 `derive` → MLIR generic assembly round-trip).
  - `composite_lib.py` — Thin `CompositeLibrary` (`OpDef` registry, refinement-checked registration, cross-level connectability, hygienic recursive inlining to verifiable native MLIR).
  - `test_bridge.py`, `test_ir_bridge.py`, `test_query.py`, `test_mlir_oracle.py`, `test_composite_lib.py` — Full integration suite including bidirectional differential oracle against real LLVM MLIR C++ `Operation.verify()`.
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
