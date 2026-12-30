# Requirements & Non-Negotiable Guardrails

> **Every design decision, Lean 4 module, and bridge change in this repository MUST be checked against this document before implementation.**
> If a proposed step violates any guardrail below, stop immediately and rethink.

Use [Modeling foundations](FOUNDATIONS.md) to assess the abstractions themselves.

---

## 1. Core Goal

Build a **complete, faithful, principled formal model of the essence of MLIR** (using Lean 4's axiomatic/compositional modeling philosophy) covering **MLIR builtin and upstream dialects and above**, so that MLIR can be used **flexibly and with mathematical confidence** — including but not limited to:

- Composing existing ops into new composite ops or functions and automatically deriving their principal signatures, constraints, and properties (traits/interfaces, effects, isolation, scoping, inferability);
- Reasoning about and executing **Graph-to-Graph (`Graph ⇄ Graph`)** operations uniformly:
  - **Op ↔ Graph** (abstraction / composition and hygienic inlining);
  - **Graph → Graph** (local pattern rewriting, canonicalization, DCE, fusion/fission) preserving global IR invariants;
  - **Graph →_τ Graph** (multi-level Dialect & Type Conversion with `TypeConverter`, `ConversionTarget`, and `UnrealizedConversionCast` elimination).

---

## 2. Non-Negotiable Scope Boundaries (NEVER DO)

1. **NO UI / Visual Frontend / HCI**: Despite the historical repository name `mlir-visual-frontend`, do **NOT** build web frontends, canvases, visual editors, or HCI layers.
2. **NO Low-Level / Backend Targets**: Stop strictly at **MLIR builtin and upstream high/mid-level dialects and above** (`builtin`, `arith`, `tensor`, `scf`, `memref`, `func`, `cf`, `affine`, `linalg`, `vector`, and arbitrary user-defined dialects/ops). Do **NOT** model LLVM IR dialect, machine codegen, JIT execution, or hardware backends.
3. **DO NOT Prove MLIR's Upstream Declarations**: Upstream MLIR dialect declarations (ODS constraints, Traits, Interfaces, MemoryEffects, Speculatability, etc.) are **axiomatic inputs**, NOT theorems for us to prove. We trust upstream declarations and faithfully model MLIR's *mechanisms and compositional laws* so derived ops, functions, and graph transformations are sound relative to those declarations.
4. **NO Op-by-Op Verification or Per-Op Execution Semantics**: Never fall into writing bitvector/tensor operational semantics op-by-op. Prove **universal metatheorems once** over arbitrary dialects, ops, and graphs.
5. **NO "Two Skins" (No Duplicate Python Solver)**: Pure Lean 4 (`essence/Essence/`) is the single authoritative kernel. Python (`bridge/`) is strictly a thin declarative translator (`eudsl-tblgen` / `mlir.ir` ↔ Essence JSON) and differential test harness.

---

## 3. Architectural North Star: Unified `Graph ⇄ Graph` Algebra

All MLIR modeling and usage unifies around one core morphism:

```text
   Graph₁ ────(τ : Port/Type Morphism)────▶ Graph₂
     │                                        │
  derive                                   derive
     ▼                                        ▼
  Schema₁ ────────── ⊑_τ (Refines) ────────▶ Schema₂
```

- **Composition / Function Property Derivation (`Graph → Schema`)**: Given any well-formed graph of native or composite ops, derive its exact principal `OpSchema` (ports, constraints, 7 mechanism families) and structural well-formedness diagnostics.
- **Op ↔ Graph Isomorphism**: Special case where `τ = id`, `Graph₁` is a single op node, and `Schema₁ ≡ Schema₂` (mutual refinement).
- **Local Rewrite / Pattern / Canonicalization (`Graph₁ ⟹ Graph₂`)**: Special case where `τ = id` and `Schema₂ ⊑ Schema₁` (`RHS` refines `LHS` without introducing new captures, escaping effects, or violating constraints). Substituting `Graph₁` with `Graph₂` in *any* valid outer context `C[·]` preserves global L1–L8 invariants. (DCE is the special case `Pure` subgraph `⟹ ∅`.)
- **Multi-Level Dialect & Type Conversion (`Graph₁ ⟹_τ Graph₂`)**: Functorial generalization where `τ` maps boundary types/ports (`1:1`, `1:N`, `0:1`), `ConversionTarget` classifies legality (`Legal` / `DynamicallyLegal` / `Illegal`), and `UnrealizedConversionCast` bridges cancel pairwise under full conversion coverage.

---

## 4. Verification Discipline

- **Zero `sorryAx`**: Every Lean 4 metatheorem in `MetaTheory.lean`, `Query.lean`, `Interface.lean`, `Affine.lean`, and `Morphism.lean` must pass `#print axioms` using only standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
- **Unified `ImportStatus` (Audited ODS/IR Boundary)**: Importers (`bridge/ods_to_essence.py`, `bridge/mlir_ir_bridge.py`) MUST exhaustively classify ODS types, attributes, `PredOpTrait`s, native/interface traits, C++ verifiers, and IR attributes (including semi-affine expressions) so unmodeled verifying constraints emit explicit argument-bound `OpaquePred`s or lossless opaque-boundary events surfaced via `ImportStatus` (`exact` / `opaque_boundary` / `fallback`).
- **Explicit Guarantee Boundaries**: Clearly separate (a) **model-internal metatheorems** proved in Lean 4, (b) **import fidelity** audited by `ImportStatus` + differential tests, and (c) **program operational semantics** (explicitly out of scope). Structural/constraint well-formedness and refinement do **not** imply runtime value equivalence.
- **Differential Grounding**: Keep the real upstream LLVM MLIR C++ verifier (`mlir.ir.Module.parse` + `Operation.verify()`) as a differential oracle to catch modeling drift without violating Boundary #3.
- **Keep Kernel Modular**: Do not bloat `Unify.lean` or `Morphism.lean` with dialect-specific special cases; put new essence layers in dedicated Lean modules (`Interface.lean`, `Affine.lean`, `Morphism.lean`, etc.).
