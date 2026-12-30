# Requirements & Non-Negotiable Guardrails

> **Every design decision, Lean 4 module, and bridge change in this repository MUST be checked against this document before implementation.**
> If a proposed step violates any guardrail below, stop immediately and rethink.

Use [Modeling foundations](FOUNDATIONS.md) to assess the abstractions. Study current MLIR design and mechanisms in the local `llvm-project/mlir` checkout. Cite upstream `main` by document section or source symbol. Keep compatibility with installed tools separate.

---

## 1. Core Goal

Turn MLIR's design into a faithful, compact, extensible mathematical system. People and tools should be able to construct, combine, infer and transform graphs with explicit guarantees. A derived operation, function or module must remain usable in further compositions under the same rules as a declaration.

Define the semantics and judgments before choosing algorithms. Test constructibility, connection, equivalence and refinement against the observations available to the caller. State which guarantees extend the upstream design and verify them separately.

**Model by construction.** For each concept, identify its meaning, decompose it into existing primitives, and give a parameterized construction. Show which consequences follow and how a derived result participates in the same construction again. Require a distinguishing use that the existing language cannot express before extending the primitives. Apply this standard across MLIR. Type constraints and traits are initial tests of the method.

---

## 2. Non-Negotiable Scope Boundaries (NEVER DO)

1. **NO UI / Visual Frontend / HCI**: Despite the historical repository name `mlir-visual-frontend`, do **NOT** build web frontends, canvases, visual editors, or HCI layers.
2. **NO Low-Level / Backend Targets**: Stop strictly at **MLIR builtin and upstream high/mid-level dialects and above** (`builtin`, `arith`, `tensor`, `scf`, `memref`, `func`, `cf`, `affine`, `linalg`, `vector`, and arbitrary user-defined dialects/ops). Do **NOT** model LLVM IR dialect, machine codegen, JIT execution, or hardware backends.
3. **DO NOT Prove MLIR's Upstream Declarations**: Upstream MLIR dialect declarations (ODS constraints, Traits, Interfaces, MemoryEffects, Speculatability, etc.) are **axiomatic inputs**, NOT theorems for us to prove. We trust upstream declarations and faithfully model MLIR's *mechanisms and compositional laws* so derived ops, functions, and graph transformations are sound relative to those declarations.
4. **General laws.** No per-op models, exceptions, proofs or execution semantics. Avoid enumerating traits, interfaces, dialects, encodings, counterexamples or execution paths as a substitute for a law. Use instances to expose distinctions and test generality.
5. **NO "Two Skins" (No Duplicate Python Solver)**: Pure Lean 4 (`essence/Essence/`) is the single authoritative kernel. Python (`bridge/`) is strictly a thin declarative translator (`eudsl-tblgen` / `mlir.ir` ↔ Essence JSON) and differential test harness.

---

## 3. Graph composition and transformation

Relate the boundary contracts of two graphs under a correspondence `τ`. State the observations, admissible contexts and preservation order for each transformation.

```text
   Graph₁ ────(τ : Port/Type Morphism)────▶ Graph₂
     │                                        │
  derive                                   derive
     ▼                                        ▼
  Schema₁ ────────── ⊑_τ (Refines) ────────▶ Schema₂
```

- **Derivation.** Infer a principal signature with joint constraints, properties, effects, environment dependencies and structural diagnostics. Distinguish exact facts from conservative bounds. Derived facts confer no native interface registration.
- **Abstraction and inlining.** Preserve observations both ways. Realize the boundary mapping without capture and check the host's structural obligations.
- **Rewriting.** Prove replacement safe in every admitted context. Account for uses, symbols, effects, captures and constraints. Erasure also requires that no retained use depends on the erased definition.
- **Dialect and type conversion.** Transport bindings through `τ`, including dropped and created ports. Adapt uses and meet the conversion target's legality policy. Justify materialization and cast elimination.

---

## 4. Verification Discipline

- Audit Lean metatheorems with `#print axioms`. Allow only `propext`, `Classical.choice` and `Quot.sound`. No `sorryAx` or custom global axioms. Give specialized extensions explicit local assumptions and dependencies.
- **Unified `ImportStatus` (Audited ODS/IR Boundary)**: Importers (`bridge/ods_to_essence.py`, `bridge/mlir_ir_bridge.py`) MUST exhaustively classify ODS types, attributes, `PredOpTrait`s, native/interface traits, C++ verifiers, and IR attributes (including semi-affine expressions) so unmodeled verifying constraints emit explicit argument-bound `OpaquePred`s or lossless opaque-boundary events surfaced via `ImportStatus` (`exact` / `opaque_boundary` / `fallback`).
- **Explicit Guarantee Boundaries**: Clearly separate (a) **model-internal metatheorems** proved in Lean 4, (b) **import fidelity** audited by `ImportStatus` + differential tests, and (c) **program operational semantics** (explicitly out of scope). Structural/constraint well-formedness and refinement do **not** imply runtime value equivalence.
- **Differential Grounding**: Keep the real upstream LLVM MLIR C++ verifier (`mlir.ir.Module.parse` + `Operation.verify()`) as a differential oracle to catch modeling drift without violating Boundary #3.
- Keep modules focused and reusable. Treat existing classifications and implementations as references. A declaration using known mechanisms should require no kernel change.

## 5. Convergence

Before each iteration, identify the missing distinction, the class of constructions it affects and the evidence that would close the gap. If the objective is stale or similar cases repeatedly require changes to the foundations, stop and correct the objective or model before proceeding.

Check the law, its implementation, import fidelity and usability independently. Use held-out declarations, compositions and dialects. Track general coverage, justified extensions and unresolved obligations in the [model audit](MODEL_AUDIT.md). Test counts and fewer unknowns do not establish sufficiency.

Compare new and existing models on the same tasks. When a new model preserves required capabilities and improves effectiveness and usability, retire the superseded implementation.
