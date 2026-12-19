# mlir-visual-frontend

Unified 6-dimensional MLIR metamodel (`model/meta`) — modeling MLIR's design, cross-dimensional interactions, and isomorphic composite operations (`Op = <Schema, Impl>`), verified differentially against real MLIR ODS and the MLIR verifier.

## Architecture (`spec/unified-metamodel.md`)

Every operation — whether a native MLIR op imported from ODS or a custom composite op derived from a graph — shares the exact same 6-dimensional `Schema`:

1. **Ports & Types**: `One / Opt / Var` port groups, segment sizes, rank-unbounded `TypeTerm`/`Shape`, type/shape/layout constraints.
2. **Attrs**: Strict separation of semantic **Properties** (with value domains & cross-dimensional participation) vs discardable **Metadata** (ignored by derivation).
3. **Regions & Structure**: `SSACFG` vs `Graph` regions, unified `RegionFlow`, multi-block CFG `BranchOpInterface` type flow, captures, `IsolatedFromAbove`, `AutomaticAllocationScope`.
4. **Symbols**: `Definer / Table / User` roles, `free_syms` propagation, and `Attr <-> Symbol -> Type` signature coupling.
5. **Effects & Semantics**: Port-targeted `MemoryEffects`, recursive region effect bubbling, sound non-escaping local allocation/read/write elimination (`Pure` / `Speculatable`).
6. **Traits & Interfaces**: `Derived` (automatically inferred for composite ops), `Parametric` (`CastOpInterface`, `RegionBranchOpInterface`, `DestinationStyleOpInterface`, `OffsetSizeAndStrideOpInterface`, `IndexingMapOpInterface`, `SymbolUserOpInterface`), and explicit `Opaque` boundaries for long-tail C++ verifiers.

## Directory Layout

- `spec/unified-metamodel.md`: Core metamodel specification.
- `formal/`: Pure Lean 4 formal verification (0 `sorry`, zero external dependencies):
  - `MetaModel.lean`: Machine-checked soundness of core metamodel laws (substitution, nesting = inlining, local effect elimination, attr domain narrowing, private symbol isolation).
  - `MlirCore.lean`: Dialect-generic nested-region MLIR-isomorphic IR (`MlirOp`/`MlirRegion` with block args/`MlirFunc`/`MlirModule`), pluggable `DialectSem` interface (flat ops + `RegionControl.{branch, loop}` + type-safe `valHasType`), quantitative Higham Bernoulli-Nat `@proof.budget` certificate (`budget_cert_of_nat`), symbolic-bound loop invariant obligation discharge (`runLoopObligs_of_invariant`), and universal meta-theorems proved once for ALL programs and ALL nesting depths (`eraseProofs_sound`, `dceOps_sound`, `applyRuleOps_sound`, `rewriteFixpoint_sound`, SSA-scoped cross-dialect lowering `lowerScopedOps_sound`, `compileVerifiedPipeline_sound`, and width-polymorphic `arithScfLoweringCompiler_sound` with `scf.if → arith.select` lowering for `arith + scf.if + scf.for + proof`).
  - `MlirMemCore.lean`: Dialect-generic stateful memory & effect-aware optimization kernel (importing `MlirCore`): pluggable `StateDialectSem V M` with `EffectSound`, `FlatTypePreserving`, and `HoistableSound` contracts; stateful nested-region evaluator (`evalOpsS` / `evalFuncS`) and invariant-based loop obligation verifier (`runLoopObligsS_of_invariant`); universally proved `@proof.*` erasure (`evalOpsS_eraseProofOps`), effect-aware recursive region DCE (`dceOpsS_sound` — erases dead pure ops while preserving effectful `memref.*` ops and effectful `scf.for` regions), and certified Loop-Invariant Code Motion (`licmOps_sound` — hoists pure total loop-invariant ops out of `scf.for`, proved sound even on 0-trip loops without SSA uniqueness preconditions); instantiated for width-polymorphic `memArithDialect w` (`arith + scf.if + scf.for + memref.{alloc, load, store} + proof`) via `memArithCompiler_sound`.
  - `LinalgSem.lean`: Dimension- & bitwidth-polymorphic formal semantics (`∀ w m k l n`) of `linalg.{matmul, add, transpose, fill}` over `BitVec w`.
  - `TilingSem.lean`: Machine-checked soundness of 3D `(M, N, K)` & `(N, M, K)` MLIR `linalg.matmul` loop tiling + loop interchange (`scf.for` + `tensor.extract_slice`/`insert_slice`, arbitrary non-dividing tile sizes).
  - `ConvSem.lean`: Machine-checked soundness of strided multi-channel 3-reduction-axis 2D convolution (`conv2dHWC`), kernel-addition fusion, and `conv2d = im2col + linalg.matmul` lowering for all bitwidths `w`, dimensions, and strides.
  - `FloatSem.lean`: Machine-checked IEEE-754 floating-point Higham forward error bounds (`γ(u, r) = (1 + u)^r - 1`, O(1) Bernoulli-Nat budget certification for distributivity fusion & Split-K reduction) and strict bit-exact 3D non-dividing in-place tiling (`genTiledMatMulMNK_exact` / `NMK_exact`) over arbitrary non-associative, non-commutative `(fadd, fmul)`.
- `model/meta/`:
  - `types.py`, `constraints.py`, `schema.py`: 6-dim IR & constraint primitives.
  - `simplify.py`: Fast algebraic simplification, ground evaluation (`Permute`, `BroadcastTail`, `Concat`, `RankReduce`, `ReshapeGroup`, `NumelEq`, `SliceShape`, `IndexingMap`), domain intersection, variable elimination.
  - `derive.py`, `check.py`, `symbols.py`: 6-dim composite op derivation, uniform 3-valued instance checking (`accept` / `reject` / `unknown`), nested `SymbolTable` & visibility rules.
  - `interfaces.py`, `ods_adapter.py`: Real MLIR ODS JSON importer & cross-dialect interface rules.
  - `ir_bridge.py`, `corpus_audit.py`: Real MLIR IR (`mlir.ir`) ↔ `GraphImpl` bridge, MLIR re-emission (`arith` & `linalg` tensors), LLVM JIT execution (`one-shot-bufferize` + `convert-linalg-to-loops` + `ExecutionEngine`), and batch mutation differential auditor.
  - `lean_export.py`, `rewrite.py`, `tiling.py`, `pipeline.py`, `conv_pass.py`, `float_pass.py`, `proof_dialect.py`: Native MLIR IRDL `@proof` dialect (`proof.assert_eq`, `proof.equiv`, `proof.budget`) + precompiled `.olean`-cached zero-semantic-gap nested-region `mlir.ir <-> Lean 4 MlirCore / MlirMemCore` bridge (verifying path- & iteration-sensitive `@proof.assert_eq` across nested `scf.if`/`scf.for` & stateful `memref` regions, O(1) Higham `@proof.budget`, and module-level `@proof.equiv` before `Prop`-like erasure, effect-aware recursive DCE, canonicalization, certified `scf.if → arith.select` lowering, and certified LICM), live Python → Lean 4 certificate export, Verify-Before-Rewrite engine, Verified MLIR Tiling Pass, end-to-end Verified Compilation Pipeline, Verified Conv2d Lowering Pass, and Verified IEEE-754 Float Compilation Pass.
  - `query.py`: Isomorphic `port_summary`, `connectable`, `suggest_ops`, `ai_spec`.
  - `smt.py`: Optional quantifier-free Z3 bridge.
  - `test_meta.py`: Unit, MLIR verifier differential, Lean 4 certification, and LLVM JIT test suite.
- `model/odsjson.py`: TableGen JSON loader.
- `scripts/check_all.sh`: Verification entrypoint.
- `legacy/`: Archived earlier-generation prototypes (`legacy/model/`, `legacy/dev/`).

## Quick Verification

```bash
bash scripts/check_all.sh
```

Batch corpus audit against upstream MLIR `.mlir` files (with mutation differential checks):

```bash
PYTHONPATH=model python3 -m meta.corpus_audit --mutate path/to/ops.mlir ...
```
