# mlir-visual-frontend

Unified 6-dimensional MLIR metamodel (`model/meta`) enhanced with Lean 4 formal modeling mechanisms (`formal/MetaModel.lean` + `model/meta/lean_model.py`) — modeling MLIR's design, cross-dimensional interactions, and isomorphic composite operations (`Op = <Schema, Impl>`), verified differentially against real MLIR ODS and the native MLIR Verifier.

> **Scope Boundary**: This project stops strictly at **MLIR builtin/upstream dialects and above** (`arith`, `tensor`, `memref`, `scf`, `func`, `vector`, `linalg`, `affine`, plus user/AI-defined composite ops). It does **not** perform LLVM lowering, JIT codegen, or compiler optimization pass verification.

## Architecture (`spec/unified-metamodel.md`)

Every operation — whether a native MLIR op imported from ODS or a custom composite op derived from a graph — shares the exact same 6-dimensional `Schema`:

1. **Ports & Types**: `One / Opt / Var` port groups, segment sizes, rank-unbounded `TypeTerm`/`Shape`, type/shape/layout constraints.
2. **Attrs**: Strict separation of semantic **Properties** (with value domains & cross-dimensional participation) vs discardable **Metadata** (ignored by derivation).
3. **Regions & Structure**: `SSACFG` vs `Graph` regions, unified `RegionFlow`, multi-block CFG `BranchOpInterface` type flow, captures, `IsolatedFromAbove`, `AutomaticAllocationScope`.
4. **Symbols**: `Definer / Table / User` roles, `free_syms` propagation, and `Attr <-> Symbol -> Type` signature coupling.
5. **Effects & Semantics**: Port-targeted `MemoryEffects`, recursive region effect bubbling, sound non-escaping local allocation/read/write elimination (`Pure` / `Speculatable`).
6. **Traits & Interfaces**: `Derived` (automatically inferred for composite ops), `Parametric` (`CastOpInterface`, `RegionBranchOpInterface`, `DestinationStyleOpInterface`, `OffsetSizeAndStrideOpInterface`, `IndexingMapOpInterface`, `SymbolUserOpInterface`), and explicit `Opaque` boundaries for unmodeled C++ verifiers.

## Lean 4 Modeling Mechanisms

Lean 4 participates directly at the **MLIR modeling & design layer** (not compiler pass verification), assisting both humans and AI:

1. **Formal 6-Dim MetaModel Kernel (`formal/MetaModel.lean`, 0 `sorry`, 0 external deps)**:
   - Formal MLIR type/shape universe (`MlirTy`, `Shape`, `Dim`, `ContainerKind`, `ScalarTy`) and full declarative `Constraint` algebra (`eq`, `kindIn`, `elemKindIn`, `bitwidthCmp`, `widthOrder`, `signless`, `rankEq`, `rankCmp`, `shapeEq`, `shapeCompat`, `isStatic`, `permute`, `broadcastTail`, `rankReduce`, `reshapeGroup`, `numelEq`).
   - Machine-checked metamodel laws: substitution, nesting = inlining, attribute domain narrowing, `RegionFlow` equality transitivity, local effect elimination (`all_local_is_pure`), `pure_no_ub_speculatable`, `same_operands_implies_inferType`, private symbol isolation, shape/width algebra theorems, and 6-dim `SchemaRefines` preorder + 3-valued verdict soundness.
2. **Schema Refinement Checking with Counterexamples (`check_schema_refinement`)**:
   - Machine-checks $\Phi_{\text{user}} \models \Phi_{\text{comp}}$ (`MetaModel.SchemaRefines`, 0 `sorryAx`) across all 6 dimensions when a human or AI writes a custom `Schema` for a composite graph.
   - On failure, pinpoints the exact failing dimension(s) and synthesizes a concrete MLIR type counterexample (e.g., `ui32` when `Signless` is forgotten, `f32` when float is accidentally allowed, or effect/capture/symbol/opaque violations).
3. **Proof-Carrying Derived Trait Witnessing (`certify_composite_traits`)**:
   - Produces Lean 4 `Prop` witnesses (`WitnessPure`, `WitnessSpeculatable`, `WitnessIsolatedFromAbove`, `WitnessSameOperandsAndResultType`, `WitnessInferType`, 0 `sorryAx`) certifying traits derived for composite operations.
4. **Symbolic Type/Shape/Width Obligation Discharge (`verify_modeling_obligation`)**:
   - Discharges universally quantified modeling obligations over `MetaModel.MlirTy` (e.g., `WidthOrder` transitivity, `ShapeEq ⊨ ShapeCompat`, `Permute ⊨ RankEq`, `RankReduce` rank bounds).

## Directory Layout

- `spec/unified-metamodel.md`: Core 6-dimensional metamodel specification.
- `formal/MetaModel.lean`: Pure Lean 4 formal 6-dim MLIR metamodel kernel (0 `sorry`).
- `model/meta/`:
  - `types.py`, `constraints.py`, `schema.py`: 6-dim IR & constraint primitives.
  - `simplify.py`: Algebraic simplification, ground evaluation (`Permute`, `BroadcastTail`, `Concat`, `RankReduce`, `ReshapeGroup`, `NumelEq`, `SliceShape`, `IndexingMap`, `LayoutCompat`), domain intersection, variable elimination.
  - `dominance.py`, `affine_model.py`, `dialect_registry.py`: Core MLIR IR mechanisms — SSA dominance & multi-block CFG verification, `AffineMap`/`IntegerSet` algebra, and `DialectRegistry` (`OpInterface`/`TypeInterface`).
  - `derive.py`, `check.py`, `symbols.py`: 6-dim composite op derivation, uniform 3-valued instance checking (`accept` / `reject` / `unknown`), nested `SymbolTable` & visibility rules.
  - `edit.py`: Total frontend edit algebra (`insert_node`, `delete_node`, `rewire`, `disconnect`, `fill_hole`, `set_prop`, `set_op`), first-class typed holes (`edit.hole`), hole completion (`hole_candidates`), and Merkle-fingerprinted `IncrementalWorkspace` (L21 early-cutoff).
  - `lean_model.py`: Live Python ↔ Lean 4 `MetaModel` engine (`check_schema_refinement`, `certify_composite_traits`, `certify_region_dominance`, `certify_affine_composition`, unified `certify_composite_op`, `audit_dialect_trust_boundary`, `VerdictLedger`, `ObligationRecord`).
  - `interfaces.py`, `ods_adapter.py`: Real MLIR ODS JSON importer & declarative cross-dialect interface rules (`Cast`, `DestinationStyle`, `OffsetSizeAndStride`, `RegionBranch`, `LoopLike`, `Branch`, `IndexingMap`, `SymbolUser`) with 0 `ods.*` opaques.
  - `ir_bridge.py`, `corpus_audit.py`: Bidirectional `ModuleIR`/`FuncDef`/`GraphImpl` ↔ MLIR generic assembly bridge, node-level `Location` diagnostic attribution (`verify_module_ir`), native MLIR Verifier differential auditing, and batch corpus mutation auditing.
  - `query.py`: Isomorphic design query API (`port_summary`, `connectable`, `suggest_ops`, `ai_spec`) for humans & AI.
  - `smt.py`: Optional quantifier-free Z3 bridge.
  - `test_meta.py`: Unit, MLIR ODS differential, bidirectional IR round-trip, edit algebra, and Lean 4 modeling verification test suite.
- `model/odsjson.py`: TableGen JSON loader.
- `scripts/check_all.sh`: Verification entrypoint.
- `legacy/`: Archived earlier prototypes (`legacy/model/`, `legacy/dev/`) and archived compiler-pass verification experiments (`legacy/verified_passes/`).

## Quick Verification

```bash
bash scripts/check_all.sh
```

Batch corpus audit against upstream MLIR `.mlir` files (with mutation differential checks):

```bash
PYTHONPATH=model python3 -m meta.corpus_audit --mutate path/to/ops.mlir ...
```
