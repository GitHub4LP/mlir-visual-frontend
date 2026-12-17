# mlir-visual-frontend

Unified 6-dimensional MLIR metamodel (`model/meta`) — modeling MLIR's design, cross-dimensional interactions, and isomorphic composite operations (`Op = <Schema, Impl>`), verified differentially against real MLIR ODS and the MLIR verifier.

## Architecture (`spec/unified-metamodel.md`)

Every operation — whether a native MLIR op imported from ODS or a custom composite op derived from a graph — shares the exact same 6-dimensional `Schema`:

1. **Ports & Types**: `One / Opt / Var` port groups, segment sizes, rank-unbounded `TypeTerm`/`Shape`, type/shape/layout constraints.
2. **Attrs**: Strict separation of semantic **Properties** (with value domains & cross-dimensional participation) vs discardable **Metadata** (ignored by derivation).
3. **Regions & Structure**: `SSACFG` vs `Graph` regions, unified `RegionFlow`, multi-block CFG `BranchOpInterface` type flow, captures, `IsolatedFromAbove`, `AutomaticAllocationScope`.
4. **Symbols**: `Definer / Table / User` roles, `free_syms` propagation, and `Attr <-> Symbol -> Type` signature coupling.
5. **Effects & Semantics**: Port-targeted `MemoryEffects`, recursive region effect bubbling, sound non-escaping local allocation/read/write elimination (`Pure` / `Speculatable`).
6. **Traits & Interfaces**: `Derived` (automatically inferred for composite ops), `Parametric` (`CastOpInterface`, `RegionBranchOpInterface`, `DestinationStyleOpInterface`, `OffsetSizeAndStrideOpInterface`, `SymbolUserOpInterface`), and explicit `Opaque` boundaries for long-tail C++ verifiers.

## Directory Layout

- `spec/unified-metamodel.md`: Core metamodel specification.
- `model/meta/`:
  - `types.py`, `constraints.py`, `schema.py`: 6-dim IR & constraint primitives.
  - `simplify.py`: Fast algebraic simplification, ground evaluation (including `Permute`, `BroadcastTail`, `Concat`, `RankReduce`, `ReshapeGroup`, `NumelEq`, `SliceShape`), domain intersection, variable elimination.
  - `derive.py`: Full 6-dim composite op derivation (`derive_composite`).
  - `check.py`: Uniform 3-valued instance checker (`accept` / `reject` / `unknown`) and graph inlining.
  - `interfaces.py`, `ods_adapter.py`: Real MLIR ODS JSON importer & cross-dialect interface rules.
  - `ir_bridge.py`, `corpus_audit.py`: Real MLIR IR (`mlir.ir`) -> `GraphImpl` bridge & batch mutation differential auditor.
  - `query.py`: Isomorphic `port_summary`, `connectable`, `suggest_ops`, `ai_spec`.
  - `smt.py`: Optional quantifier-free Z3 bridge.
  - `test_meta.py`: Unit & MLIR verifier differential test suite.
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
