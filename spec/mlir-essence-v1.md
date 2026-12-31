# MLIR Essence Metamodel & Compositional Metatheory (`v1`)

> **Scope**: Authoritative formal specification for the single-core Lean 4 MLIR Essence Kernel.
> Stops strictly at MLIR `builtin` / upstream dialects and above (no UI/HCI, no LLVM lowering, no JIT, no compiler-pass execution verification).
>
> **Core Principle**: **One Single Source of Truth (Lean 4 Kernel)** + **Thin `eudsl-tblgen` Importer**.
> Never verify modeling op-by-op; instead establish **universal metatheorems** once over the closed essence calculus, with an explicit 3-valued boundary for opaque C++ dialect predicates.

---

## 1. Unified Compile-Time Term Universe (`Term`)

MLIR separates `Type` and `Attribute` primarily for C++ storage/history; conceptually both are **compile-time parameterized algebraic terms** (aligned with xDSL's unification, extended with open dialect constructors and affine objects):

```lean
abbrev DialectName := String
abbrev CtorName    := String
abbrev VarId       := String

inductive Atom where
  | unit
  | bool   (b : Bool)
  | int    (v : Int)
  | str    (s : String)
  | symRef (path : List String)     -- @a::@b::@c
  | dynDim                          -- '?' in shaped types

inductive IntExpr where
  | const (k : Int)
  | var   (v : VarId)
  | add   (a b : IntExpr)
  | sub   (a b : IntExpr)
  | mul   (a b : IntExpr)           -- linear if one side const; nonlinear (e.g. reshape) kept as residual
  | floorDiv (a : IntExpr) (d : Nat)
  | ceilDiv  (a : IntExpr) (d : Nat)
  | mod      (a : IntExpr) (d : Nat)

structure AffineMapTerm where
  numDims : Nat
  numSyms : Nat
  results : List IntExpr            -- dim i as var "d0", "d1", ...; sym j as var "s0", "s1", ...

structure IntegerSetTerm where
  numDims : Nat
  numSyms : Nat
  conds   : List (Bool × IntExpr)   -- (isEq, expr): expr == 0 or expr >= 0

inductive Term where
  | atom    (a : Atom)
  | ctor    (dialect : DialectName) (name : CtorName) (params : List Term)
  | list    (elems : List Term)
  | dict    (entries : List (String × Term))
  | affine  (m : AffineMapTerm)
  | intSet  (s : IntegerSetTerm)
```

### Standard Builtin Constructors (Ordinary `Term.ctor`, Zero Special-Casing)
Builtin types and attributes sit on the **exact same footing** as arbitrary dialect types/attributes (`!gpu.async.token`, `!pdl.operation`, `#linalg.iterator_type<parallel>`):

| MLIR Syntax | Canonical `Term` Representation |
|---|---|
| `i32`, `si16`, `ui8` | `ctor "builtin" "int" [atom (int 32), atom (str "signless" \| "signed" \| "unsigned")]` |
| `f16`, `bf16`, `f32`, `f64`, `f8E4M3FN` | `ctor "builtin" "float" [atom (str kind), atom (int width)]` |
| `index`, `none` | `ctor "builtin" "index" []`, `ctor "builtin" "none" []` |
| `complex<E>` | `ctor "builtin" "complex" [E]` |
| `tensor<S x E, enc>` | `ctor "builtin" "tensor" [S, E, enc]` where `S = ctor "builtin" "unranked" [] \| ctor "builtin" "shape" [dims]` |
| `memref<S x E, layout, space>` | `ctor "builtin" "memref" [S, E, layout, space]` |
| `vector<fixed x [scalable] x E>` | `ctor "builtin" "vector" [list fixed, list scalable, E]` |
| `(T₁, ...) -> (R₁, ...)` | `ctor "builtin" "fn" [list inputs, list outputs]` |
| `tuple<T₁, ...>` | `ctor "builtin" "tuple" [list elems]` |
| `!dialect.ty<p₁, ...>` / `#dialect.attr<p₁, ...>` | `ctor dialect name [p₁, ...]` |

> **Why this kills ad-hoc bloat**: `ElemEq`, `ShapeEq`, `ContainerEq`, `RankEq`, `LayoutEq`, `EncodingEq`, `ScalableEq`, `Signless`, and arbitrary Dialect Type/Attr matching all collapse into **one structural pattern combinator `Param(d, n, [c₁, ..., cₖ])`**.

---

## 2. Three-Sort Dependent Constraint Calculus (`Constraint`)

Every Op signature is a **dependent telescope** over exactly **3 variable sorts**:
1. **`TermVar`**: compiles to a `Term` (types, element types, shapes, encodings, layouts, properties, attributes).
2. **`IntVar`**: compiles to an `Int` (bitwidths, ranks, static/symbolic dimensions `M, N, K`, segment lengths, axis indices).
3. **`RangeVar`**: compiles to a `List Term` (variadic/optional operand types, result types, region arg/result lists, variadic regions/successors).

### 2.1 Constraint Grammar

```lean
inductive IntCmp where | eq | ne | lt | le

inductive TermConstraint where
  | any
  | eqConst   (t : Term)
  | base      (dialect : DialectName) (name : CtorName)
  | param     (dialect : DialectName) (name : CtorName) (params : List TermConstraint)
  | listOf    (elem : TermConstraint) (len : Option IntExpr)
  | intVal    (v : VarId)                     -- matches atom (int k) and binds IntVar v = k
  | var       (v : VarId) (inner : TermConstraint)
  | allOf     (cs : List TermConstraint)      -- lattice meet (∧)
  | anyOf     (cs : List TermConstraint)      -- lattice join (∨)

inductive RangeConstraint where
  | anyRange
  | single    (c : TermConstraint)
  | rangeOf   (c : TermConstraint)
  | rangeLen  (inner : RangeConstraint) (len : IntExpr)
  | rangeVar  (r : VarId) (inner : RangeConstraint)
  | concat    (parts : List RangeConstraint)  -- segment concatenation

inductive Constraint where
  | termSat   (v : VarId) (c : TermConstraint)          -- ρ_T(v) ⊨ c
  | termEq    (v₁ v₂ : VarId)                           -- ρ_T(v₁) = ρ_T(v₂)
  | relate    (test : GroupRelation) (refs : List BindingRef)  -- ordered term and range reads
  | rangeSat  (r : VarId) (c : RangeConstraint)         -- ρ_R(r) ⊨ c
  | rangeEq   (r₁ r₂ : VarId)                           -- ρ_R(r₁) = ρ_R(r₂)
  | rangeAt   (r : VarId) (idx : IntExpr) (v : VarId)   -- ρ_R(r)[idx] = ρ_T(v)
  | rangeLenEq (r : VarId) (len : IntExpr)              -- |ρ_R(r)| = ⟦len⟧
  | intRel    (cmp : IntCmp) (lhs rhs : IntExpr)        -- linear or nonlinear integer relation
  | dimSum    (r : VarId) (axis : IntExpr) (out : IntExpr) -- sum of axis dims across variadic range (e.g. concat)
  | opaque    (id : String) (termDeps intDeps rangeDeps : List VarId) -- 3-valued external C++ verifier boundary
```

### 2.2 Exact Semantics & 3-Valued Opaque Boundary

Let an assignment be `ρ = (ρ_T : VarId → Term, ρ_I : VarId → Int, ρ_R : VarId → List Term)`, and an external oracle for opaque C++ predicates be `𝒪 : String → Env → Option Bool` (`some true` = accept, `some false` = reject, `none` = unknown/undecidable).

- Every core constraint `c ≠ opaque` has an **exact Boolean/Prop denotation** `satCore ρ c : Prop` (recursive structural matching for `TermConstraint`/`RangeConstraint`, exact integer arithmetic for `IntExpr`/`IntRel`, ordered projections for `relate`, including the legacy binary `compatShp` input).
- A formula `Φ = (core : List Constraint, opaques : List OpaquePred)` has **3-valued semantics**:
  - `Accepts 𝒪 ρ Φ  :↔  (∀ c ∈ core, satCore ρ c) ∧ (∀ o ∈ opaques, 𝒪 o.id (restrict ρ o.deps) = some true)`
  - `Rejects 𝒪 ρ Φ  :↔  (∃ c ∈ core, ¬ satCore ρ c) ∨ (∃ o ∈ opaques, 𝒪 o.id (restrict ρ o.deps) = some false)`
  - Otherwise `Unknown` (never falsely accepted, never falsely rejected).
- **Locality axiom on `𝒪`**: `𝒪 o.id ρ` depends *only* on `o.deps`. This guarantees that substituting/eliminating unrelated internal variables never invalidates an opaque predicate.

---

## 3. Complete IR Ontology & The 8 Organic Cross-Mechanism Interactions

### 3.1 IR Topology Primitives

```lean
inductive RegionKind where
  | ssaCFG        -- Dominance required; entry block MUST have 0 predecessors
  | graphRegion   -- Cycles allowed; dominance NOT required (e.g., builtin.module, HW graphs)

inductive PortVariadicity where
  | single        -- length = 1
  | optional      -- length ∈ {0, 1}
  | variadic      -- length ≥ 0

structure PortSlot where
  name : String
  variadicity : PortVariadicity
  rangeVar : VarId          -- binds the slot's type sequence in ρ_R (length 1 for single)

structure PropertySlot where
  name : String
  required : Bool
  defaultVal : Option Term
  termVar : VarId           -- binds the property's Term in ρ_T (directly usable in constraints!)

structure RegionSlot where
  name : String
  variadicity : PortVariadicity
  kind : RegionKind
  singleBlock : Bool
  implicitTerminator : Option String
  entryArgRange : VarId     -- entry block argument types (ρ_R)
  yieldedRange  : VarId     -- RegionBranchTerminator forwarded types (ρ_R)

structure SuccessorSlot where
  name : String
  variadicity : PortVariadicity
  argRange : VarId          -- block argument types forwarded to target block (ρ_R)
```

### 3.2 The 7 Orthogonal Mechanism Families (Unified Traits + Interfaces)

Stripping C++ CRTP/vtable distinctions, every modeled MLIR Trait and OpInterface belongs to one of 7 families attached to `OpSchema` (any unmodeled verifying trait/interface emits an explicit argument-bound `OpaquePred`):

1. **Nesting & Scope (`PlacementMech`)**:
   - `hasParent : Option (List OpName)` (disjunction of allowed immediate parents)
   - `hasAncestor : Option (List OpName)`
   - `isTerminator : Bool`, `returnLike : Bool`, `noTerminator : Bool`
   - `isolatedFromAbove : Bool`
2. **Control & Region Value Flow (`FlowMech`)**:
   - `isRegionBranchTerminator : Bool` (invariant: requires `isTerminator = true`, 0 results, 0 block successors)
   - `regionBranches : List RegionBranchEdge` where each edge connects `src : Parent | RegionTerm(rIdx, termOp?)` → `dst : RegionEntry(rIdx) | ParentExit`, carrying `(forwardedRange : VarId, targetRange : VarId, compatMode : Exact | CompatShape)`
   - `invocationBounds : List (Nat × Option Nat)` per region slot (`lower ≥ 0`, `upper ≥ lower`)
3. **Symbol Scoping & Call Graph (`SymbolMech`)**:
   - `isSymbolTable : Bool`
   - `symbolDef : Option Visibility` (`public | private | nested`, bound via `sym_name` property)
   - `symbolUses : List SymbolUseSpec` (referencing property `propVar`, optional expected callee/target `OpName` or `fn` signature `TermConstraint`)
   - `callable : Option (CallableSpec)` (maps entry region args & `returnLike` results to `fn` signature)
4. **Resource-Scoped Effects, Aliasing & Speculation (`EffectMech`)**:
   - `effects : EffectSet`: either `known (List EffectInstance)` or `unknown`
     - `EffectInstance = (kind : Read|Write|Alloc|Free, resource : String, target : OperandSlot | ResultSlot | SymbolRef | Global)`
   - `recursiveMemoryEffects : Bool` (aggregates effects of all ops inside all owned regions)
   - `aliasing` records possible result-to-operand edges for escape analysis. Its subset `forwarding` records exact single-value bindings. An absent field supplies no such evidence.
   - Optional `elements` gives operand and result group lengths and the same two relations over zero-based flattened positions. At matching lengths its aliases must project to the declared slot relation and its exact bindings must preserve singleton promises. Otherwise the instance uses the slot products and singleton promises alone.
   - `speculatability : Always | Conditional | Recursive | Never`
   - **Derived MLIR Law**: `Pure ↔ (effects = known [] ∧ speculatability = Always)`.
5. **Segment Layout (`SegmentMech`)**:
   - `attrSizedSegments : {operands, results, regions, successors : Bool}`
   - `sameVariadicSize : {operands, results, regions, successors : Bool}`
   - Directly encoded as `IntRel` / `rangeLenEq` constraints linking `operandSegmentSizes` properties to slot `RangeVar` lengths!
6. **Algebraic & Type-Inference (`AlgebraicMech`)**:
   - `declaredRelations` records native identities. The [ordered formula](FOUNDATIONS.md#evidence-and-open-boundaries) carries the actual requirements.
   - `sameOperandsAndResultType` claims exact type equality. `inferableResultSlots` identifies results determined by operand types.
   - `commutative : Bool`, `idempotent : Bool`, `constantLike : Bool`
7. **High-Level Interfaces (`InterfaceMech`)**:
   - `isViewLike`, `isDestinationStyle`, `isBufferizable`, `isOffsetSizeStride`, `isLoopLike`, `isBranchOp`, `isInferShapedType`, `isValueBounds`, `isDataLayout`.
   - ODS `models` retain qualified interface IDs and method names. Derived facts and legacy flags never register a model.

**Use environment.** `OpSchema.dependencies` records interface lookups by dialect, name, ID and optional method, or an expected type layout entry with an outer-to-inner scope path. A graph carries these requirements across abstraction. `boundary.environment` supplies declarations, registrations and effective layouts for this use only. An explicit `layoutScope` labels the regions of its node. An unidentified layout scope blocks ambient lookup.

`environmentChecks` reports each lookup. Direct declarations precede attachments and dialect fallback. A promise alone supplies no model. Method names do not discharge instance predicates. Layout checks compare exact entries in supplied effective specifications. They do not compute type properties or establish nested layout compatibility.

### 3.3 The 8 Cross-Mechanism Interaction Laws (Intrinsic IR Well-Formedness)

An IR node/graph is **intrinsically well-formed (`WF`)** iff ALL 8 interaction laws hold simultaneously:

| # | Organic Interaction | Exact Formal Rule |
|---|---|---|
| **L1** | `SSACFG` × Dominance × `IsolatedFromAbove` | Block arguments and results have unique `ValueId`s across a composite, including nested regions. An input may bind an entry argument. Text names can repeat in separate scopes. For unique block IDs, dominance uses all paths from entry. A dead predecessor cannot remove a dominator at a reachable join. In every `ssaCFG` region: (a) entry block has 0 CFG predecessors; (b) every operand referencing a value in the same region is dominated by its definition (earlier op in same block, or strictly dominating block); (c) a reference to an ancestor-region value is legal iff **no** enclosing op on the path has `isolatedFromAbove = true` AND the def dominates the ancestor op in that ancestor region. In `graphRegion`: (a)-(b) relaxed (cycles legal), (c) still enforced! |
| **L2** | `Properties` × `Discardable Attrs` × Types | Every required property in `OpSchema.properties` is present and bound to its `TermVar` in `Φ`, participating directly in type/shape/int constraints. Discardable attributes sit outside `Φ` (open metadata; never break core typing unless dialect-attached verifier is registered as `opaque`). |
| **L3** | Variadic Ports × `SegmentMech` | Flat operand/result/region/successor lists partition into `PortSlot` slices whose lengths satisfy `PortVariadicity` (`=1`, `≤1`, `≥0`), `sameVariadicSize`, and `attrSizedSegments` property vectors. |
| **L4** | CFG `Successors` × `RegionBranch` × Terminators | In `ssaCFG` regions: every block ends with an op having `isTerminator = true` (unless enclosing op has `noTerminator = true` or `singleBlockImplicitTerminator`). Block successors forward operand ranges matching target block argument types. `RegionBranch` edges enforce exact/compat range matching between forwarded operands and target region entry args / parent results; `RegionBranchTerminator` must have 0 results and 0 successors. |
| **L5** | `SymbolTable` × Visibility × `SymbolUser` | Names are unique within each table. Lookup starts at the nearest enclosing table and allows forward references. A qualified path descends through named tables. Private symbols are visible only in their own table. |
| **L6** | `MemoryEffect` × `Recursive` × `Aliasing` × `Speculatability` | Effective effects of op `o` = `ownEffects(o)` ∪ (if `recursiveMemoryEffects` then `⋃_{c ∈ regions(o)} effectiveEffects(c)` else `∅`); if any constituent is `unknown`, result is `unknown`. Effective speculatability: `Recursive` resolves to `meet` of contained ops (`Always > Cond > Never`). A local `Alloc` target `%v` is **eliminable** iff `%v` does not escape to any boundary result (directly or through `aliasing`), is not stored into an escaping/global buffer, and all effects on `%v` are contained inside the composite (`Alloc`/`Read`/`Write`/`Free` on `%v` vanish externally). |
| **L7** | `AffineMap` / `IntegerSet` × Symbolic `Dim` | Ranked shape dims are `Term.atom (.int n)` (static), `Term.atom .dyn` (`?`), or `TermVar`/`IntVar` (symbolic dim `M`). `AffineMap` dims/symbols bind directly to `IntVar`s, unifying broadcasting, permutation, concat (`dimSum`), slice offsets/sizes/strides, memref strided layouts, and linalg indexing maps in one `IntExpr` layer. |
| **L8** | Isomorphic `Op = ⟨Schema, Impl?⟩` | A composite Op has the **exact same** `OpSchema` (all 5 slot families + 7 mechanism families) as a native Op, plus an optional `Impl` (a structured graph/region with explicit boundary port/property/region/successor/symbol bindings). Multi-level nesting is closed: a composite Op may freely appear inside another composite Op's `Impl`, including carrying Regions, Variadics, Symbols, and Effects. |

---

## 4. Composite Op Principal-Signature Derivation & 7-Family Typeclass Synthesis

Given a composite definition `C = (G, B)` where `G` is a well-formed internal IR graph/region (whose nodes are native OR already-derived composite Ops!) and `B` is its boundary interface (external operand/result/property/region/successor slots), `deriveComposite(C)` computes the **unique Principal `OpSchema`** in 4 deterministic phases:

### Phase A: Structural & Scope Elaboration (L1, L4, L5)
1. Validate internal `WF` (`SSACFG` dominance / `GraphRegion` legality, terminator rules, local `SymbolTable` uniqueness).
2. Collect free SSA captures `Captures(G)` (values referenced inside `G` not defined in `G` and not bound to `B.operands`).
   - Synthesize **`isolatedFromAbove := (Captures(G) = ∅ ∧ ∀ r ∈ B.regions, ...)`** (if the user declares `isolatedFromAbove = true`, `Captures(G) ≠ ∅` is an immediate static error!).
3. Collect internal symbol definitions `SymDefs(G)` and symbol uses `SymUses(G)`:
   - Resolve internal `SymbolUse`s against internal `SymDefs` per visibility law L5;
   - Export open uses as named requirements. An unresolved lookup inside a table retains its scope through abstraction. No outer definition can satisfy it.

### Phase B: Dependent Constraint Aggregation
Instantiate each internal node `u ∈ G` with namespaced variables `(v_T, v_I, v_R)` from `Schema(u)`, and conjoin:
1. All instantiated node constraints `Φ(u)` (both core and `opaque`);
2. All intra-graph SSA wire equalities (`termEq` / `rangeEq`) and block-arg / `RegionBranch` forwarding equalities, including arity and ordered type agreement for every top-level `ReturnLike` exit in an SSA CFG;
3. All boundary bindings connecting `B`'s external `(operands, results, properties, regions, successors)` variables to internal ports;
4. All segment layout constraints (L3).

Let `V_ext` be the boundary variables of `B` (plus any external capture/symbol variables), and `V_int` be all strictly internal variables.

For [substitution](MODEL_AUDIT.md), prove the schema implication once. At each use, check the actual bindings and witness separation, including opaque arguments. Lift the rule through enclosing regions in their own scopes. At the outer block, redirect reads and exports simultaneously. Preserve visibility and require all redirect equations in the same type assignment. A dead pure node can disappear when no use, symbol, terminator, token or delegated binding requires it.

### Phase C: Canonical Unification, Lattice Projection & Exact Residual Retention
Run the proven-terminating fixed-point simplifier `canonicalize(Φ, V_ext)`:
1. **Structural Term Unification (`Param` Decomposition & Lattice Meet)**:
   - Unify `termEq(x, y)` via union-find with canonical representative preference **`V_ext` over `V_int`** (so internal variables automatically collapse onto external boundary variables!).
   - Meet multiple `termSat(x, c₁) ∧ termSat(x, c₂)` using `meetTermConstraint`:
     - `param d n ps₁ ⊓ param d' n' ps₂`: if `(d,n) ≠ (d',n')` ⇒ **`Unsat`**; else `param d n (zipWith meet ps₁ ps₂)` (recursively unifying element types, shapes, ranks, layouts, encodings, and arbitrary dialect params in ONE rule!).
     - `anyOf [a₁, ..., aₘ] ⊓ c` ⇒ `anyOf (filterNonEmpty (map (meet · c) [a₁..aₘ]))` (if empty ⇒ **`Unsat`**).
     - `var v c₁` emits `termEq(x, v) ∧ termSat(v, c₁)`.
2. **Range & Segment Unification**:
   - Unify `rangeEq(r₁, r₂)` (preferring `V_ext`); decompose `single(c)` ↔ length 1 + `termSat`; propagate `rangeOf(c)` across `rangeAt(r, i, v)`; unify `concat` segments against `rangeLenEq`.
3. **Integer / Dimension / Bitwidth Closure**:
   - Propagate exact `IntVar` equalities (`intRel eq x e`, preferring `V_ext`), fold constants, maintain tight `[lo, hi]` intervals per `IntVar`, and compute transitive closure on `<` and `≤` (detecting strict cycles `w < ... < w` ⇒ **`Unsat`**, projecting transitive external bounds like `w_in < w_out`).
4. **Exact Variable Elimination with Residual Preservation**:
   - Any `v ∈ V_int` that has been substituted by an expression over `V_ext` (via `termEq` / `rangeEq` / linear `IntExpr` equality) is **eliminated**;
   - Any `v ∈ V_int` appearing ONLY in satisfiable unconstrained local facts (e.g. an unconstrained intermediate constant) is discharged if witnessable;
   - **Crucial Completeness Rule**: If an internal variable participates in an irreducible nonlinear relation (e.g. `reshape` volume `∏ sᵢ = ∏ tⱼ` through an intermediate shape) or an `opaque` predicate, it is **retained as an existentially-bound canonical residual** in `Φ_derived` (never silently dropped or over-approximated!).
5. **Boundary Query Projections** (derived directly from `Φ_derived`, zero heuristic guesswork):
   - **Maximal Port Domain** per external slot: the canonical `TermConstraint` / `RangeConstraint` + `IntInterval` bounds on its variable;
   - **Inter-Port Signature Relations**: all simplified constraints touching ≥ 2 external variables (e.g., `elem(in) = elem(out)`, `width(in) < width(out)`, `dim(a, 1) = dim(b, 0)`);
   - **Directional `InferType` Graph**: variables functionally determined by external operands + properties.

### Phase D: 7-Family Typeclass Automatic Synthesis
From `(G, Φ_derived)`, automatically synthesize `C.mechanisms` by universal compositional laws:
1. **Nesting**: `isolatedFromAbove` from Phase A; `hasAncestor` = union of internal `hasAncestor` requirements not already satisfied inside `G`; `hasParent` = none unless `G` delegates root context.
2. **Flow**: If `B.regions ≠ ∅`, compose `RegionBranch` edges along boundary region slots and compute `InvocationBounds` via interval arithmetic (`+` for sequential, `×` for nested).
3. **Symbols**: `isSymbolTable` from `B`; `symbolUses` = unresolved external refs from Phase A.
4. **Effects & Speculation**:
   - Compute `E_raw` over all nodes in `G` (applying L6 recursively on region-bearing internal ops);
   - Trace possible aliases, yields and CFG edges backward from the results and corresponding positions of every return. Escape through stores remains open.
   - Follow exact forwarding for reads, writes, frees and exported results. Keep allocation identity fixed. Hide effects on nonescaping local providers. Require the same provider across every return and explicit incoming edge for exact forwarding. Publish a private effect globally if the result does not carry its target on every path or if multiple results could claim one allocation.
   - Compute `spec := meet_{u ∈ G} effectiveSpec(u)` (respecting `Always > Cond > Never`);
   - Synthesize **`Pure ↔ (E_final = known [] ∧ spec = Always)`**!
5. **Segments**: Synthesize `attrSizedSegments` whenever ≥ 2 variadic/optional slots exist on a side.
6. **Algebraic.** Derive exact equality from proved links among single ports. Derive result sources separately. A composite inherits constraints without acquiring native declarations.

---

## 5. Model-internal guarantees

The [theorem index](THEOREMS.md) records the exact hypotheses. The laws quantify over declarations and graphs.

1. **Boundary formulas.** At a fixed boundary assignment and oracle, the inlined and derived formulas agree on existential acceptance, universal rejection and the remaining unknown case. At a [hygienic use](MODEL_AUDIT.md), the host formula decomposes into independent caller and definition witnesses sharing the declared boundary and ordered group types. For a flat single block under the [splice premises](MODEL_AUDIT.md), physical expansion preserves both formula decisions by transporting private witnesses in both directions. For a checked return removal, retained constraints must recover all exit witnesses jointly with the returned types fixed. In a multi-block split, the renamed CFG edges and return equations account for the continuation forwarding constraints. Under the [multi-block premises](MODEL_AUDIT.md), the original use is equivalent to the caller frame with the renamed retained nodes and forwarding equations. A joint witness check for all inserted branches extends this result to the complete host. Separately, the [L1 composition law](MODEL_AUDIT.md) transports caller and fragment scopes to every read in the expanded host.
2. **Principal signature.** An unsatisfiable result excludes every model. Each accepted assignment has a derived witness with the same external observations and compatible port projections.
3. **Derived facts.** Isolation tracks free captures. Purity requires known empty effects and unconditional speculation. Escape analysis depends on declared aliases. Under the [structural conditions](MODEL_AUDIT.md), a multi-block splice preserves visible escapes and both alias lists when each output position has a corresponding return. Derived type ties do not establish native interface registration.
4. **Substitution.** With the [local and host conditions](MODEL_AUDIT.md), one SSA map preserves diagnostic evidence, contextual refinement and the host effect bound. Bypassing a pure node requires type, path and projection evidence. The empty map covers dead code.

---

## 6. Four Hard Cross-Mechanism Stress-Test Walkthroughs

Before writing a single line of Lean 4, we stress-test the model against the 4 nastiest cross-mechanism patterns in upstream MLIR:

### Walkthrough 1: `arith.extsi` → `arith.addi` (Container Polymorphism + Bitwidth Strict Order + `Pure`)
- **Native schemas** (purely declarative via `Param` + `IntVar`, zero ad-hoc `ElemEq`/`ContainerEq`!):
  - `arith.extsi(x : T_in) -> (y : T_out)`:
    - `T_in  ⊨ anyOf [ParamInt(w₁, "signless"), ParamTensor(S, ParamInt(w₁, "signless"), E), ParamVector(F, Sc, ParamInt(w₁, "signless"))]`
    - `T_out ⊨` matching container with `S, E, F, Sc` **shared via `Var`** and `ParamInt(w₂, "signless")`
    - `intRel lt w₁ w₂` (`w₁ < w₂`), `effects = known []`, `spec = Always` (`Pure`).
  - `arith.addi(a : U, b : U) -> (z : U)`:
    - `U ⊨ anyOf [ParamInt(w₃, "signless"), ParamTensor(S', ParamInt(w₃, "signless"), E'), ParamVector(F', Sc', ParamInt(w₃, "signless"))]`
    - `effects = known []`, `spec = Always` (`Pure`).
- **Composite**: `ext_and_add(x, b) = addi(extsi(x), b)`:
  - Wire `y = a` meets `T_out` with `U`:
    - Disjoint branches (`int` vs `tensor` vs `vector`) prune cleanly; surviving branches unify `S' = S`, `E' = E`, `F' = F`, `Sc' = Sc`, `w₃ = w₂`!
  - **Derived Principal Signature**:
    - `x` and `b`/`z` share identical container family & shape/encoding (`S`, `E`, `F`, `Sc`);
    - `elem(x) = i(w₁)`, `elem(b) = elem(z) = i(w₂)` with **`w₁ < w₂`** (`w₁ ≥ 1, w₂ ≥ 2`);
    - `b = z` exact equality; `z` is in `inferableResults` from `b`;
    - Synthesized Typeclasses: **`IsolatedFromAbove`**, **`Pure`**, **`NoMemoryEffect`**, **`AlwaysSpeculatable`**.
  - **Edge case check**: If someone wires `extsi(x) → trunci(y)` back to `w_out = w_in`, `w₁ < w₂ ∧ w₂ < w₁` immediately triggers transitive-closure strict cycle detection ⇒ **`Unsat`**!

### Walkthrough 2: `tensor.concat` → `tensor.reshape` (Variadic `RangeVar` + Affine Dim Sum + Residual Nonlinear Conservation)
- **Composite**: `concat_and_flatten(inputs : Variadic<Tensor>, dim : Prop<Int>, target_shape : Prop<Shape>) -> (out : Tensor)`
- **Constraints aggregated**:
  - `inputs : RangeVar R` with `rangeOf (ParamTensor(shape_i, E, enc))` and shared `rank = k`, shared `dim_j` for `j ≠ dim`, and `dimSum(R, dim, d_concat)` (`d_concat = ∑_{i=0}^{|R|-1} shape_i[dim]`);
  - Intermediate tensor `mid` has shape `S_mid = replace(shape_0, dim, d_concat)` and element `E`;
  - `tensor.reshape(mid) -> out` asserts `out = ParamTensor(S_out, E, enc)` and **nonlinear volume conservation**: `∏_{j} S_mid[j] = ∏_{l} S_out[l]`.
- **Canonicalization**:
  - Internal `mid` type variable and its element/encoding are eliminated (`E_out = E`, `enc_out = enc`);
  - Linear/affine dim relation `d_concat = ∑ shape_i[dim]` stays exact;
  - Nonlinear product `(∏_{j ≠ dim} shape_0[j]) * (∑ shape_i[dim]) = ∏ S_out[l]` is **retained as canonical residual** referencing *only* external variables `R, dim, S_out`.
- **Result**:
  - Port domain for `inputs`: variadic list of ranked tensors sharing element type `E`, encoding `enc`, rank `k`, and all non-`dim` axes;
  - Port domain for `out`: ranked tensor with same `E, enc`;
  - Exactness preserved: **zero false accept, zero false reject** (`Composite ≡ Inlined` holds verbatim!).

### Walkthrough 3: `scf.if` + Local `memref.alloc` / `store` / `load` / `dealloc` (`RegionBranch` + `RecursiveMemoryEffect` + Escape Analysis + `Speculatability`)
- **Case 3a (Clean local scratchpad inside `scf.if`)**:
  - Composite `cond_scratch(cond : i1, x : f32) -> (res : f32)` contains `scf.if cond` whose `then` region executes `%buf = memref.alloc() : memref<1xf32>`, `memref.store x, %buf[0]`, `%v = memref.load %buf[0]`, `memref.dealloc %buf`, `scf.yield %v`, and `else` region executes `scf.yield x`.
  - **RegionBranch** checks `then.yielded = else.yielded = res = f32` (exact type match).
  - **RecursiveMemoryEffect** gathers `{Alloc(%buf), Write(%buf), Read(%buf), Free(%buf)}` from `then`, `∅` from `else`.
  - **Escape & Aliasing analysis** sees `%buf` never flows to `scf.yield`, `res`, or any external memref ⇒ all 4 effects on `%buf` are **eliminated**!
  - All ops are `AlwaysSpeculatable` ⇒ composite **synthesizes `NoMemoryEffect` + `AlwaysSpeculatable` = `Pure`**! *(Directly surpassing `opencompl/lean-mlir`'s coarse 2-point `{pure, impure}` limitation!)*
- **Case 3b (Mutation: swap `load` for `arith.divsi`, OR return `%buf` via `scf.yield`)**:
  - If `arith.divsi` is inside `then`: `NoMemoryEffect` still holds, **but** `speculatability` degrades from `Always` to `Conditional/Never` ⇒ **`Pure` is NOT synthesized** (exact MLIR semantics!).
  - If `%buf` is yielded out (or aliased via `memref.subview` and yielded out): escape analysis marks `%buf` as **escaping** ⇒ `Alloc`/`Write`/`Read` are **preserved** on the result port ⇒ **`NoMemoryEffect` is NOT synthesized**!

### Walkthrough 4: `func.call @helper` inside vs outside a `SymbolTable` (`Symbol` Visibility + `IsolatedFromAbove` + Multi-Level Nesting)
- **Case 4a (Open call composite)**:
  - Composite `call_twice(x : T) -> (y : T)` contains `%t = func.call @helper(x)` followed by `%y = func.call @helper(%t)` (no `SymbolTable` wrapper).
  - **Unification**: `fn_type(@helper) = (T) -> (T)` (input and output types of `@helper` unify because output feeds input!).
  - **Symbol Synthesis**: `@helper` is unresolved internally ⇒ bubbles into `call_twice.mechanisms.symbolUses = [SymbolUse("@helper", expectedFn := (T) -> (T))]`.
  - **Effects**: `func.call` has `unknown` memory effects (unless callee is known pure) ⇒ `call_twice` conservatively gets `effects = unknown`, `spec = Never`.
  - **Isolation**: No external SSA captures ⇒ `isolatedFromAbove = true`.
- **Case 4b (Closed module composite)**:
  - Wrap `call_twice` together with `func.func private @helper(%a : i32) -> i32 { ... }` inside a `builtin.module` (`isSymbolTable = true`, `graphRegion`, `isolatedFromAbove = true`).
  - **Symbol Resolution (L5)**: `@helper` resolves to the internal `private` `func.func`; signature `(T) -> (T)` unifies with `(i32) -> (i32)` ⇒ `T = i32`!
  - Because `@helper` is `private` inside the `SymbolTable`, it **closes completely**: outer composite has `symbolUses = []`!

---

## 7. Implementation Blueprint: Lean 4 Single Core + `eudsl-tblgen` Thin Bridge

### 7.1 Lean 4 kernel layout

```text
essence/
├── lakefile.toml
├── Essence/
│   ├── Term.lean        -- §1-§2: Atom, IntExpr, AffineMapTerm, Term, 3-sort Constraints, exact & 3-valued semantics
│   ├── IR.lean          -- §3: Port/Property/Region/Successor slots, 7 Mechanism families, IR graph, WF (L1-L8)
│   ├── Unify/           -- Modularized certified principal-signature canonicalizer:
│   │   ├── Meet.lean    -- Boundary ExtEquiv, simplifyTC, certified lattice meetTermC
│   │   ├── Propagate.lean -- implicationsOfTermC, unpackCore, mergeTermSats, propagateDerived
│   │   ├── DiffLogic.lean -- IntVar difference-logic closure, contradiction check, exact elimination
│   │   └── Canonical.lean -- Contextual refineCoreWithDoms, canonicalize, projections, deriveComposite
│   ├── Unify.lean       -- Thin umbrella re-export
│   ├── MetaTheory.lean  -- Derivation, diagnostics and mechanism laws
│   ├── Dominance.lean   -- CFG path dominance and Mathlib lattice laws
│   ├── Contract.lean    -- Boundary observations and formula witnesses
│   ├── Query.lean       -- Schema refinement and port connectability
│   ├── Environment.lean -- Contextual interface lookup and scoped layout entries
│   ├── Interface.lean   -- Shaped types, callable, loop, destination and bufferization contracts
│   ├── Affine.lean      -- L7 AffineMap & IntegerSet evaluation, composition, rank consistency
│   ├── Morphism/        -- Graph morphisms and executable engines
│   │   ├── SSA.lean     -- Simultaneous use redirection and dominance
│   │   ├── Core.lean    -- Graph morphisms, block contexts and SSA wiring
│   │   ├── Port.lean    -- Formula transport under SSA equations
│   │   ├── Aliasing.lean -- Instantiated aliases at SSA positions
│   │   ├── Redirect.lean -- Effect targets and escape paths
│   │   ├── Visibility.lean -- Boundary outputs across CFG exits
│   │   ├── Diagnostics.lean -- Diagnostic preservation and dead node deletion
│   │   ├── Instance.lean -- Concrete type evidence
│   │   ├── DRR.lean     -- Declarative rewrite rules
│   │   ├── Binding.lean -- Ordered inputs and final result providers
│   │   ├── Renaming.lean -- Private type witnesses
│   │   ├── Exit.lean    -- Joint recovery of removed return constraints
│   │   ├── Continuation.lean -- CFG splitting and positional forwarding
│   │   ├── CFGSplice.lean -- Caller frame, dominance and escape paths
│   │   ├── CFGEquiv.lean -- Multi-block formula equivalence
│   │   ├── CFGEscape.lean -- Visible paths and caller aliases
│   │   ├── Splice.lean  -- Single-block formula equivalence
│   │   ├── Inline.lean  -- Hygienic graph expansion
│   │   ├── Context.lean -- Host refinement, symbol lookup and local witnesses
│   │   ├── Instantiation.lean -- Schema refinement at actual bindings
│   │   ├── Abstraction.lean -- Caller and definition witnesses at a use
│   │   ├── Substitution.lean -- Structural, contextual and effect preservation
│   │   ├── Nesting.lean -- Lift local evidence through an enclosing operation
│   │   ├── Rewrite.lean -- Hygienic remapping, nested-region/DAG matcher, WF-backtracking runGreedyRewrites + DCE
│   │   ├── Legality.lean-- SSA value-domain inference, DynamicallyLegal, unified materializeBoundaryCast, candidate-enumerating cast cancellation & splicing
│   │   └── Convert.lean -- 1:1/1:N function/module/scf/cf conversion & WF-backtracking transactional runDialectConversion
│   ├── Morphism.lean    -- Thin umbrella re-export and axiom audit
│   ├── Examples.lean    -- 8 executable cross-mechanism walkthroughs
│   ├── Json.lean        -- Thin Lean.Data.Json wire codec (outside the proof kernel)
│   └── Main.lean        -- Native CLI (`essence_cli`) for thin importers & external callers
└── Essence.lean
```

### 7.2 Direct Mapping from `eudsl-tblgen` (`mlir::tblgen::*`) → `Essence`

No regex scraping over raw JSON dumps; every LLVM TableGen C++ object exposed by `eudsl-tblgen` maps directly (with **zero silent constraint drops**: any uncompiled type, attribute, predicate, or C++ verifier emits an explicit argument-bound `OpaquePred` tracked by `ImportStatus`):

| `eudsl-tblgen` C++ Class | Direct Mapping into `Essence` |
|---|---|
| `mlir::tblgen::AttrOrTypeDef` (`AttrDef`/`TypeDef`) + `AttrOrTypeParameter` | Registers canonical `Term.ctor dialect name [paramSorts...]` |
| `mlir::tblgen::Operator` (`operands`, `results`, `properties`, `attributes`, `regions`, `successors`) | Maps 1:1 into `OpSchema`'s 6 slots (`PortSlot`, `PropertySlot`, `RegionSlot`, `SuccessorSlot`) |
| `mlir::tblgen::Constraint` / `Pred` (`CPred`, `CombinedPred`, `SubstLeavesPred`) | Structural ODS combinators (`AnyTypeOf`, `AllOf`, `ShapedContainerType`, `ElementType`) → `TermConstraint` / `RangeConstraint` / `IntRel`; unrecognized type/attr/op predicates → explicit `Constraint.opaque id deps` |
| `mlir::tblgen::NativeTrait` / `InternalTrait` / `InterfaceTrait` | Maps directly to the 7 `Mechanism` families (`IsolatedFromAbove`, `HasParent`, `IsTerminator`, `SymbolTable`, `RegionBranchOpInterface`, `AttrSized*Segments`, `SameOperandsAndResultType`, `ConditionallySpeculatable`, `DestinationStyle`, `Bufferizable`, etc.) |
| `mlir::tblgen::SideEffectTrait` + `SideEffect` | Maps directly to `EffectInstance(kind, resource, target)` & `RecursiveMemoryEffect` |
| `mlir::tblgen::InferredResultType` | Populates `AlgebraicMech.inferableResults` |

---

## 8. Implementation Status & Guarantee Boundaries

Run `bash scripts/check_all.sh` to build the kernel, run the walkthroughs and check the bridge against MLIR. [Kernel proofs](THEOREMS.md) apply to the modeled declarations. `ImportStatus` and differential tests provide separate evidence about import fidelity. See the [mechanism audit](MODEL_AUDIT.md) for unresolved obligations. Runtime value equivalence is out of scope.
