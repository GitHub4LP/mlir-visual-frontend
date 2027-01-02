# MLIR Essence

Build reusable MLIR operations and reason about their static contracts. The Lean 4 kernel derives an `OpSchema` from a graph. A new graph can use that schema alongside native declarations. The Python bridge translates TableGen and MLIR, calls Lean and checks results against upstream MLIR.

Start with the [requirements](spec/REQUIREMENTS.md) and [modeling foundations](spec/FOUNDATIONS.md). The [implementation audit](spec/MODEL_AUDIT.md) tracks unresolved obligations. The [theorem index](spec/THEOREMS.md) states the scope of the proofs. The [original design](spec/mlir-essence-v1.md) is a reference.

## Where to start

| Task | Entry points |
|---|---|
| Import declarations and IR | [TableGen](bridge/ods_to_essence.py), [MLIR](bridge/mlir_ir_bridge.py), [session API](bridge/essence_session.py) |
| Interpret a declaration | [Terms and formulas](essence/Essence/Term/Constraint.lean), [schemas](essence/Essence/IR/Schema.lean), [graphs](essence/Essence/IR/Model.lean), [environment](essence/Essence/Environment.lean) |
| Derive a schema | [Normalization](essence/Essence/Unify/Normalize.lean), [schema derivation](essence/Essence/Unify/Canonical.lean), [derivation laws](essence/Essence/MetaTheory.lean) |
| Reason about composition | [Shared bindings and choice](essence/Essence/Composition/), [boundary contracts](essence/Essence/Contract.lean), [queries](essence/Essence/Query.lean) |
| Transform graphs | [Composite library](bridge/composite_lib.py), [boundary maps](essence/Essence/Tau.lean), [graph transformations](essence/Essence/Morphism/) |
| Run the kernel | [CLI](essence/Essence/Main.lean), [Python client](bridge/essence_kernel.py), [examples](essence/Essence/Examples/Walkthrough.lean), [verification](scripts/check_all.sh) |

Lean proofs are relative to the supplied declarations and assumptions. `ImportStatus` records translation limits. Reconciliation covers the supplied inventory. A driver's verdict covers the obligations it checks. Runtime equivalence is outside scope.

## Reading query results

For a graph, `derive` reports `constructibility` from formation, joint constraints and outstanding symbols. `witness` gives one assignment in the declared term model. It imposes no new inference law. With pending `requests` the example is conditional on those verifier calls. Missing evidence or incomplete search can leave the decision `unknown`. Verify concrete MLIR separately.

Use `kernel.instantiate(schema, terms={...}, ranges={...})` to fix any public variables by name. Replay a [witness or counterexample](bridge/test_construction.py) with `kernel.instantiate(schema, example)`. Replay uses declaration order across renamed slots and recomputes all requests. Term readings cover scalar ports, property fields and signature variables. Range readings cover port groups, region endpoints and successors.

Use `verdict` for decisions. In a connection query, `accept` certifies at least one common instance. The compatibility bit `connectable` stays true until a conflict is proved. Opaque predicates or an inconclusive model search give `unknown`.

Use `preserve_concrete_types=True` to keep concrete types outside the operation list. The bridge reads named input bindings from `boundary.inputTypes` and flat output indices from `boundary.resultTypes`. `portConstraints` preserves nonliteral requirements. An abstract target can constrain a later use while its exact type remains open.

For [partial wiring](bridge/test_wiring.py), `kernel.wiring(instances, links, bindings=...)` takes an ID-to-schema map and result-to-operand pairs. Each endpoint is `(id, slot, member)` with zero-based indices. Bindings can fix terms and ranges per ID. Read the joint types in link order from `witness.terms`. The single-wire query selects member zero. Check dominance, region structure and effects on the assembled graph.

For refinement, `constraintVerdict` reports boundary implication separately from structural checks. A checked source model with no matching target disproves implication. An incomplete proof can prevent generic scheduling while leaving the verdict `unknown`. Single-site and greedy rewrites check the actual host after substitution. An accepted path preserves boundary acceptance under the same external assignment and oracle. Signature requirements follow symbols across reordering and deletion. A pending lookup with a `scope` belongs to its original table.

For a structurally checked definition, `kernel.formation(schema, environment=...)` rechecks its [formation requirements](bridge/test_formation.py) without the body. It returns scoped lookups, external calls and site checks. Check `unsat` and actual port bindings separately.

Set `environment.owners` from nearest to outermost. Set `ownersComplete` when the chain ends there. A boundary's `enclosingOp` comes before this chain. Set `bindsOwner` only when the definition retains that owner. Otherwise the caller must satisfy its placement requirements again. [Examples](bridge/test_scope.py) cover binding, relocation and joint checks.

Rewriting and conversion reject rules with conflicting requirements on either complete graph before matching. A viable rule may have extra `sitePremises`. If its placement fails in the actual host, both drivers try the remaining candidates. Success under these premises stays conditional.

For `kind="relate"`, use `select` for one flat comparison or `columns` for an ordered list of selections. Each column concatenates its groups. Apply the same `scope` and `aspects` to each aligned row. See [grouped examples](bridge/test_relations.py).

[Instance bindings](bridge/roles.py) use operand positions followed by result positions. Whole groups can vary in size under the recorded method premise. Partial selections require the observed partition. Type ties alone confer no storage or forwarding claim.

For [region routing](bridge/test_routing.py), `observed` carries a method premise. `declared` supplies the same plan as a local assumption. `pending` makes no claim about destinations. Expanding a plan requires equal split widths at both ends of every pair. The transformed method answer remains a premise.

Keep the optional `supports` vector alongside `effects` when saving a schema. Each entry identifies which result positions can expose a local effect and which always carry its target. Changing the result partition loses this evidence. See [reuse examples](bridge/test_exposure.py).

## Symbolic observations

In a `CompositeLibrary`, call `declare_observation(name, actions)` for each primitive you model. `define_composite` publishes the ordinary schema together with any derived symbolic contract. Use `library.observe(name, arguments, replacement=...)` to query stored definitions under the current laws. [Registration examples](bridge/test_registration.py) include withdrawing a law and checking dependencies.

Use `EssenceKernel.observe(declarations, graph, arguments, definitions=...)` or `essence_cli observe` to compare outputs after rewiring the inputs. Each declaration supplies a `schema` and optional `actions` or `equations`. Listing a primitive assumes total functions in the fixed environment. The kernel then uses its declared algebraic laws. Imported flags alone cannot grant totality.

Pass definitions in dependency order. A node can use `"use": ["dialect", "name"]` in place of its schema. To reuse a result in a fresh process, pass `contracts=[result["contract"]]` and the same primitive schemas, including dependencies of hidden results. The caller supplies the laws again. [Examples](bridge/test_observation.py) cover repeated export and withdrawal of a premise.

A contract carries the grouped schema and outputs for one dataflow block, including functions with a matching return. Within a [graph region](bridge/test_graph_regions.py), nodes may appear in any order. Each output is a term or a list of `pending` dependencies. A `feedback` entry identifies a provider position on a reachable cycle. Other results remain usable. Loading checks bindings and group sizes. Externally supplied contracts are trusted declarations. The round-trip guarantee covers unmodified kernel exports. Keep the body for inlining.

An action specifies operand and result group sizes in `inputs` and `outputs`. Given `arguments = σ` and `results = ρ`, it promises `F(x ∘ σ)[i] = F(x)[ρ[i]]`. Optional `conditions` pair predicate names with argument indices. Count flattened operands first, then property variables in declaration order (payload and any declared storage type). Rewiring keeps fields fixed. [Examples](bridge/test_observation_fields.py) show how a caller supplies an open field or a fixed term.

An equation starts with `count` variables numbered from zero. Each row of `calls` reads earlier positions and appends all the results. `lhs` must select an application that binds every variable. For example, [this law](bridge/test_equations.py) states `m(x,m(x,y)) = m(x,y)`.

```python
law = dict(inputs=[1, 1], outputs=[1], count=2, calls=[[0, 1], [0, 2]], lhs=3, rhs=2)
library.declare_observation("trial.m", equations=[law])
```

Pass `replacement` to compare a candidate graph with the original. By default the candidate is the graph itself. Each entry of `arguments` or `results` selects an original flattened position for a candidate position. The result map defaults to identity for equal arities.

- `correspondence` compares candidate rows with original columns under the declared laws.
- `transport` checks the selected equations together with the joint type constraints. An equation can be proved even when the wiring is ill-typed.
- Check `wellFormedness`, effects, aliases and other host requirements separately before rewriting.

## Composite operations

Use [`CompositeLibrary.compose`](bridge/test_assembly.py) to build and register a dataflow block from declarations. The following example uses `PYTHONPATH=bridge`.

```python
from composite_lib import CompositeLibrary
from ods_to_essence import load_upstream_dialects, term_int

lib = CompositeLibrary(load_upstream_dialects(["builtin", "func", "arith"]))
ops = {"m": "arith.muli", "a": "arith.addi"}
links = [(("m", 0, 0), ("a", 0, 0))]
first = lib.compose("mixed", ops, links, [("a", 0, 0)])
again = lib.compose("reuse", {"p": "custom.mixed"}, [], [("p", 0, 0)])
text = lib.emit_native_mlir(again, [term_int(32)] * 3)

caller = lib.compose("entry", {"c": "func.call"}, [], [("c", 0, 0)], calls={"c": again})
module = lib.emit_module([(caller, [term_int(32)] * 3), (again, [])])
```

Free operands become inputs in declaration order. Use `inputs` to group or reorder uses. An empty group declares an unused input. Outputs may select a result, a public input by index or a local block parameter with `{"argument": i}`. For example, `lib.compose("flip", {}, [], [1, 0])` swaps two inputs without an operation. `assembly.chosenWidths` lists instances whose topology needed a witness. Supply `sizes={id: (operand_lengths, result_lengths)}` to select another layout. The configurable `budget` bounds operand and result occurrences before expansion. Exceeding it leaves construction unresolved.

[`native_report`](bridge/test_program.py) takes input types in port order or a partial SSA type map. Lean builds a module using the selected `table`, `owner` and `exit` declarations. Keep `pathVerdict`, `wfReport`, `constraintVerdict` and `pending` with the candidate. An unresolved verifier can remain even when the emitted text verifies natively.

Use [`calls`](bridge/test_link.py) for a retained symbol reference. This selects a direct call forwarding all positions with exact type agreement. `module_report` solves the definitions together under one environment. Pass `[]` to leave a member's types open. Use `name=` for a named table. Pass its `host` as a member to nest it or to `emit_native_mlir` to emit it directly.

[`regions`](bridge/test_region_assembly.py) maps an owner ID to its ordered bodies. List child IDs in `nodes`, partition uses of block arguments in `arguments`, and select `outputs` for the declared exit. Other inputs remain captures. Supply `transfers` separately. The `"returns"` convention forwards each exit tuple to the parent results. Emission compares selected call and region positions against the native instance. Use `verify_cpp=True` for full native verification or `False` to inspect a candidate without it.

For [multiple blocks](bridge/test_block_assembly.py), give `blocks` or a region body an ordered map from label to block. The first block is the entry. Each `successors` pair selects a target label and a forwarding operand group on the terminator. Put outputs on each return. [Readback](bridge/verification.py) checks target and operand positions even when types coincide.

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

The [driver](essence/Essence/Morphism/Convert/Splice.lean) splices single-block rules with one SSA value per port. Creation requires distinct RHS bindings and locally defined results. New results stay private. A new input uses a zero-input cast and keeps an `unknown` obligation until materialized.

`EssenceSession.convert` uses Lean's `generatedTypes` and ordered `convertedValues`. Each entry records the materialized `newVal` and its provider after cancellation (`finalVal`, null if eliminated without a surviving definition). Lean rechecks each `type_map` group before emission. Missing concrete types block emission.

`signatureVerdict` checks ordered providers at the entry, every return and the grouped public boundary. For modules it tracks changed definitions and direct calls through nested tables. `pendingSignatureUses` identifies references that prevent a safe signature change. Null means the check did not apply or run. Inspect `castRedirects` and `pathVerdict` separately for provisional cancellations.

## Quick Verification

Inside `essence/`, use `lake build +Essence.Term.SubstitutionLaws` to check a single module and its imports. Use `lake build essence_cli` for the executable. The default `lake build` also checks the full theorem index and compile-time examples.

Import the module that owns the required declarations. Use `import` for proof dependencies and `public import` for declarations needed by clients. Reserve `import all` for proofs that require private definitions.

Use the [Lean toolchain](essence/lean-toolchain) and Mathlib dependency declared in `essence/`. On Linux, install `eudsl-tblgen` and matching builds of `mlir-python-bindings` and `mlir-wheel` in `.venv`. The suite builds the [native interface adapter](bridge/successors.cpp) with a C++20 compiler and Python headers. Run `python bridge/successors.py` to build it separately. Without the adapter, method positions remain unresolved and possible sources stay conservative.

```bash
bash scripts/check_all.sh
```

To run only the Lean kernel, use the following command.

```bash
cd essence && lake build && lake exe essence_cli selftest
```

*(Earlier prototype snapshots, including the prior Python `model/meta` + `formal/` sidecar architecture, are archived under tag `archive/legacy-v0`.)*
