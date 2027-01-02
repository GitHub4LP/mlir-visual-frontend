# MLIR mechanism audit

[Requirements](REQUIREMENTS.md) govern scope. Prove general laws in Lean relative to trusted declarations. Use instances to test those laws. [Theorems](THEOREMS.md) record the proof boundaries.

## Can a declaration generate the right contract?

**Finding.** The current implementation has useful pieces of the [proposed basis](FOUNDATIONS.md#the-proposed-model). It lacks one binding of roles, requirements and laws that every consumer can instantiate. A structurally correct formula can still refer to the wrong positions.

| Same task | Current evidence | Required construction |
|---|---|---|
| Apply an unfamiliar constraint to an ordered group | [Local predicates](../bridge/type_predicates.py) and [Lean selections](../essence/Essence/Json/Selection.lean) handle known reads and layouts. [Method positions](../bridge/roles.py) are available for selected providers. Other C++ queries remain open. | Obtain positions from a declared selector or instance query. Generate tests by projection and quantification. |
| Reuse a definition in another scope | [Formation](../essence/Essence/Formation.lean) on a published schema recovers the definition's verdict at any site after intrinsic checks pass. | Recheck free dependencies. A new instance still needs actual bindings and its own structural checks. |
| Infer a behavior through several uses | [Symbolic substitution](../essence/Essence/Observation/Wiring.lean) can distinguish wiring that the static relation forgets. [Ordinary registration](../bridge/test_registration.py) can retain this tuple and query it under new local laws. Unknowns affect only dependent expressions. A matching final transfer remains in the checked graph. [Property arguments](../bridge/test_observation_fields.py) use the same source expressions as inference. Attached regions, successors and state-dependent observations remain open. | Instantiate conditional laws and static requirements with one substitution. Preserve common symbols and private choices. |
| Derive observations from dependencies | [Result equations](../bridge/test_graph_regions.py) handle forward reads and feedback within a graph block. Only the arguments of each declared term contribute. | [Least closure](../essence/Essence/Composition/Closure.lean) selects supported observations and their missing prerequisites. The enclosing operation supplies any semantics of cyclic values. |

**Source test.** Renaming ODS groups used to change loop type equality and destination aliases. [Renaming the same declarations](../bridge/test_roles.py) now preserves both. The [native reader](../bridge/successors.cpp) observes ordered positions. [Loop][loop] comparisons retain any delegated compatibility policy. [Destination][dps] ties establish types. [Storage][buf] needs independent evidence. Without the view query, the bridge conservatively retains all possible slot pairs.

**Transfer test.** The same role, read and relation constructions yield a [conditional subset comparison](DERIVATIONS.md#transfer-to-subset-queries) and an additional disjointness guarantee. This tests the language on a mechanism outside its design examples. It leaves the provider and arithmetic interpretation explicit.

## Closure review

### Distinguishing experiments

Using anonymous [graph constructors](../bridge/test_boundary.py), compare direct derivation with a fresh caller given only the exported schema. [Closure](FOUNDATIONS.md#closure-under-reuse) requires agreement on exact observations.

| Construction | Observed difference | Consequence |
|---|---|---|
| [Publish a graph with coincident spellings](../bridge/test_hygiene.py) and reload it in a new process. | Joining names with dots merged independent witnesses. Eliminating variables still read by a deferred signature detached it from the formula. | Separate occurrences, SSA types, signatures and declared names. Preserve joint reads through publication. |
| [Place and reuse](../bridge/test_scope.py) a restricted declaration in different owners. | The former export lost the restriction. Now transparent uses recheck it and retained owners bind it. Pairwise feasible sites may have no common owner. | Use one shared path. Keep outer dependencies open. Physical expansion still needs destination checks. |
| [Export an internal value twice from a CFG with no exit](../bridge/test_formation.py), then hide both results. | Formerly the caller silently accepted. Visibility now stays open at the original positions. A forwarded input needs no such check. | Keep formation obligations through hiding. Termination and the owner's transfer semantics remain open. |
| [Export one allocation twice](../bridge/test_exposure.py), reorder or discard the results, then reuse. | The old global target lost conditional visibility. A caller now hides the event precisely when no supporting result escapes. | Possible reachability preserves visibility. Transferring an access to that allocation requires a definite owner across exits. |

### Replacement criterion

Keep `TermConstraint` for term domains, `OpSchema` for the public signature and static formulas, and `Mechanisms` for views with stated evidence. Preserve the body for physical expansion. Reuse [formula joins](../essence/Essence/Composition/Formula.lean), [observation substitution](../essence/Essence/Observation/Wiring.lean) and [environment resolution](../essence/Essence/Environment.lean) through a shared binding map.

Compare direct composition, regrouping and repeated export on the same fresh declarations. Withhold the body at reuse. Vary positions, sharing, providers and scope. Require the same joint decisions, [conditional laws](#what-must-survive-composition) and promised effect precision, including failed uses. [Context lifting](../essence/Essence/Morphism/Nesting.lean) needs stability and freshness premises. Replace a path when the new construction meets these checks and existing clients can use it without restating facts. Blanket uncertainty or a new special case fails this test.

## What must survive composition

**A schema can lose a law even when its static constraints are exact.** Take total deterministic symbolic functions on a common sort. Assume only that `s(a,b) = s(b,a)`, as in the [upstream declaration of commutativity](https://github.com/llvm/llvm-project/blob/main/mlir/include/mlir/IR/OpBase.td). Keep the same interpretation of `f` at both uses. These are explicit assumptions for this test. Memory effects alone cannot establish them.

```text
P(x,y) = (f(x,y), f(y,x))      P(y,x) = swap(P(x,y))
Q(x,y) = (f(x,y), f(x,y))
```

The output swap of `P` discharges the input swap of `s`. Hence `s(P(x,y)) = s(P(y,x))` in every admitted interpretation. The same conclusion for `Q` fails in the Boolean model `f(x,y) = x`, `s(a,b) = a ∧ b`. Neither producer alone guarantees unchanged outputs under input exchange. Recording just that final property loses the intermediate relation.

**Reproduction.** Use anonymous binary schemas with single slots, equal operand and result types, empty effects and unconditional speculatability. Give both graph definitions the same external name, boundary and node IDs. Change only the order of the second call's operands. In Lean, both graphs passed structural checks and `CanonicalResult.modelVerdict`. [`deriveComposite`](../essence/Essence/Unify/Canonical.lean) returned equal [`OpSchema`](../essence/Essence/IR.lean) values. The distinction was also absent after adding the consumer, both with the producer expanded and with its derived schema. The retained definition still distinguishes the wiring.

**Comparison.** The [Lean experiment](../essence/Essence/Examples/Observation.lean) supplies primitive symbols and the equation for `s`. [`Summary.derive`](../essence/Essence/Observation/Summary.lean) exports the existing schema with a symbolic tuple. Exchanging the inputs of `P` exchanges its outputs. The checker proves invariance after applying `s`, both directly and through the exported contract. Changing the wiring to `Q` or withdrawing the equation removes that proof.

**Declared equations.** [ODS translation](../bridge/native_relations.py) records the unary and binary equations specified in [OpDefinition.h](https://github.com/llvm/llvm-project/blob/main/mlir/include/mlir/IR/OpDefinition.h). Commutativity selects the operand positions, including variadic groups. [Tests](../bridge/test_equations.py) cover unrelated namespaces, fixed parameters and a new guarded identity. Matching is exact for an instance of one pattern. Search across equations has a depth bound. No equation licenses erasure.

**Conditional reuse.** Let `s(a,b) = s(b,a)` require `P(a)`. Swapping the inputs of `s(f(x,x),f(y,y))` is justified by `P(f(x,x)) ∨ P(f(y,y))`. Either side can supply the proof. The same experiment exports this equation and calls the new symbol on the outer arguments of a triple. Evidence about the middle argument cannot discharge either premise.

**Binding.** The [library](../essence/Essence/Observation/Library.lean) resolves primitive and derived uses by dialect and name in one immutable environment. A fresh definition preserves successful derivations. Duplicate names fail. The [query](../bridge/test_observation.py) reloads [publications](../essence/Essence/Observation/Publication.lean) across processes without the body. It checks all primitive schemas, including dependencies of unused results. Changing a law changes what can be proved under that same binding.

**Boundary.** Each summary uses one dataflow block. Graph storage order is immaterial for fixed providers and field bindings. SSA CFG dominance still applies. The caller supplies a fixed interpretation, totality assumptions and any additional equations. Published symbols require a binding proof. Premise discharge and the schema requirements remain separate. The query grants no authority to reorder effects or register traits.

**Abstraction boundary.** The [same proof](../essence/Essence/Morphism/Presentation.lean) covers a canonical schema and a published declaration with renamed witnesses. Keep joint reads, including integer arguments of deferred lookups. Require legal segments and separation from the caller outside this set. The caller and definition share external assignments and agree on every group’s ordered types. Under one oracle, a host accepts for some witness exactly when both sides accept for a compatible pair. It rejects for all witnesses exactly when every pair rejects on at least one side.

**[Inlining][inline].** [Splice.equiv](../essence/Essence/Morphism/Splice.lean) preserves existential acceptance and universal rejection for a single use under the same oracle. The local proof needs no whole-graph verdict. The driver still checks both directions.

[Specialization](../essence/Essence/Morphism/Specialization.lean) checks supplied fields against existing values and moves fixed assignments into the definition. The remaining call must have no pins, including implicit defaults. [Public bindings](../essence/Essence/Morphism/Relay.lean) can share targets on retained nodes. Require a unique source for each intermediate variable. Only those link equations may change in the caller's frame. [Tests](../essence/Essence/Examples/Delegation.lean) check the same wiring conditions in flat and multiblock graphs, including a wrong target.

Assume one flat block, a matching declaration and port groups, distinct results, fresh names, hidden redirected values and stable symbol requirements. Require successful exit checks. The proof starts without prior redirects, concrete input pins, a symbol table, symbol uses or attached regions and successors.

**[Return handling][return].** Forwarding alone cannot authorize erasure. [Exit checks](../essence/Essence/Morphism/Exit.lean) require local, effectively pure transfers. Reconstruct all removed returns together from retained constraints, CFG forwarding and boundary bindings under the same oracle. Fix the SSA types at every return. This proves formula preservation before branch insertion. [Continuation splitting](../essence/Essence/Morphism/Continuation.lean) preserves the renamed CFG edges and adds exactly the positional links from each return to the call results. With a bound call and matching SSA types, these links realize the return equations.

**[Caller context](../essence/Essence/Morphism/CFGSplice.lean).** For one split before a nonempty suffix, neither side may intercept the other's branches. The inliner and proof share `insertPiece`. Moving the suffix preserves the caller's return tuples and adds only the fragment's forwarding edges. With fresh block IDs, the call block dominates the inserted blocks. The caller frame takes its property bindings from the completed insertion, where the new owners exist.

**[SSA dominance](../essence/Essence/Morphism/CFGDominance.lean).** For the same insertion in an SSA CFG, require disjoint, unique block IDs and unique SSA definitions in the result. Check L1 on the caller and separately on the split fragment with only the actual operands in scope. These checks imply L1 on the whole insertion. The proof tracks earlier definitions, moved operations, continuation arguments, successor operands and nested captures across loops and dead exits. Deriving the fragment check from the original definition through renaming and return routing remains open.

**[Multi-block equivalence](../essence/Essence/Morphism/CFGEquiv.lean).** Take one separated insertion as above. Require matching groups, fresh namespaces, stable symbols and successful exit checks. The generic boundary permits delegated properties on retained nodes. It excludes input pins, symbol tables, attached regions and successor slots. The SSA CFG has no predecessor of the entry. The boundary results must name one actual return tuple. Retained nodes can have successors, properties and opaque checks, but no child regions or symbol uses.

`CFGExpansion.frame_equiv` transports witnesses in both directions between the original use and the caller with the renamed nodes and forwarding equations. It preserves the types of unused results. In reverse, the representative tuple recovers the ordered result groups. Every other return agrees through the continuation. Unresolved successor groups keep their opaque arguments.

`CFGExpansion.parts` isolates exactly the extra constraints of the entry branch and the branches replacing returns. If the joint `checkExits` on those nodes accepts against this frame, `CFGExpansion.equiv` preserves both formula decisions for the full splice. This is a sufficient local proof. The driver still checks the submitted hosts in both directions.

**[Escape paths](../essence/Essence/Morphism/CFGEscape.lean).** For a derived declaration with legal segments and group lengths matching the definition, [instantiated aliases](../essence/Essence/Morphism/Aliasing.lean) correspond exactly to paths from each result position in the boundary tuple or a return. A successful split preserves renamed node edges, including nested yields, and connects each return to the continuation.

For a separated insertion, require unambiguous inputs and keep private names disjoint from actual inputs, results, caller ports, returns and frame edges. Entry arguments have no incoming edges. Each internal step starts at a definition with a unique private name, even when several inputs share one caller value. Collapsing these paths proves no new visible escape. If each exported value occurs at its own index on some exit, every original path also has an expanded path. Visible escape membership and both caller alias lists then agree. This structural result allows child regions. Nested formula transport, exact forwarding and effect projection still need separate proofs.

**[Reuse check](../bridge/test_calls.py).** Export properties by key and wrap a unary declaration twice. Literal predicate matching and the first type constraint missed equivalent wrappers. Joint domains and equality of actual requests recover refinement in the installed `complex`, `math` and `index` samples. Their WF checks remain open.

When a witness transfers the core, `unmatchedCalls` lists the remaining requests in that witness's coordinates. Adding them to the source suffices for formula transfer. A different witness may need fewer premises. An empty list alone gives no verdict.

**Substitution boundary.** Apply an accepted schema comparison at the two node IDs. Check actual SSA groups, properties and defaults, scoped signatures, branch constraints, pending hooks and child formulas with the shared terms and ranges fixed. The binding check excludes the schema formula. Failure to separate witnesses leaves the joint problem open. Opaque arguments count as reads. Each node ID identifies one occurrence across the entire nested graph. Independent definitions can reuse IDs.

At each enclosing operation, preserve entry arguments, yield groups and CFG forwarding. Keep symbol entries in order, qualified signatures and nested lookup results fixed. A defining body may change. Check witness separation at each level and retain definitions read by siblings. Respect isolation and layout scopes. Known effects may shrink with allocation evidence retained. Each new alias edge needs an old path.

At the outer block, keep delegated bindings and CFG forwarding. Check placement, structure and symbols on the replacement subtree. [SSA wiring](../essence/Essence/Morphism/Core.lean) fixes frame definitions and tracks only actual reads, including captures, successor arguments and exports. [Freshness](../essence/Essence/IR/Definitions.lean) applies separately to node and value IDs. A replacement may reuse removed IDs. It must avoid duplicates and retained definitions. Values must also avoid inputs. Redirects use an input or preserve the ordered defining blocks. In an SSA CFG, keep the last node before redirection and supply later reads at the splice. These are sufficient conditions. A different dominating block can also be legal.

[Output visibility](../essence/Essence/Morphism/Visibility.lean) accounts for exit dominance and per-exit yields. An internal output with no exit remains pending. Local checks preserve non-rejection. Preserving acceptance also requires resolved replacement checks. [Port equations](../essence/Essence/Morphism/Port.lean) must hold together in one local witness. They transfer reads, yields, CFG forwarding and exports under the same opaque oracle.

[Effect transport](../essence/Essence/Morphism/Redirect.lean) requires a source path for each redirect. `SSA.Ports` checks retained forwarding, allocation identity, and the origins and published slots of corresponding raw effects on the two hosts. This is a conservative sufficient condition. The drivers still check the submitted graphs. Concrete type evidence never upgrades an unresolved generic rule.

## Regression cases and open obligations

[Boundary tests](../bridge/test_boundary.py) use symbolic declarations. The [module conversion test](../bridge/test_morphism.py) also checks emitted IR with the upstream verifier. Each row isolates a distinction a replacement must preserve.

| Distinction | Evidence and limit |
|---|---|
| Source identity vs counts | [Reconciliation](../bridge/test_bridge.py) detects changed slots or bindings and [swapped operands](../bridge/test_ir_bridge.py). A missing inventory cannot certify completeness. |
| Independent vs shared reads | A different final variadic member can pass [individual tests](../essence/Essence/Examples/Selection.lean) and fail agreement. [Local predicates](../bridge/test_type_predicates.py) preserve independent widths and ranks. [Layouts](../bridge/test_projection.py), cardinalities and opaque dependencies remain explicit. |
| Order vs membership | [Native relations](../bridge/native_relations.py) select projections, comparison scope and minimum counts. [Repartitioning](../bridge/test_relations.py) must preserve the anchor. Unsupported inference maps retain a verifier request. |
| Field value vs owner | [Typed fields](../bridge/test_property.py) survive delegation and expansion. A replacement owner with the same field name cannot supply a removed return's property. Ambiguous explicit targets reject. Missing bindings stay open. |
| Signature vs flat assignments | [Regrouping](../bridge/test_signature.py) preserves flat values. [Type evidence](../bridge/test_boundary_types.py) remains positional through splits and redirects without an extra operation. Singleton equations justify comparisons through wrappers. Layout mismatch rules out that correspondence only. |
| Free graph vs callable definition | [Program construction](../bridge/test_program.py) replaces a hand-written caller. Replaying the generated module without its SSA type map recovers the entry and return types. A conflicting map rejects. `exactBody` is explicit. Arbitrary registered callables may use other conventions. Feedback or a blocked schedule leaves sequential construction open. |
| Individual vs joint feasibility | [Replaying a boundary](../bridge/test_construction.py) fixes complete ordered groups as well as scalars. The [joint wiring query](../bridge/test_wiring.py) detects conflicts between separately feasible connections. It checks common-site requirements and types. [Assembly](../bridge/test_assembly.py) rechecks the generated graph and reuses ordinary publication. The [same incidence](../bridge/test_region_assembly.py) covers nesting and [multi-block CFGs](../bridge/test_block_assembly.py). The constructor currently binds fixed region and successor slots. A forwarded group needs a declared selector. A checked example is relative to the term model. Search can miss a witness and does not certify native type registration. |
| Determination vs construction | [Field expressions](../bridge/test_type_sources.py) survive reuse when alternatives agree. Conditions still restrict legal inputs. [Converting the same module](../bridge/test_program.py) selects the same exact rule after a literal becomes a product of forced fields. Equivalence of arbitrary open expressions remains incomplete. |
| Registration vs derived facts | For an undeclared pinned identity the legacy flags remain true. `derivedFacts` records type ties, empty effects and inferability. `declarationVerdicts` stays unknown. Resolving a method leaves instance checks intact. |
| Scoped lookup vs global names | A [retained table](../bridge/test_link.py) keeps its fields across nesting and conversion. Its private node ID cannot name an anonymous scope. Pending lookups remain scoped. A definite layout conflict rejects. Missing or conflicting providers remain unresolved. |
| Open definitions vs closed table | [A retained invocation](../bridge/test_link.py) can constrain a definition before either has a concrete signature. Reversing member order preserves the inferred signatures. Missing direct targets block emission. Selecting whole-tuple agreement is an explicit premise. The native reader checks the actual forwarded ranges. |
| Definition vs occurrence | Repeated uses are legal. Duplicate definitions fail. [Import](../bridge/test_ir_bridge.py) separates identical names across functions. Exporting just the first of `[y,x,x]` preserves `y` through wrappers at matching group lengths. |
| Reachable vs dead predecessors | [Lean and C++](../bridge/test_mlir_oracle.py) distinguish a reachable bypass from a dead predecessor. L1 still checks names, local order and isolation where the [verifier][verifier] skips dead-block operand checks. |
| Produced vs forwarded | [Native ranges](../bridge/test_ir_bridge.py) exclude the selector. [Successor checks][flow] need total arity and a compatibility provider. Missing mappings admit all possible sources without equating their types. Conversion requires disjoint operand positions and stable nested segments. |
| Forwarding vs possible alias | Returns `[x,x]` and `[x,y]` guarantee only the first provider, including [after expansion](../bridge/test_composite_lib.py). A grouped yield through a loop preserves dependencies by position. Equal SSA spellings cannot justify an edge at another position. |
| Local vs escaping storage | Forwarding through wrappers retains a visible allocation. Adding an alias may expose it despite unchanged local effects. Conditional allocation can widen to a global effect. Native alias discovery and escape through stores remain open. |
| Producer vs result type | [A retained read](../bridge/test_origin.py) can block a type-correct replacement. The former suffix test blocked ordinary dead-code removal and conflated dialect types. Preservation currently uses exact producer identity. Other equivalences need evidence. |
| Unused vs erasable | [Dead code removal][dead] preserves an exported symbol with no SSA users. A host effect summary can mask a duplicated write on a return or branch. Check removed and inserted nodes locally, including hooks and arity constraints for unread results. |
| Host success vs general replacement | Matching checks declarations. A refuted splice can yield to another candidate. Drivers check actual bindings, defaults, freshness, effects and aliases. A successful concrete redirect with unresolved evidence supplies no generic refinement proof. |
| Position vs provider | [Port creation](../bridge/test_boundary.py) preserves link order and rejects duplicate or invalid positions. A zero-input cast can verify natively while its provider remains unresolved. In [function conversion](../bridge/test_session.py), replay [each redirect](../essence/Essence/Morphism/Transfer.lean) and check retained positions too. An unsplittable exit rejects. |
| Position vs array index | The [default function update](https://github.com/llvm/llvm-project/blob/main/mlir/lib/Interfaces/FunctionInterfaces.cpp) resizes at the tail. [Signature transport](../bridge/test_indexed_fields.py) follows each image instead. ODS storage getters identify declared fields. Custom providers need their own binding. Splitting an annotated position remains pending. |
| Valid IR vs preserved signature | [Cast cancellation](../bridge/test_morphism.py) can change a signature despite native verification. Match complete ordered tuples, preserve shared readers and require proven endpoints for imported pairs. Retain provisional witnesses and path uncertainty. |
| Execution vs certification | A rejected correspondence blocks success and atomic failure restores the input. `converted` reports policy progress, `pathVerdict` the evidence along the trace and `contractVerdict` the output judgment, including constraint feasibility. |

## Mechanism coverage and reuse

| Official mechanism | Target evidence and gap |
|---|---|
| [ODS and open declarations][ods] | [Raw DAGs](../bridge/ods_to_essence.py) supply ordered slots and bindings, including native properties. A separate translation snapshot detects later changes to opaque dependencies. [IR import](../bridge/mlir_ir_bridge.py) compares node-local identities, segment sizes and successor targets. [Width tests](../bridge/test_partitions.py) exercise the same constraints at import, wiring and connection. Missing partition evidence preserves flat occurrences with a fallback declaration. [Subdivision tests](../bridge/test_subdivision.py) check the declared length field against the raw DAG. [Generated verification](https://github.com/llvm/llvm-project/blob/main/mlir/lib/IR/Operation.cpp) and Lean both require nonnegative counts summing to the enclosing operand count. Arbitrary nesting depth remains open. |
| [IR, regions and scope][ir] | `CompositeDef.delegation` links property and fixed region/successor slots. It remaps exposed branches and multiplies nested invocation bounds on single-block CFG paths. The [adapter](../bridge/successors.cpp) reads CFG ranges and [region transfers](../bridge/test_routing.py) per instance. Regions use the same pairs for type equations, origins and conversion. Unavailable routes and custom compatibility remain open. Produced arguments have no explicit provider and may alias any input. |
| [Symbols][symbols], [interfaces][interfaces] and [layout][layout] | Lookup and signature binding respect nested tables. Body edits preserve lookup under the symbol conditions above. [Signature transport](../essence/Essence/Morphism/SignatureCheck.lean) follows resolved definitions through nested tables. Complete discovery of symbol uses in arbitrary attributes remains open. Derivation preserves qualified interface queries and explicit layout requirements. Discovering all native scopes, combining raw DLTI specs and evaluating layout hooks remain open. |
| [Effects][effects], [destinations][dps] and [bufferization][buf] | `boundaryAliases` projects backward reachability onto slots. `elements` specializes group edges by position. Other partitions use the slot product. `forwarding` requires agreement across all returns and explicit predecessors. An opaque or environment-dependent predecessor blocks exact forwarding through that argument. Local effects keep [result supports](../essence/Essence/Effects/Visibility.lean) across repeated exports. Changed partitions lose this evidence. Resource hierarchies, stages, ranges and interface claims remain open. |
| Composition and queries | `Contract` and `Query` check implication and existential connection. `ContextRefines` transfers existential acceptance forward and universal rejection backward under one external assignment and oracle. It composes transitively. |
| [Patterns][patterns], [canonicalization][canon] and [tokens][tokens] | Accepted single and greedy rewrites refine the submitted host. Accepted inlining gives mutual refinement. Registration identity, open slot inlining and universal substitution across all mechanisms remain open. |
| [Conversion][conversion] | [Tau](../essence/Essence/Tau.lean) links, drops and creates ports. [Checking](../essence/Essence/Morphism/Core.lean) and [splicing](../essence/Essence/Morphism/Legality.lean) use the same target positions. A [single plan](../essence/Essence/Morphism/SignaturePlan.lean) supplies ordered materializations to every exit. The driver checks WF, constraints, legality and call, region and successor obligations. The static policy lacks the full [ordered callbacks and recursive legality](FOUNDATIONS.md#which-observations-need-more-than-a-join). |

## Acceptance criteria

Close each row when its law holds for arbitrary inputs in scope, the implementation uses it, and the counterexamples distinguish the stated cases. Keep an unresolved hook when its identity, arguments and conservative consequences survive every use. Further precision or a shorter proof is optional unless a required case fails.

| Area | Required evidence | Remaining blocker |
|---|---|---|
| Source fidelity | Reconcile declarations and bindings against the supplied source. Trace losses to their origin through IR import and reuse. | Independent coverage of hooks, traits, defaults and nested groups. A reader cannot certify its own completeness. |
| IR and mechanisms | Use the same scoped identities, structural obligations, may-alias bounds and exact facts in WF, derivation, queries and drivers. | Token restrictions and the interactions above need full checks. |
| Contextual composition | Transport the boundary contract through abstraction, physical inlining, substitution and rewriting, including failure paths. | Cover nested bindings, open ports and scoped symbols. Identify or check each premise at the actual use. A checked local premise can remain explicit. |
| Conversion | One correspondence must survive identity, composition, internal transfers, legality, materialization and cast removal. | [Signatures](../bridge/test_signature_exits.py) cover grouped boundaries and every return. [Calls](../bridge/test_invocation.py) adapt forwarded positions only. An affected reference without a transport law blocks conversion with its field, user and target. Indirect carriers, hidden calls and replacement providers still need such laws. |

**Evidence boundary.** Follow [upstream MLIR][mlir] for design and mechanisms. Installed TableGen files and bindings can differ. File inventories alone cannot establish semantic coverage. A declaration using covered mechanisms should need no kernel change. Keep [kernel proofs](THEOREMS.md), import fidelity and upstream differential checks separate. Scope questions about meta-language execution, pass orchestration, exchange formats and boundary dialects remain open.

[parent]: https://github.com/llvm/llvm-project/blob/main/mlir/include/mlir/IR/OpDefinition.h
[loop]: https://github.com/llvm/llvm-project/blob/main/mlir/lib/Interfaces/LoopLikeInterface.cpp
[mlir]: https://github.com/llvm/llvm-project/tree/main/mlir
[ods]: https://github.com/llvm/llvm-project/blob/main/mlir/docs/DefiningDialects/Operations.md
[ir]: https://github.com/llvm/llvm-project/blob/main/mlir/docs/LangRef.md
[flow]: https://github.com/llvm/llvm-project/blob/main/mlir/include/mlir/Interfaces/ControlFlowInterfaces.td
[symbols]: https://github.com/llvm/llvm-project/blob/main/mlir/docs/SymbolsAndSymbolTables.md
[interfaces]: https://github.com/llvm/llvm-project/blob/main/mlir/docs/Interfaces.md
[layout]: https://github.com/llvm/llvm-project/blob/main/mlir/docs/DataLayout.md
[effects]: https://github.com/llvm/llvm-project/blob/main/mlir/include/mlir/Interfaces/SideEffectInterfaces.td
[dps]: https://github.com/llvm/llvm-project/blob/main/mlir/include/mlir/Interfaces/DestinationStyleOpInterface.td
[buf]: https://github.com/llvm/llvm-project/blob/main/mlir/include/mlir/Dialect/Bufferization/IR/BufferizableOpInterface.td
[return]: https://github.com/llvm/llvm-project/blob/main/mlir/include/mlir/Interfaces/ControlFlowInterfaces.h
[inline]: https://github.com/llvm/llvm-project/blob/main/mlir/lib/Transforms/Utils/InliningUtils.cpp
[verifier]: https://github.com/llvm/llvm-project/blob/main/mlir/lib/IR/Verifier.cpp
[patterns]: https://github.com/llvm/llvm-project/blob/main/mlir/docs/PatternRewriter.md
[canon]: https://github.com/llvm/llvm-project/blob/main/mlir/docs/Canonicalization.md
[dead]: https://github.com/llvm/llvm-project/blob/main/mlir/lib/Interfaces/SideEffectInterfaces.cpp
[tokens]: https://github.com/llvm/llvm-project/blob/main/mlir/docs/Tokens.md
[conversion]: https://github.com/llvm/llvm-project/blob/main/mlir/docs/DialectConversion.md
