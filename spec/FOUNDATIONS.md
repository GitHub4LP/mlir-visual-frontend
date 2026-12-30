# How MLIR declarations generate reusable graphs

[Design goal](REQUIREMENTS.md) · [Implementation audit](MODEL_AUDIT.md) · [Lean evidence](THEOREMS.md)

**Proposal.** Build an operation, function, or module from declarations. Derive a contract that can be used again at any depth. Cover ordinary builtin and high- and mid-level MLIR and user extensions through general laws. No per-op models, exceptions, or proofs.

## Starting assumptions

**Names and binding** determine what is shared. **Relations and laws** determine what follows. Equal types cannot identify an SSA definition. Identical wiring admits different constraints. Neither supplies a semantic promise. Treat the [mechanism families][families] as views of this information.

- An open vocabulary supplies sorts, constructors, and field projections with domains. An [operation declaration][ir] specifies ordered parameter groups, requirements, and conditional guarantees. Trust primitive laws with provenance.
- The context `Γ` supplies visible identities, assumptions, symbol tables, callable signatures, layout, and registrations. Unresolved dependencies remain obligations.
- A definition binds occurrences into a graph with a public boundary. Its derived schema should obey the same usage rules as a primitive declaration. [Derived facts][facts] confer no native registration.

Many checks take the form `∀ b ∈ B, R(π(b))`. Select tuples `B`, guard projections `π`, and test `R`. [`FloatLike`][like] applies `AnyFloat` directly or to a [container element][container]. A [builtin enumeration][enum] needs a coverage argument. [`ConstantLike`][constant] promises folding beyond its arity checks. [Structural checks][verify] alone cannot establish [elementwise behavior][trait].

## How a graph yields a schema

1. **Instantiate.** Give private names fresh identities at each use. Substitute the same actual field into every read, including opaque arguments.
2. **Connect.** Form [nested regions and blocks][regions]. Each SSA use refers to one definition. Block arguments introduce fresh names related to incoming tuples by [edge contracts][flow]. Check arity, scope, and required dominance. Discharge a dependency locally only if a visible provider meets its contract.
3. **Abstract.** Choose public bindings `b`. Export remaining requirements and visible effects. Hide private assignments `h` after joining all their uses. Retain the definition for expansion.

Fix the wiring, `Γ`, and an interpretation of opaque predicates. Track [joint assignments][semantics] in **A** (accepted) and **P** (not rejected). Then `A ⊆ P`. Retain the reasons for uncertainty in `P ∖ A`. For either set `D`, let `W` express the wiring and scope conditions and `σᵢ` bind occurrence `i`.

```text
D_G(b) ⇔ ∃ h. D_W(b,h) ∧ ∀ i, Dᵢ(σᵢ(b,h))
```

This gives the [principal static relation][principal]. A variable private to one child can be quantified inside its clause. Repeating this step permits regrouping while keeping shared bindings fixed. Export only consequences justified by the joint premises and declared laws.

**A class closed under composition.** Suppose two declarations require `p, q`, determine static output tuples by `f, g`, and bound unordered effects by `U, V` on common resource identities. When both participate in sequence and the first exports everything the second reads, substitution gives

```text
requires    p(x) ∧ q(f(x))
determines  g(f(x))
bounds      U(x) ∪ V(f(x))
```

The result has the same form and can feed another declaration. The identity returns its input with no requirements or effects. Conjunction, function composition, and union make regrouping associative.

## Who chooses intermediate bindings?

Write `D_F(x)` for the output tuples of fragment `F` given complete input `x`. When the tuple carries all shared bindings, joint solving gives `D_{H ∘ F}(x) = ⋃ { D_H(y) | y ∈ D_F(x) }`. Nonempty `A` proves feasibility. Empty `P` refutes it. Otherwise leave it undecided.

**Independent choice.** If the producer may commit before the consumer constrains it, derive which inputs guarantee a connection. Let `E_F` be the certified input domain, initially `{x | A_F(x) ≠ ∅}` for a jointly solved fragment. Propagate a required set of outcomes `Q` backward.

```text
T_F(Q)       = {x ∈ E_F | P_F(x) ⊆ Q}
E_{H ∘ F}    = T_F(E_H)
T_{H ∘ F}(Q) = T_F(T_H(Q))
```

The last identity follows since the union lies in `Q` iff each contributing set does. It permits regrouping under the same choice policy. Exclusion from `E` can reflect uncertainty. An accepted choice rejected by the consumer witnesses failure.

An `i8` consumer leaves the same successful pairs for a producer offering `{i8,i16}` as for one offering `{i8}`. Only the second guarantees that every choice fits. Recomputing `E` from successful pairs would erase this distinction.

**Limited information.** Let `X` contain all covered cases indistinguishable to a [builder][builders]. Assume `X ≠ ∅`. Include every choice committed now, even private types. One choice works across `X` if `⋂ₓ A(x) ≠ ∅`. It is impossible if `⋂ₓ P(x) = ∅`. With per-case feasibility, agreement across `⋃ₓ P(x)` proves [determination][determined] of the field in question.

For [attribute type][typed] `a` and result type `y`, hiding `t` gives `(∃ t. a = t ∧ Integer(t) ∧ t = y) ⇔ Integer(a) ∧ a = y`. Reading `a` determines `y` even when operand types alone leave both `i8` and `i16` possible.

Construction needs a [computable choice][choice]. A [registered method][lookup] may [fail or return partial shapes][partial]. [Compatible inference][infer] may be less precise than [replacement][replace] requires.

## What survives hiding?

- **Control.** Share one exit choice across the tuple. For disjoint storage `a,b`, the exits `(a,b)/(b,a)` preserve disjointness. The exits `(a,a)/(b,b)` force aliasing. Both give the same [per-result bound][projection].
- **Resources.** [Hiding names][scope] retains effects on visible storage. A [resource hierarchy][resources] alone cannot decide [location aliasing][alias]. A conservative bound can rule out conflict. Membership alone cannot establish one.
- **Recursion.** [Graph regions][graph] permit cycles without imposing iteration. [Recursive effects][effects] follow finite containment where declared. For [forwarding][origins] and other inductive facts, let `F(X)` collect conclusions of positive rules with finitely many premises in `X`. Seeds require none. The least fixed point `μF` contains exactly the facts with finite derivations. Close mutual recursion jointly.

`F(I) ⊆ I` proves `μF ⊆ I`. Bounds must cover [external calls][calls]. Distinguish [no return][returns] `∅` from a [zero-value return][rows] `{()}`. Neither establishes termination.

A private [attribute][attr] `k` fixes one adjacent swap for a loop. Choosing anew each traversal additionally permits `(a,b,c) → (b,a,c) → (b,c,a)` for distinct inputs. For monotone rules on a common fact space, vary only `k` in each of `A,P`.

```text
U = ⋃ₖ μFₖ             hide after closure
V = μX. ⋃ₖ Fₖ(X)       hide at every step
U = V  ⇔  ∀ k, Fₖ(U) ⊆ U
```

`V` is the least set closed under every `Fₖ`, so `U ⊆ V`. Closure of `U` gives the reverse inclusion.

## How guarantees induce replacement rules

Preserving every outcome guarantee under independent choice means

`(∀ Q, T_L(Q) ⊆ T_R(Q)) ⇔ E_L ⊆ E_R ∧ ∀ x ∈ E_L, P_R(x) ⊆ P_L(x)`.

Take `Q` first universal, then `P_L(x)`. The converse follows by inclusion. Monotonicity of `T` lifts replacement through either side of a sequence.

If callers can fix outputs, preserve [fixed assignments][ctx] by requiring `A_L ⊆ A_R` and `P_L ⊆ P_R`. Dropping `y = a` preserves legal pairs but loses determination by `a`. Preserving both fixed assignments and every outcome guarantee forces `P_L(x) = P_R(x)` on `E_L`.

For general contexts `C`, fix preservation orders for observations `q`. Include the empty context and failed insertions. Require `q(C[L]) ≤q q(C[R])` for every admitted use. Prove it by showing the relation preserves observations and survives [each enclosing layer][lift]. Exact answers require equality. [Parent restrictions][term] and [nested checks][inspect] can distinguish matching port signatures.

| Transformation | Obligations |
|---|---|
| Abstraction and [inlining][inline] | Match observations both ways. Realize bindings hygienically. |
| [Rewriting][rewrite] | Preserve host validity and promised facts about uses, symbols, captures, effects, and aliases. |
| Conversion | Relate source and target contexts through [τ][tau]. Transport bindings, [adapt uses][adapt], and meet the [target policy][policy]. |

Composed steps require a [common intermediate witness][transfer], uniform across interpretations hidden at commitment. [Port composition][assoc] and [formula transfer on observed bindings][morph] cover only part of these obligations. Separate [driver progress][driver] from certification. No runtime equivalence follows.

## Evidence and open boundaries

A check `r` is redundant in `K ∧ r` iff `D(K) ⊆ D(r)` for `D ∈ {A,P}` on the same assignments. Comparing every pair `i < j` under `R` reduces to comparing from the first element on arbitrary lists iff each `D ∈ {A(R), P(R)}` satisfies `(a,b) ∈ D ∧ (a,c) ∈ D ⇒ (b,c) ∈ D`. Triples establish necessity and cover each omitted pair.

[Shape compatibility][pair] fails this law. For unencoded rank-one `f32` tensors with operand lengths `?,4,8` and result length `?`, the dynamic marker is known. Compare the isolated checks.

| Trait | Native check | Bridge predicate for single-value slots |
|---|---|---|
| [`SameOperandsAndResultShape`][group] | [Rejects][dims] conflicting sizes 4 and 8 | [Accepts][first] both against the first operand |
| [`SameOperandsAndResultType`][native] | Accepts both against the first result | [Rejects][eq] unequal types |

The [documented implication][subsumes] from type to shape needs stronger premises. [Generated inference][gen] and [interface verification][iv] can add obligations.

For [`AllTypesMatch`][same] with result `i8`, MLIR accepts `7 : i8` and rejects `7 : i16`. The [bridge][attr_store] stores the type separately. [Binding][bind] exposes only the payload. No fixed oracle can distinguish the [identical arguments][args] of the [residual check][attr_check]. In diagnostic inputs, exposing both `a` and `y = a` enabled type recovery and conflict detection. MLIR verified the emitted IR while Lean's verdict stayed unknown. A [public property][delegate] enabled inference but [expansion][expand] remained unresolved.

## When is a claim closed?

Require a law for the admitted constructions, independent evidence of faithful import, and an implementation that realizes the law. Use held-out declarations and compositions. Keep unresolved obligations traceable and separate from demonstrated coverage.

A new observation can be derived from existing information if it agrees on all cases that information identifies. To reuse a replacement law, the observation must also respect its order. Import familiar declarations without kernel changes. Require a distinguishing context before adding a primitive. Allow specialized contracts with explicit local assumptions and checked proofs. Preserve independent judgments under registration. Establish consistency before claiming feasibility. Add no global Lean axioms.

[trait]: https://github.com/llvm/llvm-project/blob/b9638fe100411a17348f4091cb4753777ae00ea8/mlir/include/mlir/IR/OpDefinition.h#L1422-L1456
[verify]: https://github.com/llvm/llvm-project/blob/b9638fe100411a17348f4091cb4753777ae00ea8/mlir/lib/IR/Operation.cpp#L1332-L1369
[semantics]: ../essence/Essence/Unify/Meet.lean#L83-L94
[infer]: https://github.com/llvm/llvm-project/blob/b9638fe100411a17348f4091cb4753777ae00ea8/mlir/include/mlir/Interfaces/InferTypeOpInterface.td#L38-L59
[partial]: https://github.com/llvm/llvm-project/blob/b9638fe100411a17348f4091cb4753777ae00ea8/mlir/include/mlir/Interfaces/InferTypeOpInterface.td#L145-L174
[builders]: https://github.com/llvm/llvm-project/blob/b9638fe100411a17348f4091cb4753777ae00ea8/mlir/docs/DefiningDialects/Operations.md#L477-L535
[replace]: https://github.com/llvm/llvm-project/blob/b9638fe100411a17348f4091cb4753777ae00ea8/mlir/include/mlir/IR/PatternMatch.h#L515-L523
[flow]: https://github.com/llvm/llvm-project/blob/b9638fe100411a17348f4091cb4753777ae00ea8/mlir/include/mlir/Interfaces/ControlFlowInterfaces.td#L124-L143
[projection]: ../essence/Essence/IR.lean#L1336-L1349
[resources]: https://github.com/llvm/llvm-project/blob/b9638fe100411a17348f4091cb4753777ae00ea8/mlir/docs/Rationale/SideEffectsAndSpeculation.md#L96-L114
[alias]: https://github.com/llvm/llvm-project/blob/b9638fe100411a17348f4091cb4753777ae00ea8/mlir/include/mlir/Analysis/AliasAnalysis.h#L25-L42
[scope]: https://github.com/llvm/llvm-project/blob/b9638fe100411a17348f4091cb4753777ae00ea8/mlir/docs/LangRef.md#L472-L500
[graph]: https://github.com/llvm/llvm-project/blob/b9638fe100411a17348f4091cb4753777ae00ea8/mlir/docs/LangRef.md#L593-L602
[effects]: https://github.com/llvm/llvm-project/blob/b9638fe100411a17348f4091cb4753777ae00ea8/mlir/lib/Interfaces/SideEffectInterfaces.cpp#L503-L531
[origins]: https://github.com/llvm/llvm-project/blob/b9638fe100411a17348f4091cb4753777ae00ea8/mlir/lib/Interfaces/ControlFlowInterfaces.cpp#L657-L713
[calls]: https://github.com/llvm/llvm-project/blob/b9638fe100411a17348f4091cb4753777ae00ea8/mlir/include/mlir/Interfaces/CallInterfaces.td#L189-L204
[returns]: https://github.com/llvm/llvm-project/blob/b9638fe100411a17348f4091cb4753777ae00ea8/mlir/docs/LangRef.md#L514-L540
[rows]: ../essence/Essence/IR.lean#L1239-L1247
[attr]: https://github.com/llvm/llvm-project/blob/b9638fe100411a17348f4091cb4753777ae00ea8/mlir/docs/LangRef.md#L796-L803
[lift]: ../essence/Essence/Morphism/Nesting.lean#L126-L144
[term]: https://github.com/llvm/llvm-project/blob/b9638fe100411a17348f4091cb4753777ae00ea8/mlir/include/mlir/IR/OpDefinition.h#L975-L1016
[inspect]: https://github.com/llvm/llvm-project/blob/b9638fe100411a17348f4091cb4753777ae00ea8/mlir/docs/DefiningDialects/Operations.md#L687-L701
[families]: ../essence/Essence/IR.lean#L375-L384
[like]: https://github.com/llvm/llvm-project/blob/b9638fe100411a17348f4091cb4753777ae00ea8/mlir/include/mlir/IR/CommonTypeConstraints.td#L1042-L1066
[container]: https://github.com/llvm/llvm-project/blob/b9638fe100411a17348f4091cb4753777ae00ea8/mlir/include/mlir/IR/CommonTypeConstraints.td#L451-L486
[enum]: ../bridge/ods_to_essence.py#L435-L439
[constant]: https://github.com/llvm/llvm-project/blob/b9638fe100411a17348f4091cb4753777ae00ea8/mlir/include/mlir/IR/OpDefinition.h#L1253-L1269
[facts]: ../essence/Essence/IR.lean#L333-L373
[lookup]: ../essence/Essence/Environment.lean#L70-L99
[pair]: https://github.com/llvm/llvm-project/blob/b9638fe100411a17348f4091cb4753777ae00ea8/mlir/lib/IR/TypeUtilities.cpp#L58-L91
[gen]: https://github.com/llvm/llvm-project/blob/b9638fe100411a17348f4091cb4753777ae00ea8/mlir/lib/TableGen/Operator.cpp#L397-L436
[iv]: https://github.com/llvm/llvm-project/blob/b9638fe100411a17348f4091cb4753777ae00ea8/mlir/include/mlir/Interfaces/InferTypeOpInterface.td#L96-L133
[group]: https://github.com/llvm/llvm-project/blob/b9638fe100411a17348f4091cb4753777ae00ea8/mlir/lib/IR/Operation.cpp#L1071-L1084
[dims]: https://github.com/llvm/llvm-project/blob/b9638fe100411a17348f4091cb4753777ae00ea8/mlir/lib/IR/TypeUtilities.cpp#L104-L165
[first]: ../bridge/ods_to_essence.py#L1554-L1561
[native]: https://github.com/llvm/llvm-project/blob/b9638fe100411a17348f4091cb4753777ae00ea8/mlir/lib/IR/Operation.cpp#L1124-L1156
[eq]: ../bridge/ods_to_essence.py#L1608-L1615
[subsumes]: https://github.com/llvm/llvm-project/blob/b9638fe100411a17348f4091cb4753777ae00ea8/mlir/include/mlir/IR/OpDefinition.h#L1108-L1119
[principal]: ../essence/Essence/MetaTheory.lean#L44-L68
[determined]: ../essence/Essence/MetaTheory.lean#L628-L638
[typed]: https://github.com/llvm/llvm-project/blob/b9638fe100411a17348f4091cb4753777ae00ea8/mlir/tools/mlir-tblgen/OpDefinitionsGen.cpp#L3820-L3847
[choice]: ../essence/Essence/Unify/Canonical.lean#L793-L806
[same]: https://github.com/llvm/llvm-project/blob/b9638fe100411a17348f4091cb4753777ae00ea8/mlir/include/mlir/IR/OpBase.td#L604-L605
[attr_store]: ../bridge/mlir_ir_bridge.py#L647-L664
[bind]: ../essence/Essence/IR.lean#L1759-L1767
[attr_check]: ../bridge/ods_to_essence.py#L1237-L1251
[args]: ../bridge/ods_to_essence.py#L1461-L1468
[delegate]: ../essence/Essence/IR.lean#L1952-L1960
[expand]: ../essence/Essence/Morphism/Inline.lean#L48-L56
[ir]: https://github.com/llvm/llvm-project/blob/b9638fe100411a17348f4091cb4753777ae00ea8/mlir/docs/LangRef.md#L28-L56
[regions]: https://github.com/llvm/llvm-project/blob/b9638fe100411a17348f4091cb4753777ae00ea8/mlir/docs/LangRef.md#L435-L452
[ctx]: ../essence/Essence/Morphism/Context.lean#L14-L23
[inline]: https://github.com/llvm/llvm-project/blob/b9638fe100411a17348f4091cb4753777ae00ea8/mlir/include/mlir/Transforms/InliningUtils.h#L96-L109
[rewrite]: https://github.com/llvm/llvm-project/blob/b9638fe100411a17348f4091cb4753777ae00ea8/mlir/docs/PatternRewriter.md#L74-L96
[tau]: ../essence/Essence/Tau.lean#L124-L134
[adapt]: https://github.com/llvm/llvm-project/blob/b9638fe100411a17348f4091cb4753777ae00ea8/mlir/docs/DialectConversion.md#L440-L452
[policy]: https://github.com/llvm/llvm-project/blob/b9638fe100411a17348f4091cb4753777ae00ea8/mlir/docs/DialectConversion.md#L16-L36
[transfer]: ../essence/Essence/Contract.lean#L49-L67
[assoc]: ../essence/Essence/Tau.lean#L477-L482
[morph]: ../essence/Essence/Morphism/Core.lean#L1238-L1244
[driver]: ../essence/Essence/Morphism/Convert.lean#L1552-L1561
