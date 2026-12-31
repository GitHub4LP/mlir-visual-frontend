# How MLIR declarations generate reusable graphs

[Design goal](REQUIREMENTS.md) · [Implementation audit](MODEL_AUDIT.md) · [Lean evidence](THEOREMS.md)

**Goal.** Build an operation, function, or module from declarations. Derive a contract that can be used again at any depth. Cover ordinary builtin and high- and mid-level MLIR and user extensions through general laws. No per-op models, exceptions, or proofs.

## The proposed model

**A declaration presents a theory over named, typed bindings. A graph composes theories. Its public contract is what survives hiding the private bindings.** The [Lean proofs](THEOREMS.md) cover static formulas and a fragment of symbolic observations. The general model below remains a design target.

| Ingredient | Role |
|---|---|
| Bindings | Sorts, constructors, fields, groups and scopes say what can be named, shared or hidden. Equal types can belong to distinct SSA definitions. |
| Requirements | Predicates say which assignments and environments admit a use. A missing provider leaves a requirement open. |
| Laws | Conditional conclusions describe what follows, possibly across several uses. A primitive [declaration][ir] supplies trusted premises with provenance. A definition must derive its conclusions. |

Fix the visible environment `Γ` and one interpretation `I` of the declared symbols satisfying the trusted laws. Interpret only the observations under study. Give each occurrence fresh private bindings. Reuse the same interpretation wherever the declaration is used. Let `b` be public bindings, `h` private bindings and `w` observations such as result types, exit tuples or visible resource effects.

```text
K_G(Γ,I,b,w) ⇔ ∃ h. wiring_G(Γ,b,h,w) ∧ ⋀ᵢ Kᵢ(Γᵢ,I,σᵢ(b,h,w))
```

Each `σᵢ` selects actual bindings and observations. `Γᵢ` accounts for local scope. Wiring includes observation rules such as routing a complete exit tuple or combining effects on shared resources. The result has the same form as a declaration. Functions and modules also bind callable signatures, symbols and visibility. [Mechanism families][families] organize projections of a contract. [Derived facts][facts] confer no native registration.

## Closure under reuse

Fix the public questions and the allowed ways to build a context `C[·]` before choosing the export `E(G)`. A context has a hole with a matching boundary. Include contexts where filling the hole fails. Requiring success on both sides would hide lost restrictions.

For a transparent definition, reuse must commute with expansion. Fix the caller's bindings, environment, symbol interpretation and oracle. Compare the **joint** sets of accepted assignments `A` and possible assignments `P` (those not rejected), up to fresh private names.

```text
D(C[use(E(G))]) = D(C[G])       for D ∈ {A, P} on exact observations
```

Each use gives private bindings fresh names. Share one witness across all reads of a binding and one interpretation across uses of a symbol. Hide only private choices. For example, `∃ parent. parent = P` would erase the requirement on the actual parent.

Discharge a requirement inside the definition only if its evidence survives reuse. Otherwise substitute actual bindings into the requirement and check it in the caller's environment. Calls that retain a separate scope follow their declared call contract. Moving the body needs an additional proof about the destination.

| Public question | Required evidence |
|---|---|
| Can I build or connect it? | Exhibit a joint assignment. A builder may use only information available when it commits. |
| What can I conclude? | Prove the claim for every admitted model. Retain its premises. For a conservative bound, prove coverage and state which distinctions it preserves. |
| Can I reuse it? | Derive the next contract from the exported one and actual bindings. Keep unresolved obligations with their sources and dependencies. |
| Can I transform it? | Prove the required direction of preservation under the boundary map. Physical expansion also needs hygienic wiring. |

**Sufficiency test.** If equal exports give different exact answers in one allowed context, the export has lost information. If the answers agree semantically but search stalls, improve the proof procedure. A wider effect bound needs a separate precision check. The [audit](MODEL_AUDIT.md#closure-review) distinguishes these cases.

**Proof strategy.** Prove identity and a lifting law for each context constructor. The conclusion must have the same form as the premise so that induction covers arbitrary nesting. Recheck the law when adding an observation. A principal contract represents this observable meaning. Different formulas and proof terms may represent the same contract.

### Deriving laws from wiring

Suppose the observations are total functions in a fixed interpretation. Give each primitive output a symbol applied to the input tuple. Substitute along SSA definitions to obtain a [tuple of terms](../essence/Essence/Observation/Contract.lean) over public inputs. To reuse it, substitute the caller's terms for those inputs. This preserves shared symbols and removes private SSA names.

Given input wiring `σ`, infer output correspondences `(i,j)` by proving `tᵢ(σ x) = tⱼ(x)`. Without additional equations, distinct terms are separated by interpreting constructors as themselves. With [local equations](../essence/Essence/Observation/Laws.lean), a successful proof holds in every interpretation satisfying them. Bounded search may leave valid equations open.

**Conditional laws.** A premise of an equation restricts its use in a proof. It need not restrict construction of the graph. Substitute actual arguments into each [premise](../essence/Essence/Observation/Equations.lean). Conjoin the steps of one derivation and retain alternative derivations as a disjunction. [Publish](../essence/Essence/Observation/Export.lean) the resulting condition with the equation when the new symbols denote the derived outputs. A caller can then substitute its own inputs without reopening the graph.

## How official mechanisms enter the model

A [slot](../essence/Essence/Constraints/Ports.lean) denotes an ordered range. For a mandatory singleton with scalar view `v`, the range is `[v]`. Legal wiring implies this equation. The declaration reader applies `OpSchema.withPortLaws` automatically. Use the same constructor on raw Lean schemas.

A [selection](../essence/Essence/Constraints/Selection.lean) pairs each actual binding `t` with a guarded [projection](../essence/Essence/Constraints/Projection.lean) `π`. A variadic port contributes every member. Let `B` collect these pairs.

```text
pull(π,P)(t) ⇔ ∃ u. π(t,u) ∧ P(u)
Like(P)(t)   ⇔ P(t) ∨ pull(valueContainerElement,P)(t)
Each(P,B)    ⇔ ∀ (π,t) ∈ B, pull(π,P)(t)
Same(B)      ⇔ ∃ u. ∀ (π,t) ∈ B, π(t,u)
```

[`ContainerType`][types] pulls back an element predicate. [`OpSchema.requireEach` and `share`](../essence/Essence/Constraints/Shared.lean) generate ordinary formulas for individual tests and agreement. For functional reads, agreement means equality of all extracted values, as in [`verifySameOperandsAndResultElementType`][verification]. Check minimum counts separately. For multivalued reads, pairwise overlap need not give a common value.

The [importer](../bridge/type_predicates.py) follows [predicate combiners](https://github.com/llvm/llvm-project/blob/main/mlir/include/mlir/IR/Constraints.td) and record references. Trust a parameterized reading only when the instantiated fields match the declaration. In `load_dialect_schemas`, `type_bindings` supplies local predicate meanings and `projections` supplies [field layouts](../bridge/element_layout.py) for container templates. Unrecognized checks retain their binding dependencies.

[Lean](../essence/Essence/Json/Selection.lean) lowers `each`, `share`, `atLeast` and `relate` to reusable formulas. [Ordered relations](../essence/Essence/Term/Relation.lean) flatten the selected groups before comparing projected fields across `pairs` or against the `first` actual value. Width and length tests read the current value. A condition such as `∀ x ∈ B, width(x) > 0` permits different widths. A single shared variable would require equality. [`getElementTypeOrSelf`][compatibility] reads a field for declared shaped constructors and uses [identity elsewhere](../essence/Essence/Constraints/Fields.lean). Declare every shaped constructor in the input universe.

This covers structural checks. [`ConstantLike`][traits] also promises folding. [Structural checks][verification] alone cannot establish [elementwise behavior][traits].

## How a graph yields a schema

1. **Instantiate.** Give private names fresh identities at each use. Substitute the same actual field into every read, including opaque arguments.
2. **Connect.** Form [nested regions and blocks][regions]. Each SSA use refers to one definition. Block arguments introduce fresh names related to incoming tuples by [edge contracts][flow]. Check arity, scope, and required dominance. Discharge a dependency locally only if a visible provider meets its contract.
3. **Abstract.** Choose public bindings `b`. Export remaining requirements and visible effects. Hide private assignments `h` after joining all their uses. Retain the definition for expansion.

Fix the wiring, `Γ`, and an interpretation of opaque predicates. Track [joint assignments][semantics] in **A** (accepted) and **P** (not rejected). Then `A ⊆ P`. Retain the reasons for uncertainty in `P ∖ A`. For either set `D`, let `W` express the wiring and scope conditions and `σᵢ` bind occurrence `i`.

```text
D_G(b) ⇔ ∃ h. D_W(b,h) ∧ ∀ i, Dᵢ(σᵢ(b,h))
```

For two formulas with outer observations `x,z`, [Lean](../essence/Essence/Composition/Formula.lean) computes a sufficient shared tuple `(reads(F) ∪ x) ∩ (reads(H) ∪ z)` by sort. Reads include opaque arguments. Joining on this tuple recovers exactly the [principal static relation][principal] of the conjunction. A derived schema preserves every observation of public variables. [Regrouping](../essence/Essence/Composition/Joint.lean) keeps the intermediate tuples fixed. Scope and wiring still need their own checks.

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

**When can a producer commit early?** Early commitment preserves the certified domain for all jointly solved consumers [exactly when](../essence/Essence/Composition/Choice.lean) each input with an accepted output has only that output in `P`. A consumer requiring the accepted tuple distinguishes any alternative. The [inference proof](../essence/Essence/Composition/Inference.lean) establishes this condition for the tuple of result types reported as inferable from operand types by `deriveComposite`. The consumer sees only that tuple at a fixed oracle. [`resultTypeSources`](../essence/Essence/Constraints/Sources.lean) also identifies results determined by required property fields. Committing them requires fixing those inputs too.

**Limited information.** Let `X` contain all covered cases indistinguishable to a [builder][builders]. Assume `X ≠ ∅`. Include every choice committed now, even private types. One choice works across `X` if `⋂ₓ A(x) ≠ ∅`. It is impossible if `⋂ₓ P(x) = ∅`. With per-case feasibility, agreement across `⋃ₓ P(x)` proves [determination][determined] of the field in question.

For [attribute type][typed] `a` and result type `y`, hiding `t` gives `(∃ t. a = t ∧ Integer(t) ∧ t = y) ⇔ Integer(a) ∧ a = y`. Reading `a` determines `y` even when operand types alone leave both `i8` and `i16` possible.

[Type expressions][choice] read public bindings, build constructors and project fields. A constructor needs every field. A known constructor also determines its bound fields. Iterate both directions through equations and conjunctions. A free parameter or an unseeded cycle supplies no value. The expression is valid in every model of the contract. Feasibility remains a separate question.

Construction needs a computable choice. A [registered method][lookup] may [fail or return partial shapes][inference]. [Compatible inference][inference] may be less precise than [replacement][replace] requires.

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

A [signature](../essence/Essence/Constraints/Signature.lean) is an ordered product of slots. Keep each role, its options and the grouping of term and range observations. With this layout fixed, equal flat assignments recover equal values in every slot. Internal names may change. Property keys participate in lookup. A [port map][tau] changes the SSA correspondence and [preserves the other slots](../essence/Essence/Morphism/Signature.lean).

For assignments `ρ,σ`, let `Q(F,ρ)` contain the [external calls](../essence/Essence/Constraints/Calls.lean) made by `F`, keyed by verifier and ordered argument values. Acceptance transfers forward and rejection backward for **every** oracle exactly when

`core(F,ρ) ⇒ core(G,σ) ∧ Q(G,σ) ⊆ Q(F,ρ)`.

An oracle accepting exactly the source requests witnesses necessity. [Proved equalities](../essence/Essence/Contract/Evidence.lean) allow reuse across different names. An unmatched request remains an explicit premise.

For a [positional map](../essence/Essence/Observation/Rewire.lean) `(σ,ρ)` selecting source inputs and outputs for a target, require a common target assignment at those positions and prove `target(x ∘ σ) = source(x) ∘ ρ` under the declared premises. The assignment must transfer acceptance forward and rejection backward across opaque interpretations. The two obligations compose under the same maps. They cover the chosen types and observations only.

Preserving every outcome guarantee under independent choice means

`(∀ Q, T_L(Q) ⊆ T_R(Q)) ⇔ E_L ⊆ E_R ∧ ∀ x ∈ E_L, P_R(x) ⊆ P_L(x)`.

Take `Q = P_L(x)` at each certified input. The converse follows by inclusion. Monotonicity of `T` lifts replacement through either side of a sequence.

If callers can fix outputs, preserve [fixed assignments][ctx] by requiring `A_L ⊆ A_R` and `P_L ⊆ P_R`. Dropping `y = a` preserves legal pairs but loses determination by `a`. Preserving both fixed assignments and every outcome guarantee forces `P_L(x) = P_R(x)` on `E_L`.

For general contexts `C`, fix preservation orders for observations `q`. Include the empty context and failed insertions. Require `q(C[L]) ≤q q(C[R])` for every admitted use. Prove it by showing the relation preserves observations and survives [each enclosing layer][lift]. Exact answers require equality. [Parent restrictions][traits] and [nested checks][inspect] can distinguish matching port signatures.

| Transformation | Obligations |
|---|---|
| Abstraction and [inlining][inline] | Match observations both ways. Realize bindings hygienically. |
| [Rewriting][rewrite] | Preserve host validity and promised facts about uses, symbols, captures, effects, and aliases. |
| Conversion | Relate source and target contexts through [τ][tau]. Transport bindings, [adapt uses][adapt], and meet the [target policy][policy]. |

Composed steps require a [common intermediate witness][transfer], uniform across interpretations hidden at commitment. [Port composition][assoc] and [formula transfer on observed bindings][morph] cover only part of these obligations. Separate [driver progress][driver] from certification. No runtime equivalence follows.

## Evidence and open boundaries

A check `r` is redundant in `K ∧ r` iff `D(K) ⊆ D(r)` for `D ∈ {A,P}` on the same assignments. Comparing every pair `i < j` under `R` reduces to comparing from the first element on arbitrary lists iff each `D ∈ {A(R), P(R)}` satisfies `(a,b) ∈ D ∧ (a,c) ∈ D ⇒ (b,c) ∈ D`. Triples establish necessity and cover each omitted pair.

[Shape compatibility][compatibility] fails this law. With operand lengths `?,4,8` and result length `?`, the [all-pairs shape check][verification] rejects the conflict between 4 and 8. The [type check][verification] compares each value with the first result and can accept. It also compares elements and requires the first result's encoding when present. [Generated inference][gen] and [interface verification][inference] can impose additional equalities.

For symmetric projections, [pairwise compatibility](../essence/Essence/Constraints/Agreement.lean) holds exactly when one partial tuple extends every reading. Keep the first known value at each coordinate, including the length. This construction leaves missing coordinates open. A directional requirement such as supplying an encoding has its own test.

For [`AllTypesMatch`][same] with result `i8`, [MLIR and Lean](../bridge/test_property.py) distinguish `7 : i8` from `7 : i16`. A payload alone loses this distinction. [A typed property](../essence/Essence/Property.lean) exposes `termVar` and `typeVar` separately through delegation. Select the latter only when the getter preserves the typed attribute. Missing type evidence for a supplied payload leaves a pending check. [Expansion][expand] uses the same links in reverse. Check supplied values against existing assignments. Keep caller-visible fields in both sides of the contract comparison, even when fixed. [Compose their bindings](../essence/Essence/Composition/Delegation.lean) through the renamed owners before hiding private fields.

[Single-block](../essence/Essence/Morphism/Splice.lean) and [CFG](../essence/Essence/Morphism/CFGEquiv.lean) expansion use the [same rule](../essence/Essence/Morphism/Frame.lean). Hide `u` in `x = u ∧ u = y` to obtain `x = y`. Recover `u` from the renamed owner, even if the body never reads `y`. Every alias must see that value. Removing an owner requires separate evidence. Reusing its name cannot transfer its fields.

## When is a claim closed?

Require a law for the admitted constructions, independent evidence of faithful import, and an implementation that realizes the law. Use held-out declarations and compositions. Keep unresolved obligations traceable and separate from demonstrated coverage.

A new observation can be derived from existing information if it agrees on all cases that information identifies. To reuse a replacement law, the observation must also respect its order. Import familiar declarations without kernel changes. Require a distinguishing context before adding a primitive. Allow specialized contracts with explicit local assumptions and checked proofs. Preserve independent judgments under registration. Establish consistency before claiming feasibility. Add no global Lean axioms.

[traits]: https://github.com/llvm/llvm-project/blob/main/mlir/include/mlir/IR/OpDefinition.h
[verification]: https://github.com/llvm/llvm-project/blob/main/mlir/lib/IR/Operation.cpp
[semantics]: ../essence/Essence/Constraints/Boundary.lean
[inference]: https://github.com/llvm/llvm-project/blob/main/mlir/include/mlir/Interfaces/InferTypeOpInterface.td
[builders]: https://github.com/llvm/llvm-project/blob/main/mlir/docs/DefiningDialects/Operations.md#builder-methods
[replace]: https://github.com/llvm/llvm-project/blob/main/mlir/include/mlir/IR/PatternMatch.h
[flow]: https://github.com/llvm/llvm-project/blob/main/mlir/include/mlir/Interfaces/ControlFlowInterfaces.td
[projection]: ../essence/Essence/IR.lean#L1334-L1347
[resources]: https://github.com/llvm/llvm-project/blob/main/mlir/docs/Rationale/SideEffectsAndSpeculation.md#resource-hierarchy-and-scope
[alias]: https://github.com/llvm/llvm-project/blob/main/mlir/include/mlir/Analysis/AliasAnalysis.h
[scope]: https://github.com/llvm/llvm-project/blob/main/mlir/docs/LangRef.md#value-scoping
[graph]: https://github.com/llvm/llvm-project/blob/main/mlir/docs/LangRef.md#graph-regions
[effects]: https://github.com/llvm/llvm-project/blob/main/mlir/lib/Interfaces/SideEffectInterfaces.cpp
[origins]: https://github.com/llvm/llvm-project/blob/main/mlir/lib/Interfaces/ControlFlowInterfaces.cpp
[calls]: https://github.com/llvm/llvm-project/blob/main/mlir/include/mlir/Interfaces/CallInterfaces.td
[returns]: https://github.com/llvm/llvm-project/blob/main/mlir/docs/LangRef.md#control-flow-and-ssacfg-regions
[rows]: ../essence/Essence/IR.lean#L1237-L1245
[attr]: https://github.com/llvm/llvm-project/blob/main/mlir/docs/LangRef.md#attributes
[lift]: ../essence/Essence/Morphism/Nesting.lean#L126-L144
[inspect]: https://github.com/llvm/llvm-project/blob/main/mlir/docs/DefiningDialects/Operations.md#custom-verifier-code
[families]: ../essence/Essence/IR.lean#L373-L382
[types]: https://github.com/llvm/llvm-project/blob/main/mlir/include/mlir/IR/CommonTypeConstraints.td
[facts]: ../essence/Essence/IR.lean
[lookup]: ../essence/Essence/Environment.lean#L74-L103
[compatibility]: https://github.com/llvm/llvm-project/blob/main/mlir/lib/IR/TypeUtilities.cpp
[gen]: https://github.com/llvm/llvm-project/blob/main/mlir/lib/TableGen/Operator.cpp
[principal]: ../essence/Essence/MetaTheory.lean#L44-L68
[determined]: ../essence/Essence/MetaTheory.lean#L628-L638
[typed]: https://github.com/llvm/llvm-project/blob/main/mlir/tools/mlir-tblgen/OpDefinitionsGen.cpp
[choice]: ../essence/Essence/Constraints/Derive.lean
[same]: https://github.com/llvm/llvm-project/blob/main/mlir/include/mlir/IR/OpBase.td
[expand]: ../essence/Essence/Morphism/Properties.lean
[ir]: https://github.com/llvm/llvm-project/blob/main/mlir/docs/LangRef.md#high-level-structure
[regions]: https://github.com/llvm/llvm-project/blob/main/mlir/docs/LangRef.md#regions
[ctx]: ../essence/Essence/Morphism/Context.lean#L14-L23
[inline]: https://github.com/llvm/llvm-project/blob/main/mlir/include/mlir/Transforms/InliningUtils.h
[rewrite]: https://github.com/llvm/llvm-project/blob/main/mlir/docs/PatternRewriter.md#restrictions
[tau]: ../essence/Essence/Tau.lean#L124-L134
[adapt]: https://github.com/llvm/llvm-project/blob/main/mlir/docs/DialectConversion.md#type-converter
[policy]: https://github.com/llvm/llvm-project/blob/main/mlir/docs/DialectConversion.md#modes-of-conversion
[transfer]: ../essence/Essence/Constraints/Transfer.lean
[assoc]: ../essence/Essence/Tau.lean#L477-L482
[morph]: ../essence/Essence/Morphism/Core.lean
[driver]: ../essence/Essence/Morphism/Convert.lean#L1547-L1556
