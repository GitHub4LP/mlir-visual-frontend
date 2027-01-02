# How MLIR declarations generate reusable graphs

[Design goal](REQUIREMENTS.md) · [Implementation audit](MODEL_AUDIT.md) · [Lean evidence](THEOREMS.md)

**Goal.** Build an operation, function, or module from declarations. Derive a contract that can be used again at any depth. Cover ordinary builtin and high- and mid-level MLIR and user extensions through general laws. No per-op models, exceptions, or proofs.

## The proposed model

**Start with the distinctions a caller can observe.** [MLIR][ir] gives us containment, ordered occurrences, references and declarations. A contract presents how these fit together, which assignments are legal and what follows from them. Its [schema][facts] and [mechanism families][families] are views. This is a candidate basis. The [audit](MODEL_AUDIT.md) separates its predictions from implemented guarantees.

### What must be represented

| Given by the source | Distinguishing use |
|---|---|
| Sorted identities, constructors and fields | Two uses of one SSA definition differ from uses of two definitions of equal type. A use can observe both a property's payload and its type. |
| Finite ordered positions with maps to entities | Repetition, argument order and group boundaries survive even when values coincide. An absent role differs from a present empty range. |
| Ownership and a scoped environment `Γ` | Owners govern [region semantics][regions]. [SSA capture][scope], [symbol paths][symbols] and [layout composition][layout] consult different parts of the environment. Moving a use can change its answer. |
| Typed observations with a declared provider | Equal signatures can admit different effects or equations. A registered method can fail. A derived equation grants no [registration][interfaces]. |

A declaration names the bindings, states **requirements** for formation and supplies **conditional laws** for observations. A definition has the same public form and must derive its laws.

### How declarations generate contracts

| Construction | Rule |
|---|---|
| Form data | Use typed fields, products, tagged alternatives and indexed families. An ordered group of length `n` is a map from `Fin n`. A use maps its position to its definition. A block argument has its own identity. |
| Read | Select roles from fields or supplied queries. Project under the read's guard. Record the provider, arguments, scope, assumptions and any state dependency. Share answers only for the same deterministic query under those dependencies. |
| Relate | Apply equality, interpreted relations and local laws to selected terms. Use Boolean connectives, case analysis and bounded quantification. Keep an uninterpreted call with its arguments when a meaning is missing. |
| Bind | Rename private identities freshly. Substitute actual references for formal ones. Join on shared bindings and hide private witnesses by existential quantification after their last use. Retain caller dependencies as parameters. |
| Aggregate | Fold over a known finite structure using a declared step and base. For inductive dependencies over a complete lattice, use a least fixed point with a monotonicity proof. |

**One meaning for these constructions.** Fix `Γ` and an interpretation `I` satisfying the trusted laws. At public assignment `b`, a contract denotes a set of joint observation records. Keep shared symbols fixed across uses. A field may itself be a response to caller inputs. Write `ρ` for the current assignment. The core operations on records are

```text
return e                { e(ρ) }
require p then F        F(ρ) if p(ρ), otherwise ∅
choose F or H           F(ρ) ∪ H(ρ)
let x ← F in H          ⋃ { H(ρ[x ↦ v]) | v ∈ F(ρ) }
```

Binding once and reading twice preserves sharing. Two independent choices can differ. A [scoped variable](../essence/Essence/Term/Variable.lean) records its origin. A published declaration keeps public names and assigns distinct names to private witnesses through their last read. A formation check filters assignments. A symmetry law `p ⇒ q` permits using `q` under `p` without requiring `p` for formation. Prove a guarantee for every admitted record and interpretation. Check feasibility separately to exclude vacuity.

Extensions supply typed declarations and expressions. Interpret a hook only with explicit assumptions and dependencies. A residual C++ call preserves the dependency but earns no coverage for the mechanism inside it. See the [worked tests](DERIVATIONS.md).

## Closure under reuse

Fix the questions and allowed contexts `C[·]`, including failed insertions. A principal contract represents all public answers jointly. For transparent definitions with export `E`, require under the same caller bindings, interpretation and oracle

```text
D(C[use(E(G))]) = D(C[G])     for D ∈ {accepted, not rejected} on exact assignments.
```

Keep one witness per shared choice. A [deferred field read](../essence/Essence/IR/Symbols.lean) follows its bound variable through proved equalities. Once hidden, it cannot use the caller’s spelling as a fallback. Discharge only stable premises. Hiding the parent in `∃ parent. parent = P` would erase a check on the caller. A call that retains its own scope follows its declared contract. Moving the body requires a destination proof.

A [conditional instance](../essence/Essence/Composition/Realization.lean) consists of ordered public values and a finite set of verifier calls. One private assignment must satisfy the core and need only calls from that set. Equality of these families characterizes both observations above for formulas. To recover a uniform witness, use the oracle that accepts exactly the listed calls. [Publication](../essence/Essence/Query/Construction.lean) preserves the family under renaming.

[Formation](../essence/Essence/Formation.lean) factors through a structurally checked definition's schema. Resolve its free requirements together in the caller. Unresolved checks on private witnesses remain in the formula even when no output is used. An effect on a local resource has a different law. Its [visibility](../essence/Essence/Effects/Visibility.lean) depends on which results escape.

Prove identity and preservation through each context constructor, then induct on nesting. One distinguishing context [refutes sufficiency](MODEL_AUDIT.md#closure-review). Check conservative bounds separately for coverage and precision. Incomplete proof search alone cannot refute the representation.

### Deriving laws from wiring

For total symbolic functions in one interpretation, substitute along SSA edges to obtain a [tuple of terms](../essence/Essence/Observation/Contract.lean) over public inputs. For input wiring `σ`, relate outputs by proving `tᵢ(σ x) = tⱼ(x)`. In a free term algebra, distinct terms separate. [Local equations](../essence/Essence/Observation/Laws.lean) can identify more terms.

Field arguments use the same [sources](../essence/Essence/Constraints/Derive.lean) as result inference. [Substitution](../essence/Essence/Constraints/Substitution.lean) carries constants, public variables, constructors and projections through each call. A [common assignment](../essence/Essence/Observation/Joint.lean) supplies these arguments to both the static transfer and the equations.

A [local equation](../essence/Essence/Observation/Declaration.lean) relates two results of wiring the same primitive. For instance, `g(x,x)=x` shares a variable and `f(f(x))=x` nests a term. [Matching](../essence/Essence/Observation/Pattern.lean) recovers one substitution and checks the entire left side. [Adjacent swaps](../essence/Essence/Observation/Permutation.lean) generate moves on selected positions while fixing the other arguments.

Substitute actuals into each [premise](../essence/Essence/Observation/Equations.lean). Conjoin steps of one derivation and disjoin alternatives. [Export](../essence/Essence/Observation/Export.lean) the equation with this sufficient condition and the binding of its output symbols. A caller can now substitute again. See the [symmetry test](MODEL_AUDIT.md#what-must-survive-composition).

## How official mechanisms enter the model

### One construction for type constraints and structural traits

A [selection](../essence/Essence/Constraints/Selection.lean) gives a family `B` of terms `tᵢ` and guarded [reads](../essence/Essence/Constraints/Projection.lean) `πᵢ`. [Port laws](../essence/Essence/Constraints/Ports.lean) identify a singleton’s scalar with its sole member. [Group widths](../essence/Essence/Constraints/Widths.lean) are natural numbers. Fixed slots have width one, optional slots at most one. A shared width binds all variable-length slots on that side, including optional ones. [Partitioning](../essence/Essence/IR/Partition.lean) recovers the ordered groups from explicit sizes or a determined common width.

```text
pull(π,P)(t) ⇔ ∃ u. π(t,u) ∧ P(u)
Like(P)(t)   ⇔ P(t) ∨ pull(valueContainerElement,P)(t)
Each(P,B)    ⇔ ∀ i. ∃ u. πᵢ(tᵢ,u) ∧ P(u)
Same(B)      ⇔ ∃ u. ∀ i. πᵢ(tᵢ,u)
```

An [ordered subdivision](../essence/Essence/IR/Subdivision.lean) is a tuple of lengths with the group's total width. A [sum](../essence/Essence/Term/Aggregate.lean) projects one integer per member of a range or list. This also expresses a sum of dimensions. Every projection must be defined. To [transport](../essence/Essence/Term/Partition.lean) a subdivision, sum the image widths inside each old interval. Reading the new slices yields exactly the concatenated images, including empty slices.

An [ordered product](../essence/Essence/Constraints/Product.lean) fixes a carrier and one constraint per position. Constructor parameters and list items share construction, projection and unification. In `[A, tag, A]` both reads of `A` share a witness. `listOf(P)` instead ranges over a variable number of items satisfying `P`.

[`ContainerType`][types] guards the element read. `TypeOrValueSemanticsContainer` supplies the choice in `Like`. Instantiating `P` with `AnyFloat` gives `FloatLike`. Even `AnyType` excludes tokens. [ODS predicate combiners][pred] include source substitution and concatenation. Interpret the resulting predicate only when its meaning and bindings are known.

Moving the binder for `u` outside the group changes independent tests into agreement. For functional reads, `Same` expresses the comparison in [`verifySameOperandsAndResultElementType`][verification] using [`getElementTypeOrSelf`][compatibility]. Require at least one operand and one result separately. Pairwise overlap of multivalued reads may lack a common witness. [Ordered comparisons](../essence/Essence/Term/Relation.lean) can instead select all pairs or a designated reference.

**Derive and reuse.** Let a nonempty group `X` satisfy `Each(Like(P),X)` on identity reads and let every element read `E(x)` equal a private type `t`. Connect a constructor `z = C(s,t)` with formation condition `ok(s,t)` and functional field `E(C(s,t)) = t`. Hiding `t` gives exactly

```text
X ≠ [] ∧ Each(Like(P),X) ∧ z = C(s,E(z)) ∧ ok(s,E(z)) ∧ ∀ x ∈ X, E(x) = E(z).
```

Substitute the field equation forward and choose `t = E(z)` backward. The first input now determines the field. With `s` fixed it determines `z` on admitted inputs. A second use with `z` in its input group must then share the same field. This derives a new joint signature and an inference rule from the wiring. [`ConstantLike`][traits] also promises folding. Such a promise needs a supplied law or a proof.

For `Left(t,k) | Right(k,t)`, no fixed field path recovers `t`. A [guard](../essence/Essence/Constraints/Guard.lean) forgets private reads and retains a necessary condition on the observed term. [Combine projections](../essence/Essence/Constraints/Branches.lean) when they coincide or when one guard excludes the other branch. Keep the original conditions for formation.

### Relating roles across boundaries

Let two selectors return ordered positions `A,B`. A correspondence is an index family `J` with maps `l : J → A` and `r : J → B`. For a declared relation `R`, impose `∀ j, R(readA(l j), readB(r j))`. A zip first requires equal lengths. A correspondence alone implies neither coverage nor equality. Check totality, order and uniqueness where required.

[Ordered relations](../essence/Essence/Term/Rows.lean) can align any number of columns. Each column concatenates selected groups in order. Require equal lengths and apply the comparison to each row. For `[a,b]` and `[c,d]` with exact agreement this yields `a = c ∧ b = d`. No equation between rows follows. A missing group binding leaves the relation in the formula. [Reusing a result](../bridge/test_relations.py) preserves the correspondence even when the groups are private.

* A [call][calls] pairs two contiguous ranges with callee arguments and results. The target comes from a symbol or SSA value. Arity follows from the correspondence. [Type agreement](../essence/Essence/IR/Invocation.lean) needs a declared law. Bind the original positions before hiding them, so a wrapper can reorder its ports without changing the call.
* An [exact function boundary](../essence/Essence/IR/BodySignature.lean) binds one signature field to the entry and every [return][succ]. For each supplied row `vs` on side `s`, require `map type vs = signature[s]`. An absent row adds no equality. An empty row forces that side to be empty. Selecting this convention adds a requirement beyond [callability][calls].
* [Loop verification][loop] pairs initial values with iteration arguments. It checks yielded values when nonempty and loop results when provided. Region branch verification can supply its own type compatibility.
* [Destination verification][dps] selects tensor inits from the method-provided range and checks their count and tied result types. A tie alone gives no [in-place guarantee][buf].
* [Region branches][flow] select positions from the parent operands or a terminator. An edge can target entry arguments or parent results. [Transport](../essence/Essence/Flow/Expansion.lean) an edge through a type split by replacing each linked pair with equally many ordered pairs. Matching total widths is insufficient.
* [Successor operands][succ] pair forwarded positions with arguments after the produced prefix. Those earlier arguments need a different origin.

A [boundary type requirement](../essence/Essence/IR/BoundaryTypes.lean) constrains a position on the flattened input or output side. SSA redirection changes the provider. Each return supplies the same ordered output types. Conversion moves the requirement along the entire positional image. A target domain can constrain later uses before it determines a concrete type.

[Partial SSA wiring](../essence/Essence/Composition/Wiring.lean) reads one type per connected position. All reads of a declaration occurrence share its local assignment. One definition may feed several uses. Equal types cannot justify two definitions for the same use. [Assembly](../essence/Essence/Composition/Assembly.lean) partitions unconnected uses into external inputs and selects outputs in order. A chosen width fixes the incidence structure. Derive the graph again with its type variables free.

[Containment](../essence/Essence/Composition/Containment.lean) assigns occurrences to regions. The same input partition describes both external values and new block arguments. An outer definition read inside is a capture. The owner supplies any transfer between distinct definitions. [Successor queries][flow] can depend on actual values, so recheck their positions after instantiation.

To realize a free graph in an [SSACFG][returns], choose a [permutation](../essence/Essence/Morphism/Schedule.lean) that makes every read available and preserves the subsequence lacking permission to move. Bind the outputs to a declared transfer and recheck the destination. The [owner][graph] determines the meaning of an existing graph region. A schedule alone cannot justify changing it.

Compose `A ← J → B` and `B ← K → C` using pairs `(j,k)` with the same middle **position**. Preserve repeated occurrences. Join their constraints on the same middle assignments before hiding them. Replacing this join by a direct test needs a separate law. Compatibility can hold through a dynamic dimension between two incompatible sizes.

## How a graph yields a contract

Instantiate each declaration under the actual owner. Give shared symbols one interpretation and private binders fresh identities. Choose public fields. Generate clauses from the graph itself.

| Structure | Generated obligation |
|---|---|
| SSA use `i ↦ d` | Resolve one visible definition with the required dominance. Substitute its identity at the use and read its type. Type equality alone cannot supply the producer. |
| [Control edge][flow] | Select the target block and an incoming tuple. Check the declared alignment and compatibility. Share one edge choice across the tuple when tracing origins. |
| Nesting | Bind arguments at entry. Honor isolation and owner restrictions. Resolve symbols and environmental requirements under their own scope rules. Keep dependencies on the eventual host open. |
| Observation | Substitute into its premises and conclusion together. Combine only by a justified rule for that observation. Preserve the provider and assumptions across export. |

[Definition identity](https://github.com/llvm/llvm-project/blob/main/mlir/docs/LangRef.md#token-type) is observable for some types. [Permissions](../essence/Essence/Constraints/Access.lean) constrain where such a value can originate or be consumed. Transparent definitions retain these dependencies without acquiring native permissions. When replacing a producer, [compare](../essence/Essence/Morphism/Producer.lean) each surviving read by site and position. Preserve its defining occurrence or prove the type outside the protected class. Removing a read needs no correspondence. A fresh continuation parameter is a new definition. Check transferability of the result tuple before using it to discharge an old exit.

[Module construction](../essence/Essence/Composition/Program.lean) gives each member private SSA identities. Every reference to the same visible definition reads one signature field. A repeated projection of that field has one value even when other positions remain undetermined. Solve the joint requirements before committing any member's signature. Recheck the concrete table, including direct call targets.

For static clauses, track [joint assignments][semantics] in **A** (accepted) and **P** (not rejected) under one oracle. Retain reasons for uncertainty in `P ∖ A`. For either set `D`, joining two clauses on the shared tuple `y` and hiding it gives

```text
D(H ∘ F)(x,z) ⇔ ∃ y. D(F)(x,y) ∧ D(H)(y,z).
```

[Lean](../essence/Essence/Composition/Formula.lean) takes `(reads(F) ∪ x) ∩ (reads(H) ∪ z)` by sort, including opaque arguments. This suffices for the [principal static relation][principal]. [Regrouping](../essence/Essence/Composition/Joint.lean) preserves it when intermediate tuples stay fixed. This result concerns the generated formulas. Scope checks and the fidelity of their generation require independent evidence.

For deterministic outputs `f,g`, requirements `p,q` and unordered effect bounds `U,V` on shared resources, substitution specializes this rule when both fragments participate.

```text
requires    p(x) ∧ q(f(x))
determines  g(f(x))
bounds      U(x) ∪ V(f(x))
```

The result can feed another declaration. Conjunction, function composition and union make regrouping associative. Identity returns its input with no requirements or effects.

### Which observations need more than a join?

**Priority and absence.** Adding a higher priority denial can revoke an earlier approval. Positive joins over a growing set of facts cannot do this. Use a complete ordered input or an explicit absence premise. [ConversionTarget][dispatch] selects the operation, dialect or default policy in priority order. Within the selected callback chain, take the first answer from newest to oldest, including false. If all dynamic legality callbacks abstain, the target gives no ruling. It does not retry a lower scope. Keep a known no-ruling answer, an unmodeled callback and unfinished proof search separate. An incomplete [symbol use query][uses] likewise cannot certify an empty set.

**Finite containment.** Select children under a guard, fold their answers and combine with the local answer. Recursive legality skips child checks. [Recursive effects][effects] include children and available local effects. With neither a provider nor recursive coverage the effect query is unanswered. Preserve order and multiplicity for list observations. Set union implements a coarser bound.

**Induction.** On a complete finite graph with fixed roots and resolved edges, the reachability step of [symbol liveness][live] follows paths from roots. For an isolated cycle with no roots, both the empty and full vertex sets solve `X = roots ∪ post(X)`. Least closure derives only reachable members. For boundary nodes `B` export

```text
r = reach(roots) ∩ B        T = reachability restricted to B × B
u(D) = r ∪ T[D]             for external demands D ⊆ B
```

Include zero-length paths. Cut paths at boundary visits to obtain this summary and concatenate the pieces to recover paths. This requires every crossing to be exposed. [Feedback elimination](DERIVATIONS.md#feedback) proves the general monotone law. A cycle in a [graph region][graph] alone implies no iteration.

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

**Determination.** A [fixed value](../essence/Essence/Constraints/Fixed.lean) is a type expression with no input reads. A conjunction can supply it through one clause. A disjunction needs agreement across branches. If the source has a model and forces `t`, [inclusion](../essence/Essence/Query/Subsumption.lean) in a closed target is equivalent to membership of `t`. Keep the full source conditions when checking feasibility.

**Limited information.** Let `X` contain all covered cases indistinguishable to a [builder][builders]. Assume `X ≠ ∅`. Include every choice committed now, even private types. One choice works across `X` if `⋂ₓ A(x) ≠ ∅`. It is impossible if `⋂ₓ P(x) = ∅`. With per-case feasibility, agreement across `⋃ₓ P(x)` proves [determination][determined] of the field in question.

For [attribute type][typed] `a` and result type `y`, hiding `t` gives `(∃ t. a = t ∧ Integer(t) ∧ t = y) ⇔ Integer(a) ∧ a = y`. Reading `a` determines `y` even when operand types alone leave both `i8` and `i16` possible.

[Type expressions][choice] read public bindings, build constructors and project fields. A constructor needs every field. A known constructor also determines its bound fields. Iterate both directions through equations and conjunctions. A free parameter or an unseeded cycle supplies no value. The expression is valid in every model of the contract. Feasibility remains a separate question.

Construction needs a computable choice. A [registered method][lookup] may [fail or return partial shapes][inference]. [Compatible inference][inference] may be less precise than [replacement][replace] requires.

## What survives hiding?

- **Control.** Share one exit choice across the tuple. For disjoint storage `a,b`, the exits `(a,b)/(b,a)` preserve disjointness. The exits `(a,a)/(b,b)` force aliasing. Both give the same [per-result bound][projection].
- **Resources.** [Hiding names][scope] retains effects on visible storage. A [resource hierarchy][resources] alone cannot decide [location aliasing][alias]. A conservative bound can rule out conflict. Membership alone cannot establish one.
- **Recursion.** [Graph regions][graph] permit cycles without imposing iteration. [Recursive effects][effects] follow finite containment where declared. For [forwarding][origins] and other inductive facts, let `F(X)` collect conclusions of positive rules with finitely many premises in `X`. Seeds require none. The least fixed point `μF` contains exactly the facts with finite derivations. Close mutual recursion jointly. For [result equations](../essence/Essence/Observation/Causes.lean), take the least set of positions with enough evidence. Report feedback only along actual reads. This assigns no runtime meaning to a cycle.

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

[Indexed fields](../essence/Essence/Morphism/Indexed.lean) attach annotations to positions. For image widths `w`, source position `i` starts at `sum(w[:i])`. A singleton image keeps the annotation. Only the declared neutral value can be copied or dropped without an additional law. This preserves the ordered non-neutral annotations on definitions and forwarded [call positions][calls].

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
| Conversion | Relate contexts through [τ][tau]. Each position has one ordered image shared by all exits. [Regroup](../essence/Essence/Morphism/SignatureEvidence.lean) by the declared roles, [adapt uses][adapt], and meet the [target policy][policy]. |

Composed steps require a [common intermediate witness][transfer], uniform across interpretations hidden at commitment. [Port composition][assoc] and [formula transfer on observed bindings][morph] cover only part of these obligations. Separate [driver progress][driver] from certification. No runtime equivalence follows.

## Evidence and open boundaries

A check `r` is redundant in `K ∧ r` iff `D(K) ⊆ D(r)` for `D ∈ {A,P}` on the same assignments. Comparing every pair `i < j` under `R` reduces to comparing from the first element on arbitrary lists iff each `D ∈ {A(R), P(R)}` satisfies `(a,b) ∈ D ∧ (a,c) ∈ D ⇒ (b,c) ∈ D`. Triples establish necessity and cover each omitted pair.

[Shape compatibility][compatibility] fails this law. With operand lengths `?,4,8` and result length `?`, the [all-pairs shape check][verification] rejects the conflict between 4 and 8. The [type check][verification] compares each value with the first result and can accept. It also compares elements and requires the first result's encoding when present. [Generated inference][gen] and [interface verification][inference] can impose additional equalities.

For symmetric projections, [pairwise compatibility](../essence/Essence/Constraints/Agreement.lean) holds exactly when one partial tuple extends every reading. Keep the first known value at each coordinate, including the length. This construction leaves missing coordinates open. A directional requirement such as supplying an encoding has its own test.

With [`AllTypesMatch`][same] and result `i8`, [MLIR and Lean](../bridge/test_property.py) distinguish `7 : i8` from `7 : i16`. A [typed property](../essence/Essence/Property.lean) can expose its type separately when the getter preserves it. Keep missing evidence pending. [Compose bindings](../essence/Essence/Composition/Delegation.lean) through renamed owners before hiding fields. [Expansion][expand] recovers each hidden field from its owner and checks all public aliases against it. Reusing a removed owner's name cannot transfer its fields.

## When is a claim closed?

An observation factors through an export on its image exactly when equal exports give equal observations. This is an information test. A usable construction also needs a rule in the language, an implementation and independent evidence of faithful import. Test held-out declarations and combinations. Require a distinguishing context before extending the basis.

Use explicit local assumptions for specialized laws. Establish consistency before claiming feasibility. Preserve independent judgments under registration. Add no global Lean axioms.

[symbols]: https://github.com/llvm/llvm-project/blob/main/mlir/docs/SymbolsAndSymbolTables.md
[layout]: https://github.com/llvm/llvm-project/blob/main/mlir/docs/DataLayout.md
[interfaces]: https://github.com/llvm/llvm-project/blob/main/mlir/docs/Interfaces.md
[pred]: https://github.com/llvm/llvm-project/blob/main/mlir/include/mlir/IR/Constraints.td
[loop]: https://github.com/llvm/llvm-project/blob/main/mlir/lib/Interfaces/LoopLikeInterface.cpp
[dps]: https://github.com/llvm/llvm-project/blob/main/mlir/lib/Interfaces/DestinationStyleOpInterface.cpp
[buf]: https://github.com/llvm/llvm-project/blob/main/mlir/include/mlir/Dialect/Bufferization/IR/BufferizableOpInterface.td
[succ]: https://github.com/llvm/llvm-project/blob/main/mlir/include/mlir/Interfaces/ControlFlowInterfaces.h
[dispatch]: https://github.com/llvm/llvm-project/blob/main/mlir/lib/Transforms/Utils/DialectConversion.cpp
[uses]: https://github.com/llvm/llvm-project/blob/main/mlir/lib/IR/SymbolTable.cpp
[live]: https://github.com/llvm/llvm-project/blob/main/mlir/lib/Transforms/SymbolDCE.cpp
[traits]: https://github.com/llvm/llvm-project/blob/main/mlir/include/mlir/IR/OpDefinition.h
[verification]: https://github.com/llvm/llvm-project/blob/main/mlir/lib/IR/Operation.cpp
[semantics]: ../essence/Essence/Constraints/Boundary.lean
[inference]: https://github.com/llvm/llvm-project/blob/main/mlir/include/mlir/Interfaces/InferTypeOpInterface.td
[builders]: https://github.com/llvm/llvm-project/blob/main/mlir/docs/DefiningDialects/Operations.md#builder-methods
[replace]: https://github.com/llvm/llvm-project/blob/main/mlir/include/mlir/IR/PatternMatch.h
[flow]: https://github.com/llvm/llvm-project/blob/main/mlir/include/mlir/Interfaces/ControlFlowInterfaces.td
[projection]: ../essence/Essence/IR.lean
[resources]: https://github.com/llvm/llvm-project/blob/main/mlir/docs/Rationale/SideEffectsAndSpeculation.md#resource-hierarchy-and-scope
[alias]: https://github.com/llvm/llvm-project/blob/main/mlir/include/mlir/Analysis/AliasAnalysis.h
[scope]: https://github.com/llvm/llvm-project/blob/main/mlir/docs/LangRef.md#value-scoping
[graph]: https://github.com/llvm/llvm-project/blob/main/mlir/docs/LangRef.md#graph-regions
[effects]: https://github.com/llvm/llvm-project/blob/main/mlir/lib/Interfaces/SideEffectInterfaces.cpp
[origins]: https://github.com/llvm/llvm-project/blob/main/mlir/lib/Interfaces/ControlFlowInterfaces.cpp
[calls]: https://github.com/llvm/llvm-project/blob/main/mlir/include/mlir/Interfaces/CallInterfaces.td
[returns]: https://github.com/llvm/llvm-project/blob/main/mlir/docs/LangRef.md#control-flow-and-ssacfg-regions
[rows]: ../essence/Essence/IR.lean
[attr]: https://github.com/llvm/llvm-project/blob/main/mlir/docs/LangRef.md#attributes
[lift]: ../essence/Essence/Morphism/Nesting.lean
[inspect]: https://github.com/llvm/llvm-project/blob/main/mlir/docs/DefiningDialects/Operations.md#custom-verifier-code
[families]: ../essence/Essence/IR/Model.lean
[types]: https://github.com/llvm/llvm-project/blob/main/mlir/include/mlir/IR/CommonTypeConstraints.td
[facts]: ../essence/Essence/IR/Model.lean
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
