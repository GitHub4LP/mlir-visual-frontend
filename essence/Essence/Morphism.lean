import Essence.Term
import Essence.IR
import Essence.Unify
import Essence.MetaTheory
import Essence.Query

/-!
# MLIR Essence — Unified `Graph ⇄ Graph` Morphism Algebra (`Morphism.lean`)

Generalizes the v1 `Op ↔ Graph` isomorphism (`OpDef = ⟨OpSchema, Option CompositeDef⟩`)
to a single unified **`Graph₁ ──(τ)──▶ Graph₂`** algebra governed by derived `OpSchema`s:

1. **Identity-Boundary Graph Rewrites (`τ = id`, `Graph₁ ⟹ Graph₂`)**:
   - Local pattern rewriting / canonicalization / fusion / fission certified by
     `checkGraphRewrite` (`checkCompositeWF` + `checkSchemaRefinement (derive RHS) (derive LHS)`).
   - Special cases:
     - **Op ↔ Graph** (composition & inlining): mutual refinement (`Schema_L ≡ Schema_R`).
     - **DCE (Dead Code Elimination)**: `Pure` unused subgraph `⟹ ∅` (`dce_pure_subgraph_sound`),
       plus counterexample theorem proving `NoMemoryEffect` alone (e.g. `arith.divsi`) is insufficient.
     - **Parallel / Independent Region Passes**: `IsolatedFromAbove` guarantees zero external SSA
       captures (`isolatedFromAbove_zero_external_captures`).

2. **Multi-Level Dialect & Type Conversion (`Graph₁ ⟹_τ Graph₂`)**:
   - `TypeConverter` functor supporting `1:1`, `1:N`, and `0:1` type/port expansions,
     with proved category/functor laws (`compose_id_left`, `compose_id_right`, `compose_assoc`).
   - `ConversionTarget` (`legal` / `dynamicallyLegal` / `illegal`) recursive legality predicate.
   - `UnrealizedConversionCast` bridge & pairwise cancellation theorem
     (`full_conversion_eliminates_all_casts`, `full_conversion_target_legal_and_cast_free`).

All metatheorems depend solely on standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

namespace Essence

-- ============================================================================
-- 1. Unified `Graph ⟹ Graph` Local Rewrite (`τ = id`)
-- ============================================================================

/-- A local graph-to-graph rewrite rule `lhs ⟹ rhs` sharing the same external boundary. -/
structure GraphRewrite where
  name   : String
  lhs    : CompositeDef
  rhs    : CompositeDef
  rounds : Nat := 8
  deriving Repr

/-- Structured result of checking a `GraphRewrite` in the Lean 4 kernel. -/
structure GraphRewriteReport where
  valid       : Bool
  lhsWF       : Bool
  rhsWF       : Bool
  lhsUnsat    : Bool
  rhsUnsat    : Bool
  refinement  : RefinementReport
  deriving Repr

/-- Certified checker for a `Graph₁ ⟹ Graph₂` rewrite rule:
    both sides must be deeply well-formed (L1/Placement/L3/L4/L5) and satisfiable,
    and `derive(rhs)` must refine `derive(lhs)` across all 6 mechanism families,
    port domains, and cross-port relational equalities. -/
def checkGraphRewrite (rw : GraphRewrite) : GraphRewriteReport :=
  let lhsWF := checkCompositeWF rw.lhs
  let rhsWF := checkCompositeWF rw.rhs
  let dL    := deriveComposite rw.lhs rw.rounds
  let dR    := deriveComposite rw.rhs rw.rounds
  let ref   := checkSchemaRefinement dL.schema dR.schema
  let ok    := lhsWF && rhsWF && !dL.unsat && !dR.unsat && ref.refines
  { valid      := ok
    lhsWF      := lhsWF
    rhsWF      := rhsWF
    lhsUnsat   := dL.unsat
    rhsUnsat   := dR.unsat
    refinement := ref }

/-- **Theorem 6a (Graph-to-Graph Rewrite Soundness)**:
    If `checkGraphRewrite rw` succeeds (`derive(rhs)` refines `derive(lhs)`), then:
    1. Both `lhs` and `rhs` satisfy all deep recursive structural laws (L1, Placement, L3, L4, L5);
    2. `Pure` is preserved or strengthened (`lhs` pure → `rhs` pure);
    3. `IsolatedFromAbove` is preserved or strengthened (`lhs` isolated → `rhs` isolated);
    4. Every cross-port type equality required by `derive(rhs)` is already guaranteed in every
       model of `derive(lhs)` (so substituting `rhs` for `lhs` in any valid outer context
       cannot introduce an unsatisfied type constraint!). -/
theorem checkGraphRewrite_sound (rw : GraphRewrite)
    (hok : (checkGraphRewrite rw).valid = true) :
    let dL := deriveComposite rw.lhs rw.rounds
    let dR := deriveComposite rw.rhs rw.rounds
    let allPairs := dL.schema.operands.zip dR.schema.operands ++ dL.schema.results.zip dR.schema.results
    let mappedVars := allPairs.filterMap fun (us, ds) =>
      match us.elemVar?, ds.elemVar? with
      | some uv, some dv => some (us.name, uv, dv)
      | _, _ => none
    (checkCompositeWF rw.lhs = true ∧ checkCompositeWF rw.rhs = true) ∧
    (dL.schema.mechanisms.isPure = true → dR.schema.mechanisms.isPure = true) ∧
    (dL.schema.mechanisms.placement.isolatedFromAbove = true →
      dR.schema.mechanisms.placement.isolatedFromAbove = true) ∧
    (∀ n₁ uv₁ dv₁ n₂ uv₂ dv₂,
      (n₁, uv₁, dv₁) ∈ mappedVars → (n₂, uv₂, dv₂) ∈ mappedVars →
      coreImpliesTermEq dR.schema.formula.core dv₁ dv₂ = true →
      ∀ ρ, satCore ρ dL.schema.formula.core → ρ.tVal uv₁ = ρ.tVal uv₂) := by
  dsimp only
  unfold checkGraphRewrite at hok
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hok
  rcases hok with ⟨⟨⟨⟨hlhsWF, hrhsWF⟩, _⟩, _⟩, href⟩
  refine ⟨⟨hlhsWF, hrhsWF⟩, ?_, ?_, ?_⟩
  · exact checkSchemaRefinement_pure_sound _ _ href
  · exact checkSchemaRefinement_iso_sound _ _ href
  · exact checkSchemaRefinement_crossPortEq_sound _ _ href

/-- **Theorem 6b (Bidirectional Op ↔ Graph Equivalence via Mutual Refinement)**:
    If `lhs ⟹ rhs` and `rhs ⟹ lhs` both pass `checkGraphRewrite`, then `lhs` and `rhs`
    have identical `Pure` and `IsolatedFromAbove` status. -/
theorem checkGraphRewrite_mutual_equiv (name : String) (g₁ g₂ : CompositeDef) (rounds : Nat := 8)
    (hfwd : (checkGraphRewrite { name := name, lhs := g₁, rhs := g₂, rounds := rounds }).valid = true)
    (hbwd : (checkGraphRewrite { name := name, lhs := g₂, rhs := g₁, rounds := rounds }).valid = true) :
    let s₁ := (deriveComposite g₁ rounds).schema
    let s₂ := (deriveComposite g₂ rounds).schema
    (s₁.mechanisms.isPure = s₂.mechanisms.isPure) ∧
    (s₁.mechanisms.placement.isolatedFromAbove = s₂.mechanisms.placement.isolatedFromAbove) := by
  have h1 := checkGraphRewrite_sound _ hfwd
  have h2 := checkGraphRewrite_sound _ hbwd
  dsimp only at h1 h2 ⊢
  constructor
  · cases hp1 : (deriveComposite g₁ rounds).schema.mechanisms.isPure <;>
    cases hp2 : (deriveComposite g₂ rounds).schema.mechanisms.isPure
    · rfl
    · have := h2.2.1 hp2; rw [hp1] at this; cases this
    · have := h1.2.1 hp1; rw [hp2] at this; cases this
    · rfl
  · cases hi1 : (deriveComposite g₁ rounds).schema.mechanisms.placement.isolatedFromAbove <;>
    cases hi2 : (deriveComposite g₂ rounds).schema.mechanisms.placement.isolatedFromAbove
    · rfl
    · have := h2.2.2.1 hi2; rw [hi1] at this; cases this
    · have := h1.2.2.1 hi1; rw [hi2] at this; cases this
    · rfl

-- ============================================================================
-- 2. Special Cases of `Graph ⟹ Graph`: DCE, Speculatability, & Parallel Isolation
-- ============================================================================

/-- Check whether an unused subgraph `sub` is legally eliminable by Dead Code Elimination
    (`sub ⟹ ∅`): it must be unused externally AND synthesized `Pure`
    (`NoMemoryEffect ∧ AlwaysSpeculatable`). -/
def checkDCEEliminable (sub : CompositeDef) (usedExternally : Bool) (rounds : Nat := 8) : Bool :=
  !usedExternally && (deriveComposite sub rounds).schema.mechanisms.effect.isPure

/-- **Theorem 7a (DCE Soundness)**:
    A subgraph certified by `checkDCEEliminable` has zero external uses, zero observable
    memory effects (`NoMemoryEffect`), and is `AlwaysSpeculatable` (cannot trap/UB). -/
theorem dce_pure_subgraph_sound (sub : CompositeDef) (usedExternally : Bool) (rounds : Nat := 8)
    (hok : checkDCEEliminable sub usedExternally rounds = true) :
    usedExternally = false ∧
    (deriveComposite sub rounds).schema.mechanisms.effect.effects = .known [] ∧
    (deriveComposite sub rounds).schema.mechanisms.effect.speculatability = .always := by
  unfold checkDCEEliminable at hok
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hok
  rcases hok with ⟨hunused, hpure⟩
  have ⟨hnoMem, hspec⟩ := (synth_pure_iff sub rounds).mp hpure
  exact ⟨hunused, hnoMem, hspec⟩

/-- **Theorem 7b (Counterexample: `NoMemoryEffect` Alone Does Not Imply `Pure` / Hoistability)**:
    An op with `NoMemoryEffect` (`.known []`) but `conditional` speculatability (such as
    `arith.divsi`, which may trap on division by zero) is NEVER `Pure`. -/
theorem nomem_conditional_not_pure (eff : EffectMech)
    (hspec : eff.speculatability = .conditional) :
    eff.isPure = false := by
  simp [EffectMech.isPure, hspec]

/-- **Theorem 7c (`IsolatedFromAbove` Guarantees Zero External SSA Captures)**:
    The mathematical prerequisite for MLIR's multi-threaded `OpPassManager`:
    a composite op synthesized as `IsolatedFromAbove` has zero free captures from
    any enclosing region, so local rewrites inside sibling isolated regions cannot
    interfere via SSA value dependencies. -/
theorem isolatedFromAbove_zero_external_captures (c : CompositeDef) (rounds : Nat := 8)
    (hiso : (deriveComposite c rounds).schema.mechanisms.placement.isolatedFromAbove = true) :
    collectFreeCapturesRegion (c.boundary.operands.foldl (fun acc (_, vs) => acc ++ vs) []) c.body = [] :=
  (synth_isolatedFromAbove_iff c rounds).mp hiso

-- ============================================================================
-- 3. Multi-Level Dialect & Type Conversion (`Graph₁ ⟹_τ Graph₂`)
-- ============================================================================

/-- MLIR `TypeConverter` functor: maps each source type to `0`, `1`, or `N` target types
    (`0:1` elimination, `1:1` direct lowering, `1:N` struct/complex decomposition). -/
structure TypeConverter where
  convertType : Term → List Term

/-- Identity `TypeConverter` (`τ = id`, corresponding to same-type `Graph ⟹ Graph` rewrites). -/
def TypeConverter.id : TypeConverter where
  convertType t := [t]

/-- Convert a list of port types by flattening `convertType` across each port. -/
def TypeConverter.convertTypes (tc : TypeConverter) (ts : List Term) : List Term :=
  ts.flatMap tc.convertType

/-- Sequential composition of two `TypeConverter`s (`tc₂ ∘ tc₁`), modeling multi-stage
    lowering pipelines `Dialect A → Dialect B → Dialect C`. -/
def TypeConverter.compose (tc₂ tc₁ : TypeConverter) : TypeConverter where
  convertType t := (tc₁.convertType t).flatMap tc₂.convertType

-- ---- Functor / Category Laws for `TypeConverter` ----

theorem TypeConverter.convertTypes_id (ts : List Term) :
    TypeConverter.id.convertTypes ts = ts := by
  induction ts with
  | nil => rfl
  | cons hd tl ih =>
      simp [TypeConverter.convertTypes, TypeConverter.id, List.flatMap_cons]

theorem TypeConverter.compose_id_left (tc : TypeConverter) :
    (TypeConverter.id.compose tc).convertType = tc.convertType := by
  funext t
  simp only [TypeConverter.compose, TypeConverter.id]
  exact TypeConverter.convertTypes_id (tc.convertType t)

theorem TypeConverter.compose_id_right (tc : TypeConverter) :
    (tc.compose TypeConverter.id).convertType = tc.convertType := by
  funext t
  simp [TypeConverter.compose, TypeConverter.id]

theorem TypeConverter.compose_assoc (tc₃ tc₂ tc₁ : TypeConverter) :
    ((tc₃.compose tc₂).compose tc₁).convertType = (tc₃.compose (tc₂.compose tc₁)).convertType := by
  funext t
  simp [TypeConverter.compose, List.flatMap_assoc]

theorem TypeConverter.convertTypes_compose (tc₂ tc₁ : TypeConverter) (ts : List Term) :
    (tc₂.compose tc₁).convertTypes ts = tc₂.convertTypes (tc₁.convertTypes ts) := by
  simp [TypeConverter.convertTypes, TypeConverter.compose, List.flatMap_assoc]

-- ---- `ConversionTarget`: Legal / DynamicallyLegal / Illegal ----

/-- MLIR `ConversionTarget` legality classification for an operation. -/
inductive ConversionLegality where
  | legal
  | dynamicallyLegal (pred : IRNode → Bool)
  | illegal

/-- A `ConversionTarget` classifies every `OpName` as legal, dynamically legal, or illegal. -/
structure ConversionTarget where
  legality : OpName → ConversionLegality

/-- Evaluate whether a single `IRNode` is legal under `tgt`. -/
def ConversionTarget.isNodeLegal (tgt : ConversionTarget) (n : IRNode) : Bool :=
  match tgt.legality n.schema.fullName with
  | .legal               => true
  | .dynamicallyLegal p  => p n
  | .illegal             => false

mutual
/-- Recursively check that every op in a region (and all nested regions) is legal under `tgt`. -/
def ConversionTarget.isRegionFullyLegal (tgt : ConversionTarget) (r : IRRegion) : Bool :=
  ConversionTarget.isBlocksFullyLegal tgt r.blocks
termination_by sizeOf r

def ConversionTarget.isBlocksFullyLegal (tgt : ConversionTarget) : List IRBlock → Bool
  | [] => true
  | ⟨_, _, nodes⟩ :: bs =>
      ConversionTarget.isNodesFullyLegal tgt nodes &&
      ConversionTarget.isBlocksFullyLegal tgt bs
termination_by bs => sizeOf bs

def ConversionTarget.isNodesFullyLegal (tgt : ConversionTarget) : List IRNode → Bool
  | [] => true
  | n :: ns =>
      have := n.sizeOf_regions_lt
      tgt.isNodeLegal n &&
      ConversionTarget.isRegionsFullyLegal tgt n.regions &&
      ConversionTarget.isNodesFullyLegal tgt ns
termination_by ns => sizeOf ns

def ConversionTarget.isRegionsFullyLegal (tgt : ConversionTarget) : List IRRegion → Bool
  | [] => true
  | r :: rs =>
      ConversionTarget.isRegionFullyLegal tgt r &&
      ConversionTarget.isRegionsFullyLegal tgt rs
termination_by rs => sizeOf rs
end

-- ---- `UnrealizedConversionCast` Materialization & Pairwise Cancellation ----

/-- Recognize MLIR's `builtin.unrealized_conversion_cast` bridge op. -/
def isUnrealizedCastNode (n : IRNode) : Bool :=
  n.schema.dialect == "builtin" && n.schema.name == "unrealized_conversion_cast"

/-- A single materialized cast bridge along an SSA edge:
    maps `fromTypes` to `toTypes`. -/
structure CastBridge where
  fromTypes : List Term
  toTypes   : List Term
  deriving DecidableEq, Repr

/-- An SSA edge between a producer and consumer carrying source type `srcType`,
    together with the optional `UnrealizedConversionCast` bridges inserted at its
    producer end (`prodCast?`) and consumer end (`consCast?`) during local conversion. -/
structure ConvertedEdge where
  srcType   : Term
  prodCast? : Option CastBridge
  consCast? : Option CastBridge
  deriving DecidableEq, Repr

/-- During a local conversion pass under `TypeConverter τ`:
    - Converting the producer emits a target-to-source materialization `cast(τ(t) → t)`;
    - Converting the consumer emits a source-to-target materialization `cast(t → τ(t))`. -/
def materializeConvertedEdge (tc : TypeConverter) (srcType : Term)
    (prodConverted consConverted : Bool) : ConvertedEdge :=
  let tgtTypes := tc.convertType srcType
  { srcType   := srcType
    prodCast? := if prodConverted then some { fromTypes := tgtTypes, toTypes := [srcType] } else none
    consCast? := if consConverted then some { fromTypes := [srcType], toTypes := tgtTypes } else none }

/-- Cancel an inverse pair `cast(A → B)` followed immediately by `cast(B → A)` on an edge. -/
def cancelEdgeCastPair (e : ConvertedEdge) : ConvertedEdge :=
  match e.prodCast?, e.consCast? with
  | some p, some c =>
      if p.toTypes == c.fromTypes && p.fromTypes == c.toTypes then
        { e with prodCast? := none, consCast? := none }
      else e
  | _, _ => e

/-- Count remaining `UnrealizedConversionCast` ops across a list of converted edges. -/
def residualCastCount (edges : List ConvertedEdge) : Nat :=
  edges.foldl (fun acc e =>
    acc + (if e.prodCast?.isSome then 1 else 0) + (if e.consCast?.isSome then 1 else 0)) 0

/-- **Theorem 8a (Full-Conversion Cast Cancellation)**:
    When both endpoints of an SSA edge are converted under the same `TypeConverter τ`,
    the producer's target-to-source cast `cast(τ(t) → t)` and the consumer's
    source-to-target cast `cast(t → τ(t))` ALWAYS cancel completely! -/
theorem cancelEdgeCastPair_full_coverage (tc : TypeConverter) (srcType : Term) :
    let e := cancelEdgeCastPair (materializeConvertedEdge tc srcType true true)
    e.prodCast? = none ∧ e.consCast? = none := by
  simp [materializeConvertedEdge, cancelEdgeCastPair]

/-- Helper: folding `residualCastCount` over edges with zero casts preserves the accumulator. -/
private theorem residualCastCount_fold_zero (edges : List ConvertedEdge)
    (hzero : ∀ e ∈ edges, e.prodCast? = none ∧ e.consCast? = none) (init : Nat) :
    edges.foldl (fun acc e =>
      acc + (if e.prodCast?.isSome then 1 else 0) + (if e.consCast?.isSome then 1 else 0)) init = init := by
  induction edges generalizing init with
  | nil => rfl
  | cons hd tl ih =>
      have ⟨hp, hc⟩ := hzero hd (by simp)
      simp only [List.foldl_cons, hp, hc, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact ih (fun e he => hzero e (by simp [he])) init

/-- **Theorem 8b (Global Cast-Free Full Conversion Theorem)**:
    In a full Dialect/Type Conversion where every SSA edge's producer and consumer are
    converted under the same `TypeConverter τ`, canceling inverse cast pairs leaves
    strictly ZERO residual `builtin.unrealized_conversion_cast` operations! -/
theorem full_conversion_eliminates_all_casts (tc : TypeConverter) (edgeTypes : List Term) :
    let converted := edgeTypes.map fun t =>
      cancelEdgeCastPair (materializeConvertedEdge tc t true true)
    residualCastCount converted = 0 := by
  unfold residualCastCount
  apply residualCastCount_fold_zero
  intro e he
  simp only [List.mem_map] at he
  rcases he with ⟨t, _, rfl⟩
  exact cancelEdgeCastPair_full_coverage tc t

/-- **Theorem 8c (Partial Conversion Preserves Unconverted Boundary Casts)**:
    When only the producer is converted (`prodConverted = true`, `consConverted = false`,
    i.e., partial dialect conversion), `cancelEdgeCastPair` preserves the boundary cast
    `cast(τ(t) → t)` intact so mixed-dialect IR stays type-sound. -/
theorem partial_conversion_preserves_boundary_cast (tc : TypeConverter) (srcType : Term) :
    let e := cancelEdgeCastPair (materializeConvertedEdge tc srcType true false)
    e.prodCast? = some { fromTypes := tc.convertType srcType, toTypes := [srcType] } ∧
    e.consCast? = none := by
  simp [materializeConvertedEdge, cancelEdgeCastPair]

-- ============================================================================
-- 4. Unified `GraphMorphism` (`Graph₁ ⟹_τ Graph₂`, Subsuming `GraphRewrite`)
-- ============================================================================

/-- Boundary port-arity expansion induced by a `TypeConverter τ`:
    `operandArities[i]` = number of target ports produced for LHS operand `i` (`0`, `1`, or `N`);
    `resultArities[j]`  = number of target ports produced for LHS result `j`. -/
structure BoundaryMorphism where
  operandArities : List Nat
  resultArities  : List Nat
  deriving DecidableEq, Repr

/-- Canonical identity boundary morphism (`1:1` on every operand and result port). -/
def BoundaryMorphism.identity (opCount resCount : Nat) : BoundaryMorphism :=
  { operandArities := List.replicate opCount 1
    resultArities  := List.replicate resCount 1 }

/-- Check whether `m` is the exact `1:1` identity boundary mapping. -/
def BoundaryMorphism.isIdentity (m : BoundaryMorphism) (opCount resCount : Nat) : Bool :=
  m == BoundaryMorphism.identity opCount resCount

/-- A unified `Graph₁ ⟹_τ Graph₂` morphism unifying:
    - `Op ↔ Graph` (mutual refinement with identity boundary),
    - `Graph ⟹ Graph` (local rewrite/canonicalization with identity boundary),
    - `Graph ⟹_τ Graph` (multi-level Dialect/Type Conversion with `1:1`, `1:N`, or `0:1` expansion). -/
structure GraphMorphism where
  name     : String
  lhs      : CompositeDef
  rhs      : CompositeDef
  boundary : BoundaryMorphism
  rounds   : Nat := 8
  deriving Repr

/-- Structured verification report for a `GraphMorphism`. -/
structure GraphMorphismReport where
  valid       : Bool
  isIdentity  : Bool
  lhsWF       : Bool
  rhsWF       : Bool
  lhsUnsat    : Bool
  rhsUnsat    : Bool
  violations  : List RefinementViolation
  deriving Repr

private def listNatSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listNatSum xs

/-- Certified checker for a general `GraphMorphism`:
    - When `boundary` is `1:1` identity (`τ = id`), reduces identically to `checkGraphRewrite`
      (full 6-family + port-domain + cross-port relational refinement).
    - For general `1:N` / `0:1` boundaries, enforces deep WF, satisfiability, boundary arity
      conservation (`sum operandArities = rhs.operands.length`, `sum resultArities = rhs.results.length`),
      and preservation/strengthening of `IsolatedFromAbove`, `EffectSet`, `Speculatability`, and `SymbolUses`. -/
def checkGraphMorphism (gm : GraphMorphism) : GraphMorphismReport :=
  let dL := deriveComposite gm.lhs gm.rounds
  let dR := deriveComposite gm.rhs gm.rounds
  if gm.boundary.isIdentity dL.schema.operands.length dL.schema.results.length then
    let rep := checkGraphRewrite { name := gm.name, lhs := gm.lhs, rhs := gm.rhs, rounds := gm.rounds }
    { valid      := rep.valid
      isIdentity := true
      lhsWF      := rep.lhsWF
      rhsWF      := rep.rhsWF
      lhsUnsat   := rep.lhsUnsat
      rhsUnsat   := rep.rhsUnsat
      violations := rep.refinement.violations }
  else
    let lhsWF := checkCompositeWF gm.lhs
    let rhsWF := checkCompositeWF gm.rhs
    let opLenOk  := gm.boundary.operandArities.length == dL.schema.operands.length
    let opSumOk  := listNatSum gm.boundary.operandArities == dR.schema.operands.length
    let resLenOk := gm.boundary.resultArities.length == dL.schema.results.length
    let resSumOk := listNatSum gm.boundary.resultArities == dR.schema.results.length
    let isoOk    := !(dL.schema.mechanisms.placement.isolatedFromAbove && !dR.schema.mechanisms.placement.isolatedFromAbove)
    let effOk    := effectSetSubsumes dR.schema.mechanisms.effect.effects dL.schema.mechanisms.effect.effects
    let specOk   := specLe dL.schema.mechanisms.effect.speculatability dR.schema.mechanisms.effect.speculatability
    let viols : List RefinementViolation :=
      (if opLenOk then [] else [{ dimension := "boundary", message := "operandArities length mismatch with LHS" }]) ++
      (if opSumOk then [] else [{ dimension := "boundary", message := "sum(operandArities) mismatch with RHS operands" }]) ++
      (if resLenOk then [] else [{ dimension := "boundary", message := "resultArities length mismatch with LHS" }]) ++
      (if resSumOk then [] else [{ dimension := "boundary", message := "sum(resultArities) mismatch with RHS results" }]) ++
      (if isoOk then [] else [{ dimension := "placement", message := "RHS loses IsolatedFromAbove" }]) ++
      (if effOk then [] else [{ dimension := "effect", message := "RHS introduces wider memory effects than LHS" }]) ++
      (if specOk then [] else [{ dimension := "speculatability", message := "RHS weakens speculatability" }])
    let ok := lhsWF && rhsWF && !dL.unsat && !dR.unsat && viols.isEmpty
    { valid      := ok
      isIdentity := false
      lhsWF      := lhsWF
      rhsWF      := rhsWF
      lhsUnsat   := dL.unsat
      rhsUnsat   := dR.unsat
      violations := viols }

/-- **Theorem 9a (Identity Boundary Reduction)**:
    When a `GraphMorphism` uses the `1:1` identity boundary (`τ = id`), `checkGraphMorphism`
    reduces identically to `checkGraphRewrite`. -/
theorem graphMorphism_id_reduces_to_rewrite (rw : GraphRewrite) :
    let dL := deriveComposite rw.lhs rw.rounds
    let gm : GraphMorphism :=
      { name     := rw.name
        lhs      := rw.lhs
        rhs      := rw.rhs
        boundary := BoundaryMorphism.identity dL.schema.operands.length dL.schema.results.length
        rounds   := rw.rounds }
    (checkGraphMorphism gm).valid = (checkGraphRewrite rw).valid := by
  dsimp only
  simp [checkGraphMorphism, BoundaryMorphism.isIdentity]

/-- **Theorem 9b (Unified `GraphMorphism` Soundness across `1:1`, `1:N`, and `0:1`)**:
    Whenever `checkGraphMorphism gm` succeeds, both `lhs` and `rhs` are deeply well-formed,
    and both `Pure` and `IsolatedFromAbove` are preserved or strengthened. -/
theorem checkGraphMorphism_sound (gm : GraphMorphism)
    (hok : (checkGraphMorphism gm).valid = true) :
    let dL := deriveComposite gm.lhs gm.rounds
    let dR := deriveComposite gm.rhs gm.rounds
    (checkCompositeWF gm.lhs = true ∧ checkCompositeWF gm.rhs = true) ∧
    (dL.schema.mechanisms.isPure = true → dR.schema.mechanisms.isPure = true) ∧
    (dL.schema.mechanisms.placement.isolatedFromAbove = true →
      dR.schema.mechanisms.placement.isolatedFromAbove = true) := by
  dsimp only
  unfold checkGraphMorphism at hok
  cases hid : gm.boundary.isIdentity (deriveComposite gm.lhs gm.rounds).schema.operands.length
      (deriveComposite gm.lhs gm.rounds).schema.results.length with
  | true =>
      simp only [hid, ↓reduceIte] at hok
      have hs := checkGraphRewrite_sound
        { name := gm.name, lhs := gm.lhs, rhs := gm.rhs, rounds := gm.rounds } hok
      exact ⟨hs.1, hs.2.1, hs.2.2.1⟩
  | false =>
      simp only [hid, Bool.false_eq_true, ↓reduceIte] at hok
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff, List.append_eq_nil_iff] at hok
      rcases hok with ⟨⟨⟨⟨hlhsWF, hrhsWF⟩, _⟩, _⟩, hviols⟩
      have hiso := hviols.1.1.2
      have heff := hviols.1.2
      have hspec := hviols.2
      refine ⟨⟨hlhsWF, hrhsWF⟩, ?_, ?_⟩
      · intro hup
        have heffT : effectSetSubsumes (deriveComposite gm.rhs gm.rounds).schema.mechanisms.effect.effects
            (deriveComposite gm.lhs gm.rounds).schema.mechanisms.effect.effects = true := by
          cases hc : effectSetSubsumes _ _ <;> simp [hc] at heff ⊢
        have hspecT : specLe (deriveComposite gm.lhs gm.rounds).schema.mechanisms.effect.speculatability
            (deriveComposite gm.rhs gm.rounds).schema.mechanisms.effect.speculatability = true := by
          cases hc : specLe _ _ <;> simp [hc] at hspec ⊢
        simp only [Mechanisms.isPure, EffectMech.isPure, Bool.and_eq_true, _root_.beq_iff_eq] at hup ⊢
        rcases hup with ⟨hemp, hsp⟩
        constructor
        · cases hue : (deriveComposite gm.lhs gm.rounds).schema.mechanisms.effect.effects with
          | unknown => simp [hue, EffectSet.isEmpty] at hemp
          | known ues =>
              cases ues with
              | cons _ _ => simp [hue, EffectSet.isEmpty] at hemp
              | nil =>
                  cases hde : (deriveComposite gm.rhs gm.rounds).schema.mechanisms.effect.effects with
                  | unknown => simp [hue, hde, effectSetSubsumes] at heffT
                  | known des =>
                      cases des with
                      | nil => rfl
                      | cons _ _ => simp [hue, hde, effectSetSubsumes] at heffT
        · rw [hsp] at hspecT
          cases hds : (deriveComposite gm.rhs gm.rounds).schema.mechanisms.effect.speculatability <;>
            simp [hds, specLe] at hspecT ⊢
      · intro hli
        cases hri : (deriveComposite gm.rhs gm.rounds).schema.mechanisms.placement.isolatedFromAbove
        · simp [hli, hri] at hiso
        · rfl

-- ============================================================================
-- 5. Kernel-Certified In-Context Graph Rewrite Execution (`applyGraphRewrite`)
-- ============================================================================

/-- Hygienic value lookup: map boundary values via `vmap`, and prefix all internal values. -/
private def mapHygienicVal (vmap : List (ValueId × ValueId)) (pfx : String) (v : ValueId) : ValueId :=
  match vmap.find? (fun kv => kv.1 == v) with
  | some (_, mapped) => mapped
  | none             => "%" ++ pfx ++ "_" ++ (if v.startsWith "%" then v.drop 1 else v)

mutual
/-- Recursively alpha-rename an `IRRegion` hygienically using `vmap` and prefix `pfx`. -/
def remapRegionHygienic (vmap : List (ValueId × ValueId)) (pfx : String) (r : IRRegion) : IRRegion :=
  { r with
    id     := pfx ++ "_" ++ r.id
    blocks := remapBlocksHygienic vmap pfx r.blocks }
termination_by sizeOf r

def remapBlocksHygienic (vmap : List (ValueId × ValueId)) (pfx : String) : List IRBlock → List IRBlock
  | [] => []
  | ⟨bid, args, nodes⟩ :: bs =>
      let b' : IRBlock :=
        { id    := pfx ++ "_" ++ bid
          args  := args.map (mapHygienicVal vmap pfx)
          nodes := remapNodesHygienic vmap pfx nodes }
      b' :: remapBlocksHygienic vmap pfx bs
termination_by bs => sizeOf bs

def remapNodesHygienic (vmap : List (ValueId × ValueId)) (pfx : String) : List IRNode → List IRNode
  | [] => []
  | n :: ns =>
      have := n.sizeOf_regions_lt
      let n' : IRNode :=
        { n with
          id          := pfx ++ "_" ++ n.id
          operandVals := n.operandVals.map (·.map (mapHygienicVal vmap pfx))
          resultVals  := n.resultVals.map (·.map (mapHygienicVal vmap pfx))
          successors  := n.successors.map (fun (b, vs) => (pfx ++ "_" ++ b, vs.map (mapHygienicVal vmap pfx)))
          regions     := remapRegionsHygienic vmap pfx n.regions }
      n' :: remapNodesHygienic vmap pfx ns
termination_by ns => sizeOf ns

def remapRegionsHygienic (vmap : List (ValueId × ValueId)) (pfx : String) : List IRRegion → List IRRegion
  | [] => []
  | r :: rs => remapRegionHygienic vmap pfx r :: remapRegionsHygienic vmap pfx rs
termination_by rs => sizeOf rs
end

/-- Replace block `idx` in a list of blocks using function `f`. -/
private def updateBlockAt (idx : Nat) (f : IRBlock → IRBlock) : List IRBlock → List IRBlock
  | [] => []
  | b :: bs =>
      match idx with
      | 0     => f b :: bs
      | k + 1 => b :: updateBlockAt k f bs

/-- Structured result of applying a certified `GraphRewrite` inside a host `CompositeDef`. -/
structure ApplyRewriteReport where
  applied       : Bool
  rewrittenHost : Option CompositeDef
  rewriteReport : GraphRewriteReport
  wfReport      : Option WFReport
  error?        : Option String := none
  deriving Repr

/-- **Pure Lean 4 Certified In-Context Subgraph Replacement (`applyGraphRewrite`)**:
    1. Certifies `lhs ⟹ rhs` via `checkGraphRewrite`;
    2. Hygienically alpha-renames `rhs`'s non-return body nodes in pure Lean 4;
    3. Splices them into `host.body.blocks[blockIdx].nodes[startIdx..endIdx]`;
    4. Re-verifies global deep structural WF (`diagnoseCompositeWF`) of the rewritten host. -/
def applyGraphRewrite (host : CompositeDef) (rw : GraphRewrite)
    (blockIdx startIdx endIdx : Nat)
    (operandVals resultVals : List ValueId) : ApplyRewriteReport :=
  let rwRep := checkGraphRewrite rw
  if !rwRep.valid then
    { applied := false, rewrittenHost := none, rewriteReport := rwRep, wfReport := none,
      error? := some s!"rewrite '{rw.name}' rejected by checkGraphRewrite" }
  else
    match rw.rhs.body.blocks with
    | [rhsBlk] =>
        if blockIdx ≥ host.body.blocks.length then
          { applied := false, rewrittenHost := none, rewriteReport := rwRep, wfReport := none,
            error? := some s!"blockIdx {blockIdx} out of bounds" }
        else
          let rhsOpFlat  := rw.rhs.boundary.operands.foldl (fun acc (_, vs) => acc ++ vs) []
          let rhsResFlat := rw.rhs.boundary.results.foldl (fun acc (_, vs) => acc ++ vs) []
          if rhsOpFlat.length != operandVals.length || rhsResFlat.length != resultVals.length then
            { applied := false, rewrittenHost := none, rewriteReport := rwRep, wfReport := none,
              error? := some "boundary operand/result binding length mismatch" }
          else
            let vmap := rhsOpFlat.zip operandVals ++ rhsResFlat.zip resultVals
            let pfx  := "rw_" ++ rw.name
            let bodyNodes := rhsBlk.nodes.filter (fun nd => !nd.schema.mechanisms.placement.returnLike)
            let spliced := remapNodesHygienic vmap pfx bodyNodes
            let newBlocks := updateBlockAt blockIdx (fun b =>
              { b with nodes := b.nodes.take startIdx ++ spliced ++ b.nodes.drop endIdx }) host.body.blocks
            let newHost : CompositeDef :=
              { host with body := { host.body with blocks := newBlocks } }
            let wfRep := diagnoseCompositeWF newHost
            if wfRep.wellFormed then
              { applied := true, rewrittenHost := some newHost, rewriteReport := rwRep,
                wfReport := some wfRep, error? := none }
            else
              { applied := false, rewrittenHost := none, rewriteReport := rwRep,
                wfReport := some wfRep, error? := some "rewritten host failed global deep WF check" }
    | _ =>
        { applied := false, rewrittenHost := none, rewriteReport := rwRep, wfReport := none,
          error? := some "only single-block RHS patterns can be spliced into a block window" }

/-- **Theorem 9c (`applyGraphRewrite` Global Soundness)**:
    Whenever `applyGraphRewrite` succeeds and returns `some newHost`, BOTH:
    1. The rewrite rule `rw` is certified valid (`checkGraphRewrite rw`).valid = true
       (hence preserves/strengthens `Pure`, `IsolatedFromAbove`, and cross-port equalities);
    2. The resulting rewritten host `newHost` satisfies ALL deep recursive structural laws
       (`checkCompositeWF newHost = true`, i.e., L1, Placement, L3, L4, L5). -/
theorem applyGraphRewrite_sound (host : CompositeDef) (rw : GraphRewrite)
    (blockIdx startIdx endIdx : Nat) (operandVals resultVals : List ValueId)
    (newHost : CompositeDef)
    (hok : (applyGraphRewrite host rw blockIdx startIdx endIdx operandVals resultVals).applied = true)
    (hres : (applyGraphRewrite host rw blockIdx startIdx endIdx operandVals resultVals).rewrittenHost = some newHost) :
    (checkGraphRewrite rw).valid = true ∧ checkCompositeWF newHost = true := by
  unfold applyGraphRewrite at hok hres
  cases hrw : (checkGraphRewrite rw).valid with
  | false => simp [hrw] at hok
  | true =>
      simp only [hrw, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok hres
      cases hblks : rw.rhs.body.blocks with
      | nil => simp [hblks] at hok
      | cons rhsBlk rest =>
          cases rest with
          | cons _ _ => simp [hblks] at hok
          | nil =>
              simp only [hblks] at hok hres
              split at hok
              · simp at hok
              · split at hok
                · simp at hok
                · split at hok
                  · rename_i hlt hlen hwf
                    simp only [hlt, ↓reduceIte, hlen, hwf] at hres
                    cases hres
                    exact ⟨rfl, (diagnoseCompositeWF_sound _ hwf).1⟩
                  · simp at hok

-- ============================================================================
-- 6. Automatic Subgraph Pattern Matcher & Certified Greedy Rewrite Driver
-- ============================================================================

mutual
/-- Collect all SSA `ValueId`s referenced as operands or successor args in a region. -/
def collectUsedValsRegion (r : IRRegion) : List ValueId :=
  collectUsedValsBlocks r.blocks
termination_by sizeOf r

def collectUsedValsBlocks : List IRBlock → List ValueId
  | [] => []
  | ⟨_, _, nodes⟩ :: bs => collectUsedValsNodes nodes ++ collectUsedValsBlocks bs
termination_by bs => sizeOf bs

def collectUsedValsNodes : List IRNode → List ValueId
  | [] => []
  | n :: ns =>
      have := n.sizeOf_regions_lt
      let opVs := n.operandVals.foldl (fun acc g => acc ++ g) []
      let succVs := n.successors.foldl (fun acc (_, vs) => acc ++ vs) []
      opVs ++ succVs ++ collectUsedValsRegions n.regions ++ collectUsedValsNodes ns
termination_by ns => sizeOf ns

def collectUsedValsRegions : List IRRegion → List ValueId
  | [] => []
  | r :: rs => collectUsedValsRegion r ++ collectUsedValsRegions rs
termination_by rs => sizeOf rs
end

/-- Bind a single pattern SSA value to a host SSA value, enforcing DAG sharing consistency. -/
private def bindValPair (env : List (ValueId × ValueId)) (pv hv : ValueId) :
    Option (List (ValueId × ValueId)) :=
  match env.find? (fun kv => kv.1 == pv) with
  | some (_, existing) => if existing == hv then some env else none
  | none               => some ((pv, hv) :: env)

private def bindValList (env : List (ValueId × ValueId)) :
    List ValueId → List ValueId → Option (List (ValueId × ValueId))
  | [], [] => some env
  | p :: ps, h :: hs => do
      let env' ← bindValPair env p h
      bindValList env' ps hs
  | _, _ => none

private def bindValGroups (env : List (ValueId × ValueId)) :
    List (List ValueId) → List (List ValueId) → Option (List (ValueId × ValueId))
  | [], [] => some env
  | pg :: pgs, hg :: hgs => do
      let env' ← bindValList env pg hg
      bindValGroups env' pgs hgs
  | _, _ => none

private def matchPropTerms (pProps hProps : List (String × Option Term)) : Bool :=
  pProps.all fun (k, v?) =>
    match v? with
    | none => true
    | some pv =>
        match hProps.find? (fun kv => kv.1 == k) with
        | some (_, some hv) => pv == hv
        | _ => false

/-- Match a single pattern node against a host node, extending the SSA value binding `env`. -/
private def matchSingleNode (env : List (ValueId × ValueId)) (pn hn : IRNode) :
    Option (List (ValueId × ValueId)) :=
  if pn.schema.fullName != hn.schema.fullName then none
  else if !matchPropTerms pn.propTerms hn.propTerms then none
  else if !pn.regions.isEmpty || !hn.regions.isEmpty then none
  else do
    let env₁ ← bindValGroups env pn.operandVals hn.operandVals
    bindValGroups env₁ pn.resultVals hn.resultVals

/-- Match pattern body nodes as a (possibly non-contiguous) DAG subsequence starting
    at exact `startIdx`, only skipping intervening `Pure` ops to preserve effect ordering. -/
private def matchNodeSubseq (env : List (ValueId × ValueId)) :
    List IRNode → List (IRNode × Nat) → Bool → Option (List (ValueId × ValueId) × List Nat)
  | [], _, _ => some (env, [])
  | _ :: _, [], _ => none
  | pn :: pns, (hn, hidx) :: rest, mustStartHere =>
      match matchSingleNode env pn hn with
      | some env' =>
          match matchNodeSubseq env' pns rest false with
          | some (finalEnv, idxs) => some (finalEnv, hidx :: idxs)
          | none =>
              if mustStartHere || !hn.schema.mechanisms.isPure then none
              else matchNodeSubseq env (pn :: pns) rest false
      | none =>
          if mustStartHere || !hn.schema.mechanisms.isPure then none
          else matchNodeSubseq env (pn :: pns) rest false

/-- Remove all nodes at `matchedIdxs` and splice `replacement` at `matchedIdxs.getLast!`. -/
private def replaceMatchedIndices (blkNodes : List IRNode) (matchedIdxs : List Nat)
    (replacement : List IRNode) : List IRNode :=
  match matchedIdxs.getLast? with
  | none => blkNodes
  | some lastIdx =>
      (blkNodes.zipIdx).foldl (fun acc (n, i) =>
        if i == lastIdx then acc ++ replacement
        else if matchedIdxs.contains i then acc
        else acc ++ [n]) []

/-- Match single-block `lhs` pattern as a (contiguous or non-contiguous) DAG subgraph
    starting at `startIdx` of `blkNodes`, verifying that:
    1. Only `Pure` intervening ops are skipped (effect-order safety);
    2. Internal pattern results do not escape the matched subgraph;
    3. No intervening node before the insertion point `lastIdx` uses any boundary result `hRes`. -/
def matchPatternAt (lhs : CompositeDef) (blkNodes : List IRNode) (startIdx : Nat)
    (outerUsedVals : List ValueId) : Option (List ValueId × List ValueId × List Nat) :=
  match lhs.body.blocks with
  | [lhsBlk] =>
      let pNodes := lhsBlk.nodes.filter (fun n => !n.schema.mechanisms.placement.returnLike)
      if pNodes.isEmpty || startIdx ≥ blkNodes.length then none
      else
        let indexedTail := (blkNodes.zipIdx).drop startIdx
        match matchNodeSubseq [] pNodes indexedTail true with
        | none => none
        | some (env, matchedIdxs) =>
            let lhsOpFlat  := lhs.boundary.operands.foldl (fun acc (_, vs) => acc ++ vs) []
            let lhsResFlat := lhs.boundary.results.foldl (fun acc (_, vs) => acc ++ vs) []
            let lookup (pv : ValueId) : Option ValueId :=
              (env.find? (fun kv => kv.1 == pv)).map Prod.snd
            match lhsOpFlat.mapM lookup, lhsResFlat.mapM lookup, matchedIdxs.getLast? with
            | some hOps, some hRes, some lastIdx =>
                let indexed := blkNodes.zipIdx
                let matchedNodes := (indexed.filter (fun (_, i) => matchedIdxs.contains i)).map Prod.fst
                let outsideNodes := (indexed.filter (fun (_, i) => !matchedIdxs.contains i)).map Prod.fst
                let beforeInsert := (indexed.filter (fun (_, i) => i < lastIdx && !matchedIdxs.contains i)).map Prod.fst
                let matchedDefs  := matchedNodes.foldl (fun acc n => acc ++ nodeAllResults n) []
                let internalDefs := matchedDefs.filter (fun v => !hRes.contains v)
                let outsideUses  := collectUsedValsNodes outsideNodes ++ outerUsedVals
                let beforeUses   := collectUsedValsNodes beforeInsert
                if internalDefs.any (fun v => outsideUses.contains v) then none
                else if hRes.any (fun v => beforeUses.contains v) then none
                else some (hOps, hRes, matchedIdxs)
            | _, _, _ => none
  | _ => none

/-- Try to splice `rhs` body nodes for a matched DAG subgraph (`matchedIdxs`) inside `blkNodes`. -/
private def spliceMatchedRHS (rhs : CompositeDef) (pfx : String)
    (blkNodes : List IRNode) (matchedIdxs : List Nat)
    (hOps hRes : List ValueId) : Option (List IRNode) :=
  match rhs.body.blocks with
  | [rhsBlk] =>
      let rhsOpFlat  := rhs.boundary.operands.foldl (fun acc (_, vs) => acc ++ vs) []
      let rhsResFlat := rhs.boundary.results.foldl (fun acc (_, vs) => acc ++ vs) []
      if rhsOpFlat.length != hOps.length || rhsResFlat.length != hRes.length then none
      else
        let vmap := rhsOpFlat.zip hOps ++ rhsResFlat.zip hRes
        let bodyNodes := rhsBlk.nodes.filter (fun nd => !nd.schema.mechanisms.placement.returnLike)
        let spliced := remapNodesHygienic vmap pfx bodyNodes
        some (replaceMatchedIndices blkNodes matchedIdxs spliced)
  | _ => none

/-- Scan all positions in a block for the first matching rule (contiguous or non-contiguous DAG). -/
private def findRuleMatchInBlock (rules : List GraphRewrite) (stepTag : String)
    (blkNodes : List IRNode) (outerUsedVals : List ValueId) :
    Option (String × List IRNode) :=
  let rec tryRules : List GraphRewrite → Option (String × List IRNode)
    | [] => none
    | rw :: rest =>
        let rec tryPos (idx : Nat) : Nat → Option (String × List IRNode)
          | 0 => none
          | fuel + 1 =>
              match matchPatternAt rw.lhs blkNodes idx outerUsedVals with
              | some (hOps, hRes, matchedIdxs) =>
                  match spliceMatchedRHS rw.rhs (stepTag ++ "_" ++ rw.name) blkNodes matchedIdxs hOps hRes with
                  | some newNodes => some (rw.name, newNodes)
                  | none => tryPos (idx + 1) fuel
              | none => tryPos (idx + 1) fuel
        match tryPos 0 blkNodes.length with
        | some hit => some hit
        | none => tryRules rest
  tryRules rules

/-- Eliminate the first dead `Pure` non-terminator op in a block whose results are never used. -/
private def tryDeadPureElimInBlock (blkNodes : List IRNode) (outerUsedVals : List ValueId) :
    Option (List IRNode) :=
  let rec go (prefixNodes : List IRNode) : List IRNode → Option (List IRNode)
    | [] => none
    | n :: rest =>
        let resVs := nodeAllResults n
        let otherUses := collectUsedValsNodes prefixNodes ++ collectUsedValsNodes rest ++ outerUsedVals
        let isDeadPure :=
          n.schema.mechanisms.isPure &&
          !n.schema.mechanisms.placement.isTerminator &&
          n.regions.isEmpty &&
          resVs.all (fun v => !otherUses.contains v)
        if isDeadPure then some (prefixNodes ++ rest)
        else go (prefixNodes ++ [n]) rest
  go [] blkNodes

mutual
/-- Recursively search a region (including nested regions like `scf.if`/`scf.for`)
    for the first certified rewrite or dead-pure-op elimination. -/
private def rewriteOnceInRegion (rules : List GraphRewrite) (enableDCE : Bool)
    (stepTag : String) (outerUsed : List ValueId) (r : IRRegion) :
    Option (String × IRRegion) :=
  match rewriteOnceInBlocks rules enableDCE stepTag outerUsed r.blocks [] with
  | some (rname, newBlocks) => some (rname, { r with blocks := newBlocks })
  | none => none
termination_by sizeOf r

private def rewriteOnceInBlocks (rules : List GraphRewrite) (enableDCE : Bool)
    (stepTag : String) (outerUsed : List ValueId) :
    List IRBlock → List IRBlock → Option (String × List IRBlock)
  | [], _ => none
  | b :: bs, prev =>
      have := b.sizeOf_nodes_lt
      let otherBlkUses := collectUsedValsBlocks prev ++ collectUsedValsBlocks bs ++ outerUsed
      match findRuleMatchInBlock rules stepTag b.nodes otherBlkUses with
      | some (rname, newNodes) =>
          some (rname, prev ++ ({ b with nodes := newNodes } :: bs))
      | none =>
          match rewriteOnceInNodes rules enableDCE stepTag otherBlkUses b.nodes [] with
          | some (rname, newNodes) =>
              some (rname, prev ++ ({ b with nodes := newNodes } :: bs))
          | none =>
              if enableDCE then
                match tryDeadPureElimInBlock b.nodes otherBlkUses with
                | some newNodes => some ("dce", prev ++ ({ b with nodes := newNodes } :: bs))
                | none => rewriteOnceInBlocks rules enableDCE stepTag outerUsed bs (prev ++ [b])
              else
                rewriteOnceInBlocks rules enableDCE stepTag outerUsed bs (prev ++ [b])
termination_by bs => sizeOf bs

private def rewriteOnceInNodes (rules : List GraphRewrite) (enableDCE : Bool)
    (stepTag : String) (outerUsed : List ValueId) :
    List IRNode → List IRNode → Option (String × List IRNode)
  | [], _ => none
  | n :: ns, prev =>
      have := n.sizeOf_regions_lt
      let sibUses := collectUsedValsNodes prev ++ collectUsedValsNodes ns ++ outerUsed
      match rewriteOnceInRegions rules enableDCE stepTag sibUses n.regions [] with
      | some (rname, newRegs) =>
          some (rname, prev ++ ({ n with regions := newRegs } :: ns))
      | none => rewriteOnceInNodes rules enableDCE stepTag outerUsed ns (prev ++ [n])
termination_by ns => sizeOf ns

private def rewriteOnceInRegions (rules : List GraphRewrite) (enableDCE : Bool)
    (stepTag : String) (outerUsed : List ValueId) :
    List IRRegion → List IRRegion → Option (String × List IRRegion)
  | [], _ => none
  | r :: rs, prev =>
      match rewriteOnceInRegion rules enableDCE stepTag outerUsed r with
      | some (rname, newR) => some (rname, prev ++ (newR :: rs))
      | none => rewriteOnceInRegions rules enableDCE stepTag outerUsed rs (prev ++ [r])
termination_by rs => sizeOf rs
end

/-- Structured report returned by the Lean 4 Greedy Pattern Rewrite Driver. -/
structure GreedyRewriteReport where
  converged     : Bool
  stepsApplied  : Nat
  appliedRules  : List String
  rejectedRules : List String
  host          : CompositeDef
  wfReport      : WFReport
  deriving Repr

private def greedyRewriteLoop (certified : List GraphRewrite) (enableDCE : Bool)
    (boundaryRes : List ValueId) (rejected : List String) :
    Nat → Nat → CompositeDef → WFReport → List String → GreedyRewriteReport
  | 0, step, cur, curWF, applied =>
      { converged := false, stepsApplied := step, appliedRules := applied,
        rejectedRules := rejected, host := cur, wfReport := curWF }
  | fuel' + 1, step, cur, curWF, applied =>
      match rewriteOnceInRegion certified enableDCE s!"g{step}" boundaryRes cur.body with
      | none =>
          { converged := true, stepsApplied := step, appliedRules := applied,
            rejectedRules := rejected, host := cur, wfReport := curWF }
      | some (rname, newBody) =>
          let cand : CompositeDef := { cur with body := newBody }
          let candWF := diagnoseCompositeWF cand
          if candWF.wellFormed then
            greedyRewriteLoop certified enableDCE boundaryRes rejected fuel' (step + 1) cand candWF (applied ++ [rname])
          else
            { converged := true, stepsApplied := step, appliedRules := applied,
              rejectedRules := rejected, host := cur, wfReport := curWF }

/-- **Pure Lean 4 Certified Greedy Fixed-Point Rewrite Driver (`runGreedyRewrites`)**:
    1. Pre-certifies every rule via `checkGraphRewrite` (rejecting any unsound rule);
    2. Iteratively matches & rewrites subgraphs across arbitrary nested regions (plus optional
       certified `Pure` DCE) up to `maxSteps` until fixed-point convergence;
    3. Re-verifies global deep structural WF (`diagnoseCompositeWF`) on every committed step. -/
def runGreedyRewrites (host : CompositeDef) (rules : List GraphRewrite)
    (enableDCE : Bool := true) (maxSteps : Nat := 16) : GreedyRewriteReport :=
  let certified := rules.filter (fun rw => (checkGraphRewrite rw).valid)
  let rejected  := (rules.filter (fun rw => !(checkGraphRewrite rw).valid)).map (·.name)
  let initWF := diagnoseCompositeWF host
  if !initWF.wellFormed then
    { converged := false, stepsApplied := 0, appliedRules := [], rejectedRules := rejected,
      host := host, wfReport := initWF }
  else
    let boundaryRes := host.boundary.results.foldl (fun acc (_, vs) => acc ++ vs) []
    greedyRewriteLoop certified enableDCE boundaryRes rejected maxSteps 0 host initWF []

private theorem greedyRewriteLoop_sound
    (certified : List GraphRewrite) (enableDCE : Bool) (boundaryRes : List ValueId)
    (rejected : List String) (fuel step : Nat) (cur : CompositeDef) (curWF : WFReport)
    (applied : List String) (hwf : checkCompositeWF cur = true) :
    checkCompositeWF (greedyRewriteLoop certified enableDCE boundaryRes rejected fuel step cur curWF applied).host = true ∧
    (greedyRewriteLoop certified enableDCE boundaryRes rejected fuel step cur curWF applied).rejectedRules = rejected := by
  induction fuel generalizing step cur curWF applied with
  | zero => exact ⟨hwf, rfl⟩
  | succ f' ih =>
      unfold greedyRewriteLoop
      cases hm : rewriteOnceInRegion certified enableDCE s!"g{step}" boundaryRes cur.body with
      | none => exact ⟨hwf, rfl⟩
      | some hit =>
          rcases hit with ⟨rname, newBody⟩
          dsimp only
          split
          · rename_i hcandWF
            exact ih (step + 1) { cur with body := newBody }
              (diagnoseCompositeWF { cur with body := newBody }) (applied ++ [rname])
              (diagnoseCompositeWF_sound _ hcandWF).1
          · exact ⟨hwf, rfl⟩

/-- **Theorem 10 (`runGreedyRewrites` Global Soundness)**:
    For ANY well-formed host composite, arbitrary list of candidate rewrite rules
    (even containing unsound rules!), and any step budget `maxSteps`, the output
    of `runGreedyRewrites` ALWAYS preserves global deep recursive well-formedness
    (`checkCompositeWF rep.host = true`), and every rejected rule fails `checkGraphRewrite`. -/
theorem runGreedyRewrites_sound (host : CompositeDef) (rules : List GraphRewrite)
    (enableDCE : Bool) (maxSteps : Nat)
    (hwf : checkCompositeWF host = true) :
    checkCompositeWF (runGreedyRewrites host rules enableDCE maxSteps).host = true ∧
    ∀ rname ∈ (runGreedyRewrites host rules enableDCE maxSteps).rejectedRules,
      ∃ rw ∈ rules, rw.name = rname ∧ (checkGraphRewrite rw).valid = false := by
  unfold runGreedyRewrites
  dsimp only
  split
  · constructor
    · exact hwf
    · intro rname hr
      simp only [List.mem_map, List.mem_filter, Bool.not_eq_true'] at hr
      rcases hr with ⟨rw, ⟨hmem, hbad⟩, rfl⟩
      exact ⟨rw, hmem, rfl, hbad⟩
  · have hloop := greedyRewriteLoop_sound
      (rules.filter (fun rw => (checkGraphRewrite rw).valid)) enableDCE
      (host.boundary.results.foldl (fun acc (_, vs) => acc ++ vs) [])
      ((rules.filter (fun rw => !(checkGraphRewrite rw).valid)).map (·.name))
      maxSteps 0 host (diagnoseCompositeWF host) [] hwf
    refine ⟨hloop.1, ?_⟩
    intro rname hr
    rw [hloop.2] at hr
    simp only [List.mem_map, List.mem_filter, Bool.not_eq_true'] at hr
    rcases hr with ⟨rw, ⟨hmem, hbad⟩, rfl⟩
    exact ⟨rw, hmem, rfl, hbad⟩

-- ============================================================================
-- 7. Executable Dialect & Type Conversion Driver (`runDialectConversion`)
-- ============================================================================

/-- Declarative JSON-serializable `ConversionTarget` specification. -/
structure ConversionTargetSpec where
  legalDialects   : List DialectName := []
  illegalDialects : List DialectName := []
  legalOps        : List OpName      := []
  illegalOps      : List OpName      := []
  deriving DecidableEq, Repr

/-- Compile a declarative `ConversionTargetSpec` into a `ConversionTarget`.
    Specific op-level declarations override dialect-level declarations. -/
def ConversionTargetSpec.toConversionTarget (spec : ConversionTargetSpec) : ConversionTarget :=
  { legality := fun fullName =>
      if spec.illegalOps.contains fullName then .illegal
      else if spec.legalOps.contains fullName then .legal
      else
        let dialect := (fullName.splitOn ".").headD ""
        if spec.illegalDialects.contains dialect then .illegal
        else if spec.legalDialects.contains dialect then .legal
        else .legal }

mutual
/-- Collect all illegal op names in a region (recursively across nested regions). -/
def collectIllegalOpsRegion (tgt : ConversionTarget) (r : IRRegion) : List OpName :=
  collectIllegalOpsBlocks tgt r.blocks
termination_by sizeOf r

def collectIllegalOpsBlocks (tgt : ConversionTarget) : List IRBlock → List OpName
  | [] => []
  | ⟨_, _, nodes⟩ :: bs => collectIllegalOpsNodes tgt nodes ++ collectIllegalOpsBlocks tgt bs
termination_by bs => sizeOf bs

def collectIllegalOpsNodes (tgt : ConversionTarget) : List IRNode → List OpName
  | [] => []
  | n :: ns =>
      have := n.sizeOf_regions_lt
      let selfIllegal := if tgt.isNodeLegal n then [] else [n.schema.fullName]
      selfIllegal ++ collectIllegalOpsRegions tgt n.regions ++ collectIllegalOpsNodes tgt ns
termination_by ns => sizeOf ns

def collectIllegalOpsRegions (tgt : ConversionTarget) : List IRRegion → List OpName
  | [] => []
  | r :: rs => collectIllegalOpsRegion tgt r ++ collectIllegalOpsRegions tgt rs
termination_by rs => sizeOf rs
end

mutual
/-- Count remaining `builtin.unrealized_conversion_cast` nodes across nested regions. -/
def countUnrealizedCastsRegion (r : IRRegion) : Nat :=
  countUnrealizedCastsBlocks r.blocks
termination_by sizeOf r

def countUnrealizedCastsBlocks : List IRBlock → Nat
  | [] => 0
  | ⟨_, _, nodes⟩ :: bs => countUnrealizedCastsNodes nodes + countUnrealizedCastsBlocks bs
termination_by bs => sizeOf bs

def countUnrealizedCastsNodes : List IRNode → Nat
  | [] => 0
  | n :: ns =>
      have := n.sizeOf_regions_lt
      (if isUnrealizedCastNode n then 1 else 0) +
      countUnrealizedCastsRegions n.regions + countUnrealizedCastsNodes ns
termination_by ns => sizeOf ns

def countUnrealizedCastsRegions : List IRRegion → Nat
  | [] => 0
  | r :: rs => countUnrealizedCastsRegion r + countUnrealizedCastsRegions rs
termination_by rs => sizeOf rs
end

mutual
/-- Substitute SSA value uses across a region (`v → repl` for `(v, repl) ∈ subst`). -/
def substValsRegion (subst : List (ValueId × ValueId)) (r : IRRegion) : IRRegion :=
  { r with blocks := substValsBlocks subst r.blocks }
termination_by sizeOf r

def substValsBlocks (subst : List (ValueId × ValueId)) : List IRBlock → List IRBlock
  | [] => []
  | ⟨bid, args, nodes⟩ :: bs =>
      { id := bid, args := args, nodes := substValsNodes subst nodes } :: substValsBlocks subst bs
termination_by bs => sizeOf bs

def substValsNodes (subst : List (ValueId × ValueId)) : List IRNode → List IRNode
  | [] => []
  | n :: ns =>
      have := n.sizeOf_regions_lt
      let rep (v : ValueId) : ValueId :=
        match subst.find? (fun kv => kv.1 == v) with
        | some (_, v') => v'
        | none => v
      let n' : IRNode :=
        { n with
          operandVals := n.operandVals.map (·.map rep)
          successors  := n.successors.map (fun (b, vs) => (b, vs.map rep))
          regions     := substValsRegions subst n.regions }
      n' :: substValsNodes subst ns
termination_by ns => sizeOf ns

def substValsRegions (subst : List (ValueId × ValueId)) : List IRRegion → List IRRegion
  | [] => []
  | r :: rs => substValsRegion subst r :: substValsRegions subst rs
termination_by rs => sizeOf rs
end

/-- Cancel one inverse pair of `builtin.unrealized_conversion_cast` nodes in a block:
    `c1 : srcVals → midVals` immediately consumed by `c2 : midVals → dstVals`
    where `midVals` has no other uses and `srcVals.length == dstVals.length`. -/
private def cancelOneCastPairInBlock (blkNodes : List IRNode) (outerUsed : List ValueId) :
    Option (List IRNode) :=
  let rec findC1 (before1 : List IRNode) : List IRNode → Option (List IRNode)
    | [] => none
    | c1 :: after1 =>
        if !isUnrealizedCastNode c1 then
          findC1 (before1 ++ [c1]) after1
        else
          let srcVals := nodeAllOperands c1
          let midVals := nodeAllResults c1
          if midVals.isEmpty then
            findC1 (before1 ++ [c1]) after1
          else
            let rec findC2 (between : List IRNode) : List IRNode → Option (List IRNode)
              | [] => none
              | c2 :: after2 =>
                  let c2Ops := nodeAllOperands c2
                  let c2Res := nodeAllResults c2
                  if isUnrealizedCastNode c2 && c2Ops == midVals && srcVals.length == c2Res.length then
                    let otherUses :=
                      collectUsedValsNodes before1 ++ collectUsedValsNodes between ++
                      collectUsedValsNodes after2 ++ outerUsed
                    if midVals.all (fun v => !otherUses.contains v) then
                      let subst := c2Res.zip srcVals
                      let newAfter2 := substValsNodes subst after2
                      some (before1 ++ between ++ newAfter2)
                    else
                      findC2 (between ++ [c2]) after2
                  else
                    findC2 (between ++ [c2]) after2
            match findC2 [] after1 with
            | some updated => some updated
            | none => findC1 (before1 ++ [c1]) after1
  findC1 [] blkNodes

mutual
/-- Recursively cancel one inverse `builtin.unrealized_conversion_cast` pair in a region. -/
private def cancelOneCastPairInRegion (outerUsed : List ValueId) (r : IRRegion) : Option IRRegion :=
  match cancelOneCastPairInBlocks outerUsed r.blocks [] with
  | some newBlocks => some { r with blocks := newBlocks }
  | none => none
termination_by sizeOf r

private def cancelOneCastPairInBlocks (outerUsed : List ValueId) :
    List IRBlock → List IRBlock → Option (List IRBlock)
  | [], _ => none
  | b :: bs, prev =>
      have := b.sizeOf_nodes_lt
      let otherUses := collectUsedValsBlocks prev ++ collectUsedValsBlocks bs ++ outerUsed
      match cancelOneCastPairInBlock b.nodes otherUses with
      | some newNodes => some (prev ++ ({ b with nodes := newNodes } :: bs))
      | none =>
          match cancelOneCastPairInNodes otherUses b.nodes [] with
          | some newNodes => some (prev ++ ({ b with nodes := newNodes } :: bs))
          | none => cancelOneCastPairInBlocks outerUsed bs (prev ++ [b])
termination_by bs => sizeOf bs

private def cancelOneCastPairInNodes (outerUsed : List ValueId) :
    List IRNode → List IRNode → Option (List IRNode)
  | [], _ => none
  | n :: ns, prev =>
      have := n.sizeOf_regions_lt
      let sibUses := collectUsedValsNodes prev ++ collectUsedValsNodes ns ++ outerUsed
      match cancelOneCastPairInRegions sibUses n.regions [] with
      | some newRegs => some (prev ++ ({ n with regions := newRegs } :: ns))
      | none => cancelOneCastPairInNodes outerUsed ns (prev ++ [n])
termination_by ns => sizeOf ns

private def cancelOneCastPairInRegions (outerUsed : List ValueId) :
    List IRRegion → List IRRegion → Option (List IRRegion)
  | [], _ => none
  | r :: rs, prev =>
      match cancelOneCastPairInRegion outerUsed r with
      | some newR => some (prev ++ (newR :: rs))
      | none => cancelOneCastPairInRegions outerUsed rs (prev ++ [r])
termination_by rs => sizeOf rs
end

/-- Build a `builtin.unrealized_conversion_cast` node converting `inVals` to `outVals`. -/
private def mkCastNode (castSchema : OpSchema) (nid : NodeId)
    (inVals outVals : List ValueId) : IRNode :=
  { id          := nid
    schema      := castSchema
    operandVals := [inVals]
    resultVals  := [outVals] }

/-- Partition a flat list of values according to a list of consecutive arities. -/
private def splitByArities : List Nat → List ValueId → List (List ValueId)
  | [], _ => []
  | k :: ks, vs => vs.take k :: splitByArities ks (vs.drop k)

/-- Splice a certified `GraphMorphism` (`1:1`, `1:N`, or `0:1`) at a matched DAG subgraph,
    materializing `builtin.unrealized_conversion_cast` bridges on boundary ports whose
    arity changes under `gm.boundary` (or when `1:N` / `0:1` conversion is applied). -/
private def spliceMatchedMorphism (gm : GraphMorphism) (castSchema : OpSchema)
    (pfx : String) (blkNodes : List IRNode) (matchedIdxs : List Nat)
    (hOps hRes : List ValueId) : Option (List IRNode) :=
  match gm.rhs.body.blocks with
  | [rhsBlk] =>
      let rhsOpFlat  := gm.rhs.boundary.operands.foldl (fun acc (_, vs) => acc ++ vs) []
      let rhsResFlat := gm.rhs.boundary.results.foldl (fun acc (_, vs) => acc ++ vs) []
      if gm.boundary.isIdentity hOps.length hRes.length &&
         rhsOpFlat.length == hOps.length && rhsResFlat.length == hRes.length then
        -- 1:1 direct boundary conversion (no casts needed)
        let vmap := rhsOpFlat.zip hOps ++ rhsResFlat.zip hRes
        let bodyNodes := rhsBlk.nodes.filter (fun nd => !nd.schema.mechanisms.placement.returnLike)
        let spliced := remapNodesHygienic vmap pfx bodyNodes
        some (replaceMatchedIndices blkNodes matchedIdxs spliced)
      else
        -- General 1:N / 0:1 boundary conversion: materialize source & target casts!
        let srcCastRes := (List.range rhsOpFlat.length).map (fun i => s!"%{pfx}_sc_{i}")
        let tgtCastIn  := (List.range rhsResFlat.length).map (fun i => s!"%{pfx}_tc_{i}")
        let opGroups   := splitByArities gm.boundary.operandArities srcCastRes
        let resGroups  := splitByArities gm.boundary.resultArities tgtCastIn
        let srcCasts : List IRNode :=
          (hOps.zip opGroups).zipIdx.filterMap fun ((hv, outs), i) =>
            if outs.isEmpty then none
            else some (mkCastNode castSchema s!"{pfx}_src_cast_{i}" [hv] outs)
        let tgtCasts : List IRNode :=
          (hRes.zip resGroups).zipIdx.filterMap fun ((hv, ins), i) =>
            if ins.isEmpty then none
            else some (mkCastNode castSchema s!"{pfx}_tgt_cast_{i}" ins [hv])
        let vmap := rhsOpFlat.zip srcCastRes ++ rhsResFlat.zip tgtCastIn
        let bodyNodes := rhsBlk.nodes.filter (fun nd => !nd.schema.mechanisms.placement.returnLike)
        let spliced := remapNodesHygienic vmap pfx bodyNodes
        some (replaceMatchedIndices blkNodes matchedIdxs (srcCasts ++ spliced ++ tgtCasts))
  | _ => none

/-- Find the first illegal DAG subgraph in a block matching any certified `GraphMorphism`. -/
private def findMorphismMatchInBlock (tgt : ConversionTarget) (morphisms : List GraphMorphism)
    (castSchema : OpSchema) (stepTag : String)
    (blkNodes : List IRNode) (outerUsed : List ValueId) :
    Option (String × List IRNode) :=
  let rec tryMorphs : List GraphMorphism → Option (String × List IRNode)
    | [] => none
    | gm :: rest =>
        let rec tryPos (idx : Nat) : Nat → Option (String × List IRNode)
          | 0 => none
          | fuel + 1 =>
              match matchPatternAt gm.lhs blkNodes idx outerUsed with
              | some (hOps, hRes, matchedIdxs) =>
                  let matchedNodes := (blkNodes.zipIdx.filter (fun (_, i) => matchedIdxs.contains i)).map Prod.fst
                  if matchedNodes.any (fun n => !tgt.isNodeLegal n) then
                    match spliceMatchedMorphism gm castSchema (stepTag ++ "_" ++ gm.name) blkNodes matchedIdxs hOps hRes with
                    | some newNodes => some (gm.name, newNodes)
                    | none => tryPos (idx + 1) fuel
                  else
                    tryPos (idx + 1) fuel
              | none => tryPos (idx + 1) fuel
        match tryPos 0 blkNodes.length with
        | some hit => some hit
        | none => tryMorphs rest
  tryMorphs morphisms

mutual
/-- Recursively apply one certified `GraphMorphism` to an illegal subgraph in a region. -/
private def convertOnceInRegion (tgt : ConversionTarget) (morphisms : List GraphMorphism)
    (castSchema : OpSchema) (stepTag : String) (outerUsed : List ValueId) (r : IRRegion) :
    Option (String × IRRegion) :=
  match convertOnceInBlocks tgt morphisms castSchema stepTag outerUsed r.blocks [] with
  | some (mname, newBlocks) => some (mname, { r with blocks := newBlocks })
  | none => none
termination_by sizeOf r

private def convertOnceInBlocks (tgt : ConversionTarget) (morphisms : List GraphMorphism)
    (castSchema : OpSchema) (stepTag : String) (outerUsed : List ValueId) :
    List IRBlock → List IRBlock → Option (String × List IRBlock)
  | [], _ => none
  | b :: bs, prev =>
      have := b.sizeOf_nodes_lt
      let otherUses := collectUsedValsBlocks prev ++ collectUsedValsBlocks bs ++ outerUsed
      match findMorphismMatchInBlock tgt morphisms castSchema stepTag b.nodes otherUses with
      | some (mname, newNodes) => some (mname, prev ++ ({ b with nodes := newNodes } :: bs))
      | none =>
          match convertOnceInNodes tgt morphisms castSchema stepTag otherUses b.nodes [] with
          | some (mname, newNodes) => some (mname, prev ++ ({ b with nodes := newNodes } :: bs))
          | none => convertOnceInBlocks tgt morphisms castSchema stepTag outerUsed bs (prev ++ [b])
termination_by bs => sizeOf bs

private def convertOnceInNodes (tgt : ConversionTarget) (morphisms : List GraphMorphism)
    (castSchema : OpSchema) (stepTag : String) (outerUsed : List ValueId) :
    List IRNode → List IRNode → Option (String × List IRNode)
  | [], _ => none
  | n :: ns, prev =>
      have := n.sizeOf_regions_lt
      let sibUses := collectUsedValsNodes prev ++ collectUsedValsNodes ns ++ outerUsed
      match convertOnceInRegions tgt morphisms castSchema stepTag sibUses n.regions [] with
      | some (mname, newRegs) => some (mname, prev ++ ({ n with regions := newRegs } :: ns))
      | none => convertOnceInNodes tgt morphisms castSchema stepTag outerUsed ns (prev ++ [n])
termination_by ns => sizeOf ns

private def convertOnceInRegions (tgt : ConversionTarget) (morphisms : List GraphMorphism)
    (castSchema : OpSchema) (stepTag : String) (outerUsed : List ValueId) :
    List IRRegion → List IRRegion → Option (String × List IRRegion)
  | [], _ => none
  | r :: rs, prev =>
      match convertOnceInRegion tgt morphisms castSchema stepTag outerUsed r with
      | some (mname, newR) => some (mname, prev ++ (newR :: rs))
      | none => convertOnceInRegions tgt morphisms castSchema stepTag outerUsed rs (prev ++ [r])
termination_by rs => sizeOf rs
end

/-- Structured report returned by the Lean 4 Executable Dialect Conversion Driver. -/
structure DialectConversionReport where
  converted           : Bool
  fullyLegal          : Bool
  castFree            : Bool
  stepsApplied        : Nat
  castsCancelled      : Nat
  appliedMorphisms    : List String
  rejectedMorphisms   : List String
  remainingIllegalOps : List OpName
  host                : CompositeDef
  wfReport            : WFReport
  deriving Repr

private def dialectConvLoop (tgt : ConversionTarget) (certified : List GraphMorphism)
    (castSchema : OpSchema) (boundaryRes : List ValueId) :
    Nat → Nat → CompositeDef → WFReport → List String →
    CompositeDef × WFReport × Nat × List String
  | 0, step, cur, curWF, applied => (cur, curWF, step, applied)
  | fuel' + 1, step, cur, curWF, applied =>
      match convertOnceInRegion tgt certified castSchema s!"c{step}" boundaryRes cur.body with
      | none => (cur, curWF, step, applied)
      | some (mname, newBody) =>
          let cand : CompositeDef := { cur with body := newBody }
          let candWF := diagnoseCompositeWF cand
          if candWF.wellFormed then
            dialectConvLoop tgt certified castSchema boundaryRes fuel' (step + 1) cand candWF (applied ++ [mname])
          else
            (cur, curWF, step, applied)

private def castCancelLoop (boundaryRes : List ValueId) :
    Nat → Nat → CompositeDef → WFReport → CompositeDef × WFReport × Nat
  | 0, cancelled, cur, curWF => (cur, curWF, cancelled)
  | fuel' + 1, cancelled, cur, curWF =>
      match cancelOneCastPairInRegion boundaryRes cur.body with
      | none => (cur, curWF, cancelled)
      | some newBody =>
          let cand : CompositeDef := { cur with body := newBody }
          let candWF := diagnoseCompositeWF cand
          if candWF.wellFormed then
            castCancelLoop boundaryRes fuel' (cancelled + 1) cand candWF
          else
            (cur, curWF, cancelled)

private theorem dialectConvLoop_wf_eq (tgt : ConversionTarget) (certified : List GraphMorphism)
    (castSchema : OpSchema) (boundaryRes : List ValueId)
    (fuel step : Nat) (cur : CompositeDef) (curWF : WFReport) (applied : List String)
    (heq : curWF = diagnoseCompositeWF cur) :
    let r := dialectConvLoop tgt certified castSchema boundaryRes fuel step cur curWF applied
    r.2.1 = diagnoseCompositeWF r.1 := by
  induction fuel generalizing step cur curWF applied with
  | zero => exact heq
  | succ f' ih =>
      unfold dialectConvLoop
      cases convertOnceInRegion tgt certified castSchema s!"c{step}" boundaryRes cur.body with
      | none => exact heq
      | some hit =>
          rcases hit with ⟨mname, newBody⟩
          dsimp only
          split
          · exact ih (step + 1) { cur with body := newBody } (diagnoseCompositeWF { cur with body := newBody })
              (applied ++ [mname]) rfl
          · exact heq

private theorem castCancelLoop_wf_eq (boundaryRes : List ValueId)
    (fuel cancelled : Nat) (cur : CompositeDef) (curWF : WFReport)
    (heq : curWF = diagnoseCompositeWF cur) :
    let r := castCancelLoop boundaryRes fuel cancelled cur curWF
    r.2.1 = diagnoseCompositeWF r.1 := by
  induction fuel generalizing cancelled cur curWF with
  | zero => exact heq
  | succ f' ih =>
      unfold castCancelLoop
      cases cancelOneCastPairInRegion boundaryRes cur.body with
      | none => exact heq
      | some newBody =>
          dsimp only
          split
          · exact ih (cancelled + 1) { cur with body := newBody } (diagnoseCompositeWF { cur with body := newBody }) rfl
          · exact heq

/-- **Pure Lean 4 Executable Dialect & Type Conversion Driver (`runDialectConversion`)**:
    1. Pre-certifies all `GraphMorphism` patterns via `checkGraphMorphism`;
    2. Iteratively converts illegal ops under `targetSpec`, materializing inverse
       `builtin.unrealized_conversion_cast` bridges for `1:N`/`0:1` conversions;
    3. Iteratively cancels inverse `builtin.unrealized_conversion_cast` pairs;
    4. Re-verifies global deep WF (`diagnoseCompositeWF`) and full target legality. -/
def runDialectConversion (host : CompositeDef) (targetSpec : ConversionTargetSpec)
    (morphisms : List GraphMorphism) (castSchema : OpSchema)
    (maxSteps : Nat := 16) : DialectConversionReport :=
  let tgt       := targetSpec.toConversionTarget
  let certified := morphisms.filter (fun gm => (checkGraphMorphism gm).valid)
  let rejected  := (morphisms.filter (fun gm => !(checkGraphMorphism gm).valid)).map (·.name)
  let initWF    := diagnoseCompositeWF host
  if !initWF.wellFormed then
    { converted := false, fullyLegal := tgt.isRegionFullyLegal host.body,
      castFree := countUnrealizedCastsRegion host.body == 0,
      stepsApplied := 0, castsCancelled := 0, appliedMorphisms := [],
      rejectedMorphisms := rejected,
      remainingIllegalOps := collectIllegalOpsRegion tgt host.body,
      host := host, wfReport := initWF }
  else
    let boundaryRes := host.boundary.results.foldl (fun acc (_, vs) => acc ++ vs) []
    let convRes := dialectConvLoop tgt certified castSchema boundaryRes maxSteps 0 host initWF []
    let cancelRes := castCancelLoop boundaryRes maxSteps 0 convRes.1 convRes.2.1
    let finalHost := cancelRes.1
    let finalWF   := cancelRes.2.1
    let legal := tgt.isRegionFullyLegal finalHost.body
    let cfree := countUnrealizedCastsRegion finalHost.body == 0
    let rem   := collectIllegalOpsRegion tgt finalHost.body
    { converted           := finalWF.wellFormed && legal
      fullyLegal          := legal
      castFree            := cfree
      stepsApplied        := convRes.2.2.1
      castsCancelled      := cancelRes.2.2
      appliedMorphisms    := convRes.2.2.2
      rejectedMorphisms   := rejected
      remainingIllegalOps := rem
      host                := finalHost
      wfReport            := finalWF }

/-- **Theorem 11 (`runDialectConversion` Global Soundness)**:
    Whenever `runDialectConversion` reports `converted = true`, the resulting IR:
    1. Satisfies ALL deep recursive structural laws (`checkCompositeWF rep.host = true`);
    2. Is 100% legal under the target dialect specification (`isRegionFullyLegal = true`). -/
theorem runDialectConversion_sound (host : CompositeDef) (targetSpec : ConversionTargetSpec)
    (morphisms : List GraphMorphism) (castSchema : OpSchema) (maxSteps : Nat)
    (hok : (runDialectConversion host targetSpec morphisms castSchema maxSteps).converted = true) :
    let rep := runDialectConversion host targetSpec morphisms castSchema maxSteps
    checkCompositeWF rep.host = true ∧
    targetSpec.toConversionTarget.isRegionFullyLegal rep.host.body = true := by
  unfold runDialectConversion at hok ⊢
  dsimp only at hok ⊢
  split at hok
  · simp at hok
  · rename_i hinit
    simp only [hinit]
    have h1 := dialectConvLoop_wf_eq targetSpec.toConversionTarget
      (morphisms.filter (fun gm => (checkGraphMorphism gm).valid)) castSchema
      (host.boundary.results.foldl (fun acc (_, vs) => acc ++ vs) [])
      maxSteps 0 host (diagnoseCompositeWF host) [] rfl
    have h2 := castCancelLoop_wf_eq
      (host.boundary.results.foldl (fun acc (_, vs) => acc ++ vs) [])
      maxSteps 0 _ _ h1
    simp only [Bool.and_eq_true] at hok
    rcases hok with ⟨hwfB, hleg⟩
    rw [h2] at hwfB
    exact ⟨(diagnoseCompositeWF_sound _ hwfB).1, hleg⟩

-- Axiom audit for Morphism.lean (all must depend ONLY on [propext, Classical.choice, Quot.sound])
#print axioms checkGraphRewrite_sound
#print axioms checkGraphRewrite_mutual_equiv
#print axioms dce_pure_subgraph_sound
#print axioms nomem_conditional_not_pure
#print axioms isolatedFromAbove_zero_external_captures
#print axioms TypeConverter.convertTypes_id
#print axioms TypeConverter.compose_id_left
#print axioms TypeConverter.compose_id_right
#print axioms TypeConverter.compose_assoc
#print axioms TypeConverter.convertTypes_compose
#print axioms cancelEdgeCastPair_full_coverage
#print axioms full_conversion_eliminates_all_casts
#print axioms partial_conversion_preserves_boundary_cast
#print axioms graphMorphism_id_reduces_to_rewrite
#print axioms checkGraphMorphism_sound
#print axioms applyGraphRewrite_sound
#print axioms runGreedyRewrites_sound
#print axioms runDialectConversion_sound

end Essence
