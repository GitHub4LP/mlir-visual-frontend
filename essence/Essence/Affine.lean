import Essence.Term

/-!
# MLIR Essence — L7 AffineMap & IntegerSet Index-Space Algebra (`Affine.lean`)

Models the mathematical core of MLIR's builtin L7 layer (`AffineMap` & `IntegerSet`),
shared across `affine`, `memref` strided layouts, `tensor` slices, and `linalg` indexing maps:

- Canonical dimension/symbol variable naming (`d0, d1, ...` and `s0, s1, ...`);
- Exact simultaneous substitution `IntExpr.substMap`;
- Exact denotational evaluation `evalAffineMap` & `evalIntegerSet`;
- Identity map `AffineMapTerm.identity` & composition `AffineMapTerm.compose`;
- Machine-checked theorems (0 `sorryAx`):
  - `IntExpr.eval_substMap` (substitution commutes with evaluation);
  - `affineMap_compose_eval` (`eval (f ∘ g) dims syms = eval f (eval g dims syms) syms`);
  - `affineMap_eval_identity` (`eval (id n) dims syms = dims` when `dims.length = n`);
  - `affineMap_compose_results_len` (`(f ∘ g).results.length = f.results.length`).
-/

namespace Essence

/-- Canonical MLIR dimension variable name `d{i}`. -/
def affineDimVar (i : Nat) : VarId := "d" ++ toString i

/-- Canonical MLIR symbol variable name `s{j}`. -/
def affineSymVar (j : Nat) : VarId := "s" ++ toString j

/-- Parse a canonical dimension variable name `d{i}` back to its index `i`. -/
def parseAffineDimIdx? (v : VarId) : Option Nat :=
  if v.startsWith "d" then (v.drop 1).toNat? else none

/-- Parse a canonical symbol variable name `s{j}` back to its index `j`. -/
def parseAffineSymIdx? (v : VarId) : Option Nat :=
  if v.startsWith "s" then (v.drop 1).toNat? else none

/-- Simultaneous variable substitution on `IntExpr`. -/
def IntExpr.substMap (σ : VarId → IntExpr) : IntExpr → IntExpr
  | .const k      => .const k
  | .var v        => σ v
  | .add a b      => .add (a.substMap σ) (b.substMap σ)
  | .sub a b      => .sub (a.substMap σ) (b.substMap σ)
  | .mul a b      => .mul (a.substMap σ) (b.substMap σ)
  | .floorDiv a d => .floorDiv (a.substMap σ) d
  | .ceilDiv a d  => .ceilDiv (a.substMap σ) d
  | .mod a d      => .mod (a.substMap σ) d

/-- Fundamental substitution lemma: evaluating `e.substMap σ` under `ρ` equals evaluating `e`
    under `fun v => (σ v).eval ρ`. -/
theorem IntExpr.eval_substMap (σ : VarId → IntExpr) (ρ : VarId → Int) (e : IntExpr) :
    (e.substMap σ).eval ρ = e.eval (fun v => (σ v).eval ρ) := by
  induction e with
  | const k => rfl
  | var v => rfl
  | add a b iha ihb => simp [IntExpr.substMap, IntExpr.eval, iha, ihb]
  | sub a b iha ihb => simp [IntExpr.substMap, IntExpr.eval, iha, ihb]
  | mul a b iha ihb => simp [IntExpr.substMap, IntExpr.eval, iha, ihb]
  | floorDiv a d iha => simp [IntExpr.substMap, IntExpr.eval, iha]
  | ceilDiv a d iha => simp [IntExpr.substMap, IntExpr.eval, iha]
  | mod a d iha => simp [IntExpr.substMap, IntExpr.eval, iha]

/-- Build the integer valuation `VarId → Int` for `(dims, syms)` using `d{i}` / `s{j}`. -/
def affineEnv (dims syms : List Int) (v : VarId) : Int :=
  match parseAffineDimIdx? v with
  | some i => dims.getD i 0
  | none =>
      match parseAffineSymIdx? v with
      | some j => syms.getD j 0
      | none   => 0

/-- Evaluate an `AffineMapTerm` on concrete dimension coordinates `dims` and symbols `syms`. -/
def evalAffineMap (m : AffineMapTerm) (dims syms : List Int) : List Int :=
  let ρ := affineEnv dims syms
  m.results.map (fun e => e.eval ρ)

/-- Evaluate an `IntegerSetTerm` (conjunction of `e == 0` when `isEq = true`, `e >= 0` when `false`). -/
def evalIntegerSet (s : IntegerSetTerm) (dims syms : List Int) : Bool :=
  let ρ := affineEnv dims syms
  s.conds.all fun (isEq, e) =>
    if isEq then e.eval ρ == 0 else decide (0 ≤ e.eval ρ)

/-- Identity `AffineMap` on `n` dimensions: `(d0, ..., d_{n-1}) -> (d0, ..., d_{n-1})`. -/
def AffineMapTerm.identity (n : Nat) : AffineMapTerm where
  numDims := n
  numSyms := 0
  results := (List.range n).map (fun i => IntExpr.var (affineDimVar i))

/-- Compose two `AffineMapTerm`s `f ∘ g` (MLIR `AffineMap::compose`):
    substitutes `g.results[i]` for dimension `d{i}` in `f.results`, preserving symbols `s{j}`. -/
def AffineMapTerm.compose (f g : AffineMapTerm) : AffineMapTerm where
  numDims := g.numDims
  numSyms := max f.numSyms g.numSyms
  results :=
    let σ : VarId → IntExpr := fun v =>
      match parseAffineDimIdx? v with
      | some i => g.results.getD i (.const 0)
      | none   => .var v
    f.results.map (fun e => e.substMap σ)

/-- Helper: `getD` on `List.map` equals applying the function to `getD` when the default matches. -/
private theorem list_getD_map {α β : Type} (f : α → β) (xs : List α) (i : Nat) (d : α) :
    (xs.map f).getD i (f d) = f (xs.getD i d) := by
  induction xs generalizing i with
  | nil => rfl
  | cons hd tl ih =>
      cases i with
      | zero => rfl
      | succ k => exact ih k

/-- **Theorem (L7 AffineMap Composition Soundness)**:
    For any `AffineMapTerm`s `f, g` and any coordinate/symbol assignment `(dims, syms)`,
    evaluating the composed map `f.compose g` equals evaluating `g` first and feeding its
    output coordinates into `f`:
      `evalAffineMap (f.compose g) dims syms = evalAffineMap f (evalAffineMap g dims syms) syms`. -/
theorem affineMap_compose_eval (f g : AffineMapTerm) (dims syms : List Int) :
    evalAffineMap (f.compose g) dims syms =
    evalAffineMap f (evalAffineMap g dims syms) syms := by
  unfold evalAffineMap AffineMapTerm.compose
  rw [List.map_map]
  apply List.map_congr_left
  intro e _
  simp only [Function.comp_apply, IntExpr.eval_substMap]
  congr 1
  funext v
  simp only [affineEnv]
  cases hdim : parseAffineDimIdx? v with
  | none =>
      simp only [IntExpr.eval, affineEnv, hdim]
  | some i =>
      have hget := list_getD_map (fun expr : IntExpr => expr.eval (affineEnv dims syms))
        g.results i (.const 0)
      simpa [IntExpr.eval] using hget.symm

/-- Composition preserves the outer map's output rank (`results.length`). -/
theorem affineMap_compose_results_len (f g : AffineMapTerm) :
    (f.compose g).results.length = f.results.length := by
  simp [AffineMapTerm.compose]

/-- **Theorem (L7 Identity Map Evaluation)**:
    Whenever `parseAffineDimIdx? (affineDimVar i) = some i` for all `i < dims.length`,
    evaluating `AffineMapTerm.identity dims.length` returns `dims` identically. -/
theorem affineMap_eval_identity (dims syms : List Int)
    (hparse : ∀ i < dims.length, parseAffineDimIdx? (affineDimVar i) = some i) :
    evalAffineMap (AffineMapTerm.identity dims.length) dims syms = dims := by
  unfold evalAffineMap AffineMapTerm.identity
  rw [List.map_map]
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.length_map, List.length_range] at h1
    simp only [List.getElem_map, List.getElem_range, Function.comp_apply, IntExpr.eval,
      affineEnv, hparse i h2, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2,
      Option.getD_some]

/-- Check L7 `linalg.generic`-style indexing-map rank consistency:
    all maps share the same iteration-space dimension count `iterDims`, and each map `m_k`
    produces exactly `operandRanks[k]` coordinates matching its tensor/memref operand rank. -/
def checkIndexingMapsRankConsistent (iterDims : Nat)
    (maps : List AffineMapTerm) (operandRanks : List Nat) : Bool :=
  maps.length == operandRanks.length &&
  (maps.zip operandRanks).all fun (m, r) => m.numDims == iterDims && m.results.length == r

/-- **Theorem (L7 Indexing Maps Rank Soundness)**:
    If `checkIndexingMapsRankConsistent` succeeds, the map count equals the operand count,
    and every `(map, rank)` pair has `map.numDims = iterDims` and `map.results.length = rank`. -/
theorem checkIndexingMapsRankConsistent_sound (iterDims : Nat)
    (maps : List AffineMapTerm) (operandRanks : List Nat)
    (hok : checkIndexingMapsRankConsistent iterDims maps operandRanks = true) :
    maps.length = operandRanks.length ∧
    ∀ p ∈ maps.zip operandRanks, p.1.numDims = iterDims ∧ p.1.results.length = p.2 := by
  unfold checkIndexingMapsRankConsistent at hok
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hok
  rcases hok with ⟨hlen, hall⟩
  refine ⟨hlen, ?_⟩
  intro ⟨m, r⟩ hp
  exact hall (m, r) hp

-- Axiom audit for Affine.lean (all must depend ONLY on [propext, Classical.choice, Quot.sound])
#print axioms IntExpr.eval_substMap
#print axioms affineMap_compose_eval
#print axioms affineMap_compose_results_len
#print axioms affineMap_eval_identity
#print axioms checkIndexingMapsRankConsistent_sound

end Essence
