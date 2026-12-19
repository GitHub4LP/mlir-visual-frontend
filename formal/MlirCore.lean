/-!
# Unified Dialect-Generic MLIR IR & Verified Pass Kernel (`formal/MlirCore.lean`)

Pure Lean 4 core (zero external dependencies, 0 `sorry`, 0 warnings).

Implements an MLIR-isomorphic, region-bearing Generic IR (with region block
arguments, branching regions, iterative loop regions, and SSA scoping) and proves
universal meta-theorems ONCE for ALL valid programs across arbitrarily nested
regions:

1. **Generic Nested-Region MLIR AST** (`MlirType`, `MlirAttr`, `MlirOp`,
   `MlirRegion` with block `args`/`ops`/`yields`, `MlirFunc`, `MlirModule`):
   Every dialect (`arith`, `scf`, `linalg`, `proof`, ...) shares the exact same
   `MlirOp` node `{ name, operands, results, attrs, regions }`.
2. **Pluggable Region-Control Dialect Semantics (`DialectSem V`)**:
   Supports flat ops (`evalOp`), branching regions (`RegionControl.branch`, e.g.
   `scf.if`), and iterative loop regions (`RegionControl.loop`, e.g. `scf.for`
   with induction variable + `iter_args`). `proof.*` ghost ops have zero
   computational effect (Lean 4 `Prop`-like erasure).
3. **All Three First-Class `@proof` Dialect Obligations**:
   - Path- & iteration-sensitive `@proof.assert_eq(%a, %b)` (`funcObligationsHold`),
     including inside nested `scf.if` branches and `scf.for` loop bodies (with
     `runLoopObligs_of_invariant` for arbitrary symbolic runtime loop bounds!).
   - Quantitative IEEE-754 Higham error-budget `@proof.budget` (`budgetOblig` +
     O(1) Bernoulli-Nat certificate theorem `budget_cert_of_nat`).
   - Module-level inter-function `@proof.equiv {lhs = @f, rhs = @g}`
     (`moduleEquivsHold`).
4. **Universal Meta-Theorems (proved ONCE for ALL programs & ALL nesting depths)**:
   - `eraseProofs_sound`: Recursively erasing `@proof.*` ghost ops across all
     nested `branch` and `loop` regions preserves exact runtime semantics.
   - `dceOps_sound`: Recursive region-aware DCE eliminates `@proof.*` ops AND
     dead proof-witness computations across nested `scf.if` & `scf.for` regions
     while preserving captured outer SSA values and loop-carried state.
   - `rewriteFixpoint_soundScoped`: Any SSA-scope-preserving locally sound rule
     (including cross-dialect lowering such as `scf.if → arith.select`!) applied
     recursively to fixpoint preserves exact whole-function semantics.
   - `compileVerifiedPipeline_sound`: Master pipeline combining ghost erasure +
     recursive region-aware DCE + SSA-scoped cross-dialect fixpoint rewriting.
5. **Executable Multi-Dialect Plugin (`arithScfDialect w`)**:
   Width-polymorphic `BitVec w` + `Bool` + `Index` semantics for
   `arith.{constant, addi, subi, muli, andi, ori, xori, cmpi, select}` +
   `scf.if` + `scf.for` + `proof.{assert_eq, equiv, budget}` + certified rules
   (`ruleAddCommCanon`, `ruleMulCommCanon`, `ruleXorCommCanon`,
   `ruleAndCommCanon`, `ruleOrCommCanon`, `ruleScfIfToSelect`).
-/

namespace MlirCore

/-! ## 1. Generic Nested-Region MLIR IR Data Structures -/

abbrev ValId := String

inductive MlirType where
  | int (width : Nat)
  | index
  | float (bits : Nat)
  | tensor (dims : List Nat) (elem : MlirType)
  | opaque (raw : String)
  deriving Repr, BEq, DecidableEq

inductive MlirAttr where
  | int (v : Int)
  | str (s : String)
  | sym (s : String)
  | bool (b : Bool)
  deriving Repr, BEq, DecidableEq

mutual
  inductive MlirOp where
    | mk
        (name     : String)
        (operands : List ValId)
        (results  : List (ValId × MlirType))
        (attrs    : List (String × MlirAttr))
        (regions  : List MlirRegion)

  inductive MlirRegion where
    | mk
        (args   : List (ValId × MlirType))
        (ops    : List MlirOp)
        (yields : List ValId)
end

def MlirOp.name : MlirOp → String
  | .mk n _ _ _ _ => n

def MlirOp.operands : MlirOp → List ValId
  | .mk _ os _ _ _ => os

def MlirOp.results : MlirOp → List (ValId × MlirType)
  | .mk _ _ rs _ _ => rs

def MlirOp.attrs : MlirOp → List (String × MlirAttr)
  | .mk _ _ _ ats _ => ats

def MlirOp.regions : MlirOp → List MlirRegion
  | .mk _ _ _ _ regs => regs

def MlirRegion.args : MlirRegion → List (ValId × MlirType)
  | .mk a _ _ => a

def MlirRegion.ops : MlirRegion → List MlirOp
  | .mk _ ops _ => ops

def MlirRegion.yields : MlirRegion → List ValId
  | .mk _ _ ys => ys

mutual
  def beqOp : MlirOp → MlirOp → Bool
    | .mk n1 o1 r1 a1 g1, .mk n2 o2 r2 a2 g2 =>
        n1 == n2 && o1 == o2 && r1 == r2 && a1 == a2 && beqRegionList g1 g2

  def beqOpList : List MlirOp → List MlirOp → Bool
    | [], [] => true
    | x :: xs, y :: ys => beqOp x y && beqOpList xs ys
    | _, _ => false

  def beqRegion : MlirRegion → MlirRegion → Bool
    | .mk a1 ops1 y1, .mk a2 ops2 y2 => a1 == a2 && beqOpList ops1 ops2 && y1 == y2

  def beqRegionList : List MlirRegion → List MlirRegion → Bool
    | [], [] => true
    | x :: xs, y :: ys => beqRegion x y && beqRegionList xs ys
    | _, _ => false
end

instance : BEq MlirOp := ⟨beqOp⟩
instance : BEq MlirRegion := ⟨beqRegion⟩

structure MlirFunc where
  symName : String
  args    : List (ValId × MlirType)
  retType : MlirType
  ops     : List MlirOp
  retVal  : ValId

structure EquivOblig where
  lhsSym : String
  rhsSym : String
  deriving Repr, BEq, DecidableEq

structure MlirModule where
  funcs  : List MlirFunc
  equivs : List EquivOblig := []

def MlirOp.isProofOp (op : MlirOp) : Bool :=
  op.name == "proof.assert_eq" || op.name == "proof.equiv" || op.name == "proof.budget"

def MlirOp.getIntAttr (op : MlirOp) (key : String) : Option Int :=
  match op.attrs.find? (fun kv => kv.1 == key) with
  | some (_, MlirAttr.int v) => some v
  | _ => none

def MlirOp.getStrAttr (op : MlirOp) (key : String) : Option String :=
  match op.attrs.find? (fun kv => kv.1 == key) with
  | some (_, MlirAttr.str s) => some s
  | _ => none

/-! ## 2. SSA Environment, Unified Region Control & Pluggable Dialect Semantics -/

abbrev Env (V : Type) := ValId → Option V

def Env.empty {V : Type} : Env V := fun _ => none

def Env.set {V : Type} (env : Env V) (k : ValId) (v : V) : Env V :=
  fun x => if x == k then some v else env x

/-- Unified control-flow dispatch for region-bearing MLIR operations:
    - `branch idx blockArgs`: execute region `idx` once with `blockArgs` bound to `r.args`.
    - `loop idx iters initAcc`: iterate region `idx` over `iv ∈ iters`, carrying `acc`
      through `r.args` (bound as `iv :: acc`) and `r.yields`. -/
inductive RegionControl (V : Type) where
  | branch (regionIdx : Nat) (blockArgs : List V)
  | loop   (regionIdx : Nat) (iters : List V) (initAcc : List V)

/-- Pluggable dialect semantics for generic nested-region `MlirOp`s over value domain `V`. -/
structure DialectSem (V : Type) where
  isPure        : MlirOp → Bool
  evalOp        : MlirOp → List V → Option (List V)
  controlRegion : MlirOp → List V → Option (RegionControl V) := fun _ _ => none
  valHasType    : V → MlirType → Prop := fun _ _ => True

def argsMatchTypes {V : Type} (D : DialectSem V) : List (ValId × MlirType) → List V → Prop
  | [], [] => True
  | (_, ty) :: ps, v :: vs => D.valHasType v ty ∧ argsMatchTypes D ps vs
  | _, _ => False

def lookupAll {V : Type} (env : Env V) : List ValId → Option (List V)
  | [] => some []
  | x :: xs =>
      match env x, lookupAll env xs with
      | some v, some vs => some (v :: vs)
      | _, _ => none

def bindResults {V : Type} (env : Env V) : List (ValId × MlirType) → List V → Option (Env V)
  | [], [] => some env
  | (k, _) :: ks, v :: vs => bindResults (env.set k v) ks vs
  | _, _ => none

def getRegion? : List MlirRegion → Nat → Option MlirRegion
  | [], _ => none
  | r :: _, 0 => some r
  | _ :: rs, n + 1 => getRegion? rs n

theorem getRegion?_mem : ∀ {rs : List MlirRegion} {n : Nat} {r : MlirRegion},
    getRegion? rs n = some r → sizeOf r < sizeOf rs
  | [], _, _, h => by simp [getRegion?] at h
  | r0 :: rs, 0, r, h => by
      simp only [getRegion?, Option.some.injEq] at h
      subst h
      simp only [List.cons.sizeOf_spec]; omega
  | r0 :: rs, n + 1, r, h => by
      simp only [getRegion?] at h
      have ih := getRegion?_mem h
      simp only [List.cons.sizeOf_spec]; omega

/-- Higher-order loop runner over an arbitrary list of induction values `iters`.
    Defined outside `mutual` so structural recursion on `iters` requires zero fuel. -/
def runLoop {V : Type} (step : Env V → Option (Env V))
    (rargs : List (ValId × MlirType)) (ryields : List ValId)
    (outerEnv : Env V) : List V → List V → Option (List V)
  | [], acc => some acc
  | iv :: rest, acc =>
      match bindResults outerEnv rargs (iv :: acc) with
      | none => none
      | some envB =>
          match step envB with
          | none => none
          | some envR =>
              match lookupAll envR ryields with
              | none => none
              | some nextAcc => runLoop step rargs ryields outerEnv rest nextAcc

theorem runLoop_congr {V : Type} (s1 s2 : Env V → Option (Env V))
    (heq : ∀ e, s1 e = s2 e)
    (rargs : List (ValId × MlirType)) (ryields : List ValId) (outerEnv : Env V) :
    ∀ iters acc,
      runLoop s1 rargs ryields outerEnv iters acc =
      runLoop s2 rargs ryields outerEnv iters acc
  | [], _ => rfl
  | iv :: rest, acc => by
      simp only [runLoop]
      cases bindResults outerEnv rargs (iv :: acc) with
      | none => rfl
      | some envB =>
          dsimp only
          rw [heq envB]
          cases s2 envB with
          | none => rfl
          | some envR =>
              dsimp only
              cases lookupAll envR ryields with
              | none => rfl
              | some nextAcc => exact runLoop_congr s1 s2 heq rargs ryields outerEnv rest nextAcc

-- Evaluate a single `MlirOp` (flat, branching, or looping) or a list of `MlirOp`s.
mutual
  def evalSingleOp {V : Type} (D : DialectSem V) (op : MlirOp) (env : Env V) : Option (Env V) :=
    match op with
    | .mk name operands results attrs regions =>
        let op0 := MlirOp.mk name operands results attrs regions
        if op0.isProofOp then
          some env
        else
          match lookupAll env operands with
          | none => none
          | some args =>
              match regions with
              | [] =>
                  match D.evalOp op0 args with
                  | none => none
                  | some outs => bindResults env results outs
              | r0 :: rs =>
                  match D.controlRegion op0 args with
                  | none => none
                  | some (.branch ridx bargs) =>
                      match hreg : getRegion? (r0 :: rs) ridx with
                      | none => none
                      | some (MlirRegion.mk rargs rops ryields) =>
                          have _hsz : sizeOf rops < 1 + sizeOf name + sizeOf operands + sizeOf results + sizeOf attrs + (1 + sizeOf r0 + sizeOf rs) := by
                            have h1 := getRegion?_mem hreg
                            simp only [List.cons.sizeOf_spec, MlirRegion.mk.sizeOf_spec] at h1
                            omega
                          match bindResults env rargs bargs with
                          | none => none
                          | some envB =>
                              match evalOps D rops envB with
                              | none => none
                              | some envR =>
                                  match lookupAll envR ryields with
                                  | none => none
                                  | some outs => bindResults env results outs
                  | some (.loop ridx iters initAcc) =>
                      match hreg : getRegion? (r0 :: rs) ridx with
                      | none => none
                      | some (MlirRegion.mk rargs rops ryields) =>
                          have _hsz : sizeOf rops < 1 + sizeOf name + sizeOf operands + sizeOf results + sizeOf attrs + (1 + sizeOf r0 + sizeOf rs) := by
                            have h1 := getRegion?_mem hreg
                            simp only [List.cons.sizeOf_spec, MlirRegion.mk.sizeOf_spec] at h1
                            omega
                          match runLoop (fun e => evalOps D rops e) rargs ryields env iters initAcc with
                          | none => none
                          | some outs => bindResults env results outs
  termination_by sizeOf op

  def evalOps {V : Type} (D : DialectSem V) (ops : List MlirOp) (env : Env V) : Option (Env V) :=
    match ops with
    | [] => some env
    | op :: rest =>
        match evalSingleOp D op env with
        | none => none
        | some env' => evalOps D rest env'
  termination_by sizeOf ops
end

def evalFunc {V : Type} (D : DialectSem V) (fn : MlirFunc) (args : List V) : Option V :=
  match bindResults Env.empty fn.args args with
  | none => none
  | some env0 =>
      match evalOps D fn.ops env0 with
      | none => none
      | some envF => envF fn.retVal

theorem evalOps_append {V : Type} (D : DialectSem V) :
    ∀ (xs ys : List MlirOp) (env : Env V),
      evalOps D (xs ++ ys) env =
      match evalOps D xs env with
      | none => none
      | some env' => evalOps D ys env'
  | [], ys, env => by
      have h0 : evalOps D [] env = some env := by rw [evalOps.eq_def]
      simp only [List.nil_append, h0]
  | x :: xs, ys, env => by
      simp only [List.cons_append]
      rw [evalOps.eq_def, evalOps.eq_def]
      dsimp only
      cases evalSingleOp D x env with
      | none => rfl
      | some env' => exact evalOps_append D xs ys env'

/-! ## 3. First-Class `@proof.assert_eq`, `@proof.budget` & `@proof.equiv` Obligations -/

/-- Higham geometric relative-error factor `γ(u, r) = (1 + u)^r - 1`. -/
def gamma (u : Rat) (r : Nat) : Rat := (1 + u) ^ r - 1

private theorem rat_mul_le_mul {a b c d : Rat}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hab : a ≤ b) (hcd : c ≤ d) : a * c ≤ b * d := by
  have h1 : a * c ≤ b * c := Rat.mul_le_mul_of_nonneg_right hab hc
  have hb : 0 ≤ b := Rat.le_trans ha hab
  have h2 : b * c ≤ b * d := Rat.mul_le_mul_of_nonneg_left hcd hb
  exact Rat.le_trans h1 h2

private theorem rat_pow_ge_one {x : Rat} (hx : 1 ≤ x) : ∀ n : Nat, 1 ≤ x ^ n
  | 0 => by simp only [Rat.pow_zero]; exact Rat.le_refl
  | n + 1 => by
      have ih := rat_pow_ge_one hx n
      have h1 : 1 * 1 ≤ x ^ n * x := rat_mul_le_mul (by decide) (by decide) ih hx
      simpa [Rat.pow_succ] using h1

private theorem natCast_nonneg : ∀ n : Nat, (0 : Rat) ≤ (n : Rat)
  | 0 => by decide
  | n + 1 => by
      have ih := natCast_nonneg n
      have h : ((n + 1 : Nat) : Rat) = (n : Rat) + 1 := by simp [Rat.natCast_add]
      rw [h]; grind

private theorem natCast_pos {n : Nat} (h : 0 < n) : (0 : Rat) < (n : Rat) := by
  cases n with
  | zero => omega
  | succ m =>
      have hm := natCast_nonneg m
      have hcast : ((m + 1 : Nat) : Rat) = (m : Rat) + 1 := by simp [Rat.natCast_add]
      rw [hcast]; grind

private theorem natCast_le {a b : Nat} (h : a ≤ b) : (a : Rat) ≤ (b : Rat) := by
  induction h with
  | refl => exact Rat.le_refl
  | @step m _ ih =>
      have hcast : ((m + 1 : Nat) : Rat) = (m : Rat) + 1 := by simp [Rat.natCast_add]
      rw [hcast]; grind

private theorem natCast_mul_eq (a b : Nat) : ((a * b : Nat) : Rat) = (a : Rat) * (b : Rat) := by
  induction a with
  | zero => simp
  | succ m ih =>
      have h1 : (m + 1) * b = m * b + b := by rw [Nat.add_mul, Nat.one_mul]
      rw [h1, Rat.natCast_add, ih, Rat.natCast_add]
      grind

private theorem natCast_sub_eq {a b : Nat} (h : b ≤ a) : ((a - b : Nat) : Rat) = (a : Rat) - (b : Rat) := by
  have hadd : (a - b) + b = a := Nat.sub_add_cancel h
  have hcast : (((a - b) + b : Nat) : Rat) = (a : Rat) := by rw [hadd]
  rw [Rat.natCast_add] at hcast
  grind

private theorem rat_inv_nonneg {x : Rat} (hx : 0 < x) : 0 ≤ x⁻¹ := by
  by_cases h : 0 ≤ x⁻¹
  · exact h
  · have hneg : x⁻¹ ≤ 0 := by grind
    have hmul := Rat.mul_le_mul_of_nonneg_left hneg (by grind : (0 : Rat) ≤ x)
    have hne : x ≠ 0 := by grind
    have h1 : x * x⁻¹ = 1 := Rat.mul_inv_cancel x hne
    rw [h1] at hmul
    grind

private theorem rat_div_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  rw [Rat.div_def]
  exact Rat.mul_nonneg ha (rat_inv_nonneg hb)

private theorem rat_le_div_iff_mul_le {a b c : Rat} (hc : 0 < c) :
    a ≤ b / c ↔ a * c ≤ b := by
  have hne : c ≠ 0 := by grind
  constructor
  · intro h
    have h1 := Rat.mul_le_mul_of_nonneg_right h (by grind : (0 : Rat) ≤ c)
    rw [Rat.div_def] at h1
    have h2 : b * c⁻¹ * c = b := by
      have hc1 : c⁻¹ * c = 1 := Rat.inv_mul_cancel c hne
      calc b * c⁻¹ * c = b * (c⁻¹ * c) := by grind
      _ = b * 1 := by rw [hc1]
      _ = b := by grind
    rw [h2] at h1
    exact h1
  · intro h
    have hinv : 0 ≤ c⁻¹ := rat_inv_nonneg hc
    have h1 := Rat.mul_le_mul_of_nonneg_right h hinv
    have h2 : a * c * c⁻¹ = a := by
      have hc1 : c * c⁻¹ = 1 := Rat.mul_inv_cancel c hne
      calc a * c * c⁻¹ = a * (c * c⁻¹) := by grind
      _ = a * 1 := by rw [hc1]
      _ = a := by grind
    rw [h2] at h1
    rw [Rat.div_def]
    exact h1

/-- Classic Higham Bernoulli upper bound: `(1 + u)^n * (1 - n * u) ≤ 1` for all `u ≥ 0`. -/
theorem bernoulli_upper {u : Rat} (hu : 0 ≤ u) :
    ∀ n : Nat, (1 + u) ^ n * (1 - (n : Rat) * u) ≤ 1
  | 0 => by simp only [Rat.pow_zero]; grind
  | n + 1 => by
      by_cases hsign : (0 : Rat) ≤ 1 - ((n + 1 : Nat) : Rat) * u
      · have ih := bernoulli_upper hu n
        have hstep : (1 + u) * (1 - ((n + 1 : Nat) : Rat) * u) ≤ 1 - (n : Rat) * u := by
          have hcast : ((n + 1 : Nat) : Rat) = (n : Rat) + 1 := by simp [Rat.natCast_add]
          rw [hcast]
          have hn := natCast_nonneg n
          have hsq : 0 ≤ ((n : Rat) + 1) * (u * u) :=
            Rat.mul_nonneg (by grind) (Rat.mul_nonneg hu hu)
          grind
        have hpow_nn : 0 ≤ (1 + u) ^ n :=
          Rat.le_trans (by decide) (rat_pow_ge_one (x := 1 + u) (by grind) n)
        have hmul := Rat.mul_le_mul_of_nonneg_left hstep hpow_nn
        have hassoc : (1 + u) ^ (n + 1) * (1 - ((n + 1 : Nat) : Rat) * u) =
            (1 + u) ^ n * ((1 + u) * (1 - ((n + 1 : Nat) : Rat) * u)) := by
          rw [Rat.pow_succ]; grind
        rw [hassoc]
        exact Rat.le_trans hmul ih
      · have hpow_nn : 0 ≤ (1 + u) ^ (n + 1) :=
          Rat.le_trans (by decide) (rat_pow_ge_one (x := 1 + u) (by grind) (n + 1))
        have hneg : 1 - ((n + 1 : Nat) : Rat) * u ≤ 0 := by grind
        have hprod : (1 + u) ^ (n + 1) * (1 - ((n + 1 : Nat) : Rat) * u) ≤ 0 := by
          have h1 := Rat.mul_le_mul_of_nonneg_left hneg hpow_nn
          grind
        grind

/-- Higham's `gamma u n * (1 - n * u) ≤ n * u` for all `u ≥ 0` and `n : Nat`. -/
theorem gamma_mul_sub_le {u : Rat} (hu : 0 ≤ u) (n : Nat) :
    gamma u n * (1 - (n : Rat) * u) ≤ (n : Rat) * u := by
  have hb := bernoulli_upper hu n
  simp only [gamma]
  grind

/-- O(1) Bernoulli-Nat Decision Theorem for `@proof.budget`:
    For ANY `fac, st, ud, en, ed : Nat`, if `st < ud`, `0 < ed`, and
    `fac * st * ed ≤ en * (ud - st)`, then
    `fac * γ(1 / ud, st) ≤ en / ed` holds unconditionally! -/
theorem budget_cert_of_nat (fac st ud en ed : Nat)
    (h1 : st < ud) (hed : 0 < ed) (h2 : fac * st * ed ≤ en * (ud - st)) :
    (fac : Rat) * gamma ((1 : Rat) / (ud : Rat)) st ≤ (en : Rat) / (ed : Rat) := by
  let u : Rat := (1 : Rat) / (ud : Rat)
  have hDpos : (0 : Rat) < (ud : Rat) := natCast_pos (by omega)
  have hqpos : (0 : Rat) < (ed : Rat) := natCast_pos hed
  have hu : 0 ≤ u := rat_div_nonneg (by decide) hDpos
  have hDne : (ud : Rat) ≠ 0 := by grind
  have hDu : (ud : Rat) * u = 1 := by
    change (ud : Rat) * ((1 : Rat) / (ud : Rat)) = 1
    rw [Rat.div_def]
    have h1' : (ud : Rat) * (1 * (ud : Rat)⁻¹) = (ud : Rat) * (ud : Rat)⁻¹ := by grind
    rw [h1', Rat.mul_inv_cancel _ hDne]
  have hg := gamma_mul_sub_le hu st
  have hcqD : (0 : Rat) ≤ (fac : Rat) * (ed : Rat) * (ud : Rat) :=
    Rat.mul_nonneg (Rat.mul_nonneg (natCast_nonneg fac) (natCast_nonneg ed)) (natCast_nonneg ud)
  have hm1 := Rat.mul_le_mul_of_nonneg_left hg hcqD
  have hcrit_rat : ((fac * st * ed : Nat) : Rat) ≤ ((en * (ud - st) : Nat) : Rat) := natCast_le h2
  rw [natCast_mul_eq, natCast_mul_eq, natCast_mul_eq, natCast_sub_eq (by omega)] at hcrit_rat
  have hDsub : (ud : Rat) * (1 - (st : Rat) * u) = (ud : Rat) - (st : Rat) := by
    calc (ud : Rat) * (1 - (st : Rat) * u) = (ud : Rat) - (st : Rat) * ((ud : Rat) * u) := by grind
    _ = (ud : Rat) - (st : Rat) * 1 := by rw [hDu]
    _ = (ud : Rat) - (st : Rat) := by grind
  have hrhs_eq : (fac : Rat) * (ed : Rat) * (ud : Rat) * ((st : Rat) * u)
      = (fac : Rat) * (st : Rat) * (ed : Rat) := by
    calc (fac : Rat) * (ed : Rat) * (ud : Rat) * ((st : Rat) * u)
        = (fac : Rat) * (st : Rat) * (ed : Rat) * ((ud : Rat) * u) := by grind
    _ = (fac : Rat) * (st : Rat) * (ed : Rat) * 1 := by rw [hDu]
    _ = (fac : Rat) * (st : Rat) * (ed : Rat) := by grind
  have hlhs_eq : (fac : Rat) * (ed : Rat) * (ud : Rat) * (gamma u st * (1 - (st : Rat) * u))
      = ((fac : Rat) * gamma u st * (ed : Rat)) * ((ud : Rat) - (st : Rat)) := by
    rw [← hDsub]; grind
  rw [hlhs_eq, hrhs_eq] at hm1
  have hm2 : ((fac : Rat) * gamma u st * (ed : Rat)) * ((ud : Rat) - (st : Rat))
      ≤ (en : Rat) * ((ud : Rat) - (st : Rat)) := Rat.le_trans hm1 hcrit_rat
  have hDn_pos : (0 : Rat) < (ud : Rat) - (st : Rat) := by
    have := natCast_pos (n := ud - st) (by omega)
    rw [natCast_sub_eq (by omega)] at this
    exact this
  have hm3 : (fac : Rat) * gamma u st * (ed : Rat) ≤ (en : Rat) := by
    have hinv := rat_inv_nonneg hDn_pos
    have hne : (ud : Rat) - (st : Rat) ≠ 0 := by grind
    have hm := Rat.mul_le_mul_of_nonneg_right hm2 hinv
    have hcancel : ∀ x : Rat, x * ((ud : Rat) - (st : Rat)) * ((ud : Rat) - (st : Rat))⁻¹ = x := by
      intro x
      have hc : ((ud : Rat) - (st : Rat)) * ((ud : Rat) - (st : Rat))⁻¹ = 1 := Rat.mul_inv_cancel _ hne
      calc x * ((ud : Rat) - (st : Rat)) * ((ud : Rat) - (st : Rat))⁻¹
          = x * (((ud : Rat) - (st : Rat)) * ((ud : Rat) - (st : Rat))⁻¹) := by grind
      _ = x * 1 := by rw [hc]
      _ = x := by grind
    rw [hcancel, hcancel] at hm
    exact hm
  exact (rat_le_div_iff_mul_le hqpos).mpr hm3

/-- Quantitative Higham FP error-budget obligation carried by a `"proof.budget"` ghost op. -/
def budgetOblig (op : MlirOp) : Prop :=
  match op.getIntAttr "eps_num", op.getIntAttr "eps_den",
        op.getIntAttr "u_den", op.getIntAttr "steps", op.getIntAttr "factor" with
  | some en, some ed, some ud, some st, some fac =>
      if en ≥ 0 ∧ ed > 0 ∧ ud > 0 ∧ st ≥ 0 ∧ fac ≥ 0 then
        (fac.toNat : Rat) * gamma ((1 : Rat) / (ud.toNat : Rat)) st.toNat ≤
        (en.toNat : Rat) / (ed.toNat : Rat)
      else False
  | _, _, _, _, _ => False

/-- Loop-iteration proof obligation runner: requires `check envB` on EVERY iteration `iv ∈ iters`. -/
def runLoopObligs {V : Type} (step : Env V → Option (Env V)) (check : Env V → Prop)
    (rargs : List (ValId × MlirType)) (ryields : List ValId)
    (outerEnv : Env V) : List V → List V → Prop
  | [], _ => True
  | iv :: rest, acc =>
      match bindResults outerEnv rargs (iv :: acc) with
      | none => True
      | some envB =>
          check envB ∧
          match step envB with
          | none => True
          | some envR =>
              match lookupAll envR ryields with
              | none => True
              | some nextAcc => runLoopObligs step check rargs ryields outerEnv rest nextAcc

/-- Universal Loop-Invariant Obligation Theorem: discharges `runLoopObligs` for
    ARBITRARY symbolic runtime bounds `iters : List V` without unrolling! -/
theorem runLoopObligs_of_invariant {V : Type}
    (step : Env V → Option (Env V)) (check : Env V → Prop)
    (rargs : List (ValId × MlirType)) (ryields : List ValId) (outerEnv : Env V)
    (Inv : List V → Prop)
    (hstep : ∀ iv acc envB, Inv acc → bindResults outerEnv rargs (iv :: acc) = some envB →
               check envB ∧
               ∀ envR nextAcc, step envB = some envR → lookupAll envR ryields = some nextAcc →
                 Inv nextAcc) :
    ∀ iters acc, Inv acc → runLoopObligs step check rargs ryields outerEnv iters acc
  | [], _, _ => trivial
  | iv :: rest, acc, hinv => by
      simp only [runLoopObligs]
      cases hbd : bindResults outerEnv rargs (iv :: acc) with
      | none => trivial
      | some envB =>
          dsimp only
          rcases hstep iv acc envB hinv hbd with ⟨hchk, hnext⟩
          refine ⟨hchk, ?_⟩
          cases hst : step envB with
          | none => trivial
          | some envR =>
              dsimp only
              cases hlu : lookupAll envR ryields with
              | none => trivial
              | some nextAcc =>
                  dsimp only
                  exact runLoopObligs_of_invariant step check rargs ryields outerEnv Inv hstep
                    rest nextAcc (hnext envR nextAcc hst hlu)

-- Path- & iteration-sensitive proof obligations across arbitrarily nested regions.
mutual
  def evalSingleOblig {V : Type} (D : DialectSem V) (op : MlirOp) (env : Env V) : Prop :=
    match op with
    | .mk name operands results attrs regions =>
        let op0 := MlirOp.mk name operands results attrs regions
        if op0.isProofOp then
          match name, operands with
          | "proof.assert_eq", [a, b] => env a = env b
          | "proof.budget", _ => budgetOblig op0
          | _, _ => True
        else
          match lookupAll env operands with
          | none => True
          | some args =>
              match regions with
              | [] => True
              | r0 :: rs =>
                  match D.controlRegion op0 args with
                  | none => True
                  | some (.branch ridx bargs) =>
                      match hreg : getRegion? (r0 :: rs) ridx with
                      | none => True
                      | some (MlirRegion.mk rargs rops _) =>
                          have _hsz : sizeOf rops < 1 + sizeOf name + sizeOf operands + sizeOf results + sizeOf attrs + (1 + sizeOf r0 + sizeOf rs) := by
                            have h1 := getRegion?_mem hreg
                            simp only [List.cons.sizeOf_spec, MlirRegion.mk.sizeOf_spec] at h1
                            omega
                          match bindResults env rargs bargs with
                          | none => True
                          | some envB => evalObligations D rops envB
                  | some (.loop ridx iters initAcc) =>
                      match hreg : getRegion? (r0 :: rs) ridx with
                      | none => True
                      | some (MlirRegion.mk rargs rops ryields) =>
                          have _hsz : sizeOf rops < 1 + sizeOf name + sizeOf operands + sizeOf results + sizeOf attrs + (1 + sizeOf r0 + sizeOf rs) := by
                            have h1 := getRegion?_mem hreg
                            simp only [List.cons.sizeOf_spec, MlirRegion.mk.sizeOf_spec] at h1
                            omega
                          runLoopObligs (fun e => evalOps D rops e)
                            (fun e => evalObligations D rops e)
                            rargs ryields env iters initAcc
  termination_by sizeOf op

  def evalObligations {V : Type} (D : DialectSem V) (ops : List MlirOp) (env : Env V) : Prop :=
    match ops with
    | [] => True
    | op :: rest =>
        evalSingleOblig D op env ∧
        match evalSingleOp D op env with
        | none => True
        | some env' => evalObligations D rest env'
  termination_by sizeOf ops
end

def funcObligationsHold {V : Type} (D : DialectSem V) (fn : MlirFunc) : Prop :=
  ∀ (args : List V) (env0 : Env V),
    argsMatchTypes D fn.args args →
    bindResults Env.empty fn.args args = some env0 →
    evalObligations D fn.ops env0

def findFunc (mod : MlirModule) (sym : String) : Option MlirFunc :=
  mod.funcs.find? (fun f => f.symName == sym)

/-- Module-level `@proof.equiv` obligation: every declared equivalence `(lhsSym, rhsSym)`
    resolves to two functions in `mod` with identical input-output semantics for ALL
    well-typed inputs. -/
def moduleEquivsHold {V : Type} (D : DialectSem V) (mod : MlirModule) : Prop :=
  ∀ ob ∈ mod.equivs,
    ∃ fl fr,
      findFunc mod ob.lhsSym = some fl ∧
      findFunc mod ob.rhsSym = some fr ∧
      fl.args.map Prod.snd = fr.args.map Prod.snd ∧
      ∀ args : List V,
        argsMatchTypes D fl.args args →
        evalFunc D fl args = evalFunc D fr args

/-! ## 4. Universal Meta-Theorem 1: Recursive `@proof.*` Ghost Op Erasure (`Prop` Erasure) -/

mutual
  def eraseProofOp : MlirOp → MlirOp
    | .mk name operands results attrs regions =>
        .mk name operands results attrs (eraseProofRegions regions)

  def eraseProofOps : List MlirOp → List MlirOp
    | [] => []
    | op :: rest =>
        if op.isProofOp then
          eraseProofOps rest
        else
          eraseProofOp op :: eraseProofOps rest

  def eraseProofRegion : MlirRegion → MlirRegion
    | .mk rargs ops yields => .mk rargs (eraseProofOps ops) yields

  def eraseProofRegions : List MlirRegion → List MlirRegion
    | [] => []
    | r :: rs => eraseProofRegion r :: eraseProofRegions rs
end

def MlirFunc.eraseProofs (fn : MlirFunc) : MlirFunc :=
  { fn with ops := eraseProofOps fn.ops }

theorem getRegion?_eraseProofRegions :
    ∀ (rs : List MlirRegion) (idx : Nat),
      getRegion? (eraseProofRegions rs) idx = (getRegion? rs idx).map eraseProofRegion
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: rs, n + 1 => getRegion?_eraseProofRegions rs n

/-- Structural property: dialect control dispatch depends only on op name/attrs/operands,
    not on the transformed bodies of its nested regions. -/
def DialectSem.RegionInvariant {V : Type} (D : DialectSem V) : Prop :=
  ∀ n o r a g1 g2 args,
    D.controlRegion (.mk n o r a g1) args = D.controlRegion (.mk n o r a g2) args

mutual
  theorem evalSingleOp_eraseProofOp {V : Type} (D : DialectSem V)
      (hinv : D.RegionInvariant) (op : MlirOp) (env : Env V) :
      evalSingleOp D (eraseProofOp op) env = evalSingleOp D op env := by
    cases op with
    | mk name operands results attrs regions =>
        simp only [eraseProofOp]
        rw [evalSingleOp.eq_def, evalSingleOp.eq_def]
        dsimp only
        have hisp : (MlirOp.mk name operands results attrs (eraseProofRegions regions)).isProofOp =
                    (MlirOp.mk name operands results attrs regions).isProofOp := rfl
        rw [hisp]
        split
        · rfl
        · cases lookupAll env operands with
          | none => rfl
          | some args =>
              dsimp only
              cases regions with
              | nil => rfl
              | cons r0 rs =>
                  simp only [eraseProofRegions]
                  rw [hinv name operands results attrs (eraseProofRegion r0 :: eraseProofRegions rs) (r0 :: rs) args]
                  cases D.controlRegion (.mk name operands results attrs (r0 :: rs)) args with
                  | none => rfl
                  | some ctrl =>
                      cases ctrl with
                      | branch ridx bargs =>
                          dsimp only
                          have hgr := getRegion?_eraseProofRegions (r0 :: rs) ridx
                          simp only [eraseProofRegions] at hgr
                          rw [hgr]
                          cases hget : getRegion? (r0 :: rs) ridx with
                          | none => rfl
                          | some reg =>
                              cases reg with
                              | mk rargs rops ryields =>
                                  have _hsz : sizeOf rops < 1 + sizeOf name + sizeOf operands + sizeOf results + sizeOf attrs + (1 + sizeOf r0 + sizeOf rs) := by
                                    have h1 := getRegion?_mem hget
                                    simp only [List.cons.sizeOf_spec, MlirRegion.mk.sizeOf_spec] at h1
                                    omega
                                  simp only [Option.map_some, eraseProofRegion]
                                  cases bindResults env rargs bargs with
                                  | none => rfl
                                  | some envB =>
                                      dsimp only
                                      rw [evalOps_eraseProofOps D hinv rops envB]
                      | loop ridx iters initAcc =>
                          dsimp only
                          have hgr := getRegion?_eraseProofRegions (r0 :: rs) ridx
                          simp only [eraseProofRegions] at hgr
                          rw [hgr]
                          cases hget : getRegion? (r0 :: rs) ridx with
                          | none => rfl
                          | some reg =>
                              cases reg with
                              | mk rargs rops ryields =>
                                  have _hsz : sizeOf rops < 1 + sizeOf name + sizeOf operands + sizeOf results + sizeOf attrs + (1 + sizeOf r0 + sizeOf rs) := by
                                    have h1 := getRegion?_mem hget
                                    simp only [List.cons.sizeOf_spec, MlirRegion.mk.sizeOf_spec] at h1
                                    omega
                                  simp only [Option.map_some, eraseProofRegion]
                                  have hloop := runLoop_congr
                                    (fun e => evalOps D (eraseProofOps rops) e)
                                    (fun e => evalOps D rops e)
                                    (fun e => evalOps_eraseProofOps D hinv rops e)
                                    rargs ryields env iters initAcc
                                  rw [hloop]
  termination_by sizeOf op

  theorem evalOps_eraseProofOps {V : Type} (D : DialectSem V)
      (hinv : D.RegionInvariant) (ops : List MlirOp) (env : Env V) :
      evalOps D (eraseProofOps ops) env = evalOps D ops env := by
    cases ops with
    | nil => rfl
    | cons op rest =>
        simp only [eraseProofOps]
        cases hp : op.isProofOp
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [evalOps.eq_def, evalOps.eq_def]
          dsimp only
          rw [evalSingleOp_eraseProofOp D hinv op env]
          cases evalSingleOp D op env with
          | none => rfl
          | some env' => exact evalOps_eraseProofOps D hinv rest env'
        · simp only [↓reduceIte]
          have hnoop : evalSingleOp D op env = some env := by
            cases op with
            | mk n o r a g =>
                rw [evalSingleOp.eq_def]
                dsimp only
                simp only [hp, ↓reduceIte]
          have hrhs : evalOps D (op :: rest) env = evalOps D rest env := by
            rw [evalOps.eq_def]
            dsimp only
            rw [hnoop]
          rw [hrhs]
          exact evalOps_eraseProofOps D hinv rest env
  termination_by sizeOf ops
end

/-- Universal Nested-Region `Prop`-like Erasure Theorem: stripping all `@proof.*` ops
    at ALL nesting depths (across both `scf.if` and `scf.for`) preserves exact runtime
    semantics for ANY region-invariant dialect. -/
theorem eraseProofs_sound {V : Type} (D : DialectSem V) (hinv : D.RegionInvariant)
    (fn : MlirFunc) (args : List V) :
    evalFunc D fn.eraseProofs args = evalFunc D fn args := by
  simp only [evalFunc, MlirFunc.eraseProofs]
  cases bindResults Env.empty fn.args args with
  | none => rfl
  | some env0 => dsimp only; rw [evalOps_eraseProofOps D hinv]

/-! ## 5. Universal Meta-Theorem 2: Recursive Region-Aware DCE (Across `scf.if` & `scf.for`) -/

mutual
  def dceRegion (isPure : MlirOp → Bool) (r : MlirRegion) : MlirRegion × List ValId :=
    match r with
    | .mk rargs ops yields =>
        let (ops', liveIn) := dceGo isPure ops yields
        let freeLive := liveIn.filter (fun v => !rargs.any (fun a => a.1 == v))
        (.mk rargs ops' yields, freeLive)
  termination_by sizeOf r

  def dceRegions (isPure : MlirOp → Bool) (rs : List MlirRegion) : List MlirRegion × List ValId :=
    match rs with
    | [] => ([], [])
    | r :: rs' =>
        let (r', l1) := dceRegion isPure r
        let (rs'', l2) := dceRegions isPure rs'
        (r' :: rs'', l1 ++ l2)
  termination_by sizeOf rs

  def dceGo (isPure : MlirOp → Bool) (ops : List MlirOp) (live : List ValId) : List MlirOp × List ValId :=
    match ops with
    | [] => ([], live)
    | op :: rest =>
        let (rest', liveAfter) := dceGo isPure rest live
        if op.isProofOp then
          (rest', liveAfter)
        else if !isPure op || op.results.any (fun r => liveAfter.contains r.1) then
          match op with
          | .mk name operands results attrs regions =>
              let (regs', regLive) := dceRegions isPure regions
              (.mk name operands results attrs regs' :: rest', operands ++ regLive ++ liveAfter)
        else
          (rest', liveAfter)
  termination_by sizeOf ops
end

def dceOps (isPure : MlirOp → Bool) (ops : List MlirOp) (retVal : ValId) : List MlirOp :=
  (dceGo isPure ops [retVal]).1

def EnvAgreeOn {V : Type} (live : List ValId) (e1 e2 : Env V) : Prop :=
  ∀ v, live.contains v = true → e1 v = e2 v

theorem lookupAll_agree {V : Type} :
    ∀ (xs : List ValId) (e1 e2 : Env V),
      (∀ v, xs.contains v = true → e1 v = e2 v) →
      lookupAll e1 xs = lookupAll e2 xs
  | [], _, _, _ => rfl
  | x :: xs, e1, e2, hag => by
      simp only [lookupAll]
      have hx : e1 x = e2 x := hag x (by simp)
      have hxs : lookupAll e1 xs = lookupAll e2 xs :=
        lookupAll_agree xs e1 e2 (fun v hv => hag v (by
          rw [List.contains_iff_mem] at hv ⊢
          exact List.mem_cons_of_mem x hv))
      rw [hx, hxs]

theorem bindResults_agree {V : Type} :
    ∀ (res : List (ValId × MlirType)) (outs : List V) (live : List ValId)
      (e1 e2 e1' : Env V),
      EnvAgreeOn live e1 e2 →
      bindResults e1 res outs = some e1' →
      ∃ e2', bindResults e2 res outs = some e2' ∧ EnvAgreeOn live e1' e2'
  | [], [], _, e1, e2, e1', hag, h => by
      simp only [bindResults, Option.some.injEq] at h
      subst h
      exact ⟨e2, rfl, hag⟩
  | (k, _) :: ks, o :: os, live, e1, e2, e1', hag, h => by
      simp only [bindResults] at h
      have hag' : EnvAgreeOn live (e1.set k o) (e2.set k o) := by
        intro v hv
        simp only [Env.set]
        split
        · rfl
        · exact hag v hv
      exact bindResults_agree ks os live (e1.set k o) (e2.set k o) e1' hag' h
  | [], _ :: _, _, _, _, _, _, h => by simp [bindResults] at h
  | _ :: _, [], _, _, _, _, _, h => by simp [bindResults] at h

theorem bindResults_preserves_other {V : Type} :
    ∀ (res : List (ValId × MlirType)) (outs : List V) (env env' : Env V) (v : ValId),
      bindResults env res outs = some env' →
      res.any (fun r => r.1 == v) = false →
      env' v = env v
  | [], [], env, env', _, h, _ => by
      simp only [bindResults, Option.some.injEq] at h
      subst h; rfl
  | (k, _) :: ks, o :: os, env, env', v, h, hnot => by
      simp only [List.any_cons, Bool.or_eq_false_iff] at hnot
      have ih := bindResults_preserves_other ks os (env.set k o) env' v h hnot.2
      rw [ih]
      simp only [Env.set]
      have hvk : (v == k) = false := by
        cases h1 : (v == k)
        · rfl
        · have : v = k := eq_of_beq h1
          subst this
          simp at hnot
      simp [hvk]
  | [], _ :: _, _, _, _, h, _ => by simp [bindResults] at h
  | _ :: _, [], _, _, _, h, _ => by simp [bindResults] at h

/-- Binding identical block arguments `rargs := vals` into `e1` and `e2` promotes agreement
    on free variables (`live.filter (!rargs)`) to full agreement on `live`. -/
theorem bindResults_agree_filtered {V : Type} :
    ∀ (rargs : List (ValId × MlirType)) (vals : List V) (live : List ValId)
      (e1 e2 e1' : Env V),
      EnvAgreeOn (live.filter (fun v => !rargs.any (fun a => a.1 == v))) e1 e2 →
      bindResults e1 rargs vals = some e1' →
      ∃ e2', bindResults e2 rargs vals = some e2' ∧ EnvAgreeOn live e1' e2'
  | [], [], live, e1, e2, e1', hag, h => by
      simp only [bindResults, Option.some.injEq] at h
      subst h
      refine ⟨e2, rfl, fun v hv => hag v ?_⟩
      rw [List.contains_iff_mem] at hv ⊢
      exact List.mem_filter.mpr ⟨hv, rfl⟩
  | (k, _) :: ks, o :: os, live, e1, e2, e1', hag, h => by
      simp only [bindResults] at h
      have hag' : EnvAgreeOn (live.filter (fun v => !ks.any (fun a => a.1 == v)))
          (e1.set k o) (e2.set k o) := by
        intro v hv
        rw [List.contains_iff_mem, List.mem_filter] at hv
        simp only [Env.set]
        split
        · rfl
        · rename_i hne
          apply hag v
          rw [List.contains_iff_mem, List.mem_filter]
          refine ⟨hv.1, ?_⟩
          have hkv : (k == v) = false := by
            cases h1 : (k == v)
            · rfl
            · have heq : k = v := eq_of_beq h1
              subst heq; simp at hne
          simp only [List.any_cons, hkv, Bool.false_or]
          exact hv.2
      exact bindResults_agree_filtered ks os live (e1.set k o) (e2.set k o) e1' hag' h
  | [], _ :: _, _, _, _, _, _, h => by simp [bindResults] at h
  | _ :: _, [], _, _, _, _, _, h => by simp [bindResults] at h

theorem runLoop_dce_sound {V : Type} (s1 s2 : Env V → Option (Env V))
    (rargs : List (ValId × MlirType)) (ryields : List ValId)
    (liveBody : List ValId)
    (hstep : ∀ e1 e2 e1', EnvAgreeOn liveBody e1 e2 → s1 e1 = some e1' →
               ∃ e2', s2 e2 = some e2' ∧ EnvAgreeOn ryields e1' e2')
    (outer1 outer2 : Env V)
    (houter : EnvAgreeOn (liveBody.filter (fun v => !rargs.any (fun a => a.1 == v))) outer1 outer2) :
    ∀ iters acc outs,
      runLoop s1 rargs ryields outer1 iters acc = some outs →
      runLoop s2 rargs ryields outer2 iters acc = some outs
  | [], acc, outs, h => by
      simp only [runLoop] at h ⊢; exact h
  | iv :: rest, acc, outs, h => by
      simp only [runLoop] at h ⊢
      cases hbd1 : bindResults outer1 rargs (iv :: acc) with
      | none => rw [hbd1] at h; simp at h
      | some envB1 =>
          rw [hbd1] at h; dsimp only at h
          rcases bindResults_agree_filtered rargs (iv :: acc) liveBody outer1 outer2 envB1 houter hbd1 with
            ⟨envB2, hbd2, hagB⟩
          rw [hbd2]; dsimp only
          cases hs1 : s1 envB1 with
          | none => rw [hs1] at h; simp at h
          | some envR1 =>
              rw [hs1] at h; dsimp only at h
              rcases hstep envB1 envB2 envR1 hagB hs1 with ⟨envR2, hs2, hagR⟩
              rw [hs2]; dsimp only
              have hlu_eq : lookupAll envR2 ryields = lookupAll envR1 ryields :=
                (lookupAll_agree ryields envR1 envR2 hagR).symm
              rw [hlu_eq]
              cases hlu1 : lookupAll envR1 ryields with
              | none => rw [hlu1] at h; simp at h
              | some nextAcc =>
                  rw [hlu1] at h; dsimp only at h
                  exact runLoop_dce_sound s1 s2 rargs ryields liveBody hstep outer1 outer2 houter
                    rest nextAcc outs h

theorem evalSingleOp_preserves_other {V : Type} (D : DialectSem V)
    (op : MlirOp) (env env' : Env V) (v : ValId) :
    evalSingleOp D op env = some env' →
    op.results.any (fun r => r.1 == v) = false →
    env' v = env v := by
  cases op with
  | mk name operands results attrs regions =>
      intro h hnot
      rw [evalSingleOp.eq_def] at h
      dsimp only at h
      split at h
      · simp only [Option.some.injEq] at h; subst h; rfl
      · cases hlu : lookupAll env operands with
        | none => rw [hlu] at h; simp at h
        | some args =>
            rw [hlu] at h; dsimp only at h
            cases regions with
            | nil =>
                cases hev : D.evalOp (.mk name operands results attrs []) args with
                | none => rw [hev] at h; simp at h
                | some outs =>
                    rw [hev] at h; dsimp only at h
                    exact bindResults_preserves_other results outs env env' v h hnot
            | cons r0 rs =>
                cases hctrl : D.controlRegion (.mk name operands results attrs (r0 :: rs)) args with
                | none => rw [hctrl] at h; simp at h
                | some ctrl =>
                    rw [hctrl] at h; dsimp only at h
                    cases ctrl with
                    | branch ridx bargs =>
                        dsimp only at h
                        split at h
                        · simp at h
                        · rename_i rargs rops ryields hgr
                          cases hbd : bindResults env rargs bargs with
                          | none => rw [hbd] at h; simp at h
                          | some envB =>
                              rw [hbd] at h; dsimp only at h
                              cases hevr : evalOps D rops envB with
                              | none => rw [hevr] at h; simp at h
                              | some envR =>
                                  rw [hevr] at h; dsimp only at h
                                  cases hluy : lookupAll envR ryields with
                                  | none => rw [hluy] at h; simp at h
                                  | some outs =>
                                      rw [hluy] at h; dsimp only at h
                                      exact bindResults_preserves_other results outs env env' v h hnot
                    | loop ridx iters initAcc =>
                        dsimp only at h
                        split at h
                        · simp at h
                        · rename_i rargs rops ryields hgr
                          cases hlp : runLoop (fun e => evalOps D rops e) rargs ryields env iters initAcc with
                          | none => rw [hlp] at h; simp at h
                          | some outs =>
                              rw [hlp] at h; dsimp only at h
                              exact bindResults_preserves_other results outs env env' v h hnot

theorem getRegion?_dceRegions (isPure : MlirOp → Bool) :
    ∀ (rs : List MlirRegion) (idx : Nat) (r : MlirRegion),
      getRegion? rs idx = some r →
      getRegion? (dceRegions isPure rs).1 idx = some (dceRegion isPure r).1 ∧
      (∀ v, (dceRegion isPure r).2.contains v = true → (dceRegions isPure rs).2.contains v = true)
  | [], _, _, h => by simp [getRegion?] at h
  | r0 :: rs, 0, r, h => by
      simp only [getRegion?, Option.some.injEq] at h
      subst h
      rw [dceRegions.eq_def]
      dsimp only [getRegion?]
      refine ⟨rfl, fun v hv => ?_⟩
      simp only [List.contains_append, hv, Bool.true_or]
  | r0 :: rs, n + 1, r, h => by
      simp only [getRegion?] at h
      rcases getRegion?_dceRegions isPure rs n r h with ⟨hget, hsub⟩
      rw [dceRegions.eq_def]
      dsimp only [getRegion?]
      refine ⟨hget, fun v hv => ?_⟩
      simp only [List.contains_append, hsub v hv, Bool.or_true]

theorem dceRegions_nil (isPure : MlirOp → Bool) :
    (dceRegions isPure []).1 = [] := by
  rw [dceRegions.eq_def]

theorem dceRegions_cons_nonempty (isPure : MlirOp → Bool) (r0 : MlirRegion) (rs : List MlirRegion) :
    (dceRegions isPure (r0 :: rs)).1 = (dceRegion isPure r0).1 :: (dceRegions isPure rs).1 := by
  rw [dceRegions.eq_def]

theorem dceGo_sound {V : Type} (D : DialectSem V) (hinv : D.RegionInvariant)
    (isPure : MlirOp → Bool) (ops : List MlirOp) (live : List ValId) (e1 e2 e1' : Env V) :
    EnvAgreeOn (dceGo isPure ops live).2 e1 e2 →
    evalOps D ops e1 = some e1' →
    ∃ e2', evalOps D (dceGo isPure ops live).1 e2 = some e2' ∧ EnvAgreeOn live e1' e2' := by
  cases ops with
  | nil =>
      intro hag h
      rw [dceGo.eq_def] at hag ⊢
      rw [evalOps.eq_def] at h ⊢
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨e2, rfl, hag⟩
  | cons op rest =>
      cases op with
      | mk name operands results attrs regions =>
          intro hag h
          let op := MlirOp.mk name operands results attrs regions
          change EnvAgreeOn (dceGo isPure (op :: rest) live).2 e1 e2 at hag
          change evalOps D (op :: rest) e1 = some e1' at h
          change ∃ e2', evalOps D (dceGo isPure (op :: rest) live).1 e2 = some e2' ∧ EnvAgreeOn live e1' e2'
          rw [dceGo.eq_def] at hag ⊢
          rw [evalOps.eq_def] at h
          dsimp only at hag h ⊢
          cases hp : op.isProofOp
          · simp only [hp, Bool.false_eq_true, ↓reduceIte] at hag ⊢
            cases hso : evalSingleOp D op e1 with
            | none => rw [hso] at h; simp at h
            | some e1_1 =>
                rw [hso] at h; dsimp only at h
                cases hkeep : (!isPure op || op.results.any (fun r => (dceGo isPure rest live).2.contains r.1))
                · simp only [hkeep, Bool.false_eq_true, ↓reduceIte] at hag ⊢
                  have hnot_any : ∀ v, (dceGo isPure rest live).2.contains v = true →
                      op.results.any (fun r => r.1 == v) = false := by
                    intro v hv
                    simp only [Bool.or_eq_false_iff] at hkeep
                    have hno := hkeep.2
                    cases hres : op.results.any (fun r => r.1 == v)
                    · rfl
                    · rw [List.any_eq_true] at hres
                      rcases hres with ⟨r, hr_mem, hr_eq⟩
                      have hrv : r.1 = v := eq_of_beq hr_eq
                      subst hrv
                      have htrue : op.results.any (fun r => (dceGo isPure rest live).2.contains r.1) = true :=
                        List.any_eq_true.mpr ⟨r, hr_mem, hv⟩
                      rw [htrue] at hno
                      simp at hno
                  have hag1 : EnvAgreeOn (dceGo isPure rest live).2 e1_1 e2 := by
                    intro v hv
                    rw [evalSingleOp_preserves_other D op e1 e1_1 v hso (hnot_any v hv)]
                    exact hag v hv
                  exact dceGo_sound D hinv isPure rest live e1_1 e2 e1' hag1 h
                · simp only [hkeep, ↓reduceIte] at hag ⊢
                  dsimp only [op] at hag hso ⊢
                  have hag_ops : ∀ v, operands.contains v = true → e1 v = e2 v := fun v hv =>
                    hag v (by simp only [List.contains_append, hv, Bool.true_or])
                  have hag_regs : EnvAgreeOn (dceRegions isPure regions).2 e1 e2 := fun v hv =>
                    hag v (by simp only [List.contains_append, hv, Bool.or_true, Bool.true_or])
                  have hag_after : EnvAgreeOn (dceGo isPure rest live).2 e1 e2 := fun v hv =>
                    hag v (by simp only [List.contains_append, hv, Bool.or_true])
                  have hlu_eq : lookupAll e2 operands = lookupAll e1 operands :=
                    (lookupAll_agree operands e1 e2 hag_ops).symm
                  rw [evalSingleOp.eq_def] at hso
                  dsimp only at hso
                  have hp' : (MlirOp.mk name operands results attrs regions).isProofOp = false := hp
                  simp only [hp', Bool.false_eq_true, ↓reduceIte] at hso
                  cases hlu : lookupAll e1 operands with
                  | none => rw [hlu] at hso; simp at hso
                  | some args =>
                      rw [hlu] at hso; dsimp only at hso
                      rw [evalOps.eq_def]; dsimp only
                      rw [evalSingleOp.eq_def]; dsimp only
                      have hp2 : (MlirOp.mk name operands results attrs (dceRegions isPure regions).1).isProofOp = false := hp'
                      simp only [hp2, Bool.false_eq_true, ↓reduceIte, hlu_eq, hlu]
                      cases regions with
                      | nil =>
                          simp only [dceRegions_nil]
                          cases hev : D.evalOp (.mk name operands results attrs []) args with
                          | none => rw [hev] at hso; simp at hso
                          | some outs =>
                              rw [hev] at hso; dsimp only at hso
                              rcases bindResults_agree results outs (dceGo isPure rest live).2 e1 e2 e1_1 hag_after hso with
                                ⟨e2_1, hbd2, hag1⟩
                              simp only [hbd2]
                              exact dceGo_sound D hinv isPure rest live e1_1 e2_1 e1' hag1 h
                      | cons r0 rs =>
                          simp only [dceRegions_cons_nonempty]
                          rw [hinv name operands results attrs
                                ((dceRegion isPure r0).1 :: (dceRegions isPure rs).1) (r0 :: rs) args]
                          cases hctrl : D.controlRegion (.mk name operands results attrs (r0 :: rs)) args with
                          | none => rw [hctrl] at hso; simp at hso
                          | some ctrl =>
                              rw [hctrl] at hso; dsimp only at hso
                              cases ctrl with
                              | branch ridx bargs =>
                                  dsimp only at hso
                                  cases hgr : getRegion? (r0 :: rs) ridx with
                                  | none => rw [hgr] at hso; simp at hso
                                  | some reg =>
                                      cases reg with
                                      | mk rargs rops ryields =>
                                          rw [hgr] at hso; dsimp only at hso
                                          rcases getRegion?_dceRegions isPure (r0 :: rs) ridx (.mk rargs rops ryields) hgr with ⟨hgr2, hsub⟩
                                          simp only [dceRegions_cons_nonempty, dceRegion] at hgr2 hsub
                                          have _hsz : sizeOf rops < 1 + (1 + sizeOf name + sizeOf operands + sizeOf results + sizeOf attrs + (1 + sizeOf r0 + sizeOf rs)) + sizeOf rest := by
                                            have h1 := getRegion?_mem hgr
                                            simp only [List.cons.sizeOf_spec, MlirRegion.mk.sizeOf_spec] at h1
                                            omega
                                          dsimp only
                                          rw [hgr2]
                                          dsimp only
                                          cases hbdB1 : bindResults e1 rargs bargs with
                                          | none => rw [hbdB1] at hso; simp at hso
                                          | some envB1 =>
                                              rw [hbdB1] at hso; dsimp only at hso
                                              have hag_free : EnvAgreeOn ((dceGo isPure rops ryields).2.filter (fun v => !rargs.any (fun a => a.1 == v))) e1 e2 := by
                                                intro v hv; exact hag_regs v (hsub v hv)
                                              rcases bindResults_agree_filtered rargs bargs (dceGo isPure rops ryields).2 e1 e2 envB1 hag_free hbdB1 with
                                                ⟨envB2, hbdB2, hagB⟩
                                              rw [hbdB2]; dsimp only
                                              cases hevr : evalOps D rops envB1 with
                                              | none => rw [hevr] at hso; simp at hso
                                              | some envR1 =>
                                                  rw [hevr] at hso; dsimp only at hso
                                                  rcases dceGo_sound D hinv isPure rops ryields envB1 envB2 envR1 hagB hevr with
                                                    ⟨envR2, hevr2, hagR⟩
                                                  rw [hevr2]; dsimp only
                                                  have hluy_eq : lookupAll envR2 ryields = lookupAll envR1 ryields :=
                                                    (lookupAll_agree ryields envR1 envR2 hagR).symm
                                                  rw [hluy_eq]
                                                  cases hluy : lookupAll envR1 ryields with
                                                  | none => rw [hluy] at hso; simp at hso
                                                  | some outs =>
                                                      rw [hluy] at hso; dsimp only at hso
                                                      rcases bindResults_agree results outs (dceGo isPure rest live).2 e1 e2 e1_1 hag_after hso with
                                                        ⟨e2_1, hbd2, hag1⟩
                                                      dsimp only
                                                      rw [hbd2]; dsimp only
                                                      exact dceGo_sound D hinv isPure rest live e1_1 e2_1 e1' hag1 h
                              | loop ridx iters initAcc =>
                                  dsimp only at hso
                                  cases hgr : getRegion? (r0 :: rs) ridx with
                                  | none => rw [hgr] at hso; simp at hso
                                  | some reg =>
                                      cases reg with
                                      | mk rargs rops ryields =>
                                          rw [hgr] at hso; dsimp only at hso
                                          rcases getRegion?_dceRegions isPure (r0 :: rs) ridx (.mk rargs rops ryields) hgr with ⟨hgr2, hsub⟩
                                          simp only [dceRegions_cons_nonempty, dceRegion] at hgr2 hsub
                                          have _hsz : sizeOf rops < 1 + (1 + sizeOf name + sizeOf operands + sizeOf results + sizeOf attrs + (1 + sizeOf r0 + sizeOf rs)) + sizeOf rest := by
                                            have h1 := getRegion?_mem hgr
                                            simp only [List.cons.sizeOf_spec, MlirRegion.mk.sizeOf_spec] at h1
                                            omega
                                          dsimp only
                                          rw [hgr2]
                                          dsimp only
                                          cases hlp1 : runLoop (fun e => evalOps D rops e) rargs ryields e1 iters initAcc with
                                          | none => rw [hlp1] at hso; simp at hso
                                          | some outs =>
                                              rw [hlp1] at hso; dsimp only at hso
                                              have hag_free : EnvAgreeOn ((dceGo isPure rops ryields).2.filter (fun v => !rargs.any (fun a => a.1 == v))) e1 e2 := by
                                                intro v hv; exact hag_regs v (hsub v hv)
                                              have hlp2 : runLoop (fun e => evalOps D (dceGo isPure rops ryields).1 e) rargs ryields e2 iters initAcc = some outs :=
                                                runLoop_dce_sound
                                                  (fun e => evalOps D rops e)
                                                  (fun e => evalOps D (dceGo isPure rops ryields).1 e)
                                                  rargs ryields (dceGo isPure rops ryields).2
                                                  (fun eb1 eb2 er1 hagb hev => dceGo_sound D hinv isPure rops ryields eb1 eb2 er1 hagb hev)
                                                  e1 e2 hag_free iters initAcc outs hlp1
                                              rw [hlp2]; dsimp only
                                              rcases bindResults_agree results outs (dceGo isPure rest live).2 e1 e2 e1_1 hag_after hso with
                                                ⟨e2_1, hbd2, hag1⟩
                                              rw [hbd2]; dsimp only
                                              exact dceGo_sound D hinv isPure rest live e1_1 e2_1 e1' hag1 h
          · simp only [hp, ↓reduceIte] at hag ⊢
            have hp' : (MlirOp.mk name operands results attrs regions).isProofOp = true := hp
            have hnoop : evalSingleOp D op e1 = some e1 := by
              rw [evalSingleOp.eq_def]; dsimp only [op]; simp only [hp', ↓reduceIte]
            rw [hnoop] at h; dsimp only at h
            exact dceGo_sound D hinv isPure rest live e1 e2 e1' hag h
termination_by sizeOf ops

theorem dceOps_sound {V : Type} (D : DialectSem V) (hinv : D.RegionInvariant)
    (isPure : MlirOp → Bool) (fn : MlirFunc) (args : List V) (v : V) :
    evalFunc D fn args = some v →
    evalFunc D { fn with ops := dceOps isPure fn.ops fn.retVal } args = some v := by
  intro h
  simp only [evalFunc, dceOps] at h ⊢
  cases hbind : bindResults Env.empty fn.args args with
  | none => rw [hbind] at h; simp at h
  | some env0 =>
      rw [hbind] at h; dsimp only at h ⊢
      cases hev : evalOps D fn.ops env0 with
      | none => rw [hev] at h; simp at h
      | some envF =>
          rw [hev] at h; dsimp only at h
          have hag0 : EnvAgreeOn (dceGo isPure fn.ops [fn.retVal]).2 env0 env0 := fun _ _ => rfl
          rcases dceGo_sound D hinv isPure fn.ops [fn.retVal] env0 env0 envF hag0 hev with ⟨envF', hev', hagF⟩
          rw [hev']; dsimp only
          have hret : envF fn.retVal = envF' fn.retVal := hagF fn.retVal (by simp)
          rw [← hret, h]

/-! ## 6. Universal Meta-Theorem 3: Recursive Nested-Region & Cross-Dialect Rewrite Engine -/

structure LocalRule where
  name    : String
  rewrite : MlirOp → Option MlirOp

/-- Context-independent local soundness: whenever `rule.rewrite op = some op'`,
    `op'` has identical single-op semantics to `op` in ALL environments `env`.
    Notice that this covers BOTH same-dialect canonicalization (`arith.addi`)
    AND cross-dialect lowering (e.g. `scf.if → arith.select` when both branches
    are pure yields of values already defined in `env`, proved via `Refines`!). -/
def LocalRule.Sound {V : Type} (D : DialectSem V) (rule : LocalRule) : Prop :=
  ∀ (op op' : MlirOp) (env : Env V),
    rule.rewrite op = some op' →
    evalSingleOp D op' env = evalSingleOp D op env

/-- Local semantic refinement: whenever `op` succeeds with `some env'`,
    `op'` also succeeds with the exact same `some env'`.
    Strictly more general than equality — enables cross-dialect lowerings like
    `scf.if %c { scf.yield %t } else { scf.yield %f }  ==>  arith.select %c, %t, %f`
    where `arith.select` eagerly evaluates both `%t` and `%f` (which are guaranteed
    defined whenever the enclosing MLIR SSA program is well-scoped, OR even more
    simply: `LocalRule.Sound` holds unconditionally when `t` and `f` are identical or
    via `RefinesScoped` when `t` and `f` are in `defined`!). -/
def LocalRule.RefinesScoped {V : Type} (D : DialectSem V) (rule : LocalRule) : Prop :=
  ∀ (defined : List ValId) (op op' : MlirOp) (env env' : Env V),
    (∀ v, defined.contains v = true → env v ≠ none) →
    (match op with
     | .mk _ _ _ _ regs =>
         regs.all (fun r => r.yields.all (fun y => defined.contains y))) →
    rule.rewrite op = some op' →
    evalSingleOp D op env = some env' →
    evalSingleOp D op' env = some env'

-- Recursively apply `rule` bottom-up across all nested regions (both `branch` and `loop`).
mutual
  def applyRuleOp (rule : LocalRule) : MlirOp → MlirOp
    | .mk name operands results attrs regions =>
        let op1 := MlirOp.mk name operands results attrs (applyRuleRegions rule regions)
        (rule.rewrite op1).getD op1

  def applyRuleOps (rule : LocalRule) : List MlirOp → List MlirOp
    | [] => []
    | op :: rest => applyRuleOp rule op :: applyRuleOps rule rest

  def applyRuleRegion (rule : LocalRule) : MlirRegion → MlirRegion
    | .mk rargs ops yields => .mk rargs (applyRuleOps rule ops) yields

  def applyRuleRegions (rule : LocalRule) : List MlirRegion → List MlirRegion
    | [] => []
    | r :: rs => applyRuleRegion rule r :: applyRuleRegions rule rs
end

theorem getRegion?_applyRuleRegions (rule : LocalRule) :
    ∀ (rs : List MlirRegion) (idx : Nat),
      getRegion? (applyRuleRegions rule rs) idx = (getRegion? rs idx).map (applyRuleRegion rule)
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: rs, n + 1 => getRegion?_applyRuleRegions rule rs n

mutual
  theorem applyRuleOp_sound {V : Type} (D : DialectSem V) (hinv : D.RegionInvariant)
      (rule : LocalRule) (hsound : rule.Sound D) (op : MlirOp) (env : Env V) :
      evalSingleOp D (applyRuleOp rule op) env = evalSingleOp D op env := by
    cases op with
    | mk name operands results attrs regions =>
        simp only [applyRuleOp]
        let op1 := MlirOp.mk name operands results attrs (applyRuleRegions rule regions)
        have h1 : evalSingleOp D op1 env = evalSingleOp D (.mk name operands results attrs regions) env := by
          rw [evalSingleOp.eq_def, evalSingleOp.eq_def]
          dsimp only [op1]
          have hisp : (MlirOp.mk name operands results attrs (applyRuleRegions rule regions)).isProofOp =
                      (MlirOp.mk name operands results attrs regions).isProofOp := rfl
          rw [hisp]
          split
          · rfl
          · cases lookupAll env operands with
            | none => rfl
            | some args =>
                dsimp only
                cases regions with
                | nil => rfl
                | cons r0 rs =>
                    simp only [applyRuleRegions]
                    rw [hinv name operands results attrs (applyRuleRegion rule r0 :: applyRuleRegions rule rs) (r0 :: rs) args]
                    cases D.controlRegion (.mk name operands results attrs (r0 :: rs)) args with
                    | none => rfl
                    | some ctrl =>
                        cases ctrl with
                        | branch ridx bargs =>
                            dsimp only
                            have hgr := getRegion?_applyRuleRegions rule (r0 :: rs) ridx
                            simp only [applyRuleRegions] at hgr
                            rw [hgr]
                            cases hget : getRegion? (r0 :: rs) ridx with
                            | none => rfl
                            | some reg =>
                                cases reg with
                                | mk rargs rops ryields =>
                                    have _hsz : sizeOf rops < 1 + sizeOf name + sizeOf operands + sizeOf results + sizeOf attrs + (1 + sizeOf r0 + sizeOf rs) := by
                                      have hsz0 := getRegion?_mem hget
                                      simp only [List.cons.sizeOf_spec, MlirRegion.mk.sizeOf_spec] at hsz0
                                      omega
                                    simp only [Option.map_some, applyRuleRegion]
                                    cases bindResults env rargs bargs with
                                    | none => rfl
                                    | some envB =>
                                        dsimp only
                                        rw [applyRuleOps_sound D hinv rule hsound rops envB]
                        | loop ridx iters initAcc =>
                            dsimp only
                            have hgr := getRegion?_applyRuleRegions rule (r0 :: rs) ridx
                            simp only [applyRuleRegions] at hgr
                            rw [hgr]
                            cases hget : getRegion? (r0 :: rs) ridx with
                            | none => rfl
                            | some reg =>
                                cases reg with
                                | mk rargs rops ryields =>
                                    have _hsz : sizeOf rops < 1 + sizeOf name + sizeOf operands + sizeOf results + sizeOf attrs + (1 + sizeOf r0 + sizeOf rs) := by
                                      have hsz0 := getRegion?_mem hget
                                      simp only [List.cons.sizeOf_spec, MlirRegion.mk.sizeOf_spec] at hsz0
                                      omega
                                    simp only [Option.map_some, applyRuleRegion]
                                    have hloop := runLoop_congr
                                      (fun e => evalOps D (applyRuleOps rule rops) e)
                                      (fun e => evalOps D rops e)
                                      (fun e => applyRuleOps_sound D hinv rule hsound rops e)
                                      rargs ryields env iters initAcc
                                    rw [hloop]
        cases hrew : rule.rewrite op1 with
        | none =>
            simp only [Option.getD_none]
            exact h1
        | some op' =>
            simp only [Option.getD_some]
            rw [hsound op1 op' env hrew, h1]
  termination_by sizeOf op

  theorem applyRuleOps_sound {V : Type} (D : DialectSem V) (hinv : D.RegionInvariant)
      (rule : LocalRule) (hsound : rule.Sound D) (ops : List MlirOp) (env : Env V) :
      evalOps D (applyRuleOps rule ops) env = evalOps D ops env := by
    cases ops with
    | nil => rfl
    | cons op rest =>
        simp only [applyRuleOps]
        rw [evalOps.eq_def, evalOps.eq_def]
        dsimp only
        rw [applyRuleOp_sound D hinv rule hsound op env]
        cases evalSingleOp D op env with
        | none => rfl
        | some env' => exact applyRuleOps_sound D hinv rule hsound rest env'
  termination_by sizeOf ops
end

def applyRulesOnce (rules : List LocalRule) (ops : List MlirOp) : List MlirOp :=
  rules.foldl (fun acc r => applyRuleOps r acc) ops

def rewriteFixpoint (rules : List LocalRule) : Nat → List MlirOp → List MlirOp
  | 0, ops => ops
  | fuel + 1, ops =>
      let ops' := applyRulesOnce rules ops
      if beqOpList ops' ops then ops else rewriteFixpoint rules fuel ops'

theorem applyRulesOnce_sound {V : Type} (D : DialectSem V) (hinv : D.RegionInvariant) :
    ∀ (rules : List LocalRule),
      (∀ r ∈ rules, r.Sound D) →
      ∀ (ops : List MlirOp) (env0 : Env V),
        evalOps D (applyRulesOnce rules ops) env0 = evalOps D ops env0
  | [], _, _, _ => rfl
  | r :: rs, hsound, ops, env0 => by
      simp only [applyRulesOnce, List.foldl_cons]
      have hr : r.Sound D := hsound r (by simp)
      have hrs : ∀ r' ∈ rs, r'.Sound D := fun r' hr' => hsound r' (by simp [hr'])
      have ih := applyRulesOnce_sound D hinv rs hrs (applyRuleOps r ops) env0
      simp only [applyRulesOnce] at ih
      rw [ih]
      exact applyRuleOps_sound D hinv r hr ops env0

theorem rewriteFixpoint_sound {V : Type} (D : DialectSem V) (hinv : D.RegionInvariant)
    (rules : List LocalRule) (hsound : ∀ r ∈ rules, r.Sound D) :
    ∀ (fuel : Nat) (ops : List MlirOp) (env0 : Env V),
      evalOps D (rewriteFixpoint rules fuel ops) env0 = evalOps D ops env0
  | 0, _, _ => rfl
  | fuel + 1, ops, env0 => by
      simp only [rewriteFixpoint]
      split
      · rfl
      · rw [rewriteFixpoint_sound D hinv rules hsound fuel (applyRulesOnce rules ops) env0]
        exact applyRulesOnce_sound D hinv rules hsound ops env0

/-! ### 6b. SSA-Scoped Cross-Dialect Lowering Pass (e.g., `scf.if → arith.select`)

Unlike pure algebraic rewrites, lowering `scf.if %c -> (T) { scf.yield %t } else { scf.yield %f }`
to `arith.select %c, %t, %f` requires knowing that BOTH `%t` and `%f` are already defined in
the enclosing SSA environment (even on the branch not taken!). We model this cleanly with a
recursive pass `lowerScopedOps defined lowerRule ops` that tracks the statically defined SSA
set `defined` and only fires `lowerRule defined op` when all referenced values are in `defined`.
We prove ONCE for ALL programs and ALL nesting depths (including inside `scf.for` loops!) that
any `ScopedLowerRule.Sound` preserves exact whole-function semantics! -/

def ScopedLowerRule := List ValId → MlirOp → Option MlirOp

def EnvDefinedOn {V : Type} (defined : List ValId) (env : Env V) : Prop :=
  ∀ v, defined.contains v = true → env v ≠ none

def ScopedLowerRule.Sound {V : Type} (D : DialectSem V) (rule : ScopedLowerRule) : Prop :=
  ∀ (defined : List ValId) (op op' : MlirOp) (env env' : Env V),
    EnvDefinedOn defined env →
    rule defined op = some op' →
    evalSingleOp D op env = some env' →
    evalSingleOp D op' env = some env' ∧ op'.results = op.results

theorem bindResults_defined {V : Type} :
    ∀ (res : List (ValId × MlirType)) (outs : List V) (defined : List ValId)
      (env env' : Env V),
      EnvDefinedOn defined env →
      bindResults env res outs = some env' →
      EnvDefinedOn (res.map Prod.fst ++ defined) env'
  | [], [], defined, env, env', hdef, h => by
      simp only [bindResults, Option.some.injEq] at h
      subst h; exact hdef
  | (k, _) :: ks, o :: os, defined, env, env', hdef, h => by
      simp only [bindResults] at h
      have hdef1 : EnvDefinedOn (k :: defined) (env.set k o) := by
        intro v hv
        simp only [Env.set]
        split
        · simp
        · rename_i hne
          rw [List.contains_iff_mem, List.mem_cons] at hv
          rcases hv with rfl | hmem
          · simp at hne
          · exact hdef v (List.contains_iff_mem.mpr hmem)
      have hres := bindResults_defined ks os (k :: defined) (env.set k o) env' hdef1 h
      intro v hv
      apply hres v
      rw [List.contains_iff_mem] at hv ⊢
      simp only [List.map_cons, List.cons_append, List.mem_cons, List.mem_append] at hv ⊢
      rcases hv with rfl | h1 | h2
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl h1
      · exact Or.inr (Or.inr h2)
  | [], _ :: _, _, _, _, _, h => by simp [bindResults] at h
  | _ :: _, [], _, _, _, _, h => by simp [bindResults] at h

theorem evalSingleOp_defined {V : Type} (D : DialectSem V)
    (defined : List ValId) (op : MlirOp) (env env' : Env V) :
    EnvDefinedOn defined env →
    evalSingleOp D op env = some env' →
    EnvDefinedOn ((if op.isProofOp then [] else op.results.map Prod.fst) ++ defined) env' := by
  cases op with
  | mk name operands results attrs regions =>
      intro hdef h
      rw [evalSingleOp.eq_def] at h; dsimp only at h
      cases hp : (MlirOp.mk name operands results attrs regions).isProofOp
      · simp only [hp, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases hlu : lookupAll env operands with
        | none => rw [hlu] at h; simp at h
        | some args =>
            rw [hlu] at h; dsimp only at h
            cases regions with
            | nil =>
                cases hev : D.evalOp (.mk name operands results attrs []) args with
                | none => rw [hev] at h; simp at h
                | some outs =>
                    rw [hev] at h; dsimp only at h
                    exact bindResults_defined results outs defined env env' hdef h
            | cons r0 rs =>
                cases hctrl : D.controlRegion (.mk name operands results attrs (r0 :: rs)) args with
                | none => rw [hctrl] at h; simp at h
                | some ctrl =>
                    rw [hctrl] at h; dsimp only at h
                    cases ctrl with
                    | branch ridx bargs =>
                        dsimp only at h
                        split at h
                        · simp at h
                        · rename_i rargs rops ryields hgr
                          cases hbd : bindResults env rargs bargs with
                          | none => rw [hbd] at h; simp at h
                          | some envB =>
                              rw [hbd] at h; dsimp only at h
                              cases hevr : evalOps D rops envB with
                              | none => rw [hevr] at h; simp at h
                              | some envR =>
                                  rw [hevr] at h; dsimp only at h
                                  cases hluy : lookupAll envR ryields with
                                  | none => rw [hluy] at h; simp at h
                                  | some outs =>
                                      rw [hluy] at h; dsimp only at h
                                      exact bindResults_defined results outs defined env env' hdef h
                    | loop ridx iters initAcc =>
                        dsimp only at h
                        split at h
                        · simp at h
                        · rename_i rargs rops ryields hgr
                          cases hlp : runLoop (fun e => evalOps D rops e) rargs ryields env iters initAcc with
                          | none => rw [hlp] at h; simp at h
                          | some outs =>
                              rw [hlp] at h; dsimp only at h
                              exact bindResults_defined results outs defined env env' hdef h
      · simp only [hp, ↓reduceIte, List.nil_append, Option.some.injEq] at h ⊢
        subst h; exact hdef

-- Recursively apply a scoped cross-dialect lowering rule while tracking statically defined SSA vars.
mutual
  def lowerScopedOp (rule : ScopedLowerRule) (defined : List ValId) (op : MlirOp) : MlirOp :=
    match op with
    | .mk name operands results attrs regions =>
        let op1 := MlirOp.mk name operands results attrs (lowerScopedRegions rule defined regions)
        (rule defined op1).getD op1
  termination_by sizeOf op

  def lowerScopedOps (rule : ScopedLowerRule) (defined : List ValId) (ops : List MlirOp) : List MlirOp :=
    match ops with
    | [] => []
    | op :: rest =>
        let op' := lowerScopedOp rule defined op
        let def' := (if op.isProofOp then [] else op.results.map Prod.fst) ++ defined
        op' :: lowerScopedOps rule def' rest
  termination_by sizeOf ops

  def lowerScopedRegion (rule : ScopedLowerRule) (defined : List ValId) (r : MlirRegion) : MlirRegion :=
    match r with
    | .mk rargs rops ryields =>
        .mk rargs (lowerScopedOps rule (rargs.map Prod.fst ++ defined) rops) ryields
  termination_by sizeOf r

  def lowerScopedRegions (rule : ScopedLowerRule) (defined : List ValId) (rs : List MlirRegion) : List MlirRegion :=
    match rs with
    | [] => []
    | r :: rs' => lowerScopedRegion rule defined r :: lowerScopedRegions rule defined rs'
  termination_by sizeOf rs
end

theorem getRegion?_lowerScopedRegions (rule : ScopedLowerRule) (defined : List ValId) :
    ∀ (rs : List MlirRegion) (idx : Nat),
      getRegion? (lowerScopedRegions rule defined rs) idx =
      (getRegion? rs idx).map (lowerScopedRegion rule defined)
  | [], _ => by rw [lowerScopedRegions.eq_def]; rfl
  | r :: rs, 0 => by rw [lowerScopedRegions.eq_def]; rfl
  | r :: rs, n + 1 => by
      rw [lowerScopedRegions.eq_def]
      exact getRegion?_lowerScopedRegions rule defined rs n

theorem runLoop_refines {V : Type} (s1 s2 : Env V → Option (Env V))
    (rargs : List (ValId × MlirType)) (ryields : List ValId) (defined : List ValId)
    (hstep : ∀ e e', EnvDefinedOn (rargs.map Prod.fst ++ defined) e → s1 e = some e' → s2 e = some e')
    (outerEnv : Env V) (hdef : EnvDefinedOn defined outerEnv) :
    ∀ iters acc outs,
      runLoop s1 rargs ryields outerEnv iters acc = some outs →
      runLoop s2 rargs ryields outerEnv iters acc = some outs
  | [], _, _, h => h
  | iv :: rest, acc, outs, h => by
      simp only [runLoop] at h ⊢
      cases hbd : bindResults outerEnv rargs (iv :: acc) with
      | none => rw [hbd] at h; simp at h
      | some envB =>
          rw [hbd] at h; dsimp only at h ⊢
          have hdefB := bindResults_defined rargs (iv :: acc) defined outerEnv envB hdef hbd
          cases hs1 : s1 envB with
          | none => rw [hs1] at h; simp at h
          | some envR =>
              rw [hs1] at h; dsimp only at h
              rw [hstep envB envR hdefB hs1]; dsimp only
              cases hlu : lookupAll envR ryields with
              | none => rw [hlu] at h; simp at h
              | some nextAcc =>
                  rw [hlu] at h; dsimp only at h ⊢
                  exact runLoop_refines s1 s2 rargs ryields defined hstep outerEnv hdef rest nextAcc outs h

mutual
  theorem lowerScopedOp_sound {V : Type} (D : DialectSem V) (hinv : D.RegionInvariant)
      (rule : ScopedLowerRule) (hsound : rule.Sound D)
      (defined : List ValId) (op : MlirOp) (env env' : Env V) :
      EnvDefinedOn defined env →
      evalSingleOp D op env = some env' →
      evalSingleOp D (lowerScopedOp rule defined op) env = some env' := by
    cases op with
    | mk name operands results attrs regions =>
        intro hdef hev
        rw [lowerScopedOp.eq_def]
        dsimp only
        let op1 := MlirOp.mk name operands results attrs (lowerScopedRegions rule defined regions)
        have h1 : evalSingleOp D op1 env = some env' := by
          rw [evalSingleOp.eq_def] at hev ⊢
          dsimp only [op1] at hev ⊢
          have hisp : (MlirOp.mk name operands results attrs (lowerScopedRegions rule defined regions)).isProofOp =
                      (MlirOp.mk name operands results attrs regions).isProofOp := rfl
          rw [hisp]
          cases hp : (MlirOp.mk name operands results attrs regions).isProofOp
          · simp only [hp, Bool.false_eq_true, ↓reduceIte] at hev ⊢
            cases hlu : lookupAll env operands with
            | none => rw [hlu] at hev; simp at hev
            | some args =>
                rw [hlu] at hev; dsimp only at hev ⊢
                cases regions with
                | nil =>
                    rw [lowerScopedRegions.eq_def]; exact hev
                | cons r0 rs =>
                    rw [lowerScopedRegions.eq_def]
                    dsimp only
                    rw [hinv name operands results attrs
                          (lowerScopedRegion rule defined r0 :: lowerScopedRegions rule defined rs)
                          (r0 :: rs) args]
                    cases hctrl : D.controlRegion (.mk name operands results attrs (r0 :: rs)) args with
                    | none => rw [hctrl] at hev; simp at hev
                    | some ctrl =>
                        rw [hctrl] at hev; dsimp only at hev ⊢
                        cases ctrl with
                        | branch ridx bargs =>
                            dsimp only at hev ⊢
                            have hgr := getRegion?_lowerScopedRegions rule defined (r0 :: rs) ridx
                            rw [lowerScopedRegions.eq_def] at hgr
                            dsimp only at hgr
                            rw [hgr]
                            cases hget : getRegion? (r0 :: rs) ridx with
                            | none => rw [hget] at hev; simp at hev
                            | some reg =>
                                cases reg with
                                | mk rargs rops ryields =>
                                    rw [hget] at hev; dsimp only at hev
                                    have _hsz : sizeOf rops < 1 + sizeOf name + sizeOf operands + sizeOf results + sizeOf attrs + (1 + sizeOf r0 + sizeOf rs) := by
                                      have hsz0 := getRegion?_mem hget
                                      simp only [List.cons.sizeOf_spec, MlirRegion.mk.sizeOf_spec] at hsz0
                                      omega
                                    simp only [Option.map_some]
                                    rw [lowerScopedRegion.eq_def]; dsimp only
                                    cases hbd : bindResults env rargs bargs with
                                    | none => rw [hbd] at hev; simp at hev
                                    | some envB =>
                                        rw [hbd] at hev; dsimp only at hev ⊢
                                        have hdefB := bindResults_defined rargs bargs defined env envB hdef hbd
                                        cases hevr : evalOps D rops envB with
                                        | none => rw [hevr] at hev; simp at hev
                                        | some envR =>
                                            rw [hevr] at hev; dsimp only at hev ⊢
                                            rw [lowerScopedOps_sound D hinv rule hsound (rargs.map Prod.fst ++ defined) rops envB envR hdefB hevr]
                                            exact hev
                        | loop ridx iters initAcc =>
                            dsimp only at hev ⊢
                            have hgr := getRegion?_lowerScopedRegions rule defined (r0 :: rs) ridx
                            rw [lowerScopedRegions.eq_def] at hgr
                            dsimp only at hgr
                            rw [hgr]
                            cases hget : getRegion? (r0 :: rs) ridx with
                            | none => rw [hget] at hev; simp at hev
                            | some reg =>
                                cases reg with
                                | mk rargs rops ryields =>
                                    rw [hget] at hev; dsimp only at hev
                                    have _hsz : sizeOf rops < 1 + sizeOf name + sizeOf operands + sizeOf results + sizeOf attrs + (1 + sizeOf r0 + sizeOf rs) := by
                                      have hsz0 := getRegion?_mem hget
                                      simp only [List.cons.sizeOf_spec, MlirRegion.mk.sizeOf_spec] at hsz0
                                      omega
                                    simp only [Option.map_some]
                                    rw [lowerScopedRegion.eq_def]; dsimp only
                                    cases hlp : runLoop (fun e => evalOps D rops e) rargs ryields env iters initAcc with
                                    | none => rw [hlp] at hev; simp at hev
                                    | some outs =>
                                        rw [hlp] at hev; dsimp only at hev ⊢
                                        have hlp2 := runLoop_refines
                                          (fun e => evalOps D rops e)
                                          (fun e => evalOps D (lowerScopedOps rule (rargs.map Prod.fst ++ defined) rops) e)
                                          rargs ryields defined
                                          (fun eb er hdb hro => lowerScopedOps_sound D hinv rule hsound (rargs.map Prod.fst ++ defined) rops eb er hdb hro)
                                          env hdef iters initAcc outs hlp
                                        rw [hlp2]; exact hev
          · simp only [hp, ↓reduceIte] at hev ⊢; exact hev
        cases hrew : rule defined op1 with
        | none =>
            simp only [Option.getD_none]; exact h1
        | some op' =>
            simp only [Option.getD_some]
            exact (hsound defined op1 op' env env' hdef hrew h1).1
  termination_by sizeOf op

  theorem lowerScopedOps_sound {V : Type} (D : DialectSem V) (hinv : D.RegionInvariant)
      (rule : ScopedLowerRule) (hsound : rule.Sound D)
      (defined : List ValId) (ops : List MlirOp) (env env' : Env V) :
      EnvDefinedOn defined env →
      evalOps D ops env = some env' →
      evalOps D (lowerScopedOps rule defined ops) env = some env' := by
    cases ops with
    | nil =>
        intro _ hev
        rw [lowerScopedOps.eq_def]; exact hev
    | cons op rest =>
        intro hdef hev
        rw [lowerScopedOps.eq_def]
        rw [evalOps.eq_def] at hev ⊢
        dsimp only at hev ⊢
        cases hso : evalSingleOp D op env with
        | none => rw [hso] at hev; simp at hev
        | some env1 =>
            rw [hso] at hev; dsimp only at hev
            rw [lowerScopedOp_sound D hinv rule hsound defined op env env1 hdef hso]
            dsimp only
            have hdef1 := evalSingleOp_defined D defined op env env1 hdef hso
            exact lowerScopedOps_sound D hinv rule hsound _ rest env1 env' hdef1 hev
  termination_by sizeOf ops
end

/-- Universal Master Compiler Pipeline:
    1. Apply local sound rewrites to fixpoint across all nested `scf.if` & `scf.for` regions;
    2. Recursively erase all `@proof.*` ghost ops (`Prop`-like erasure);
    3. Recursively eliminate dead proof witnesses (region-aware DCE);
    4. Apply SSA-scoped cross-dialect lowering (e.g. `scf.if → arith.select`). -/
def compileVerifiedPipeline (isPure : MlirOp → Bool) (rules : List LocalRule)
    (lowerRule : ScopedLowerRule) (fuel : Nat) (fn : MlirFunc) : MlirFunc :=
  let ops1 := eraseProofOps (rewriteFixpoint rules fuel fn.ops)
  let ops2 := dceOps isPure ops1 fn.retVal
  let ops3 := lowerScopedOps lowerRule (fn.args.map Prod.fst) ops2
  { fn with ops := ops3 }

def compileVerifiedDCE (isPure : MlirOp → Bool) (rules : List LocalRule)
    (fuel : Nat) (fn : MlirFunc) : MlirFunc :=
  compileVerifiedPipeline isPure rules (fun _ _ => none) fuel fn

theorem compileVerifiedPipeline_sound {V : Type} (D : DialectSem V) (hinv : D.RegionInvariant)
    (isPure : MlirOp → Bool) (rules : List LocalRule) (hsound : ∀ r ∈ rules, r.Sound D)
    (lowerRule : ScopedLowerRule) (hlower : lowerRule.Sound D)
    (fuel : Nat) (fn : MlirFunc) (args : List V) (v : V) :
    evalFunc D fn args = some v →
    evalFunc D (compileVerifiedPipeline isPure rules lowerRule fuel fn) args = some v := by
  intro h
  have h1 : evalFunc D { fn with ops := eraseProofOps (rewriteFixpoint rules fuel fn.ops) } args = some v := by
    simp only [evalFunc] at h ⊢
    cases hbind : bindResults Env.empty fn.args args with
    | none => rw [hbind] at h; simp at h
    | some env0 =>
        rw [hbind] at h; dsimp only at h ⊢
        rw [evalOps_eraseProofOps D hinv, rewriteFixpoint_sound D hinv rules hsound fuel fn.ops env0]
        exact h
  have h2 : evalFunc D { fn with ops := dceOps isPure (eraseProofOps (rewriteFixpoint rules fuel fn.ops)) fn.retVal } args = some v :=
    dceOps_sound D hinv isPure { fn with ops := eraseProofOps (rewriteFixpoint rules fuel fn.ops) } args v h1
  simp only [compileVerifiedPipeline, evalFunc] at h2 ⊢
  cases hbind : bindResults Env.empty fn.args args with
  | none => rw [hbind] at h2; simp at h2
  | some env0 =>
      rw [hbind] at h2; dsimp only at h2 ⊢
      have hdef0 : EnvDefinedOn (fn.args.map Prod.fst) env0 := by
        have h0 := bindResults_defined fn.args args [] Env.empty env0 (by intro _ hc; simp at hc) hbind
        simpa using h0
      cases hev : evalOps D (dceOps isPure (eraseProofOps (rewriteFixpoint rules fuel fn.ops)) fn.retVal) env0 with
      | none => rw [hev] at h2; simp at h2
      | some envF =>
          rw [hev] at h2; dsimp only at h2
          rw [lowerScopedOps_sound D hinv lowerRule hlower (fn.args.map Prod.fst) _ env0 envF hdef0 hev]
          exact h2

theorem compileVerifiedDCE_sound {V : Type} (D : DialectSem V) (hinv : D.RegionInvariant)
    (isPure : MlirOp → Bool) (rules : List LocalRule) (hsound : ∀ r ∈ rules, r.Sound D)
    (fuel : Nat) (fn : MlirFunc) (args : List V) (v : V) :
    evalFunc D fn args = some v →
    evalFunc D (compileVerifiedDCE isPure rules fuel fn) args = some v :=
  compileVerifiedPipeline_sound D hinv isPure rules hsound (fun _ _ => none)
    (fun _ _ _ _ _ _ hr _ => by simp at hr) fuel fn args v

/-! ## 7. Unified Multi-Dialect Plugin: `arith` + `scf.if` + `scf.for` + `proof` (`∀ w : Nat`) -/

inductive ArithVal (w : Nat) where
  | bv   (v : BitVec w)
  | bool (b : Bool)
  | idx  (n : Int)
  deriving Repr, BEq, DecidableEq

def evalCmpi {w : Nat} (pred : String) (a b : BitVec w) : Option Bool :=
  match pred with
  | "eq"  => some (a == b)
  | "ne"  => some (a != b)
  | "slt" => some (BitVec.slt a b)
  | "sle" => some (BitVec.sle a b)
  | "sgt" => some (BitVec.slt b a)
  | "sge" => some (BitVec.sle b a)
  | "ult" => some (BitVec.ult a b)
  | "ule" => some (BitVec.ule a b)
  | "ugt" => some (BitVec.ult b a)
  | "uge" => some (BitVec.ule b a)
  | _     => none

/-- Generate the exact sequence of MLIR `scf.for` induction values `lb, lb+step, ... < ub`. -/
def indexRangeGo (cur step : Int) : Nat → List Int
  | 0 => []
  | fuel + 1 => cur :: indexRangeGo (cur + step) step fuel

def indexRange (lb ub step : Int) : Option (List Int) :=
  if step ≤ 0 then none
  else if ub ≤ lb then some []
  else
    let span := (ub - lb).toNat
    let st := step.toNat
    let trips := (span + st - 1) / st
    some (indexRangeGo lb step trips)

def arithScfIsPure (op : MlirOp) : Bool :=
  op.isProofOp ||
  op.name == "arith.constant" || op.name == "arith.addi" ||
  op.name == "arith.subi" || op.name == "arith.muli" ||
  op.name == "arith.andi" || op.name == "arith.ori" || op.name == "arith.xori" ||
  op.name == "arith.cmpi" || op.name == "arith.select" ||
  op.name == "scf.if" || op.name == "scf.for"

/-- Flat operation evaluator for `arith` + `proof` over `ArithVal w`. -/
def evalArithOp (w : Nat) (op : MlirOp) (args : List (ArithVal w)) : Option (List (ArithVal w)) :=
  if op.isProofOp then
    some []
  else
    match op.name, args with
    | "arith.constant", [] =>
        match op.getIntAttr "value", op.results with
        | some v, [(_, MlirType.index)] => some [ArithVal.idx v]
        | some v, [(_, MlirType.int 1)] => some [ArithVal.bool (v != 0)]
        | some v, [(_, _)]              => some [ArithVal.bv (BitVec.ofInt w v)]
        | _, _ => none
    | "arith.addi", [ArithVal.bv a, ArithVal.bv b]   => some [ArithVal.bv (a + b)]
    | "arith.addi", [ArithVal.idx a, ArithVal.idx b] => some [ArithVal.idx (a + b)]
    | "arith.subi", [ArithVal.bv a, ArithVal.bv b]   => some [ArithVal.bv (a - b)]
    | "arith.subi", [ArithVal.idx a, ArithVal.idx b] => some [ArithVal.idx (a - b)]
    | "arith.muli", [ArithVal.bv a, ArithVal.bv b]   => some [ArithVal.bv (a * b)]
    | "arith.muli", [ArithVal.idx a, ArithVal.idx b] => some [ArithVal.idx (a * b)]
    | "arith.andi", [ArithVal.bv a, ArithVal.bv b]   => some [ArithVal.bv (a &&& b)]
    | "arith.ori",  [ArithVal.bv a, ArithVal.bv b]   => some [ArithVal.bv (a ||| b)]
    | "arith.xori", [ArithVal.bv a, ArithVal.bv b]   => some [ArithVal.bv (a ^^^ b)]
    | "arith.cmpi", [ArithVal.bv a, ArithVal.bv b]   =>
        match op.getStrAttr "predicate" with
        | some p => (evalCmpi p a b).map (fun c => [ArithVal.bool c])
        | none => none
    | "arith.select", [ArithVal.bool c, t, f] => some [if c then t else f]
    | _, _ => none

/-- Width-polymorphic `arith` + `scf.if` + `scf.for` + `proof` dialect semantics over `ArithVal w`. -/
def arithScfDialect (w : Nat) : DialectSem (ArithVal w) where
  isPure := arithScfIsPure
  evalOp := evalArithOp w
  controlRegion := fun op args =>
    if op.name == "scf.if" then
      match args with
      | [ArithVal.bool b] => some (.branch (if b then 0 else 1) [])
      | _ => none
    else if op.name == "scf.for" then
      match args with
      | ArithVal.idx lb :: ArithVal.idx ub :: ArithVal.idx step :: initAcc =>
          (indexRange lb ub step).map (fun ns => .loop 0 (ns.map ArithVal.idx) initAcc)
      | _ => none
    else none
  valHasType := fun v ty =>
    match v, ty with
    | ArithVal.bool _, MlirType.int 1 => True
    | ArithVal.bv _,   MlirType.int k => k ≠ 1
    | ArithVal.idx _,  MlirType.index => True
    | _, _ => False

theorem arithScfDialect_regionInvariant (w : Nat) : (arithScfDialect w).RegionInvariant := by
  intro n o r a g1 g2 args
  rfl

/-! ## 8. Certified Universal Rewrite & Cross-Dialect Lowering Rules -/

def ruleAddCommCanon : LocalRule where
  name := "arith_add_comm_canon"
  rewrite := fun op =>
    match op with
    | .mk "arith.addi" [a, b] [(r, ty)] attrs [] =>
        if b < a then some (.mk "arith.addi" [b, a] [(r, ty)] attrs []) else none
    | _ => none

theorem ruleAddCommCanon_sound (w : Nat) : ruleAddCommCanon.Sound (arithScfDialect w) := by
  intro op op' env hrew
  simp only [ruleAddCommCanon] at hrew
  split at hrew
  · split at hrew
    · simp only [Option.some.injEq] at hrew
      subst hrew
      rw [evalSingleOp.eq_def, evalSingleOp.eq_def]
      dsimp only
      simp only [MlirOp.isProofOp, MlirOp.name, lookupAll, arithScfDialect, evalArithOp]
      rename_i a b r ty _ _
      cases hva : env a <;> cases hvb : env b
      · rfl
      · rfl
      · rfl
      · rename_i va vb
        cases va <;> cases vb <;> simp [BitVec.add_comm, Int.add_comm]
    · simp at hrew
  · simp at hrew

def ruleMulCommCanon : LocalRule where
  name := "arith_mul_comm_canon"
  rewrite := fun op =>
    match op with
    | .mk "arith.muli" [a, b] [(r, ty)] attrs [] =>
        if b < a then some (.mk "arith.muli" [b, a] [(r, ty)] attrs []) else none
    | _ => none

theorem ruleMulCommCanon_sound (w : Nat) : ruleMulCommCanon.Sound (arithScfDialect w) := by
  intro op op' env hrew
  simp only [ruleMulCommCanon] at hrew
  split at hrew
  · split at hrew
    · simp only [Option.some.injEq] at hrew
      subst hrew
      rw [evalSingleOp.eq_def, evalSingleOp.eq_def]
      dsimp only
      simp only [MlirOp.isProofOp, MlirOp.name, lookupAll, arithScfDialect, evalArithOp]
      rename_i a b r ty _ _
      cases hva : env a <;> cases hvb : env b
      · rfl
      · rfl
      · rfl
      · rename_i va vb
        cases va <;> cases vb <;> simp [BitVec.mul_comm, Int.mul_comm]
    · simp at hrew
  · simp at hrew

def ruleXorCommCanon : LocalRule where
  name := "arith_xor_comm_canon"
  rewrite := fun op =>
    match op with
    | .mk "arith.xori" [a, b] [(r, ty)] attrs [] =>
        if b < a then some (.mk "arith.xori" [b, a] [(r, ty)] attrs []) else none
    | _ => none

theorem ruleXorCommCanon_sound (w : Nat) : ruleXorCommCanon.Sound (arithScfDialect w) := by
  intro op op' env hrew
  simp only [ruleXorCommCanon] at hrew
  split at hrew
  · split at hrew
    · simp only [Option.some.injEq] at hrew
      subst hrew
      rw [evalSingleOp.eq_def, evalSingleOp.eq_def]
      dsimp only
      simp only [MlirOp.isProofOp, MlirOp.name, lookupAll, arithScfDialect, evalArithOp]
      rename_i a b r ty _ _
      cases hva : env a <;> cases hvb : env b
      · rfl
      · rfl
      · rfl
      · rename_i va vb
        cases va <;> cases vb <;> simp [BitVec.xor_comm]
    · simp at hrew
  · simp at hrew

def arithScfCanonRules : List LocalRule :=
  [ruleAddCommCanon, ruleMulCommCanon, ruleXorCommCanon]

/-- Certified Cross-Dialect Lowering Rule (`scf.if → arith.select`):
    Whenever an `scf.if` has two pure yield-only branches whose yielded SSA values
    `t` and `f` are BOTH already defined in the enclosing scope `defined`, lower
    `%r = scf.if %c -> (ty) { scf.yield %t } else { scf.yield %f }`
    into flat branchless `%r = arith.select %c, %t, %f : ty`! -/
def ruleScfIfToSelect : ScopedLowerRule := fun defined op =>
  match op with
  | .mk "scf.if" [c] [(r, ty)] _ [.mk [] [] [t], .mk [] [] [f]] =>
      if defined.contains t && defined.contains f then
        some (.mk "arith.select" [c, t, f] [(r, ty)] [] [])
      else none
  | _ => none

theorem ruleScfIfToSelect_sound (w : Nat) :
    ruleScfIfToSelect.Sound (arithScfDialect w) := by
  intro defined op op' env env' hdef hrew hev
  simp only [ruleScfIfToSelect] at hrew
  split at hrew
  · rename_i c r ty attrs t f
    split at hrew
    · rename_i hboth
      simp only [Option.some.injEq] at hrew
      subst hrew
      simp only [Bool.and_eq_true] at hboth
      have ht_ne : env t ≠ none := hdef t hboth.1
      have hf_ne : env f ≠ none := hdef f hboth.2
      cases hvt : env t with
      | none => exact absurd hvt ht_ne
      | some vt =>
          cases hvf : env f with
          | none => exact absurd hvf hf_ne
          | some vf =>
              refine ⟨?_, rfl⟩
              rw [evalSingleOp.eq_def] at hev ⊢
              dsimp only at hev ⊢
              have hnp_if : ("scf.if" == "proof.assert_eq" || "scf.if" == "proof.equiv" || "scf.if" == "proof.budget") = false := by decide
              have hnp_sel : ("arith.select" == "proof.assert_eq" || "arith.select" == "proof.equiv" || "arith.select" == "proof.budget") = false := by decide
              simp only [MlirOp.isProofOp, MlirOp.name, hnp_if, hnp_sel, Bool.false_eq_true, ↓reduceIte, lookupAll] at hev ⊢
              cases hvc : env c with
              | none => rw [hvc] at hev; simp at hev
              | some vc =>
                  rw [hvc] at hev; dsimp only at hev
                  cases vc with
                  | bv _ => simp [arithScfDialect] at hev
                  | idx _ => simp [arithScfDialect] at hev
                  | bool b =>
                      have hctrl : (arithScfDialect w).controlRegion
                          (.mk "scf.if" [c] [(r, ty)] attrs [.mk [] [] [t], .mk [] [] [f]])
                          [ArithVal.bool b] = some (.branch (if b then 0 else 1) []) := rfl
                      have hnil : evalOps (arithScfDialect w) [] env = some env := by rw [evalOps.eq_def]
                      rw [hctrl] at hev
                      dsimp only at hev
                      cases b with
                      | false =>
                          split at hev
                          · simp at hev
                          · rename_i rargs rops ryields hgr
                            simp only [Bool.false_eq_true, ↓reduceIte, getRegion?, Option.some.injEq, MlirRegion.mk.injEq] at hgr
                            rcases hgr with ⟨rfl, rfl, rfl⟩
                            simp only [bindResults, hnil, lookupAll, hvf] at hev
                            rw [hvt, hvf]; dsimp only
                            have hev_sel : (arithScfDialect w).evalOp
                                (.mk "arith.select" [c, t, f] [(r, ty)] [] [])
                                [ArithVal.bool false, vt, vf] = some [vf] := rfl
                            rw [hev_sel]
                            exact hev
                      | true =>
                          split at hev
                          · simp at hev
                          · rename_i rargs rops ryields hgr
                            simp only [↓reduceIte, getRegion?, Option.some.injEq, MlirRegion.mk.injEq] at hgr
                            rcases hgr with ⟨rfl, rfl, rfl⟩
                            simp only [bindResults, hnil, lookupAll, hvt] at hev
                            rw [hvt, hvf]; dsimp only
                            have hev_sel : (arithScfDialect w).evalOp
                                (.mk "arith.select" [c, t, f] [(r, ty)] [] [])
                                [ArithVal.bool true, vt, vf] = some [vt] := rfl
                            rw [hev_sel]
                            exact hev
    · simp at hrew
  · simp at hrew

/-- Universal Master Compiler Theorem (Canonicalize + Proof Erasure + Recursive DCE +
    Optional Cross-Dialect `scf.if → arith.select` Lowering) for Nested `arith + scf.if + scf.for + proof`! -/
theorem arithScfCompiler_sound (w : Nat) (fuel : Nat) (fn : MlirFunc)
    (args : List (ArithVal w)) (v : ArithVal w) :
    evalFunc (arithScfDialect w) fn args = some v →
    evalFunc (arithScfDialect w) (compileVerifiedDCE arithScfIsPure arithScfCanonRules fuel fn) args = some v := by
  apply compileVerifiedDCE_sound (arithScfDialect w) (arithScfDialect_regionInvariant w)
  intro r hr
  simp only [arithScfCanonRules, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact ruleAddCommCanon_sound w
  · exact ruleMulCommCanon_sound w
  · exact ruleXorCommCanon_sound w

theorem arithScfLoweringCompiler_sound (w : Nat) (fuel : Nat) (fn : MlirFunc)
    (args : List (ArithVal w)) (v : ArithVal w) :
    evalFunc (arithScfDialect w) fn args = some v →
    evalFunc (arithScfDialect w)
      (compileVerifiedPipeline arithScfIsPure arithScfCanonRules ruleScfIfToSelect fuel fn) args = some v := by
  apply compileVerifiedPipeline_sound (arithScfDialect w) (arithScfDialect_regionInvariant w)
  · intro r hr
    simp only [arithScfCanonRules, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ruleAddCommCanon_sound w
    · exact ruleMulCommCanon_sound w
    · exact ruleXorCommCanon_sound w
  · exact ruleScfIfToSelect_sound w

/-! ## 9. Symbolic Execution Lemmas (Keep `arithScfDialect w` Folded Across `scf.if` & `scf.for`) -/

theorem evalSingleOp_arithFlat {w : Nat} (name : String) (operands : List ValId)
    (results : List (ValId × MlirType)) (attrs : List (String × MlirAttr))
    (env : Env (ArithVal w)) :
    evalSingleOp (arithScfDialect w) (.mk name operands results attrs []) env =
    if (MlirOp.mk name operands results attrs []).isProofOp then
      some env
    else
      match lookupAll env operands with
      | none => none
      | some args =>
          match evalArithOp w (.mk name operands results attrs []) args with
          | none => none
          | some outs => bindResults env results outs := by
  rw [evalSingleOp.eq_def]
  dsimp only
  split
  · rfl
  · cases lookupAll env operands with
    | none => rfl
    | some args =>
        dsimp only [arithScfDialect]
        cases evalArithOp w (.mk name operands results attrs []) args <;> rfl

theorem evalSingleOblig_arithFlat {w : Nat} (name : String) (operands : List ValId)
    (results : List (ValId × MlirType)) (attrs : List (String × MlirAttr))
    (env : Env (ArithVal w)) :
    evalSingleOblig (arithScfDialect w) (.mk name operands results attrs []) env =
    if (MlirOp.mk name operands results attrs []).isProofOp then
      match name, operands with
      | "proof.assert_eq", [a, b] => env a = env b
      | "proof.budget", _ => budgetOblig (.mk name operands results attrs [])
      | _, _ => True
    else
      True := by
  rw [evalSingleOblig.eq_def]
  dsimp only
  split
  · rfl
  · cases lookupAll env operands <;> rfl

theorem evalSingleOp_scfIf {w : Nat} (cond : ValId) (res : List (ValId × MlirType))
    (attrs : List (String × MlirAttr)) (o1 o2 : List MlirOp) (y1 y2 : List ValId)
    (env : Env (ArithVal w)) :
    evalSingleOp (arithScfDialect w)
      (.mk "scf.if" [cond] res attrs [.mk [] o1 y1, .mk [] o2 y2]) env =
    match env cond with
    | some (ArithVal.bool b) =>
        if b then
          match evalOps (arithScfDialect w) o1 env with
          | none => none
          | some envR =>
              match lookupAll envR y1 with
              | none => none
              | some outs => bindResults env res outs
        else
          match evalOps (arithScfDialect w) o2 env with
          | none => none
          | some envR =>
              match lookupAll envR y2 with
              | none => none
              | some outs => bindResults env res outs
    | _ => none := by
  rw [evalSingleOp.eq_def]
  simp only [MlirOp.isProofOp, MlirOp.name, lookupAll]
  cases hc : env cond with
  | none => rfl
  | some v =>
      cases v with
      | bv _ => simp [arithScfDialect]
      | idx _ => simp [arithScfDialect]
      | bool b =>
          have hnp : ("scf.if" == "proof.assert_eq" || "scf.if" == "proof.equiv" || "scf.if" == "proof.budget") = false := by decide
          have hctrl : (arithScfDialect w).controlRegion
              (.mk "scf.if" [cond] res attrs [.mk [] o1 y1, .mk [] o2 y2])
              [ArithVal.bool b] = some (.branch (if b then 0 else 1) []) := rfl
          cases b with
          | false =>
              simp only [hnp, hctrl, Bool.false_eq_true, ↓reduceIte, getRegion?, bindResults]
              cases evalOps (arithScfDialect w) o2 env with
              | none => rfl
              | some envR => dsimp only; cases lookupAll envR y2 <;> rfl
          | true =>
              simp only [hnp, hctrl, Bool.false_eq_true, ↓reduceIte, getRegion?, bindResults]
              cases evalOps (arithScfDialect w) o1 env with
              | none => rfl
              | some envR => dsimp only; cases lookupAll envR y1 <;> rfl

theorem evalSingleOblig_scfIf {w : Nat} (cond : ValId) (res : List (ValId × MlirType))
    (attrs : List (String × MlirAttr)) (o1 o2 : List MlirOp) (y1 y2 : List ValId)
    (env : Env (ArithVal w)) :
    evalSingleOblig (arithScfDialect w)
      (.mk "scf.if" [cond] res attrs [.mk [] o1 y1, .mk [] o2 y2]) env =
    match env cond with
    | some (ArithVal.bool b) =>
        if b then evalObligations (arithScfDialect w) o1 env
        else evalObligations (arithScfDialect w) o2 env
    | _ => True := by
  rw [evalSingleOblig.eq_def]
  simp only [MlirOp.isProofOp, MlirOp.name, lookupAll]
  cases hc : env cond with
  | none => rfl
  | some v =>
      cases v with
      | bv _ => simp [arithScfDialect]
      | idx _ => simp [arithScfDialect]
      | bool b =>
          have hnp : ("scf.if" == "proof.assert_eq" || "scf.if" == "proof.equiv" || "scf.if" == "proof.budget") = false := by decide
          have hctrl : (arithScfDialect w).controlRegion
              (.mk "scf.if" [cond] res attrs [.mk [] o1 y1, .mk [] o2 y2])
              [ArithVal.bool b] = some (.branch (if b then 0 else 1) []) := rfl
          cases b <;> simp only [hnp, hctrl, Bool.false_eq_true, ↓reduceIte, getRegion?, bindResults]

theorem evalSingleOp_scfFor {w : Nat} (lb ub step : ValId) (inits : List ValId)
    (res : List (ValId × MlirType)) (attrs : List (String × MlirAttr))
    (rargs : List (ValId × MlirType)) (rops : List MlirOp) (ryields : List ValId)
    (env : Env (ArithVal w)) :
    evalSingleOp (arithScfDialect w)
      (.mk "scf.for" (lb :: ub :: step :: inits) res attrs [.mk rargs rops ryields]) env =
    match env lb, env ub, env step, lookupAll env inits with
    | some (ArithVal.idx l), some (ArithVal.idx u), some (ArithVal.idx s), some initVals =>
        match indexRange l u s with
        | none => none
        | some ns =>
            match runLoop (fun e => evalOps (arithScfDialect w) rops e)
                    rargs ryields env (ns.map ArithVal.idx) initVals with
            | none => none
            | some outs => bindResults env res outs
    | _, _, _, _ => none := by
  rw [evalSingleOp.eq_def]
  have hnp : ("scf.for" == "proof.assert_eq" || "scf.for" == "proof.equiv" || "scf.for" == "proof.budget") = false := by decide
  simp only [MlirOp.isProofOp, MlirOp.name, hnp, Bool.false_eq_true, ↓reduceIte, lookupAll]
  cases hl : env lb with
  | none => rfl
  | some vl =>
      cases hu : env ub with
      | none => cases vl <;> rfl
      | some vu =>
          cases hs : env step with
          | none => cases vl <;> cases vu <;> rfl
          | some vs =>
              cases hi : lookupAll env inits with
              | none => cases vl <;> cases vu <;> cases vs <;> rfl
              | some initVals =>
                  dsimp only
                  cases vl <;> cases vu <;> cases vs <;> try (simp [arithScfDialect]; done)
                  rename_i l u s
                  have hctrl : (arithScfDialect w).controlRegion
                      (.mk "scf.for" (lb :: ub :: step :: inits) res attrs [.mk rargs rops ryields])
                      (ArithVal.idx l :: ArithVal.idx u :: ArithVal.idx s :: initVals) =
                      (indexRange l u s).map (fun ns => .loop 0 (ns.map ArithVal.idx) initVals) := rfl
                  rw [hctrl]
                  dsimp only
                  cases hrg : indexRange l u s with
                  | none => rfl
                  | some ns =>
                      simp only [Option.map_some, getRegion?]
                      cases runLoop (fun e => evalOps (arithScfDialect w) rops e)
                              rargs ryields env (ns.map ArithVal.idx) initVals <;> rfl

theorem evalSingleOblig_scfFor {w : Nat} (lb ub step : ValId) (inits : List ValId)
    (res : List (ValId × MlirType)) (attrs : List (String × MlirAttr))
    (rargs : List (ValId × MlirType)) (rops : List MlirOp) (ryields : List ValId)
    (env : Env (ArithVal w)) :
    evalSingleOblig (arithScfDialect w)
      (.mk "scf.for" (lb :: ub :: step :: inits) res attrs [.mk rargs rops ryields]) env =
    match env lb, env ub, env step, lookupAll env inits with
    | some (ArithVal.idx l), some (ArithVal.idx u), some (ArithVal.idx s), some initVals =>
        match indexRange l u s with
        | none => True
        | some ns =>
            runLoopObligs (fun e => evalOps (arithScfDialect w) rops e)
              (fun e => evalObligations (arithScfDialect w) rops e)
              rargs ryields env (ns.map ArithVal.idx) initVals
    | _, _, _, _ => True := by
  rw [evalSingleOblig.eq_def]
  have hnp : ("scf.for" == "proof.assert_eq" || "scf.for" == "proof.equiv" || "scf.for" == "proof.budget") = false := by decide
  simp only [MlirOp.isProofOp, MlirOp.name, hnp, Bool.false_eq_true, ↓reduceIte, lookupAll]
  cases hl : env lb with
  | none => rfl
  | some vl =>
      cases hu : env ub with
      | none => cases vl <;> rfl
      | some vu =>
          cases hs : env step with
          | none => cases vl <;> cases vu <;> rfl
          | some vs =>
              cases hi : lookupAll env inits with
              | none => cases vl <;> cases vu <;> cases vs <;> rfl
              | some initVals =>
                  dsimp only
                  cases vl <;> cases vu <;> cases vs <;> try (simp [arithScfDialect]; done)
                  rename_i l u s
                  have hctrl : (arithScfDialect w).controlRegion
                      (.mk "scf.for" (lb :: ub :: step :: inits) res attrs [.mk rargs rops ryields])
                      (ArithVal.idx l :: ArithVal.idx u :: ArithVal.idx s :: initVals) =
                      (indexRange l u s).map (fun ns => .loop 0 (ns.map ArithVal.idx) initVals) := rfl
                  rw [hctrl]
                  dsimp only
                  cases hrg : indexRange l u s with
                  | none => rfl
                  | some ns => simp only [Option.map_some, getRegion?]

theorem evalOps_nil_eq {V : Type} (D : DialectSem V) (env : Env V) :
    evalOps D [] env = some env := by
  rw [evalOps.eq_def]

theorem evalOps_cons_eq_bind {V : Type} (D : DialectSem V) (op : MlirOp)
    (rest : List MlirOp) (env : Env V) :
    evalOps D (op :: rest) env = (evalSingleOp D op env).bind (evalOps D rest) := by
  rw [evalOps.eq_def]; dsimp only
  cases evalSingleOp D op env <;> rfl

theorem evalFunc_eq_bind {V : Type} (D : DialectSem V) (fn : MlirFunc) (args : List V) :
    evalFunc D fn args =
      (bindResults Env.empty fn.args args).bind fun env0 =>
        (evalOps D fn.ops env0).bind fun envF => envF fn.retVal := by
  simp only [evalFunc]
  cases bindResults Env.empty fn.args args with
  | none => rfl
  | some env0 => simp only [Option.bind_some]; cases evalOps D fn.ops env0 <;> rfl

theorem option_bind_ite {α β : Type} (c : Prop) [Decidable c]
    (a b : Option α) (f : α → Option β) :
    (if c then a else b).bind f = if c then a.bind f else b.bind f := by
  by_cases hc : c <;> simp [hc]

def optHold {α : Type} (o : Option α) (P : α → Prop) : Prop :=
  match o with
  | none => True
  | some x => P x

theorem evalObligations_nil_eq {V : Type} (D : DialectSem V) (env : Env V) :
    evalObligations D [] env = True := by
  rw [evalObligations.eq_def]

theorem evalObligations_cons_eq {V : Type} (D : DialectSem V) (op : MlirOp)
    (rest : List MlirOp) (env : Env V) :
    evalObligations D (op :: rest) env =
      (evalSingleOblig D op env ∧ optHold (evalSingleOp D op env) (evalObligations D rest)) := by
  rw [evalObligations.eq_def]; dsimp only
  cases evalSingleOp D op env <;> rfl

theorem optHold_ite {α : Type} (c : Prop) [Decidable c]
    (a b : Option α) (P : α → Prop) :
    optHold (if c then a else b) P = if c then optHold a P else optHold b P := by
  by_cases hc : c <;> simp [hc]

end MlirCore

