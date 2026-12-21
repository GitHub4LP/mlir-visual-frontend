/-!
# Formal IEEE-754 Floating-Point Error-Bound & Exact Tiling Semantics (`formal/FloatSem.lean`)

Pure Lean 4 core (zero external dependencies, 0 `sorry`, 0 warnings).

Provides two complementary formal pillars for floating-point MLIR `linalg`
compilation (`f16`, `bf16`, `f32`, `f64`) over exact dyadic rationals (`Rat`):

1. **Quantitative Higham Forward Error Bounds (`FloatModel u`)**:
   Models finite IEEE-754 arithmetic (`fl(a ⊙ b) = (a ⊙ b)(1 + δ), |δ| ≤ u`)
   without any `fastmath` cheat and proves unconditionally for ALL dimensions
   `m, k, n : Nat` and ALL `u ≥ 0`:
   - `flDotAcc_err` / `flMatMul_zero_err`:
     `|fl(A * B)[i,j] - (A * B)[i,j]| ≤ γ(u, k + 1) * (|A| * |B|)[i,j]`
     where `γ(u, r) = (1 + u)^r - 1`.
   - `flMatMul_distrib_fusion_diff` & `flMatMul_distrib_fusion_within_budget`:
     Algebraic fusion `fl(A * B) + fl(A * C) -> fl(A * (B + C))` is NOT bit-exact
     on IEEE-754 floats, and its entrywise discrepancy is rigorously bounded by:
     `|F[i,j] - U[i,j]| ≤ 2 * γ(u, k + 2) * ((|A|*|B|)[i,j] + (|A|*|C|)[i,j])`.
   - `flSplitK_diff`:
     Two-way Split-K parallel reduction (`flAdd (flDot a_lo b_lo) (flDot a_hi b_hi)`)
     differs from sequential `flDot` by at most `(γ(u, k + 1) + γ(u, k + 2)) * (|a|·|b|)`.

2. **Strict Bit-Exact 3D Non-Dividing In-Place Tiling (`genTiledMatMulMNK_exact`)**:
   Parametric over ANY carrier type `α` and ANY binary operations `fadd fmul : α → α → α`
   with ZERO algebraic assumptions (no associativity, no commutativity — valid for
   strict IEEE-754 `f16`/`bf16`/`f32`/`f64`, signed zeros, subnormals, and NaNs):
   - In-place 3D non-dividing `MNK` and `NMK` tiling (`scf.for` + `extract_slice` +
     `linalg.matmul` accumulating into running `C_tile` + `insert_slice`) preserves
     the exact reduction parenthesization and therefore has **zero floating-point error**.
-/

namespace FloatSem

/-! ## 1. Rational Order, Absolute Value, and Higham Error Factor `γ(u, r) = (1 + u)^r - 1` -/

theorem rat_abs_of_nonneg {x : Rat} (hx : 0 ≤ x) : x.abs = x := by
  simp only [Rat.abs]
  split
  · rfl
  · contradiction

theorem rat_abs_of_nonpos {x : Rat} (hx : x ≤ 0) : x.abs = -x := by
  simp only [Rat.abs]
  split
  · grind
  · rfl

theorem rat_le_abs (x : Rat) : x ≤ x.abs := by
  simp only [Rat.abs]
  split <;> grind

theorem rat_neg_le_abs (x : Rat) : -x ≤ x.abs := by
  simp only [Rat.abs]
  split <;> grind

theorem rat_abs_add_le (x y : Rat) : (x + y).abs ≤ x.abs + y.abs := by
  simp only [Rat.abs]
  split <;> split <;> split <;> grind

theorem rat_abs_sub_comm (x y : Rat) : (x - y).abs = (y - x).abs := by
  simp only [Rat.abs]
  split <;> split <;> grind

theorem rat_abs_sub_le (x y z : Rat) : (x - z).abs ≤ (x - y).abs + (y - z).abs := by
  have h : x - z = (x - y) + (y - z) := by grind
  rw [h]
  exact rat_abs_add_le (x - y) (y - z)

theorem rat_abs_mul (x y : Rat) : (x * y).abs = x.abs * y.abs := by
  by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y
  · have hxy : 0 ≤ x * y := Rat.mul_nonneg hx hy
    rw [rat_abs_of_nonneg hx, rat_abs_of_nonneg hy, rat_abs_of_nonneg hxy]
  · have hny : 0 ≤ -y := by grind
    have hxy0 : 0 ≤ x * (-y) := Rat.mul_nonneg hx hny
    have hxy : x * y ≤ 0 := by grind
    have h1 := rat_abs_of_nonneg hx
    have h2 := rat_abs_of_nonpos (x := y) (by grind)
    have h3 := rat_abs_of_nonpos hxy
    rw [h1, h2, h3]; grind
  · have hnx : 0 ≤ -x := by grind
    have hxy0 : 0 ≤ (-x) * y := Rat.mul_nonneg hnx hy
    have hxy : x * y ≤ 0 := by grind
    have h1 := rat_abs_of_nonpos (x := x) (by grind)
    have h2 := rat_abs_of_nonneg hy
    have h3 := rat_abs_of_nonpos hxy
    rw [h1, h2, h3]; grind
  · have hnx : 0 ≤ -x := by grind
    have hny : 0 ≤ -y := by grind
    have hxy0 : 0 ≤ (-x) * (-y) := Rat.mul_nonneg hnx hny
    have hxy : 0 ≤ x * y := by
      have heq : (-x) * (-y) = x * y := by grind
      rw [← heq]; exact hxy0
    have h1 := rat_abs_of_nonpos (x := x) (by grind)
    have h2 := rat_abs_of_nonpos (x := y) (by grind)
    have h3 := rat_abs_of_nonneg hxy
    rw [h1, h2, h3]; grind

theorem rat_mul_le_mul {a b c d : Rat}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hab : a ≤ b) (hcd : c ≤ d) : a * c ≤ b * d := by
  have h1 : a * c ≤ b * c := Rat.mul_le_mul_of_nonneg_right hab hc
  have hb : 0 ≤ b := Rat.le_trans ha hab
  have h2 : b * c ≤ b * d := Rat.mul_le_mul_of_nonneg_left hcd hb
  exact Rat.le_trans h1 h2

theorem rat_pow_ge_one {x : Rat} (hx : 1 ≤ x) : ∀ n : Nat, 1 ≤ x ^ n
  | 0 => by simp
  | n + 1 => by
      have ih := rat_pow_ge_one hx n
      have h1 : 1 * 1 ≤ x ^ n * x := rat_mul_le_mul (by decide) (by decide) ih hx
      simpa [Rat.pow_succ] using h1

theorem rat_pow_mono {x : Rat} (hx : 1 ≤ x) : ∀ {a b : Nat}, a ≤ b → x ^ a ≤ x ^ b := by
  intro a b hab
  induction hab with
  | refl => exact Rat.le_refl
  | @step m _ ih =>
      have hm : 0 ≤ x ^ m := Rat.le_trans (by decide) (rat_pow_ge_one hx m)
      have h1 : x ^ m * 1 ≤ x ^ m * x := Rat.mul_le_mul_of_nonneg_left hx hm
      have h2 : x ^ m ≤ x ^ (m + 1) := by simpa [Rat.pow_succ] using h1
      exact Rat.le_trans ih h2

/-- Higham geometric relative-error factor `γ(u, n) = (1 + u)^n - 1`. -/
def gamma (u : Rat) (n : Nat) : Rat := (1 + u) ^ n - 1

theorem gamma_zero (u : Rat) : gamma u 0 = 0 := by
  simp only [gamma, Rat.pow_zero]; grind

theorem gamma_one (u : Rat) : gamma u 1 = u := by
  simp only [gamma, Rat.pow_succ, Rat.pow_zero]; grind

theorem gamma_two (u : Rat) : gamma u 2 = 2 * u + u * u := by
  simp only [gamma, Rat.pow_succ, Rat.pow_zero]
  grind

theorem gamma_nonneg {u : Rat} (hu : 0 ≤ u) (n : Nat) : 0 ≤ gamma u n := by
  have h := rat_pow_ge_one (x := 1 + u) (by grind) n
  simp only [gamma]; grind

theorem gamma_mono {u : Rat} (hu : 0 ≤ u) {a b : Nat} (hab : a ≤ b) :
    gamma u a ≤ gamma u b := by
  have h := rat_pow_mono (x := 1 + u) (by grind) hab
  simp only [gamma]; grind

theorem gamma_step (u : Rat) (n : Nat) :
    gamma u n * (1 + u) + u = gamma u (n + 1) := by
  simp only [gamma, Rat.pow_succ]
  grind

/-! ## 1b. Higham Bernoulli Closed-Form Bound (`γ(u, n) ≤ n*u / (1 - n*u)`) & O(1) Nat Decision -/

theorem natCast_nonneg : ∀ n : Nat, (0 : Rat) ≤ (n : Rat)
  | 0 => by decide
  | n + 1 => by
      have ih := natCast_nonneg n
      have h : ((n + 1 : Nat) : Rat) = (n : Rat) + 1 := by simp [Rat.natCast_add]
      rw [h]; grind

theorem natCast_pos {n : Nat} (h : 0 < n) : (0 : Rat) < (n : Rat) := by
  cases n with
  | zero => omega
  | succ m =>
      have hm := natCast_nonneg m
      have hcast : ((m + 1 : Nat) : Rat) = (m : Rat) + 1 := by simp [Rat.natCast_add]
      rw [hcast]; grind

theorem natCast_le {a b : Nat} (h : a ≤ b) : (a : Rat) ≤ (b : Rat) := by
  induction h with
  | refl => exact Rat.le_refl
  | @step m _ ih =>
      have hcast : ((m + 1 : Nat) : Rat) = (m : Rat) + 1 := by simp [Rat.natCast_add]
      rw [hcast]; grind

theorem natCast_mul_eq (a b : Nat) : ((a * b : Nat) : Rat) = (a : Rat) * (b : Rat) := by
  induction a with
  | zero => simp
  | succ m ih =>
      have h1 : (m + 1) * b = m * b + b := by rw [Nat.add_mul, Nat.one_mul]
      rw [h1, Rat.natCast_add, ih, Rat.natCast_add]
      grind

theorem natCast_sub_eq {a b : Nat} (h : b ≤ a) : ((a - b : Nat) : Rat) = (a : Rat) - (b : Rat) := by
  have hadd : (a - b) + b = a := Nat.sub_add_cancel h
  have hcast : (((a - b) + b : Nat) : Rat) = (a : Rat) := by rw [hadd]
  rw [Rat.natCast_add] at hcast
  grind

theorem rat_inv_nonneg {x : Rat} (hx : 0 < x) : 0 ≤ x⁻¹ := by
  by_cases h : 0 ≤ x⁻¹
  · exact h
  · have hneg : x⁻¹ ≤ 0 := by grind
    have hmul := Rat.mul_le_mul_of_nonneg_left hneg (by grind : (0 : Rat) ≤ x)
    have hne : x ≠ 0 := by grind
    have h1 : x * x⁻¹ = 1 := Rat.mul_inv_cancel x hne
    rw [h1] at hmul
    grind

theorem rat_div_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  rw [Rat.div_def]
  exact Rat.mul_nonneg ha (rat_inv_nonneg hb)

theorem rat_le_div_iff_mul_le {a b c : Rat} (hc : 0 < c) :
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

/-- O(1) pure-Nat certificate criterion for `c * gamma (1 / D) n ≤ p / q`.
    Machine-checkable via `omega` in constant time for arbitrarily large `n` (e.g. `k = 4096`)
    and any IEEE-754 precision `D ∈ {2^8, 2^11, 2^24, 2^53}`. -/
theorem mul_gamma_le_of_nat (c D n p q : Nat)
    (hD : 0 < D) (hq : 0 < q) (hnD : n < D)
    (hcrit : c * n * q ≤ p * (D - n)) :
    (c : Rat) * gamma ((1 : Rat) / (D : Rat)) n ≤ (p : Rat) / (q : Rat) := by
  let u : Rat := (1 : Rat) / (D : Rat)
  have hDpos : (0 : Rat) < (D : Rat) := natCast_pos hD
  have hqpos : (0 : Rat) < (q : Rat) := natCast_pos hq
  have hu : 0 ≤ u := rat_div_nonneg (by decide) hDpos
  have hDne : (D : Rat) ≠ 0 := by grind
  have hDu : (D : Rat) * u = 1 := by
    change (D : Rat) * ((1 : Rat) / (D : Rat)) = 1
    rw [Rat.div_def]
    have h1 : (D : Rat) * (1 * (D : Rat)⁻¹) = (D : Rat) * (D : Rat)⁻¹ := by grind
    rw [h1, Rat.mul_inv_cancel _ hDne]
  have hg := gamma_mul_sub_le hu n
  have hcqD : (0 : Rat) ≤ (c : Rat) * (q : Rat) * (D : Rat) :=
    Rat.mul_nonneg (Rat.mul_nonneg (natCast_nonneg c) (natCast_nonneg q)) (natCast_nonneg D)
  have h1 := Rat.mul_le_mul_of_nonneg_left hg hcqD
  have hcrit_rat : ((c * n * q : Nat) : Rat) ≤ ((p * (D - n) : Nat) : Rat) := natCast_le hcrit
  rw [natCast_mul_eq, natCast_mul_eq, natCast_mul_eq, natCast_sub_eq (by omega)] at hcrit_rat
  have hDsub : (D : Rat) * (1 - (n : Rat) * u) = (D : Rat) - (n : Rat) := by
    calc (D : Rat) * (1 - (n : Rat) * u) = (D : Rat) - (n : Rat) * ((D : Rat) * u) := by grind
    _ = (D : Rat) - (n : Rat) * 1 := by rw [hDu]
    _ = (D : Rat) - (n : Rat) := by grind
  have hrhs_eq : (c : Rat) * (q : Rat) * (D : Rat) * ((n : Rat) * u)
      = (c : Rat) * (n : Rat) * (q : Rat) := by
    calc (c : Rat) * (q : Rat) * (D : Rat) * ((n : Rat) * u)
        = (c : Rat) * (n : Rat) * (q : Rat) * ((D : Rat) * u) := by grind
    _ = (c : Rat) * (n : Rat) * (q : Rat) * 1 := by rw [hDu]
    _ = (c : Rat) * (n : Rat) * (q : Rat) := by grind
  have hlhs_eq : (c : Rat) * (q : Rat) * (D : Rat) * (gamma u n * (1 - (n : Rat) * u))
      = ((c : Rat) * gamma u n * (q : Rat)) * ((D : Rat) - (n : Rat)) := by
    rw [← hDsub]; grind
  rw [hlhs_eq, hrhs_eq] at h1
  have h2 : ((c : Rat) * gamma u n * (q : Rat)) * ((D : Rat) - (n : Rat))
      ≤ (p : Rat) * ((D : Rat) - (n : Rat)) := Rat.le_trans h1 hcrit_rat
  have hDn_pos : (0 : Rat) < (D : Rat) - (n : Rat) := by
    have := natCast_pos (n := D - n) (by omega)
    rw [natCast_sub_eq (by omega)] at this
    exact this
  have h3 : (c : Rat) * gamma u n * (q : Rat) ≤ (p : Rat) := by
    have hinv := rat_inv_nonneg hDn_pos
    have hne : (D : Rat) - (n : Rat) ≠ 0 := by grind
    have hm := Rat.mul_le_mul_of_nonneg_right h2 hinv
    have hcancel : ∀ x : Rat, x * ((D : Rat) - (n : Rat)) * ((D : Rat) - (n : Rat))⁻¹ = x := by
      intro x
      have hc : ((D : Rat) - (n : Rat)) * ((D : Rat) - (n : Rat))⁻¹ = 1 := Rat.mul_inv_cancel _ hne
      calc x * ((D : Rat) - (n : Rat)) * ((D : Rat) - (n : Rat))⁻¹
          = x * (((D : Rat) - (n : Rat)) * ((D : Rat) - (n : Rat))⁻¹) := by grind
      _ = x * 1 := by rw [hc]
      _ = x := by grind
    rw [hcancel, hcancel] at hm
    exact hm
  exact (rat_le_div_iff_mul_le hqpos).mpr h3

/-! ## 2. Standard IEEE-754 Unit Roundoff Constants & Rounding Model -/

def u_bf16 : Rat := ⟨1, 256, by decide, by decide⟩
def u_f16  : Rat := ⟨1, 2048, by decide, by decide⟩
def u_f32  : Rat := ⟨1, 16777216, by decide, by decide⟩
def u_f64  : Rat := ⟨1, 9007199254740992, by decide, by decide⟩

theorem u_bf16_nonneg : 0 ≤ u_bf16 := by decide
theorem u_f16_nonneg  : 0 ≤ u_f16  := by decide
theorem u_f32_nonneg  : 0 ≤ u_f32  := by decide
theorem u_f64_nonneg  : 0 ≤ u_f64  := by decide

/-- IEEE-754 finite rounding model with unit roundoff `u ≥ 0`. -/
structure FloatModel (u : Rat) where
  hu       : 0 ≤ u
  fadd     : Rat → Rat → Rat
  fmul     : Rat → Rat → Rat
  fadd_err : ∀ a b : Rat, ∃ δ : Rat, δ.abs ≤ u ∧ fadd a b = (a + b) * (1 + δ)
  fmul_err : ∀ a b : Rat, ∃ δ : Rat, δ.abs ≤ u ∧ fmul a b = (a * b) * (1 + δ)

/-! ## 3. Exact & Rounded Matrix / Dot-Product Semantics -/

abbrev RMat (m n : Nat) := Fin m → Fin n → Rat

def rSumFin : {n : Nat} → (Fin n → Rat) → Rat
  | 0, _     => 0
  | n + 1, f => rSumFin (fun i : Fin n => f ⟨i.val, by omega⟩) + f ⟨n, by omega⟩

theorem rSumFin_abs_le : ∀ {n : Nat} (f : Fin n → Rat),
    (rSumFin f).abs ≤ rSumFin (fun i => (f i).abs)
  | 0, _ => by simp [rSumFin, Rat.abs]
  | n + 1, f => by
      simp only [rSumFin]
      have ih := rSumFin_abs_le (fun i : Fin n => f ⟨i.val, by omega⟩)
      have htri := rat_abs_add_le
        (rSumFin (fun i : Fin n => f ⟨i.val, by omega⟩)) (f ⟨n, by omega⟩)
      grind

theorem rSumFin_nonneg : ∀ {n : Nat} (f : Fin n → Rat),
    (∀ i, 0 ≤ f i) → 0 ≤ rSumFin f
  | 0, _, _ => by simp [rSumFin]
  | n + 1, f, hf => by
      simp only [rSumFin]
      have ih := rSumFin_nonneg (fun i : Fin n => f ⟨i.val, by omega⟩) (fun i => hf ⟨i.val, by omega⟩)
      have hlast := hf ⟨n, by omega⟩
      grind

theorem rSumFin_add : ∀ {n : Nat} (f g : Fin n → Rat),
    rSumFin (fun i => f i + g i) = rSumFin f + rSumFin g
  | 0, _, _ => by simp only [rSumFin]; grind
  | n + 1, f, g => by
      simp only [rSumFin]
      rw [rSumFin_add (fun i : Fin n => f ⟨i.val, by omega⟩) (fun i : Fin n => g ⟨i.val, by omega⟩)]
      grind

theorem rSumFin_congr {n : Nat} {f g : Fin n → Rat} (h : ∀ i, f i = g i) :
    rSumFin f = rSumFin g := by
  have : f = g := funext h
  rw [this]

def rDot {k : Nat} (a b : Fin k → Rat) : Rat :=
  rSumFin (fun j => a j * b j)

def rAbsDot {k : Nat} (a b : Fin k → Rat) : Rat :=
  rSumFin (fun j => (a j).abs * (b j).abs)

theorem rAbsDot_nonneg {k : Nat} (a b : Fin k → Rat) : 0 ≤ rAbsDot a b :=
  rSumFin_nonneg _ (fun _ => Rat.mul_nonneg Rat.abs_nonneg Rat.abs_nonneg)

theorem rDot_abs_le {k : Nat} (a b : Fin k → Rat) :
    (rDot a b).abs ≤ rAbsDot a b := by
  have h1 := rSumFin_abs_le (fun j : Fin k => a j * b j)
  have h2 : rSumFin (fun j : Fin k => (a j * b j).abs) = rAbsDot a b :=
    rSumFin_congr (fun j => rat_abs_mul (a j) (b j))
  rw [h2] at h1
  exact h1

/-- Left-to-right inner accumulation matching MLIR `linalg.matmul` loops over arbitrary `(fadd, fmul)`. -/
def genDotAcc {α : Type} (fadd fmul : α → α → α) :
    {k : Nat} → α → (Fin k → α) → (Fin k → α) → α
  | 0, init, _, _     => init
  | k + 1, init, a, b =>
      fadd (genDotAcc fadd fmul init (fun j : Fin k => a ⟨j.val, by omega⟩) (fun j : Fin k => b ⟨j.val, by omega⟩))
           (fmul (a ⟨k, by omega⟩) (b ⟨k, by omega⟩))

def flDotAcc {u : Rat} (M : FloatModel u) {k : Nat}
    (init : Rat) (a b : Fin k → Rat) : Rat :=
  genDotAcc M.fadd M.fmul init a b

/-- Unconditional Higham forward error bound for sequential dot product accumulation.
    Holds for ALL `k : Nat`, ALL `u ≥ 0`, and ALL inputs `init, a, b`. -/
theorem flDotAcc_err {u : Rat} (M : FloatModel u) :
    ∀ {k : Nat} (init : Rat) (a b : Fin k → Rat),
      (flDotAcc M init a b - (init + rDot a b)).abs
        ≤ gamma u (k + 1) * (init.abs + rAbsDot a b)
  | 0, init, a, b => by
      simp only [flDotAcc, genDotAcc, rDot, rAbsDot, rSumFin]
      have h0 : (init - (init + 0)).abs = 0 := by simp only [Rat.abs]; split <;> grind
      rw [h0]
      have hg : 0 ≤ gamma u 1 := gamma_nonneg M.hu 1
      have ha : 0 ≤ init.abs + 0 := by have := @Rat.abs_nonneg init; grind
      exact Rat.mul_nonneg hg ha
  | k + 1, init, a, b => by
      let a' : Fin k → Rat := fun j => a ⟨j.val, by omega⟩
      let b' : Fin k → Rat := fun j => b ⟨j.val, by omega⟩
      let ak : Rat := a ⟨k, by omega⟩
      let bk : Rat := b ⟨k, by omega⟩
      have ih := flDotAcc_err M init a' b'
      rcases M.fmul_err ak bk with ⟨δm, hδm, hmul⟩
      rcases M.fadd_err (flDotAcc M init a' b') (M.fmul ak bk) with ⟨δa, hδa, hadd⟩
      have hstep : flDotAcc M init a b = M.fadd (flDotAcc M init a' b') (M.fmul ak bk) := rfl
      have hdot : rDot a b = rDot a' b' + ak * bk := rfl
      have habs : rAbsDot a b = rAbsDot a' b' + ak.abs * bk.abs := rfl
      let prevFl := flDotAcc M init a' b'
      let prevEx := init + rDot a' b'
      let prevAbs := init.abs + rAbsDot a' b'
      have hdecomp :
          flDotAcc M init a b - (init + rDot a b) =
            ((prevFl - prevEx) * (1 + δa) + prevEx * δa) +
            (ak * bk) * (δm + δa + δm * δa) := by
        rw [hstep, hadd, hmul, hdot]
        grind
      rw [hdecomp, habs]
      have h1a : (1 + δa).abs ≤ 1 + u := by
        have htri := rat_abs_add_le 1 δa
        have h1 : (1 : Rat).abs = 1 := by decide
        grind
      have hterm1_1 : ((prevFl - prevEx) * (1 + δa)).abs ≤ gamma u (k + 1) * prevAbs * (1 + u) := by
        rw [rat_abs_mul]
        exact rat_mul_le_mul Rat.abs_nonneg Rat.abs_nonneg ih h1a
      have hprevEx_abs : prevEx.abs ≤ prevAbs := by
        have htri := rat_abs_add_le init (rDot a' b')
        have hrd := rDot_abs_le a' b'
        grind
      have hterm1_2 : (prevEx * δa).abs ≤ prevAbs * u := by
        rw [rat_abs_mul]
        exact rat_mul_le_mul Rat.abs_nonneg Rat.abs_nonneg hprevEx_abs hδa
      have hterm1 : ((prevFl - prevEx) * (1 + δa) + prevEx * δa).abs
          ≤ gamma u (k + 2) * prevAbs := by
        have htri := rat_abs_add_le ((prevFl - prevEx) * (1 + δa)) (prevEx * δa)
        have hgs := gamma_step u (k + 1)
        have hcomb : gamma u (k + 1) * prevAbs * (1 + u) + prevAbs * u =
            (gamma u (k + 1) * (1 + u) + u) * prevAbs := by grind
        rw [hgs] at hcomb
        grind
      have hδprod : (δm + δa + δm * δa).abs ≤ gamma u 2 := by
        have htri1 := rat_abs_add_le (δm + δa) (δm * δa)
        have htri2 := rat_abs_add_le δm δa
        have hmul_abs : (δm * δa).abs ≤ u * u := by
          rw [rat_abs_mul]
          exact rat_mul_le_mul Rat.abs_nonneg Rat.abs_nonneg hδm hδa
        rw [gamma_two]
        grind
      have hγ2_le : gamma u 2 ≤ gamma u (k + 2) := gamma_mono M.hu (by omega)
      have hterm2 : ((ak * bk) * (δm + δa + δm * δa)).abs
          ≤ gamma u (k + 2) * (ak.abs * bk.abs) := by
        rw [rat_abs_mul, rat_abs_mul]
        have hprod := Rat.mul_le_mul_of_nonneg_left
          (Rat.le_trans hδprod hγ2_le)
          (Rat.mul_nonneg (@Rat.abs_nonneg ak) (@Rat.abs_nonneg bk))
        grind
      have hfinal := rat_abs_add_le
        ((prevFl - prevEx) * (1 + δa) + prevEx * δa)
        ((ak * bk) * (δm + δa + δm * δa))
      have hdist : gamma u (k + 2) * prevAbs + gamma u (k + 2) * (ak.abs * bk.abs)
          = gamma u (k + 2) * (init.abs + (rAbsDot a' b' + ak.abs * bk.abs)) := by grind
      grind

theorem flDot_zero_err {u : Rat} (M : FloatModel u) {k : Nat} (a b : Fin k → Rat) :
    (flDotAcc M 0 a b - rDot a b).abs ≤ gamma u (k + 1) * rAbsDot a b := by
  have h := flDotAcc_err M 0 a b
  have h0 : (0 : Rat).abs = 0 := by decide
  have h1 : (0 : Rat) + rDot a b = rDot a b := by grind
  have h2 : (0 : Rat).abs + rAbsDot a b = rAbsDot a b := by rw [h0]; grind
  rw [h1, h2] at h
  exact h

/-! ## 4. Matrix Multiplication & Certified Floating-Point Distributivity Fusion Bound -/

def rMatZero (m n : Nat) : RMat m n := fun _ _ => 0

def rMatAdd {m n : Nat} (A B : RMat m n) : RMat m n :=
  fun i j => A i j + B i j

def rMatMul {m k n : Nat} (A : RMat m k) (B : RMat k n) : RMat m n :=
  fun i j => rDot (fun t => A i t) (fun t => B t j)

def rMatAbsMul {m k n : Nat} (A : RMat m k) (B : RMat k n) : RMat m n :=
  fun i j => rAbsDot (fun t => A i t) (fun t => B t j)

def flMatAdd {u : Rat} (M : FloatModel u) {m n : Nat} (A B : RMat m n) : RMat m n :=
  fun i j => M.fadd (A i j) (B i j)

def flMatMul {u : Rat} (M : FloatModel u) {m k n : Nat}
    (A : RMat m k) (B : RMat k n) (C : RMat m n) : RMat m n :=
  fun i j => flDotAcc M (C i j) (fun t => A i t) (fun t => B t j)

theorem rMatMul_distrib_left {m k n : Nat} (A : RMat m k) (B C : RMat k n)
    (i : Fin m) (j : Fin n) :
    rMatMul A (rMatAdd B C) i j = rMatMul A B i j + rMatMul A C i j := by
  simp only [rMatMul, rMatAdd, rDot]
  rw [← rSumFin_add]
  exact rSumFin_congr (fun t => by grind)

theorem flMatMul_zero_err {u : Rat} (M : FloatModel u) {m k n : Nat}
    (A : RMat m k) (B : RMat k n) (i : Fin m) (j : Fin n) :
    (flMatMul M A B (rMatZero m n) i j - rMatMul A B i j).abs
      ≤ gamma u (k + 1) * rMatAbsMul A B i j :=
  flDot_zero_err M (fun t => A i t) (fun t => B t j)

/-- Unfused `fl(fl(A*B) + fl(A*C))` forward error against exact `A*(B+C)`. -/
theorem flMatMul_unfused_err {u : Rat} (M : FloatModel u) {m k n : Nat}
    (A : RMat m k) (B C : RMat k n) (i : Fin m) (j : Fin n) :
    (flMatAdd M (flMatMul M A B (rMatZero m n)) (flMatMul M A C (rMatZero m n)) i j
      - rMatMul A (rMatAdd B C) i j).abs
      ≤ gamma u (k + 2) * (rMatAbsMul A B i j + rMatAbsMul A C i j) := by
  let flAB := flMatMul M A B (rMatZero m n) i j
  let flAC := flMatMul M A C (rMatZero m n) i j
  let exAB := rMatMul A B i j
  let exAC := rMatMul A C i j
  let absAB := rMatAbsMul A B i j
  let absAC := rMatAbsMul A C i j
  have hAB : (flAB - exAB).abs ≤ gamma u (k + 1) * absAB := flMatMul_zero_err M A B i j
  have hAC : (flAC - exAC).abs ≤ gamma u (k + 1) * absAC := flMatMul_zero_err M A C i j
  have hexAB : exAB.abs ≤ absAB := rDot_abs_le (fun t => A i t) (fun t => B t j)
  have hexAC : exAC.abs ≤ absAC := rDot_abs_le (fun t => A i t) (fun t => C t j)
  rcases M.fadd_err flAB flAC with ⟨δ, hδ, hadd⟩
  have hgoal :
      flMatAdd M (flMatMul M A B (rMatZero m n)) (flMatMul M A C (rMatZero m n)) i j
        - rMatMul A (rMatAdd B C) i j =
      ((flAB - exAB) + (flAC - exAC)) * (1 + δ) + (exAB + exAC) * δ := by
    simp only [flMatAdd]
    rw [hadd, rMatMul_distrib_left]
    grind
  rw [hgoal]
  have h1δ : (1 + δ).abs ≤ 1 + u := by
    have htri := rat_abs_add_le 1 δ
    have h1 : (1 : Rat).abs = 1 := by decide
    grind
  have hsum_err : ((flAB - exAB) + (flAC - exAC)).abs ≤ gamma u (k + 1) * (absAB + absAC) := by
    have htri := rat_abs_add_le (flAB - exAB) (flAC - exAC)
    grind
  have ht1 : (((flAB - exAB) + (flAC - exAC)) * (1 + δ)).abs
      ≤ gamma u (k + 1) * (absAB + absAC) * (1 + u) := by
    rw [rat_abs_mul]
    exact rat_mul_le_mul Rat.abs_nonneg Rat.abs_nonneg hsum_err h1δ
  have hsum_ex : (exAB + exAC).abs ≤ absAB + absAC := by
    have htri := rat_abs_add_le exAB exAC
    grind
  have ht2 : ((exAB + exAC) * δ).abs ≤ (absAB + absAC) * u := by
    rw [rat_abs_mul]
    exact rat_mul_le_mul Rat.abs_nonneg Rat.abs_nonneg hsum_ex hδ
  have htri := rat_abs_add_le
    (((flAB - exAB) + (flAC - exAC)) * (1 + δ))
    ((exAB + exAC) * δ)
  have hgs := gamma_step u (k + 1)
  have halg : gamma u (k + 1) * (absAB + absAC) * (1 + u) + (absAB + absAC) * u
      = (gamma u (k + 1) * (1 + u) + u) * (absAB + absAC) := by grind
  rw [hgs] at halg
  grind

/-- Helper: `rSumFin` bounded termwise by another `rSumFin`. -/
theorem rSumFin_le_rSumFin : ∀ {n : Nat} (f g : Fin n → Rat),
    (∀ i, f i ≤ g i) → rSumFin f ≤ rSumFin g
  | 0, _, _, _ => by simp only [rSumFin]; exact Rat.le_refl
  | n + 1, f, g, h => by
      simp only [rSumFin]
      have ih := rSumFin_le_rSumFin
        (fun i : Fin n => f ⟨i.val, by omega⟩)
        (fun i : Fin n => g ⟨i.val, by omega⟩)
        (fun i => h ⟨i.val, by omega⟩)
      have hl := h ⟨n, by omega⟩
      grind

theorem rSumFin_mul_left : ∀ {n : Nat} (c : Rat) (f : Fin n → Rat),
    rSumFin (fun i => c * f i) = c * rSumFin f
  | 0, c, _ => by simp [rSumFin]
  | n + 1, c, f => by
      simp only [rSumFin]
      rw [rSumFin_mul_left c (fun i : Fin n => f ⟨i.val, by omega⟩)]
      grind

/-- Fused `fl(A * fl(B + C))` forward error against exact `A*(B+C)`. -/
theorem flMatMul_fused_err {u : Rat} (M : FloatModel u) {m k n : Nat}
    (A : RMat m k) (B C : RMat k n) (i : Fin m) (j : Fin n) :
    (flMatMul M A (flMatAdd M B C) (rMatZero m n) i j
      - rMatMul A (rMatAdd B C) i j).abs
      ≤ gamma u (k + 2) * (rMatAbsMul A B i j + rMatAbsMul A C i j) := by
  let BCfl := flMatAdd M B C
  let BCex := rMatAdd B C
  have h1 : (flMatMul M A BCfl (rMatZero m n) i j - rMatMul A BCfl i j).abs
      ≤ gamma u (k + 1) * rMatAbsMul A BCfl i j := flMatMul_zero_err M A BCfl i j
  -- Bound `rMatAbsMul A BCfl i j ≤ (1 + u) * (rMatAbsMul A B i j + rMatAbsMul A C i j)`
  have h_abs_term : ∀ t : Fin k,
      (A i t).abs * (BCfl t j).abs ≤ (1 + u) * ((A i t).abs * (B t j).abs + (A i t).abs * (C t j).abs) := by
    intro t
    rcases M.fadd_err (B t j) (C t j) with ⟨δ, hδ, hadd⟩
    have hbc : (BCfl t j).abs ≤ (1 + u) * ((B t j).abs + (C t j).abs) := by
      change (M.fadd (B t j) (C t j)).abs ≤ _
      rw [hadd, rat_abs_mul]
      have htri := rat_abs_add_le (B t j) (C t j)
      have h1δ : (1 + δ).abs ≤ 1 + u := by
        have ht := rat_abs_add_le 1 δ
        have h1' : (1 : Rat).abs = 1 := by decide
        grind
      have hprod := rat_mul_le_mul Rat.abs_nonneg Rat.abs_nonneg htri h1δ
      grind
    have hmul := Rat.mul_le_mul_of_nonneg_left hbc (@Rat.abs_nonneg (A i t))
    grind
  have h_abs_sum : rMatAbsMul A BCfl i j
      ≤ (1 + u) * (rMatAbsMul A B i j + rMatAbsMul A C i j) := by
    simp only [rMatAbsMul, rAbsDot]
    have hle := rSumFin_le_rSumFin
      (fun t => (A i t).abs * (BCfl t j).abs)
      (fun t => (1 + u) * ((A i t).abs * (B t j).abs + (A i t).abs * (C t j).abs))
      h_abs_term
    rw [rSumFin_mul_left, rSumFin_add] at hle
    exact hle
  -- Bound `|rMatMul A BCfl i j - rMatMul A BCex i j| ≤ u * (rMatAbsMul A B i j + rMatAbsMul A C i j)`
  have h_diff_eq : rMatMul A BCfl i j - rMatMul A BCex i j
      = rSumFin (fun t => A i t * (BCfl t j - BCex t j)) := by
    simp only [rMatMul, rDot]
    have hsub : ∀ {p : Nat} (f g : Fin p → Rat),
        rSumFin f - rSumFin g = rSumFin (fun t => f t - g t) := by
      intro p
      induction p with
      | zero => intro f g; simp only [rSumFin]; grind
      | succ p ih =>
          intro f g
          simp only [rSumFin]
          rw [← ih (fun t : Fin p => f ⟨t.val, by omega⟩) (fun t : Fin p => g ⟨t.val, by omega⟩)]
          grind
    rw [hsub]
    exact rSumFin_congr (fun t => by grind)
  have h_diff_term : ∀ t : Fin k,
      (A i t * (BCfl t j - BCex t j)).abs
        ≤ u * ((A i t).abs * (B t j).abs + (A i t).abs * (C t j).abs) := by
    intro t
    rcases M.fadd_err (B t j) (C t j) with ⟨δ, hδ, hadd⟩
    have hsub : BCfl t j - BCex t j = (B t j + C t j) * δ := by
      change M.fadd (B t j) (C t j) - (B t j + C t j) = _
      rw [hadd]; grind
    rw [hsub, rat_abs_mul, rat_abs_mul]
    have htri := rat_abs_add_le (B t j) (C t j)
    have h2 := rat_mul_le_mul Rat.abs_nonneg Rat.abs_nonneg htri hδ
    have h3 := Rat.mul_le_mul_of_nonneg_left h2 (@Rat.abs_nonneg (A i t))
    grind
  have h2 : (rMatMul A BCfl i j - rMatMul A BCex i j).abs
      ≤ u * (rMatAbsMul A B i j + rMatAbsMul A C i j) := by
    rw [h_diff_eq]
    have htri := rSumFin_abs_le (fun t => A i t * (BCfl t j - BCex t j))
    have hle := rSumFin_le_rSumFin
      (fun t => (A i t * (BCfl t j - BCex t j)).abs)
      (fun t => u * ((A i t).abs * (B t j).abs + (A i t).abs * (C t j).abs))
      h_diff_term
    rw [rSumFin_mul_left, rSumFin_add] at hle
    exact Rat.le_trans htri hle
  -- Combine via triangle inequality & `gamma_step`
  have h1' : (flMatMul M A BCfl (rMatZero m n) i j - rMatMul A BCfl i j).abs
      ≤ gamma u (k + 1) * (1 + u) * (rMatAbsMul A B i j + rMatAbsMul A C i j) := by
    have hmul := Rat.mul_le_mul_of_nonneg_left h_abs_sum (gamma_nonneg M.hu (k + 1))
    have hle := Rat.le_trans h1 hmul
    grind
  have htri := rat_abs_sub_le
    (flMatMul M A BCfl (rMatZero m n) i j)
    (rMatMul A BCfl i j)
    (rMatMul A BCex i j)
  have hgs := gamma_step u (k + 1)
  have hcomb :
      gamma u (k + 1) * (1 + u) * (rMatAbsMul A B i j + rMatAbsMul A C i j)
        + u * (rMatAbsMul A B i j + rMatAbsMul A C i j)
      = (gamma u (k + 1) * (1 + u) + u) * (rMatAbsMul A B i j + rMatAbsMul A C i j) := by grind
  rw [hgs] at hcomb
  grind

/-- Certified entrywise discrepancy between fused `fl(A * fl(B + C))` and unfused
    `fl(fl(A * B) + fl(A * C))` for ALL `u ≥ 0`, ALL `m, k, n : Nat`, ALL `A, B, C`. -/
theorem flMatMul_distrib_fusion_diff {u : Rat} (M : FloatModel u) {m k n : Nat}
    (A : RMat m k) (B C : RMat k n) (i : Fin m) (j : Fin n) :
    (flMatMul M A (flMatAdd M B C) (rMatZero m n) i j
      - flMatAdd M (flMatMul M A B (rMatZero m n)) (flMatMul M A C (rMatZero m n)) i j).abs
      ≤ (2 * gamma u (k + 2)) * (rMatAbsMul A B i j + rMatAbsMul A C i j) := by
  have hf := flMatMul_fused_err M A B C i j
  have hu := flMatMul_unfused_err M A B C i j
  have htri := rat_abs_sub_le
    (flMatMul M A (flMatAdd M B C) (rMatZero m n) i j)
    (rMatMul A (rMatAdd B C) i j)
    (flMatAdd M (flMatMul M A B (rMatZero m n)) (flMatMul M A C (rMatZero m n)) i j)
  rw [rat_abs_sub_comm (rMatMul A (rMatAdd B C) i j)] at htri
  grind

/-- Budget-checked floating-point fusion theorem: if the compiler proves
    `2 * γ(u, k + 2) ≤ eps`, then the fusion obeys the user's relative error budget `eps`. -/
theorem flMatMul_distrib_fusion_within_budget {u eps : Rat} (M : FloatModel u) {m k n : Nat}
    (hbud : 2 * gamma u (k + 2) ≤ eps)
    (A : RMat m k) (B C : RMat k n) (i : Fin m) (j : Fin n) :
    (flMatMul M A (flMatAdd M B C) (rMatZero m n) i j
      - flMatAdd M (flMatMul M A B (rMatZero m n)) (flMatMul M A C (rMatZero m n)) i j).abs
      ≤ eps * (rMatAbsMul A B i j + rMatAbsMul A C i j) := by
  have hd := flMatMul_distrib_fusion_diff M A B C i j
  have hnonneg : 0 ≤ rMatAbsMul A B i j + rMatAbsMul A C i j := by
    have h1 := rAbsDot_nonneg (fun t => A i t) (fun t => B t j)
    have h2 := rAbsDot_nonneg (fun t => A i t) (fun t => C t j)
    change 0 ≤ rAbsDot (fun t => A i t) (fun t => B t j) + rAbsDot (fun t => A i t) (fun t => C t j)
    grind
  have hmul := Rat.mul_le_mul_of_nonneg_right hbud hnonneg
  exact Rat.le_trans hd hmul

/-! ## 5. Split-K Parallel Reduction Error Bound -/

theorem rSumFin_congr_eq {m n : Nat} (h : m = n) (f : Fin m → Rat) (g : Fin n → Rat)
    (hfg : ∀ i : Fin m, f i = g ⟨i.val, by omega⟩) :
    rSumFin f = rSumFin g := by
  subst h
  exact rSumFin_congr (fun i => hfg i)

theorem rSumFin_split {k1 k2 : Nat} (f : Fin (k1 + k2) → Rat) :
    rSumFin f =
      rSumFin (fun i : Fin k1 => f ⟨i.val, by omega⟩) +
      rSumFin (fun j : Fin k2 => f ⟨k1 + j.val, by omega⟩) := by
  induction k2 with
  | zero =>
      simp only [rSumFin]
      have h : rSumFin f = rSumFin (fun i : Fin k1 => f ⟨i.val, by omega⟩) :=
        rSumFin_congr (fun i => rfl)
      grind
  | succ k2 ih =>
      have hstep : rSumFin f =
          rSumFin (fun t : Fin (k1 + k2) => f ⟨t.val, by omega⟩) + f ⟨k1 + k2, by omega⟩ := by
        have h1 : k1 + (k2 + 1) = (k1 + k2) + 1 := by omega
        have h2 := rSumFin_congr_eq h1 f (fun t : Fin ((k1 + k2) + 1) => f ⟨t.val, by omega⟩) (fun _ => rfl)
        rw [h2]
        simp only [rSumFin]
      rw [hstep, ih (fun t : Fin (k1 + k2) => f ⟨t.val, by omega⟩)]
      simp only [rSumFin]
      grind

/-- Two-way Split-K reduction: compute `flDot a_lo b_lo` and `flDot a_hi b_hi` independently
    from `0`, then combine with `M.fadd`. Differs from sequential `flDot` by at most
    `(γ(u, k1 + k2 + 1) + γ(u, max k1 k2 + 2)) * (|a|·|b|) ≤ (γ(u, k+1) + γ(u, k+2)) * (|a|·|b|)`. -/
theorem flSplitK_diff {u : Rat} (M : FloatModel u) {k1 k2 : Nat}
    (a b : Fin (k1 + k2) → Rat) :
    (M.fadd
        (flDotAcc M 0 (fun i : Fin k1 => a ⟨i.val, by omega⟩) (fun i : Fin k1 => b ⟨i.val, by omega⟩))
        (flDotAcc M 0 (fun j : Fin k2 => a ⟨k1 + j.val, by omega⟩) (fun j : Fin k2 => b ⟨k1 + j.val, by omega⟩))
      - flDotAcc M 0 a b).abs
      ≤ (gamma u (k1 + k2 + 1) + gamma u (k1 + k2 + 2)) * rAbsDot a b := by
  let a1 : Fin k1 → Rat := fun i => a ⟨i.val, by omega⟩
  let b1 : Fin k1 → Rat := fun i => b ⟨i.val, by omega⟩
  let a2 : Fin k2 → Rat := fun j => a ⟨k1 + j.val, by omega⟩
  let b2 : Fin k2 → Rat := fun j => b ⟨k1 + j.val, by omega⟩
  let fl1 := flDotAcc M 0 a1 b1
  let fl2 := flDotAcc M 0 a2 b2
  let ex1 := rDot a1 b1
  let ex2 := rDot a2 b2
  let abs1 := rAbsDot a1 b1
  let abs2 := rAbsDot a2 b2
  have h1 : (fl1 - ex1).abs ≤ gamma u (k1 + k2 + 1) * abs1 :=
    Rat.le_trans (flDot_zero_err M a1 b1)
      (Rat.mul_le_mul_of_nonneg_right (gamma_mono M.hu (by omega)) (rAbsDot_nonneg a1 b1))
  have h2 : (fl2 - ex2).abs ≤ gamma u (k1 + k2 + 1) * abs2 :=
    Rat.le_trans (flDot_zero_err M a2 b2)
      (Rat.mul_le_mul_of_nonneg_right (gamma_mono M.hu (by omega)) (rAbsDot_nonneg a2 b2))
  have hseq : (flDotAcc M 0 a b - rDot a b).abs ≤ gamma u (k1 + k2 + 1) * rAbsDot a b :=
    flDot_zero_err M a b
  have hex_split : rDot a b = ex1 + ex2 := rSumFin_split (fun t => a t * b t)
  have habs_split : rAbsDot a b = abs1 + abs2 := rSumFin_split (fun t => (a t).abs * (b t).abs)
  rcases M.fadd_err fl1 fl2 with ⟨δ, hδ, hadd⟩
  have hsplit_err : (M.fadd fl1 fl2 - (ex1 + ex2)).abs ≤ gamma u (k1 + k2 + 2) * (abs1 + abs2) := by
    have hdecomp : M.fadd fl1 fl2 - (ex1 + ex2) =
        ((fl1 - ex1) + (fl2 - ex2)) * (1 + δ) + (ex1 + ex2) * δ := by
      rw [hadd]; grind
    rw [hdecomp]
    have h1δ : (1 + δ).abs ≤ 1 + u := by
      have ht := rat_abs_add_le 1 δ
      have h1' : (1 : Rat).abs = 1 := by decide
      grind
    have hsum_err : ((fl1 - ex1) + (fl2 - ex2)).abs ≤ gamma u (k1 + k2 + 1) * (abs1 + abs2) := by
      have htri := rat_abs_add_le (fl1 - ex1) (fl2 - ex2)
      grind
    have ht1 : (((fl1 - ex1) + (fl2 - ex2)) * (1 + δ)).abs
        ≤ gamma u (k1 + k2 + 1) * (abs1 + abs2) * (1 + u) := by
      rw [rat_abs_mul]
      exact rat_mul_le_mul Rat.abs_nonneg Rat.abs_nonneg hsum_err h1δ
    have hsum_ex : (ex1 + ex2).abs ≤ abs1 + abs2 := by
      have htri := rat_abs_add_le ex1 ex2
      have he1 := rDot_abs_le a1 b1
      have he2 := rDot_abs_le a2 b2
      grind
    have ht2 : ((ex1 + ex2) * δ).abs ≤ (abs1 + abs2) * u := by
      rw [rat_abs_mul]
      exact rat_mul_le_mul Rat.abs_nonneg Rat.abs_nonneg hsum_ex hδ
    have htri := rat_abs_add_le
      (((fl1 - ex1) + (fl2 - ex2)) * (1 + δ))
      ((ex1 + ex2) * δ)
    have hgs := gamma_step u (k1 + k2 + 1)
    have hcomb : gamma u (k1 + k2 + 1) * (abs1 + abs2) * (1 + u) + (abs1 + abs2) * u
        = (gamma u (k1 + k2 + 1) * (1 + u) + u) * (abs1 + abs2) := by grind
    rw [hgs] at hcomb
    grind
  have htri := rat_abs_sub_le (M.fadd fl1 fl2) (rDot a b) (flDotAcc M 0 a b)
  rw [rat_abs_sub_comm (rDot a b) (flDotAcc M 0 a b)] at htri
  rw [hex_split] at htri
  rw [habs_split] at hseq ⊢
  grind

/-- Budget-checked Split-K reduction: if `2 * γ(u, k1 + k2 + 2) ≤ eps`, then Split-K
    parallel reduction stays within relative error budget `eps` of sequential `flDotAcc`. -/
theorem flSplitK_within_budget {u eps : Rat} (M : FloatModel u) {k1 k2 : Nat}
    (hbud : 2 * gamma u (k1 + k2 + 2) ≤ eps)
    (a b : Fin (k1 + k2) → Rat) :
    (M.fadd
        (flDotAcc M 0 (fun i : Fin k1 => a ⟨i.val, by omega⟩) (fun i : Fin k1 => b ⟨i.val, by omega⟩))
        (flDotAcc M 0 (fun j : Fin k2 => a ⟨k1 + j.val, by omega⟩) (fun j : Fin k2 => b ⟨k1 + j.val, by omega⟩))
      - flDotAcc M 0 a b).abs
      ≤ eps * rAbsDot a b := by
  have hd := flSplitK_diff M a b
  have hmono : gamma u (k1 + k2 + 1) ≤ gamma u (k1 + k2 + 2) := gamma_mono M.hu (by omega)
  have hsum : gamma u (k1 + k2 + 1) + gamma u (k1 + k2 + 2) ≤ eps := by grind
  have hmul := Rat.mul_le_mul_of_nonneg_right hsum (rAbsDot_nonneg a b)
  exact Rat.le_trans hd hmul

/-! ## 6. Strict Bit-Exact 3D Non-Dividing In-Place Tiling for Arbitrary Non-Associative `(fadd, fmul)` -/

section GenericExactTiling

variable {α : Type} (fadd fmul : α → α → α)

abbrev GMat (α : Type) (m n : Nat) := Fin m → Fin n → α

def genMatMul {m k n : Nat}
    (A : GMat α m k) (B : GMat α k n) (C : GMat α m n) : GMat α m n :=
  fun i j => genDotAcc fadd fmul (C i j) (fun t => A i t) (fun t => B t j)

def genExtractSlice {m n : Nat} (M : GMat α m n)
    (off0 off1 sz0 sz1 : Nat) (h0 : off0 + sz0 ≤ m) (h1 : off1 + sz1 ≤ n) :
    GMat α sz0 sz1 :=
  fun i j => M ⟨off0 + i.val, by omega⟩ ⟨off1 + j.val, by omega⟩

def genInsertSlice {m n sz0 sz1 : Nat} (src : GMat α sz0 sz1) (dst : GMat α m n)
    (off0 off1 : Nat) : GMat α m n :=
  fun i j =>
    if h : off0 ≤ i.val ∧ i.val < off0 + sz0 ∧ off1 ≤ j.val ∧ j.val < off1 + sz1 then
      src ⟨i.val - off0, by omega⟩ ⟨j.val - off1, by omega⟩
    else
      dst i j

theorem genDotAcc_congr_eq {m n : Nat} (h : m = n) (init : α)
    (a1 b1 : Fin m → α) (a2 b2 : Fin n → α)
    (ha : ∀ i : Fin m, a1 i = a2 ⟨i.val, by omega⟩)
    (hb : ∀ i : Fin m, b1 i = b2 ⟨i.val, by omega⟩) :
    genDotAcc fadd fmul init a1 b1 = genDotAcc fadd fmul init a2 b2 := by
  subst h
  have ha' : a1 = a2 := funext ha
  have hb' : b1 = b2 := funext hb
  rw [ha', hb']

/-- Generalized prefix-concatenation of left-to-right `genDotAcc` with ZERO
    associativity or commutativity assumptions on `fadd`/`fmul`. -/
theorem genDotAcc_concat {k : Nat} (init : α) (a b : Fin k → α)
    (off sz : Nat) (h : off + sz ≤ k) :
    genDotAcc fadd fmul
      (genDotAcc fadd fmul init
        (fun t : Fin off => a ⟨t.val, by omega⟩)
        (fun t : Fin off => b ⟨t.val, by omega⟩))
      (fun t : Fin sz => a ⟨off + t.val, by omega⟩)
      (fun t : Fin sz => b ⟨off + t.val, by omega⟩)
    = genDotAcc fadd fmul init
        (fun t : Fin (off + sz) => a ⟨t.val, by omega⟩)
        (fun t : Fin (off + sz) => b ⟨t.val, by omega⟩) := by
  induction sz with
  | zero =>
      exact genDotAcc_congr_eq fadd fmul (by omega) init _ _ _ _ (fun _ => rfl) (fun _ => rfl)
  | succ sz ih =>
      have hlhs :
          genDotAcc fadd fmul
            (genDotAcc fadd fmul init
              (fun t : Fin off => a ⟨t.val, by omega⟩)
              (fun t : Fin off => b ⟨t.val, by omega⟩))
            (fun t : Fin (sz + 1) => a ⟨off + t.val, by omega⟩)
            (fun t : Fin (sz + 1) => b ⟨off + t.val, by omega⟩)
          = fadd
              (genDotAcc fadd fmul init
                (fun t : Fin (off + sz) => a ⟨t.val, by omega⟩)
                (fun t : Fin (off + sz) => b ⟨t.val, by omega⟩))
              (fmul (a ⟨off + sz, by omega⟩) (b ⟨off + sz, by omega⟩)) := by
        simp only [genDotAcc]
        rw [ih (by omega)]
      have hrhs :
          genDotAcc fadd fmul init
            (fun t : Fin (off + (sz + 1)) => a ⟨t.val, by omega⟩)
            (fun t : Fin (off + (sz + 1)) => b ⟨t.val, by omega⟩)
          = fadd
              (genDotAcc fadd fmul init
                (fun t : Fin (off + sz) => a ⟨t.val, by omega⟩)
                (fun t : Fin (off + sz) => b ⟨t.val, by omega⟩))
              (fmul (a ⟨off + sz, by omega⟩) (b ⟨off + sz, by omega⟩)) := by
        have h1 : off + (sz + 1) = (off + sz) + 1 := by omega
        rw [genDotAcc_congr_eq fadd fmul h1 init _ _
              (fun t : Fin ((off + sz) + 1) => a ⟨t.val, by omega⟩)
              (fun t : Fin ((off + sz) + 1) => b ⟨t.val, by omega⟩)
              (fun _ => rfl) (fun _ => rfl)]
        rfl
      rw [hlhs, hrhs]

def genTileLoopK {m k n : Nat} (A : GMat α m k) (B : GMat α k n)
    (im in_ sm sn : Nat) (hm : im + sm ≤ m) (hn : in_ + sn ≤ n)
    (tk : Nat) (htk : 0 < tk) :
    (ik : Nat) → GMat α sm sn → GMat α sm sn
  | ik, acc =>
      if hlt : ik < k then
        let sk := min tk (k - ik)
        let A_sub := genExtractSlice A im ik sm sk hm (by omega)
        let B_sub := genExtractSlice B ik in_ sk sn (by omega) hn
        let acc' := genMatMul fadd fmul A_sub B_sub acc
        genTileLoopK A B im in_ sm sn hm hn tk htk (ik + tk) acc'
      else
        acc
termination_by ik _ => k - ik

theorem genTileLoopK_eq {m k n : Nat} (A : GMat α m k) (B : GMat α k n)
    (im in_ sm sn : Nat) (hm : im + sm ≤ m) (hn : in_ + sn ≤ n)
    (tk : Nat) (htk : 0 < tk)
    (ik : Nat) (hik : ik ≤ k) (C0 : GMat α sm sn) (i : Fin sm) (j : Fin sn) :
    genTileLoopK fadd fmul A B im in_ sm sn hm hn tk htk ik
      (fun ii jj => genDotAcc fadd fmul (C0 ii jj)
        (fun t : Fin ik => A ⟨im + ii.val, by omega⟩ ⟨t.val, by omega⟩)
        (fun t : Fin ik => B ⟨t.val, by omega⟩ ⟨in_ + jj.val, by omega⟩))
      i j
    = genDotAcc fadd fmul (C0 i j)
        (fun t : Fin k => A ⟨im + i.val, by omega⟩ t)
        (fun t : Fin k => B t ⟨in_ + j.val, by omega⟩) := by
  unfold genTileLoopK
  split
  · rename_i hlt
    dsimp only
    let sk := min tk (k - ik)
    have hsk_le : ik + sk ≤ k := by omega
    have hnext_eq :
        genMatMul fadd fmul
          (genExtractSlice A im ik sm sk hm (by omega))
          (genExtractSlice B ik in_ sk sn (by omega) hn)
          (fun ii jj => genDotAcc fadd fmul (C0 ii jj)
            (fun t : Fin ik => A ⟨im + ii.val, by omega⟩ ⟨t.val, by omega⟩)
            (fun t : Fin ik => B ⟨t.val, by omega⟩ ⟨in_ + jj.val, by omega⟩))
        = (fun ii jj => genDotAcc fadd fmul (C0 ii jj)
            (fun t : Fin (ik + sk) => A ⟨im + ii.val, by omega⟩ ⟨t.val, by omega⟩)
            (fun t : Fin (ik + sk) => B ⟨t.val, by omega⟩ ⟨in_ + jj.val, by omega⟩)) := by
      funext ii jj
      exact genDotAcc_concat fadd fmul (C0 ii jj)
        (fun t : Fin k => A ⟨im + ii.val, by omega⟩ t)
        (fun t : Fin k => B t ⟨in_ + jj.val, by omega⟩)
        ik sk hsk_le
    rw [hnext_eq]
    by_cases hdone : ik + tk ≤ k
    · have hsk_eq : sk = tk := by omega
      have hstep := genTileLoopK_eq A B im in_ sm sn hm hn tk htk (ik + tk) hdone C0 i j
      have hcast :
          (fun ii jj => genDotAcc fadd fmul (C0 ii jj)
            (fun t : Fin (ik + sk) => A ⟨im + ii.val, by omega⟩ ⟨t.val, by omega⟩)
            (fun t : Fin (ik + sk) => B ⟨t.val, by omega⟩ ⟨in_ + jj.val, by omega⟩))
          = (fun ii jj => genDotAcc fadd fmul (C0 ii jj)
            (fun t : Fin (ik + tk) => A ⟨im + ii.val, by omega⟩ ⟨t.val, by omega⟩)
            (fun t : Fin (ik + tk) => B ⟨t.val, by omega⟩ ⟨in_ + jj.val, by omega⟩)) := by
        funext ii jj
        exact genDotAcc_congr_eq fadd fmul (by omega) (C0 ii jj) _ _ _ _ (fun _ => rfl) (fun _ => rfl)
      rw [hcast]
      exact hstep
    · have hsk_eq : ik + sk = k := by omega
      unfold genTileLoopK
      split
      · omega
      · exact genDotAcc_congr_eq fadd fmul hsk_eq (C0 i j) _ _ _ _ (fun _ => rfl) (fun _ => rfl)
  · have heq : ik = k := by omega
    exact genDotAcc_congr_eq fadd fmul heq (C0 i j) _ _ _ _ (fun _ => rfl) (fun _ => rfl)
termination_by k - ik

def genTileLoopN {m k n : Nat} (A : GMat α m k) (B : GMat α k n)
    (im sm : Nat) (hm : im + sm ≤ m)
    (tn tk : Nat) (htn : 0 < tn) (htk : 0 < tk) :
    (in_ : Nat) → GMat α m n → GMat α m n
  | in_, C =>
      if hlt : in_ < n then
        let sn := min tn (n - in_)
        let C_sub := genExtractSlice C im in_ sm sn hm (by omega)
        let C_sub' := genTileLoopK fadd fmul A B im in_ sm sn hm (by omega) tk htk 0 C_sub
        let C' := genInsertSlice C_sub' C im in_
        genTileLoopN A B im sm hm tn tk htn htk (in_ + tn) C'
      else
        C
termination_by in_ _ => n - in_

theorem genTileLoopN_eq {m k n : Nat} (A : GMat α m k) (B : GMat α k n)
    (im sm : Nat) (hm : im + sm ≤ m)
    (tn tk : Nat) (htn : 0 < tn) (htk : 0 < tk)
    (in_ : Nat) (C : GMat α m n) (i : Fin m) (j : Fin n) :
    genTileLoopN fadd fmul A B im sm hm tn tk htn htk in_ C i j =
      if im ≤ i.val ∧ i.val < im + sm ∧ in_ ≤ j.val then
        genMatMul fadd fmul A B C i j
      else
        C i j := by
  unfold genTileLoopN
  split
  · rename_i hlt
    let sn := min tn (n - in_)
    rw [genTileLoopN_eq A B im sm hm tn tk htn htk (in_ + tn)]
    have hK0 : ∀ ii jj,
        genTileLoopK fadd fmul A B im in_ sm sn hm (by omega) tk htk 0
          (genExtractSlice C im in_ sm sn hm (by omega)) ii jj
        = genMatMul fadd fmul A B C ⟨im + ii.val, by omega⟩ ⟨in_ + jj.val, by omega⟩ := by
      intro ii jj
      exact genTileLoopK_eq fadd fmul A B im in_ sm sn hm (by omega) tk htk
        0 (Nat.zero_le k) (genExtractSlice C im in_ sm sn hm (by omega)) ii jj
    split
    · rename_i hge
      have h_not_cur : ¬(im ≤ i.val ∧ i.val < im + sm ∧ in_ ≤ j.val ∧ j.val < in_ + sn) := by omega
      have h_in_orig : im ≤ i.val ∧ i.val < im + sm ∧ in_ ≤ j.val := by omega
      split
      · simp only [genMatMul, genInsertSlice]
        have hC : (if h : im ≤ i.val ∧ i.val < im + sm ∧ in_ ≤ j.val ∧ j.val < in_ + sn
                   then genTileLoopK fadd fmul A B im in_ sm sn hm (by omega) tk htk 0
                          (genExtractSlice C im in_ sm sn hm (by omega))
                          ⟨i.val - im, by omega⟩ ⟨j.val - in_, by omega⟩
                   else C i j) = C i j := by
          split
          · contradiction
          · rfl
        rw [hC]
      · contradiction
    · rename_i hnge
      simp only [genInsertSlice]
      split
      · rename_i hcur
        have h_in_orig : im ≤ i.val ∧ i.val < im + sm ∧ in_ ≤ j.val := by omega
        split
        · rw [hK0]
          have hi_eq : (⟨im + (i.val - im), by omega⟩ : Fin m) = i := Fin.ext (by dsimp; omega)
          have hj_eq : (⟨in_ + (j.val - in_), by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
          rw [hi_eq, hj_eq]
        · contradiction
      · rename_i hncur
        split
        · omega
        · rfl
  · rename_i hnlt
    split
    · omega
    · rfl
termination_by n - in_

def genTileLoopM {m k n : Nat} (A : GMat α m k) (B : GMat α k n)
    (tm tn tk : Nat) (htm : 0 < tm) (htn : 0 < tn) (htk : 0 < tk) :
    (im : Nat) → GMat α m n → GMat α m n
  | im, C =>
      if hlt : im < m then
        let sm := min tm (m - im)
        let C' := genTileLoopN fadd fmul A B im sm (by omega) tn tk htn htk 0 C
        genTileLoopM A B tm tn tk htm htn htk (im + tm) C'
      else
        C
termination_by im _ => m - im

theorem genTileLoopM_eq {m k n : Nat} (A : GMat α m k) (B : GMat α k n)
    (tm tn tk : Nat) (htm : 0 < tm) (htn : 0 < tn) (htk : 0 < tk)
    (im : Nat) (C : GMat α m n) (i : Fin m) (j : Fin n) :
    genTileLoopM fadd fmul A B tm tn tk htm htn htk im C i j =
      if im ≤ i.val then genMatMul fadd fmul A B C i j else C i j := by
  unfold genTileLoopM
  split
  · rename_i hlt
    let sm := min tm (m - im)
    rw [genTileLoopM_eq A B tm tn tk htm htn htk (im + tm)]
    split
    · rename_i hge
      have h_in_orig : im ≤ i.val := by omega
      split
      · simp only [genMatMul]
        rw [genTileLoopN_eq]
        split
        · omega
        · rfl
      · contradiction
    · rename_i hnge
      rw [genTileLoopN_eq]
      split
      · rename_i hcur
        split
        · rfl
        · omega
      · rename_i hncur
        split
        · omega
        · rfl
  · rename_i hnlt
    split
    · omega
    · rfl
termination_by m - im

/-- In-place 3D `(M, N, K)` non-dividing tiled matmul over arbitrary `(fadd, fmul)`. -/
def genTiledMatMulMNK {m k n : Nat}
    (A : GMat α m k) (B : GMat α k n) (C : GMat α m n)
    (tm tn tk : Nat) (htm : 0 < tm) (htn : 0 < tn) (htk : 0 < tk) : GMat α m n :=
  genTileLoopM fadd fmul A B tm tn tk htm htn htk 0 C

/-- Strict bit-exact soundness of 3D `(M, N, K)` non-dividing in-place tiling for ANY
    non-associative, non-commutative `(fadd, fmul)` — including strict IEEE-754 floats. -/
theorem genTiledMatMulMNK_exact {m k n : Nat}
    (A : GMat α m k) (B : GMat α k n) (C : GMat α m n)
    (tm tn tk : Nat) (htm : 0 < tm) (htn : 0 < tn) (htk : 0 < tk) :
    genTiledMatMulMNK fadd fmul A B C tm tn tk htm htn htk = genMatMul fadd fmul A B C := by
  funext i j
  unfold genTiledMatMulMNK
  rw [genTileLoopM_eq]
  split
  · rfl
  · omega

def genTileLoopM_inner {m k n : Nat} (A : GMat α m k) (B : GMat α k n)
    (in_ sn : Nat) (hn : in_ + sn ≤ n)
    (tm tk : Nat) (htm : 0 < tm) (htk : 0 < tk) :
    (im : Nat) → GMat α m n → GMat α m n
  | im, C =>
      if hlt : im < m then
        let sm := min tm (m - im)
        let C_sub := genExtractSlice C im in_ sm sn (by omega) hn
        let C_sub' := genTileLoopK fadd fmul A B im in_ sm sn (by omega) hn tk htk 0 C_sub
        let C' := genInsertSlice C_sub' C im in_
        genTileLoopM_inner A B in_ sn hn tm tk htm htk (im + tm) C'
      else
        C
termination_by im _ => m - im

theorem genTileLoopM_inner_eq {m k n : Nat} (A : GMat α m k) (B : GMat α k n)
    (in_ sn : Nat) (hn : in_ + sn ≤ n)
    (tm tk : Nat) (htm : 0 < tm) (htk : 0 < tk)
    (im : Nat) (C : GMat α m n) (i : Fin m) (j : Fin n) :
    genTileLoopM_inner fadd fmul A B in_ sn hn tm tk htm htk im C i j =
      if im ≤ i.val ∧ in_ ≤ j.val ∧ j.val < in_ + sn then
        genMatMul fadd fmul A B C i j
      else
        C i j := by
  unfold genTileLoopM_inner
  split
  · rename_i hlt
    let sm := min tm (m - im)
    rw [genTileLoopM_inner_eq A B in_ sn hn tm tk htm htk (im + tm)]
    have hK0 : ∀ ii jj,
        genTileLoopK fadd fmul A B im in_ sm sn (by omega) hn tk htk 0
          (genExtractSlice C im in_ sm sn (by omega) hn) ii jj
        = genMatMul fadd fmul A B C ⟨im + ii.val, by omega⟩ ⟨in_ + jj.val, by omega⟩ := by
      intro ii jj
      exact genTileLoopK_eq fadd fmul A B im in_ sm sn (by omega) hn tk htk
        0 (Nat.zero_le k) (genExtractSlice C im in_ sm sn (by omega) hn) ii jj
    split
    · rename_i hge
      have h_not_cur : ¬(im ≤ i.val ∧ i.val < im + sm ∧ in_ ≤ j.val ∧ j.val < in_ + sn) := by omega
      have h_in_orig : im ≤ i.val ∧ in_ ≤ j.val ∧ j.val < in_ + sn := by omega
      split
      · simp only [genMatMul, genInsertSlice]
        have hC : (if h : im ≤ i.val ∧ i.val < im + sm ∧ in_ ≤ j.val ∧ j.val < in_ + sn
                   then genTileLoopK fadd fmul A B im in_ sm sn (by omega) hn tk htk 0
                          (genExtractSlice C im in_ sm sn (by omega) hn)
                          ⟨i.val - im, by omega⟩ ⟨j.val - in_, by omega⟩
                   else C i j) = C i j := by
          split
          · contradiction
          · rfl
        rw [hC]
      · contradiction
    · rename_i hnge
      simp only [genInsertSlice]
      split
      · rename_i hcur
        have h_in_orig : im ≤ i.val ∧ in_ ≤ j.val ∧ j.val < in_ + sn := by omega
        split
        · rw [hK0]
          have hi_eq : (⟨im + (i.val - im), by omega⟩ : Fin m) = i := Fin.ext (by dsimp; omega)
          have hj_eq : (⟨in_ + (j.val - in_), by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
          rw [hi_eq, hj_eq]
        · contradiction
      · rename_i hncur
        split
        · omega
        · rfl
  · rename_i hnlt
    split
    · omega
    · rfl
termination_by m - im

def genTileLoopN_outer {m k n : Nat} (A : GMat α m k) (B : GMat α k n)
    (tm tn tk : Nat) (htm : 0 < tm) (htn : 0 < tn) (htk : 0 < tk) :
    (in_ : Nat) → GMat α m n → GMat α m n
  | in_, C =>
      if hlt : in_ < n then
        let sn := min tn (n - in_)
        let C' := genTileLoopM_inner fadd fmul A B in_ sn (by omega) tm tk htm htk 0 C
        genTileLoopN_outer A B tm tn tk htm htn htk (in_ + tn) C'
      else
        C
termination_by in_ _ => n - in_

theorem genTileLoopN_outer_eq {m k n : Nat} (A : GMat α m k) (B : GMat α k n)
    (tm tn tk : Nat) (htm : 0 < tm) (htn : 0 < tn) (htk : 0 < tk)
    (in_ : Nat) (C : GMat α m n) (i : Fin m) (j : Fin n) :
    genTileLoopN_outer fadd fmul A B tm tn tk htm htn htk in_ C i j =
      if in_ ≤ j.val then genMatMul fadd fmul A B C i j else C i j := by
  unfold genTileLoopN_outer
  split
  · rename_i hlt
    let sn := min tn (n - in_)
    rw [genTileLoopN_outer_eq A B tm tn tk htm htn htk (in_ + tn)]
    split
    · rename_i hge
      have h_in_orig : in_ ≤ j.val := by omega
      split
      · simp only [genMatMul]
        rw [genTileLoopM_inner_eq]
        split
        · omega
        · rfl
      · contradiction
    · rename_i hnge
      rw [genTileLoopM_inner_eq]
      split
      · rename_i hcur
        split
        · rfl
        · omega
      · rename_i hncur
        split
        · omega
        · rfl
  · rename_i hnlt
    split
    · omega
    · rfl
termination_by n - in_

/-- In-place 3D `(N, M, K)` non-dividing tiled matmul over arbitrary `(fadd, fmul)`. -/
def genTiledMatMulNMK {m k n : Nat}
    (A : GMat α m k) (B : GMat α k n) (C : GMat α m n)
    (tm tn tk : Nat) (htm : 0 < tm) (htn : 0 < tn) (htk : 0 < tk) : GMat α m n :=
  genTileLoopN_outer fadd fmul A B tm tn tk htm htn htk 0 C

/-- Strict bit-exact soundness of 3D `(N, M, K)` non-dividing in-place tiling for ANY
    non-associative, non-commutative `(fadd, fmul)`. -/
theorem genTiledMatMulNMK_exact {m k n : Nat}
    (A : GMat α m k) (B : GMat α k n) (C : GMat α m n)
    (tm tn tk : Nat) (htm : 0 < tm) (htn : 0 < tn) (htk : 0 < tk) :
    genTiledMatMulNMK fadd fmul A B C tm tn tk htm htn htk = genMatMul fadd fmul A B C := by
  funext i j
  unfold genTiledMatMulNMK
  rw [genTileLoopN_outer_eq]
  split
  · rfl
  · omega

theorem genTiledMatMul_interchange_exact {m k n : Nat}
    (A : GMat α m k) (B : GMat α k n) (C : GMat α m n)
    (tm tn tk : Nat) (htm : 0 < tm) (htn : 0 < tn) (htk : 0 < tk) :
    genTiledMatMulMNK fadd fmul A B C tm tn tk htm htn htk
      = genTiledMatMulNMK fadd fmul A B C tm tn tk htm htn htk := by
  rw [genTiledMatMulMNK_exact, genTiledMatMulNMK_exact]

end GenericExactTiling

end FloatSem
