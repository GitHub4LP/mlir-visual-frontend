/-
  Formal Semantics & Soundness Proofs for Multi-Channel Strided 2D Convolution
  (`linalg.generic` with 3 reduction axes + affine offset maps `oh*sh + kh`)
  and the `im2col + matmul = conv2d` Transformation.

  Pure Lean 4 core (zero external dependencies, zero `sorry`, zero warnings).
  All theorems hold for ALL bitwidths `w : Nat`, ALL spatial/kernel/channel
  dimensions `IH, IW, OH, OW, KH, KW, IC, OC : Nat`, and ALL strides `sh, sw : Nat`.
-/

namespace ConvSem

abbrev Mat (m n : Nat) (α : Type) := Fin m → Fin n → α
abbrev Ten3 (d0 d1 d2 : Nat) (α : Type) := Fin d0 → Fin d1 → Fin d2 → α
abbrev Ten4 (d0 d1 d2 d3 : Nat) (α : Type) := Fin d0 → Fin d1 → Fin d2 → Fin d3 → α

def sumFin {w : Nat} : {k : Nat} → (Fin k → BitVec w) → BitVec w
  | 0,     _ => 0#w
  | k + 1, f => sumFin (fun i : Fin k => f i.castSucc) + f (Fin.last k)

def matAdd {w m n : Nat} (A B : Mat m n (BitVec w)) : Mat m n (BitVec w) :=
  fun i j => A i j + B i j

def matMul {w m k n : Nat} (A : Mat m k (BitVec w)) (B : Mat k n (BitVec w)) : Mat m n (BitVec w) :=
  fun i j => sumFin (fun t => A i t * B t j)

-- ============================================================================
-- Summation Algebra & 2D Reduction Flattening (`∑_i ∑_j = ∑_{p < a*b}`)
-- ============================================================================

theorem sumFin_add {w k : Nat} (f g : Fin k → BitVec w) :
    sumFin (fun i => f i + g i) = sumFin f + sumFin g := by
  induction k with
  | zero => simp [sumFin]
  | succ k ih =>
    simp only [sumFin, ih]
    grind

theorem sumFin_congr_eq {w m n : Nat} (h : m = n) (f : Fin m → BitVec w) (g : Fin n → BitVec w)
    (hfg : ∀ i : Fin m, f i = g ⟨i.val, h ▸ i.isLt⟩) :
    sumFin f = sumFin g := by
  subst h
  congr 1
  funext i
  exact hfg i

theorem sumFin_append {w a b : Nat} (f : Fin (a + b) → BitVec w) :
    sumFin f =
      sumFin (fun i : Fin a => f ⟨i.val, by omega⟩) +
      sumFin (fun j : Fin b => f ⟨a + j.val, by omega⟩) := by
  induction b with
  | zero =>
    have h : sumFin (fun j : Fin 0 => f ⟨a + j.val, by omega⟩) = 0#w := rfl
    rw [h]
    have hl : sumFin f = sumFin (fun i : Fin a => f ⟨i.val, by omega⟩) := by
      congr 1
    rw [hl]
    grind
  | succ b ih =>
    have hstep :
        sumFin f =
          sumFin (fun p : Fin (a + b) => f ⟨p.val, by omega⟩) +
          f ⟨a + b, by omega⟩ := rfl
    have hr :
        sumFin (fun j : Fin (b + 1) => f ⟨a + j.val, by omega⟩) =
          sumFin (fun j : Fin b => f ⟨a + j.val, by omega⟩) +
          f ⟨a + b, by omega⟩ := by
      simp only [sumFin, Fin.val_castSucc, Fin.val_last]
    rw [hstep, ih (fun p : Fin (a + b) => f ⟨p.val, by omega⟩), hr]
    grind

private theorem div_lt_of_lt_mul_right {p a b : Nat} (h : p < a * b) : p / b < a := by
  have hb : 0 < b := by
    cases b with
    | zero => simp at h
    | succ b' => exact Nat.succ_pos b'
  exact (Nat.div_lt_iff_lt_mul hb).mpr h

private theorem mod_lt_of_lt_mul_right {p a b : Nat} (h : p < a * b) : p % b < b := by
  have hb : 0 < b := by
    cases b with
    | zero => simp at h
    | succ b' => exact Nat.succ_pos b'
  exact Nat.mod_lt p hb

/-- Theorem 1 (2D Reduction Flattening):
    Nested reduction `∑_{i : Fin a} ∑_{j : Fin b} f i j` equals flattened 1D reduction
    `∑_{p : Fin (a * b)} f (p / b) (p % b)` for ALL `w, a, b : Nat`. -/
theorem sumFin_flatten {w a b : Nat} (f : Fin a → Fin b → BitVec w) :
    sumFin (fun i : Fin a => sumFin (fun j : Fin b => f i j)) =
    sumFin (fun p : Fin (a * b) =>
      f ⟨p.val / b, div_lt_of_lt_mul_right p.isLt⟩
        ⟨p.val % b, mod_lt_of_lt_mul_right p.isLt⟩) := by
  induction a with
  | zero =>
    symm
    exact sumFin_congr_eq (Nat.zero_mul b) _ (fun _ : Fin 0 => 0#w) (fun p => absurd p.isLt (by simp))
  | succ a ih =>
    simp only [sumFin]
    rw [ih (fun i j => f i.castSucc j)]
    have hmul : (a + 1) * b = a * b + b := Nat.succ_mul a b
    let g : Fin (a * b + b) → BitVec w := fun p =>
      have hp : p.val < (a + 1) * b := by omega
      f ⟨p.val / b, div_lt_of_lt_mul_right hp⟩ ⟨p.val % b, mod_lt_of_lt_mul_right hp⟩
    have hcast :
        sumFin (fun p : Fin ((a + 1) * b) =>
          f ⟨p.val / b, div_lt_of_lt_mul_right p.isLt⟩
            ⟨p.val % b, mod_lt_of_lt_mul_right p.isLt⟩) =
        sumFin g :=
      sumFin_congr_eq hmul _ g (fun _ => rfl)
    rw [hcast, sumFin_append g]
    congr 1
    congr 1
    funext j
    simp only [g, Fin.last]
    have hb : 0 < b := Nat.lt_of_le_of_lt (Nat.zero_le j.val) j.isLt
    have hdiv : (a * b + j.val) / b = a := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt j.isLt, Nat.zero_add]
    have hmod : (a * b + j.val) % b = j.val := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
    have hlt : a * b + j.val < (a + 1) * b := by omega
    have hi : (⟨(a * b + j.val) / b, div_lt_of_lt_mul_right hlt⟩ : Fin (a + 1)) = ⟨a, by omega⟩ :=
      Fin.ext (by dsimp; exact hdiv)
    have hj : (⟨(a * b + j.val) % b, mod_lt_of_lt_mul_right hlt⟩ : Fin b) = j :=
      Fin.ext (by dsimp; exact hmod)
    rw [hi, hj]

-- ============================================================================
-- Strided Multi-Channel 2D Convolution (`conv2dHWC`) & `im2col + matmul`
-- ============================================================================

/-- Direct 3-reduction-axis strided multi-channel 2D convolution (MLIR `linalg.generic`
    with affine offset map `(oh, ow, oc, kh, kw, ic) -> (oh*sh + kh, ow*sw + kw, ic)`). -/
def conv2dHWC {w IH IW OH OW KH KW IC OC : Nat}
    (sh sw : Nat)
    (hH : ∀ (oh : Fin OH) (kh : Fin KH), oh.val * sh + kh.val < IH)
    (hW : ∀ (ow : Fin OW) (kw : Fin KW), ow.val * sw + kw.val < IW)
    (Img : Ten3 IH IW IC (BitVec w))
    (Ker : Ten4 KH KW IC OC (BitVec w))
    (Init : Ten3 OH OW OC (BitVec w)) : Ten3 OH OW OC (BitVec w) :=
  fun oh ow oc =>
    Init oh ow oc +
    sumFin (fun kh : Fin KH =>
      sumFin (fun kw : Fin KW =>
        sumFin (fun ic : Fin IC =>
          Img ⟨oh.val * sh + kh.val, hH oh kh⟩ ⟨ow.val * sw + kw.val, hW ow kw⟩ ic *
          Ker kh kw ic oc)))

/-- Exact MLIR `im2col` (`tensor.generate` materializing `(OH*OW) × ((KH*KW)*IC)` patch matrix). -/
def im2colHWC {w IH IW OH OW KH KW IC : Nat}
    (sh sw : Nat)
    (hH : ∀ (oh : Fin OH) (kh : Fin KH), oh.val * sh + kh.val < IH)
    (hW : ∀ (ow : Fin OW) (kw : Fin KW), ow.val * sw + kw.val < IW)
    (Img : Ten3 IH IW IC (BitVec w)) :
    Mat (OH * OW) ((KH * KW) * IC) (BitVec w) :=
  fun row col =>
    let oh : Fin OH := ⟨row.val / OW, div_lt_of_lt_mul_right row.isLt⟩
    let ow : Fin OW := ⟨row.val % OW, mod_lt_of_lt_mul_right row.isLt⟩
    let q  : Fin (KH * KW) := ⟨col.val / IC, div_lt_of_lt_mul_right col.isLt⟩
    let ic : Fin IC := ⟨col.val % IC, mod_lt_of_lt_mul_right col.isLt⟩
    let kh : Fin KH := ⟨q.val / KW, div_lt_of_lt_mul_right q.isLt⟩
    let kw : Fin KW := ⟨q.val % KW, mod_lt_of_lt_mul_right q.isLt⟩
    Img ⟨oh.val * sh + kh.val, hH oh kh⟩ ⟨ow.val * sw + kw.val, hW ow kw⟩ ic

/-- Exact MLIR `tensor.collapse_shape %Ker [[0, 1, 2], [3]]`. -/
def collapseKer {w KH KW IC OC : Nat} (Ker : Ten4 KH KW IC OC (BitVec w)) :
    Mat ((KH * KW) * IC) OC (BitVec w) :=
  fun col oc =>
    let q  : Fin (KH * KW) := ⟨col.val / IC, div_lt_of_lt_mul_right col.isLt⟩
    let ic : Fin IC := ⟨col.val % IC, mod_lt_of_lt_mul_right col.isLt⟩
    let kh : Fin KH := ⟨q.val / KW, div_lt_of_lt_mul_right q.isLt⟩
    let kw : Fin KW := ⟨q.val % KW, mod_lt_of_lt_mul_right q.isLt⟩
    Ker kh kw ic oc

/-- Exact MLIR `tensor.collapse_shape %Init [[0, 1], [2]]`. -/
def collapseInit {w OH OW OC : Nat} (Init : Ten3 OH OW OC (BitVec w)) :
    Mat (OH * OW) OC (BitVec w) :=
  fun row oc =>
    let oh : Fin OH := ⟨row.val / OW, div_lt_of_lt_mul_right row.isLt⟩
    let ow : Fin OW := ⟨row.val % OW, mod_lt_of_lt_mul_right row.isLt⟩
    Init oh ow oc

private theorem spatial_idx_lt {OH OW : Nat} (oh : Fin OH) (ow : Fin OW) :
    oh.val * OW + ow.val < OH * OW := by
  have h1 : (oh.val + 1) * OW ≤ OH * OW := Nat.mul_le_mul_right OW oh.isLt
  have h2 : (oh.val + 1) * OW = oh.val * OW + OW := Nat.succ_mul oh.val OW
  omega

/-- Exact MLIR `tensor.expand_shape %omat [[0, 1], [2]] output_shape [OH, OW, OC]`. -/
def expandOut {w OH OW OC : Nat} (M : Mat (OH * OW) OC (BitVec w)) :
    Ten3 OH OW OC (BitVec w) :=
  fun oh ow oc => M ⟨oh.val * OW + ow.val, spatial_idx_lt oh ow⟩ oc

-- ============================================================================
-- Crown-Jewel Convolution Theorems
-- ============================================================================

/-- Theorem 2 (Kernel Linearity / Filter Fusion):
    `conv2d(Img, K1 + K2, Init) = conv2d(Img, K1, Init) + conv2d(Img, K2, 0)`. -/
theorem conv2dHWC_linear_kernel {w IH IW OH OW KH KW IC OC : Nat}
    (sh sw : Nat)
    (hH : ∀ (oh : Fin OH) (kh : Fin KH), oh.val * sh + kh.val < IH)
    (hW : ∀ (ow : Fin OW) (kw : Fin KW), ow.val * sw + kw.val < IW)
    (Img : Ten3 IH IW IC (BitVec w))
    (K1 K2 : Ten4 KH KW IC OC (BitVec w))
    (Init : Ten3 OH OW OC (BitVec w)) :
    conv2dHWC sh sw hH hW Img (fun kh kw ic oc => K1 kh kw ic oc + K2 kh kw ic oc) Init =
    fun oh ow oc =>
      conv2dHWC sh sw hH hW Img K1 Init oh ow oc +
      conv2dHWC sh sw hH hW Img K2 (fun _ _ _ => 0#w) oh ow oc := by
  funext oh ow oc
  simp only [conv2dHWC]
  have h_inner :
      ∀ kh kw,
        sumFin (fun ic : Fin IC =>
          Img ⟨oh.val * sh + kh.val, hH oh kh⟩ ⟨ow.val * sw + kw.val, hW ow kw⟩ ic *
          (K1 kh kw ic oc + K2 kh kw ic oc)) =
        sumFin (fun ic : Fin IC =>
          Img ⟨oh.val * sh + kh.val, hH oh kh⟩ ⟨ow.val * sw + kw.val, hW ow kw⟩ ic * K1 kh kw ic oc) +
        sumFin (fun ic : Fin IC =>
          Img ⟨oh.val * sh + kh.val, hH oh kh⟩ ⟨ow.val * sw + kw.val, hW ow kw⟩ ic * K2 kh kw ic oc) := by
    intro kh kw
    rw [← sumFin_add]
    congr 1
    funext ic
    grind
  simp only [h_inner, sumFin_add]
  grind

/-- Theorem 3 (Strided Multi-Channel 2D Convolution = `im2col + matmul`):
    For ALL bitwidths `w`, ALL spatial/kernel/channel sizes `IH, IW, OH, OW, KH, KW, IC, OC`,
    and ALL strides `sh, sw`, MLIR `im2col + collapse_shape + linalg.matmul + expand_shape`
    computes the exact same tensor bit-for-bit as direct 3-reduction-axis `conv2d`! -/
theorem conv2dHWC_eq_im2col_matmul {w IH IW OH OW KH KW IC OC : Nat}
    (sh sw : Nat)
    (hH : ∀ (oh : Fin OH) (kh : Fin KH), oh.val * sh + kh.val < IH)
    (hW : ∀ (ow : Fin OW) (kw : Fin KW), ow.val * sw + kw.val < IW)
    (Img : Ten3 IH IW IC (BitVec w))
    (Ker : Ten4 KH KW IC OC (BitVec w))
    (Init : Ten3 OH OW OC (BitVec w)) :
    expandOut (matAdd (collapseInit Init) (matMul (im2colHWC sh sw hH hW Img) (collapseKer Ker))) =
    conv2dHWC sh sw hH hW Img Ker Init := by
  funext oh ow oc
  simp only [expandOut, matAdd, collapseInit, matMul, im2colHWC, collapseKer, conv2dHWC]
  have hOW : 0 < OW := Nat.lt_of_le_of_lt (Nat.zero_le ow.val) ow.isLt
  have hrow_div : (oh.val * OW + ow.val) / OW = oh.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hOW, Nat.div_eq_of_lt ow.isLt, Nat.zero_add]
  have hrow_mod : (oh.val * OW + ow.val) % OW = ow.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ow.isLt]
  have hoh_eq :
      (⟨(oh.val * OW + ow.val) / OW, div_lt_of_lt_mul_right (spatial_idx_lt oh ow)⟩ : Fin OH) = oh :=
    Fin.ext (by dsimp; exact hrow_div)
  have how_eq :
      (⟨(oh.val * OW + ow.val) % OW, mod_lt_of_lt_mul_right (spatial_idx_lt oh ow)⟩ : Fin OW) = ow :=
    Fin.ext (by dsimp; exact hrow_mod)
  simp only [hoh_eq, how_eq]
  congr 1
  -- Flatten `∑_{kh} ∑_{kw}` into `∑_{q : Fin (KH * KW)}`, then flatten `∑_q ∑_{ic}` into `∑_{col : Fin ((KH * KW) * IC)}`
  rw [sumFin_flatten (fun kh kw =>
        sumFin (fun ic : Fin IC =>
          Img ⟨oh.val * sh + kh.val, hH oh kh⟩ ⟨ow.val * sw + kw.val, hW ow kw⟩ ic *
          Ker kh kw ic oc))]
  rw [sumFin_flatten]
  congr 1
  funext t
  simp only [hrow_div, hrow_mod]

end ConvSem
