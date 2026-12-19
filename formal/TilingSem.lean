/-
  Formal Semantics & Soundness Proof of MLIR 3D `(M, N, K)` & `(N, M, K)` Loop Tiling
  and Loop Interchange (`scf.for` + `arith.minsi` + `tensor.extract_slice` +
  `linalg.matmul` + `tensor.insert_slice`).

  Pure Lean 4 core (zero external dependencies, zero `sorry`, zero warnings).
  Proves bit-exact two's-complement equivalence for ALL bitwidths `w : Nat`,
  ALL matrix dimensions `m, k, n : Nat`, and ALL positive tile sizes
  `tm, tn, tk > 0` — INCLUDING arbitrary non-dividing remainder/tail tiles!
-/

namespace TilingSem

abbrev Mat (m n : Nat) (α : Type) := Fin m → Fin n → α

def sumFin {w : Nat} : {k : Nat} → (Fin k → BitVec w) → BitVec w
  | 0,     _ => 0#w
  | k + 1, f => sumFin (fun i : Fin k => f i.castSucc) + f (Fin.last k)

def matAdd {w m n : Nat} (A B : Mat m n (BitVec w)) : Mat m n (BitVec w) :=
  fun i j => A i j + B i j

def matMul {w m k n : Nat} (A : Mat m k (BitVec w)) (B : Mat k n (BitVec w)) : Mat m n (BitVec w) :=
  fun i j => sumFin (fun t => A i t * B t j)

-- ============================================================================
-- Exact MLIR `tensor.extract_slice` & `tensor.insert_slice` Semantics
-- ============================================================================

/-- `tensor.extract_slice A[r0, c0][rs, cs][1, 1]`. -/
def extractSlice {α : Type} {m n : Nat}
    (A : Mat m n α) (r0 c0 rs cs : Nat)
    (hr : r0 + rs ≤ m) (hc : c0 + cs ≤ n) : Mat rs cs α :=
  fun i j => A ⟨r0 + i.val, by omega⟩ ⟨c0 + j.val, by omega⟩

/-- `tensor.insert_slice tile into dst[r0, c0][rs, cs][1, 1]`. -/
def insertSlice {α : Type} {m n rs cs : Nat}
    (tile : Mat rs cs α) (dst : Mat m n α) (r0 c0 : Nat) : Mat m n α :=
  fun i j =>
    if h : r0 ≤ i.val ∧ i.val < r0 + rs ∧ c0 ≤ j.val ∧ j.val < c0 + cs then
      tile ⟨i.val - r0, by omega⟩ ⟨j.val - c0, by omega⟩
    else
      dst i j

-- ============================================================================
-- Reduction Range Splitting Lemmas (`sumRange`)
-- ============================================================================

def sumRange {w k : Nat} (f : Fin k → BitVec w) (lo len : Nat) (h : lo + len ≤ k) : BitVec w :=
  sumFin (fun t : Fin len => f ⟨lo + t.val, by omega⟩)

theorem sumRange_zero {w k : Nat} (f : Fin k → BitVec w) (lo : Nat) (h : lo + 0 ≤ k) :
    sumRange f lo 0 h = 0#w := rfl

theorem sumRange_full {w k : Nat} (f : Fin k → BitVec w) :
    sumRange f 0 k (by omega) = sumFin f := by
  unfold sumRange
  congr 1
  funext t
  congr 1
  apply Fin.ext
  simp

theorem sumRange_congr_len {w k : Nat} (f : Fin k → BitVec w)
    (lo len1 len2 : Nat) (hlen : len1 = len2) (h1 : lo + len1 ≤ k) (h2 : lo + len2 ≤ k) :
    sumRange f lo len1 h1 = sumRange f lo len2 h2 := by
  subst hlen
  rfl

theorem sumRange_split {w k : Nat} (f : Fin k → BitVec w)
    (lo len1 len2 : Nat) (h : lo + (len1 + len2) ≤ k) :
    sumRange f lo (len1 + len2) h =
      sumRange f lo len1 (by omega) + sumRange f (lo + len1) len2 (by omega) := by
  induction len2 with
  | zero =>
    change sumRange f lo len1 (by omega) = sumRange f lo len1 (by omega) + 0#w
    grind
  | succ len2 ih =>
    have h1 : lo + (len1 + len2) ≤ k := by omega
    have hstep :
        sumRange f lo (len1 + (len2 + 1)) h =
          sumRange f lo (len1 + len2) h1 + f ⟨lo + (len1 + len2), by omega⟩ := by
      unfold sumRange
      change sumFin (fun t : Fin ((len1 + len2) + 1) => f ⟨lo + t.val, by omega⟩) =
        sumFin (fun t : Fin (len1 + len2) => f ⟨lo + t.val, by omega⟩) + f ⟨lo + (len1 + len2), by omega⟩
      simp only [sumFin, Fin.val_castSucc, Fin.val_last]
    have hright :
        sumRange f (lo + len1) (len2 + 1) (by omega) =
          sumRange f (lo + len1) len2 (by omega) + f ⟨lo + (len1 + len2), by omega⟩ := by
      unfold sumRange
      simp only [sumFin, Fin.val_castSucc, Fin.val_last]
      congr 2
      apply Fin.ext
      simp [Nat.add_assoc]
    rw [hstep, ih h1, hright]
    grind

-- ============================================================================
-- Inner K-Reduction Tile Loop (`scf.for %p = off to k step tk`)
-- ============================================================================

def matmulTileLoopK {w m k n sm sn : Nat}
    (tk : Nat) (htk : 0 < tk)
    (A : Mat m k (BitVec w)) (B : Mat k n (BitVec w))
    (r0 c0 : Nat) (hr : r0 + sm ≤ m) (hc : c0 + sn ≤ n)
    (off : Nat) (_hoff : off ≤ k)
    (acc : Mat sm sn (BitVec w)) : Mat sm sn (BitVec w) :=
  if hlt : off < k then
    let sk := min tk (k - off)
    let a_tile := extractSlice A r0 off sm sk hr (by omega)
    let b_tile := extractSlice B off c0 sk sn (by omega) hc
    let upd := matAdd acc (matMul a_tile b_tile)
    matmulTileLoopK tk htk A B r0 c0 hr hc (off + sk) (by omega) upd
  else
    acc
termination_by k - off

theorem matmulTileLoopK_inv {w m k n sm sn : Nat}
    (tk : Nat) (htk : 0 < tk)
    (A : Mat m k (BitVec w)) (B : Mat k n (BitVec w))
    (r0 c0 : Nat) (hr : r0 + sm ≤ m) (hc : c0 + sn ≤ n)
    (off : Nat) (_hoff : off ≤ k)
    (acc : Mat sm sn (BitVec w)) :
    matmulTileLoopK tk htk A B r0 c0 hr hc off _hoff acc =
      fun i j =>
        acc i j + sumRange
          (fun t => A ⟨r0 + i.val, by omega⟩ t * B t ⟨c0 + j.val, by omega⟩)
          off (k - off) (by omega) := by
  unfold matmulTileLoopK
  split
  · rename_i hlt
    let sk := min tk (k - off)
    have hsk_pos : 0 < sk := by omega
    have ih := matmulTileLoopK_inv tk htk A B r0 c0 hr hc (off + sk) (by omega)
      (matAdd acc (matMul (extractSlice A r0 off sm sk hr (by omega))
                          (extractSlice B off c0 sk sn (by omega) hc)))
    rw [ih]
    funext i j
    simp only [matAdd, matMul, extractSlice]
    have hsplit := sumRange_split
      (fun t => A ⟨r0 + i.val, by omega⟩ t * B t ⟨c0 + j.val, by omega⟩)
      off sk (k - (off + sk)) (by omega)
    have hlen : sk + (k - (off + sk)) = k - off := by omega
    have hcongr := sumRange_congr_len
      (fun t => A ⟨r0 + i.val, by omega⟩ t * B t ⟨c0 + j.val, by omega⟩)
      off (sk + (k - (off + sk))) (k - off) hlen (by omega) (by omega)
    rw [← hcongr, hsplit]
    unfold sumRange
    grind
  · rename_i hge
    funext i j
    have hzero : k - off = 0 := by omega
    have hcongr := sumRange_congr_len
      (fun t => A ⟨r0 + i.val, by omega⟩ t * B t ⟨c0 + j.val, by omega⟩)
      off (k - off) 0 hzero (by omega) (by omega)
    rw [hcongr, sumRange_zero]
    grind
termination_by k - off

-- ============================================================================
-- Schedule 1: `(M, N, K)` 3D Tiling (`scf.for i -> scf.for j -> scf.for p`)
-- ============================================================================

def matmulTileLoopN {w m k n : Nat}
    (tn tk : Nat) (htn : 0 < tn) (htk : 0 < tk)
    (A : Mat m k (BitVec w)) (B : Mat k n (BitVec w))
    (r0 sm : Nat) (hr : r0 + sm ≤ m)
    (off_n : Nat) (_hoff_n : off_n ≤ n)
    (acc : Mat m n (BitVec w)) : Mat m n (BitVec w) :=
  if hlt : off_n < n then
    let sn := min tn (n - off_n)
    let c_tile0 := extractSlice acc r0 off_n sm sn hr (by omega)
    let c_tile := matmulTileLoopK tk htk A B r0 off_n hr (by omega) 0 (Nat.zero_le k) c_tile0
    let acc' := insertSlice c_tile acc r0 off_n
    matmulTileLoopN tn tk htn htk A B r0 sm hr (off_n + sn) (by omega) acc'
  else
    acc
termination_by n - off_n

theorem matmulTileLoopN_inv {w m k n : Nat}
    (tn tk : Nat) (htn : 0 < tn) (htk : 0 < tk)
    (A : Mat m k (BitVec w)) (B : Mat k n (BitVec w))
    (r0 sm : Nat) (hr : r0 + sm ≤ m)
    (off_n : Nat) (_hoff_n : off_n ≤ n)
    (acc : Mat m n (BitVec w)) :
    matmulTileLoopN tn tk htn htk A B r0 sm hr off_n _hoff_n acc =
      fun i j =>
        if r0 ≤ i.val ∧ i.val < r0 + sm ∧ off_n ≤ j.val then
          acc i j + matMul A B i j
        else
          acc i j := by
  unfold matmulTileLoopN
  split
  · rename_i hlt
    let sn := min tn (n - off_n)
    have hsn_pos : 0 < sn := by omega
    let c_tile0 := extractSlice acc r0 off_n sm sn hr (by omega)
    let c_tile := matmulTileLoopK tk htk A B r0 off_n hr (by omega) 0 (Nat.zero_le k) c_tile0
    let acc' := insertSlice c_tile acc r0 off_n
    have ih := matmulTileLoopN_inv tn tk htn htk A B r0 sm hr (off_n + sn) (by omega) acc'
    rw [ih]
    funext i j
    have hk_eq := matmulTileLoopK_inv tk htk A B r0 off_n hr (by omega) 0 (Nat.zero_le k) c_tile0
    simp only [acc', insertSlice]
    split
    · split
      · omega
      · split
        · rfl
        · omega
    · split
      · split
        · simp only [c_tile]
          rw [hk_eq]
          simp only [c_tile0, extractSlice, matMul]
          have hri : (⟨r0 + (i.val - r0), by omega⟩ : Fin m) = i := Fin.ext (by dsimp; omega)
          have hcj : (⟨off_n + (j.val - off_n), by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
          simp only [hri, hcj, Nat.sub_zero, sumRange_full]
        · omega
      · split
        · omega
        · rfl
  · rename_i hge
    funext i j
    split
    · omega
    · rfl
termination_by n - off_n

def matmulTileLoopM {w m k n : Nat}
    (tm tn tk : Nat) (htm : 0 < tm) (htn : 0 < tn) (htk : 0 < tk)
    (A : Mat m k (BitVec w)) (B : Mat k n (BitVec w))
    (off_m : Nat) (_hoff_m : off_m ≤ m)
    (acc : Mat m n (BitVec w)) : Mat m n (BitVec w) :=
  if hlt : off_m < m then
    let sm := min tm (m - off_m)
    let acc' := matmulTileLoopN tn tk htn htk A B off_m sm (by omega) 0 (Nat.zero_le n) acc
    matmulTileLoopM tm tn tk htm htn htk A B (off_m + sm) (by omega) acc'
  else
    acc
termination_by m - off_m

theorem matmulTileLoopM_inv {w m k n : Nat}
    (tm tn tk : Nat) (htm : 0 < tm) (htn : 0 < tn) (htk : 0 < tk)
    (A : Mat m k (BitVec w)) (B : Mat k n (BitVec w))
    (off_m : Nat) (_hoff_m : off_m ≤ m)
    (acc : Mat m n (BitVec w)) :
    matmulTileLoopM tm tn tk htm htn htk A B off_m _hoff_m acc =
      fun i j =>
        if off_m ≤ i.val then
          acc i j + matMul A B i j
        else
          acc i j := by
  unfold matmulTileLoopM
  split
  · rename_i hlt
    let sm := min tm (m - off_m)
    have hsm_pos : 0 < sm := by omega
    let acc' := matmulTileLoopN tn tk htn htk A B off_m sm (by omega) 0 (Nat.zero_le n) acc
    have ih := matmulTileLoopM_inv tm tn tk htm htn htk A B (off_m + sm) (by omega) acc'
    rw [ih]
    have hn_eq := matmulTileLoopN_inv tn tk htn htk A B off_m sm (by omega) 0 (Nat.zero_le n) acc
    funext i j
    simp only [acc', hn_eq]
    split
    · split
      · omega
      · split
        · rfl
        · omega
    · split
      · split
        · rfl
        · omega
      · split
        · omega
        · rfl
  · rename_i hge
    funext i j
    split
    · omega
    · rfl
termination_by m - off_m

def tiledMatMulMNK {w m k n : Nat}
    (tm tn tk : Nat) (htm : 0 < tm) (htn : 0 < tn) (htk : 0 < tk)
    (A : Mat m k (BitVec w)) (B : Mat k n (BitVec w)) (C : Mat m n (BitVec w)) :
    Mat m n (BitVec w) :=
  matmulTileLoopM tm tn tk htm htn htk A B 0 (Nat.zero_le m) C

/-- Theorem 1: 3D `(M, N, K)` MLIR Tiling Soundness (all bitwidths, dims, and non-dividing tile sizes). -/
theorem tiledMatMulMNK_eq {w m k n : Nat}
    (tm tn tk : Nat) (htm : 0 < tm) (htn : 0 < tn) (htk : 0 < tk)
    (A : Mat m k (BitVec w)) (B : Mat k n (BitVec w)) (C : Mat m n (BitVec w)) :
    tiledMatMulMNK tm tn tk htm htn htk A B C = matAdd C (matMul A B) := by
  unfold tiledMatMulMNK
  rw [matmulTileLoopM_inv]
  funext i j
  simp [matAdd]

-- ============================================================================
-- Schedule 2: `(N, M, K)` Interchanged 3D Tiling (`scf.for j -> scf.for i -> scf.for p`)
-- ============================================================================

def matmulTileLoopM_inN {w m k n : Nat}
    (tm tk : Nat) (htm : 0 < tm) (htk : 0 < tk)
    (A : Mat m k (BitVec w)) (B : Mat k n (BitVec w))
    (c0 sn : Nat) (hc : c0 + sn ≤ n)
    (off_m : Nat) (_hoff_m : off_m ≤ m)
    (acc : Mat m n (BitVec w)) : Mat m n (BitVec w) :=
  if hlt : off_m < m then
    let sm := min tm (m - off_m)
    let c_tile0 := extractSlice acc off_m c0 sm sn (by omega) hc
    let c_tile := matmulTileLoopK tk htk A B off_m c0 (by omega) hc 0 (Nat.zero_le k) c_tile0
    let acc' := insertSlice c_tile acc off_m c0
    matmulTileLoopM_inN tm tk htm htk A B c0 sn hc (off_m + sm) (by omega) acc'
  else
    acc
termination_by m - off_m

theorem matmulTileLoopM_inN_inv {w m k n : Nat}
    (tm tk : Nat) (htm : 0 < tm) (htk : 0 < tk)
    (A : Mat m k (BitVec w)) (B : Mat k n (BitVec w))
    (c0 sn : Nat) (hc : c0 + sn ≤ n)
    (off_m : Nat) (_hoff_m : off_m ≤ m)
    (acc : Mat m n (BitVec w)) :
    matmulTileLoopM_inN tm tk htm htk A B c0 sn hc off_m _hoff_m acc =
      fun i j =>
        if off_m ≤ i.val ∧ c0 ≤ j.val ∧ j.val < c0 + sn then
          acc i j + matMul A B i j
        else
          acc i j := by
  unfold matmulTileLoopM_inN
  split
  · rename_i hlt
    let sm := min tm (m - off_m)
    have hsm_pos : 0 < sm := by omega
    let c_tile0 := extractSlice acc off_m c0 sm sn (by omega) hc
    let c_tile := matmulTileLoopK tk htk A B off_m c0 (by omega) hc 0 (Nat.zero_le k) c_tile0
    let acc' := insertSlice c_tile acc off_m c0
    have ih := matmulTileLoopM_inN_inv tm tk htm htk A B c0 sn hc (off_m + sm) (by omega) acc'
    rw [ih]
    funext i j
    have hk_eq := matmulTileLoopK_inv tk htk A B off_m c0 (by omega) hc 0 (Nat.zero_le k) c_tile0
    simp only [acc', insertSlice]
    split
    · split
      · omega
      · split
        · rfl
        · omega
    · split
      · split
        · simp only [c_tile]
          rw [hk_eq]
          simp only [c_tile0, extractSlice, matMul]
          have hri : (⟨off_m + (i.val - off_m), by omega⟩ : Fin m) = i := Fin.ext (by dsimp; omega)
          have hcj : (⟨c0 + (j.val - c0), by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
          simp only [hri, hcj, Nat.sub_zero, sumRange_full]
        · omega
      · split
        · omega
        · rfl
  · rename_i hge
    funext i j
    split
    · omega
    · rfl
termination_by m - off_m

def matmulTileLoopN_outer {w m k n : Nat}
    (tm tn tk : Nat) (htm : 0 < tm) (htn : 0 < tn) (htk : 0 < tk)
    (A : Mat m k (BitVec w)) (B : Mat k n (BitVec w))
    (off_n : Nat) (_hoff_n : off_n ≤ n)
    (acc : Mat m n (BitVec w)) : Mat m n (BitVec w) :=
  if hlt : off_n < n then
    let sn := min tn (n - off_n)
    let acc' := matmulTileLoopM_inN tm tk htm htk A B off_n sn (by omega) 0 (Nat.zero_le m) acc
    matmulTileLoopN_outer tm tn tk htm htn htk A B (off_n + sn) (by omega) acc'
  else
    acc
termination_by n - off_n

theorem matmulTileLoopN_outer_inv {w m k n : Nat}
    (tm tn tk : Nat) (htm : 0 < tm) (htn : 0 < tn) (htk : 0 < tk)
    (A : Mat m k (BitVec w)) (B : Mat k n (BitVec w))
    (off_n : Nat) (_hoff_n : off_n ≤ n)
    (acc : Mat m n (BitVec w)) :
    matmulTileLoopN_outer tm tn tk htm htn htk A B off_n _hoff_n acc =
      fun i j =>
        if off_n ≤ j.val then
          acc i j + matMul A B i j
        else
          acc i j := by
  unfold matmulTileLoopN_outer
  split
  · rename_i hlt
    let sn := min tn (n - off_n)
    have hsn_pos : 0 < sn := by omega
    let acc' := matmulTileLoopM_inN tm tk htm htk A B off_n sn (by omega) 0 (Nat.zero_le m) acc
    have ih := matmulTileLoopN_outer_inv tm tn tk htm htn htk A B (off_n + sn) (by omega) acc'
    rw [ih]
    have hm_eq := matmulTileLoopM_inN_inv tm tk htm htk A B off_n sn (by omega) 0 (Nat.zero_le m) acc
    funext i j
    simp only [acc', hm_eq]
    split
    · split
      · omega
      · split
        · rfl
        · omega
    · split
      · split
        · rfl
        · omega
      · split
        · omega
        · rfl
  · rename_i hge
    funext i j
    split
    · omega
    · rfl
termination_by n - off_n

def tiledMatMulNMK {w m k n : Nat}
    (tm tn tk : Nat) (htm : 0 < tm) (htn : 0 < tn) (htk : 0 < tk)
    (A : Mat m k (BitVec w)) (B : Mat k n (BitVec w)) (C : Mat m n (BitVec w)) :
    Mat m n (BitVec w) :=
  matmulTileLoopN_outer tm tn tk htm htn htk A B 0 (Nat.zero_le n) C

/-- Theorem 2: Interchanged 3D `(N, M, K)` MLIR Tiling Soundness. -/
theorem tiledMatMulNMK_eq {w m k n : Nat}
    (tm tn tk : Nat) (htm : 0 < tm) (htn : 0 < tn) (htk : 0 < tk)
    (A : Mat m k (BitVec w)) (B : Mat k n (BitVec w)) (C : Mat m n (BitVec w)) :
    tiledMatMulNMK tm tn tk htm htn htk A B C = matAdd C (matMul A B) := by
  unfold tiledMatMulNMK
  rw [matmulTileLoopN_outer_inv]
  funext i j
  simp [matAdd]

/-- Theorem 3: Loop Interchange Equivalence (`(M, N, K)` tiling = `(N, M, K)` tiling)
    for ALL bitwidths, matrix dimensions, and independent tile sizes. -/
theorem tiledMatMul_interchange_eq {w m k n : Nat}
    (tm1 tn1 tk1 tm2 tn2 tk2 : Nat)
    (htm1 : 0 < tm1) (htn1 : 0 < tn1) (htk1 : 0 < tk1)
    (htm2 : 0 < tm2) (htn2 : 0 < tn2) (htk2 : 0 < tk2)
    (A : Mat m k (BitVec w)) (B : Mat k n (BitVec w)) (C : Mat m n (BitVec w)) :
    tiledMatMulMNK tm1 tn1 tk1 htm1 htn1 htk1 A B C =
      tiledMatMulNMK tm2 tn2 tk2 htm2 htn2 htk2 A B C := by
  rw [tiledMatMulMNK_eq, tiledMatMulNMK_eq]

end TilingSem
