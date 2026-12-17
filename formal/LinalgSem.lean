/-
  Dimension- and bitwidth-polymorphic formal semantics of core MLIR `linalg`
  tensor operations (`linalg.matmul`, `linalg.add`, `linalg.transpose`).

  Pure Lean 4 core (zero external dependencies, zero `sorry`).
  All theorems hold for ALL matrix dimensions `m, k, l, n : Nat` and ALL
  bitwidths `w : Nat` (matching MLIR two's-complement `BitVec w` arithmetic).
-/

namespace LinalgSem

/-- `m × n` tensor / matrix over element type `α` (MLIR `tensor<m x n x α>`). -/
abbrev Mat (m n : Nat) (α : Type) := Fin m → Fin n → α

/-- Finite summation `∑_{i : Fin k} f i` over `BitVec w`. -/
def sumFin {w : Nat} : {k : Nat} → (Fin k → BitVec w) → BitVec w
  | 0,     _ => 0#w
  | k + 1, f => sumFin (fun i : Fin k => f i.castSucc) + f (Fin.last k)

theorem sumFin_add {w k : Nat} (f g : Fin k → BitVec w) :
    sumFin (fun i => f i + g i) = sumFin f + sumFin g := by
  induction k with
  | zero => simp [sumFin]
  | succ k ih =>
    simp only [sumFin, ih]
    grind

theorem sumFin_mul_left {w k : Nat} (c : BitVec w) (f : Fin k → BitVec w) :
    sumFin (fun i => c * f i) = c * sumFin f := by
  induction k with
  | zero => simp [sumFin]
  | succ k ih =>
    simp only [sumFin, ih]
    grind

theorem sumFin_mul_right {w k : Nat} (f : Fin k → BitVec w) (c : BitVec w) :
    sumFin (fun i => f i * c) = sumFin f * c := by
  induction k with
  | zero => simp [sumFin]
  | succ k ih =>
    simp only [sumFin, ih]
    grind

theorem sumFin_zero {w n : Nat} : sumFin (fun _ : Fin n => (0#w)) = 0#w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin, ih]
    grind

theorem bv_mul_add {w : Nat} (a b c : BitVec w) : a * (b + c) = a * b + a * c := by
  grind

theorem bv_add_mul {w : Nat} (a b c : BitVec w) : (a + b) * c = a * c + b * c := by
  grind

theorem sumFin_comm {w m n : Nat} (f : Fin m → Fin n → BitVec w) :
    sumFin (fun i => sumFin (fun j => f i j)) =
    sumFin (fun j => sumFin (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumFin, sumFin_zero]
  | succ m ihm =>
    simp only [sumFin, ihm]
    rw [← sumFin_add]

-- ============================================================================
-- Core MLIR Linalg Operations
-- ============================================================================

def matZero {w m n : Nat} : Mat m n (BitVec w) :=
  fun _ _ => 0#w

def matAdd {w m n : Nat} (A B : Mat m n (BitVec w)) : Mat m n (BitVec w) :=
  fun i j => A i j + B i j

def matTrans {α : Type} {m n : Nat} (A : Mat m n α) : Mat n m α :=
  fun i j => A j i

def matMul {w m k n : Nat} (A : Mat m k (BitVec w)) (B : Mat k n (BitVec w)) : Mat m n (BitVec w) :=
  fun i j => sumFin (fun t => A i t * B t j)

-- ============================================================================
-- Dimension- & Bitwidth-Polymorphic Algebraic Theorems
-- ============================================================================

theorem matAdd_zero_left {w m n : Nat} (A : Mat m n (BitVec w)) :
    matAdd matZero A = A := by
  funext i j; simp only [matAdd, matZero]; grind

theorem matAdd_zero_right {w m n : Nat} (A : Mat m n (BitVec w)) :
    matAdd A matZero = A := by
  funext i j; simp only [matAdd, matZero]; grind

theorem matAdd_comm {w m n : Nat} (A B : Mat m n (BitVec w)) :
    matAdd A B = matAdd B A := by
  funext i j; simp only [matAdd]; grind

theorem matAdd_assoc {w m n : Nat} (A B C : Mat m n (BitVec w)) :
    matAdd (matAdd A B) C = matAdd A (matAdd B C) := by
  funext i j; simp only [matAdd]; grind

theorem matTrans_zero {w m n : Nat} :
    matTrans (matZero : Mat m n (BitVec w)) = matZero := by
  funext i j; rfl

theorem matTrans_matAdd {w m n : Nat} (A B : Mat m n (BitVec w)) :
    matTrans (matAdd A B) = matAdd (matTrans A) (matTrans B) := by
  funext i j; rfl

theorem matMul_zero_left {w m k n : Nat} (B : Mat k n (BitVec w)) :
    matMul (matZero : Mat m k (BitVec w)) B = matZero := by
  funext i j
  simp only [matMul, matZero]
  have h : (fun t : Fin k => (0#w) * B t j) = (fun _ : Fin k => 0#w) := by
    funext t; grind
  rw [h, sumFin_zero]

theorem matMul_zero_right {w m k n : Nat} (A : Mat m k (BitVec w)) :
    matMul A (matZero : Mat k n (BitVec w)) = matZero := by
  funext i j
  simp only [matMul, matZero]
  have h : (fun t : Fin k => A i t * (0#w)) = (fun _ : Fin k => 0#w) := by
    funext t; grind
  rw [h, sumFin_zero]

/-- Theorem 1 (`linalg.matmul` associativity): `(A * B) * C = A * (B * C)`. -/
theorem matMul_assoc {w m k l n : Nat}
    (A : Mat m k (BitVec w)) (B : Mat k l (BitVec w)) (C : Mat l n (BitVec w)) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  simp only [matMul]
  have hL : sumFin (fun s => sumFin (fun t => A i t * B t s) * C s j) =
            sumFin (fun s => sumFin (fun t => A i t * (B t s * C s j))) := by
    congr 1; funext s
    rw [← sumFin_mul_right]
    congr 1; funext t; grind
  have hR : sumFin (fun t => A i t * sumFin (fun s => B t s * C s j)) =
            sumFin (fun t => sumFin (fun s => A i t * (B t s * C s j))) := by
    congr 1; funext t
    rw [← sumFin_mul_left]
  rw [hL, hR, sumFin_comm]

/-- Theorem 2 (Left distributivity / matmul-add fusion): `A*B + A*C = A*(B + C)`. -/
theorem matMul_add_left {w m k n : Nat}
    (A : Mat m k (BitVec w)) (B C : Mat k n (BitVec w)) :
    matAdd (matMul A B) (matMul A C) = matMul A (matAdd B C) := by
  funext i j
  simp only [matAdd, matMul]
  rw [← sumFin_add]
  congr 1; funext t; grind

/-- Theorem 3 (Right distributivity / matmul-add fusion): `A*C + B*C = (A + B)*C`. -/
theorem matMul_add_right {w m k n : Nat}
    (A B : Mat m k (BitVec w)) (C : Mat k n (BitVec w)) :
    matAdd (matMul A C) (matMul B C) = matMul (matAdd A B) C := by
  funext i j
  simp only [matAdd, matMul]
  rw [← sumFin_add]
  congr 1; funext t; grind

/-- Theorem 4 (Transpose reversal law): `(A * B)ᵀ = Bᵀ * Aᵀ`. -/
theorem matTrans_matMul {w m k n : Nat}
    (A : Mat m k (BitVec w)) (B : Mat k n (BitVec w)) :
    matTrans (matMul A B) = matMul (matTrans B) (matTrans A) := by
  funext i j
  simp only [matTrans, matMul]
  congr 1; funext t; grind

/-- Theorem 5 (Transpose involution): `(Aᵀ)ᵀ = A`. -/
theorem matTrans_involutive {α : Type} {m n : Nat} (A : Mat m n α) :
    matTrans (matTrans A) = A := by
  funext i j; rfl

end LinalgSem
