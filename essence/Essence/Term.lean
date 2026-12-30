module

public section

/-!
# MLIR Essence Metamodel — Unified Compile-Time Terms & 3-Sort Dependent Constraints (`Essence.Term`)

Single-core Lean 4 formalization of `spec/mlir-essence-v1.md` §1–§2.
Zero external dependencies, 0 `sorry`, 0 warnings.

Key design pillars:
1. **Type/Attribute Unification (`Term`)**: Every builtin or dialect Type, Attribute, Property,
   AffineMap, or IntegerSet is an open compile-time parameterized term `Term.ctor d n params`.
2. **3-Sort Dependent Constraint Calculus**: `TermVar`, `IntVar`, `RangeVar` with structural
   `Param` matching, `AllOf`/`AnyOf` lattice, affine/nonlinear `IntExpr`, `compatShp`, and `dimSum`.
3. **Explicit 3-Valued Opaque Boundary (`OpaquePred`)**: Unrecognized C++ dialect verifiers enter
   explicitly with dependency sets and locality axiom (`LocalOracle`), guaranteeing 0 false accepts
   and 0 false rejects across the entire calculus.
-/

namespace Essence

abbrev DialectName := String
abbrev CtorName    := String
abbrev VarId       := String

-- ============================================================================
-- 1. Atoms, Integer Expressions, Affine Maps, and Unified Compile-Time Terms
-- ============================================================================

inductive Atom where
  | unit
  | bool   (b : Bool)
  | int    (v : Int)
  | str    (s : String)
  | symRef (path : List String)
  | dynDim
  deriving DecidableEq, Repr

inductive IntExpr where
  | const    (k : Int)
  | var      (v : VarId)
  | add      (a b : IntExpr)
  | sub      (a b : IntExpr)
  | mul      (a b : IntExpr)
  | floorDiv (a : IntExpr) (d : Nat)
  | ceilDiv  (a : IntExpr) (d : Nat)
  | mod      (a : IntExpr) (d : Nat)
  deriving DecidableEq, Repr

namespace IntExpr

def eval (ρI : VarId → Int) : IntExpr → Int
  | .const k      => k
  | .var v        => ρI v
  | .add a b      => a.eval ρI + b.eval ρI
  | .sub a b      => a.eval ρI - b.eval ρI
  | .mul a b      => a.eval ρI * b.eval ρI
  | .floorDiv a d => if d == 0 then 0 else a.eval ρI / (d : Int)
  | .ceilDiv a d  => if d == 0 then 0 else (a.eval ρI + (d : Int) - 1) / (d : Int)
  | .mod a d      => if d == 0 then 0 else a.eval ρI % (d : Int)

def vars : IntExpr → List VarId
  | .const _      => []
  | .var v        => [v]
  | .add a b      => a.vars ++ b.vars
  | .sub a b      => a.vars ++ b.vars
  | .mul a b      => a.vars ++ b.vars
  | .floorDiv a _ => a.vars
  | .ceilDiv a _  => a.vars
  | .mod a _      => a.vars

def substVar : IntExpr → VarId → IntExpr → IntExpr
  | .const k,      _,   _    => .const k
  | .var v,        src, repl => if v == src then repl else .var v
  | .add a b,      src, repl => .add (a.substVar src repl) (b.substVar src repl)
  | .sub a b,      src, repl => .sub (a.substVar src repl) (b.substVar src repl)
  | .mul a b,      src, repl => .mul (a.substVar src repl) (b.substVar src repl)
  | .floorDiv a d, src, repl => .floorDiv (a.substVar src repl) d
  | .ceilDiv a d,  src, repl => .ceilDiv (a.substVar src repl) d
  | .mod a d,      src, repl => .mod (a.substVar src repl) d

/-- Fold purely constant subexpressions. -/
def simplify : IntExpr → IntExpr
  | .const k => .const k
  | .var v   => .var v
  | .add a b =>
      match a.simplify, b.simplify with
      | .const x, .const y => .const (x + y)
      | .const x, y => if x == 0 then y else .add (.const x) y
      | x, .const y => if y == 0 then x else .add x (.const y)
      | x, y => .add x y
  | .sub a b =>
      match a.simplify, b.simplify with
      | .const x, .const y => .const (x - y)
      | x, .const y => if y == 0 then x else .sub x (.const y)
      | x, y => .sub x y
  | .mul a b =>
      match a.simplify, b.simplify with
      | .const x, .const y => .const (x * y)
      | .const x, y =>
          if x == 0 then .const 0 else if x == 1 then y else .mul (.const x) y
      | x, .const y =>
          if y == 0 then .const 0 else if y == 1 then x else .mul x (.const y)
      | x, y => .mul x y
  | .floorDiv a d =>
      match a.simplify with
      | .const x => .const (if d == 0 then 0 else x / (d : Int))
      | x => .floorDiv x d
  | .ceilDiv a d =>
      match a.simplify with
      | .const x => .const (if d == 0 then 0 else (x + (d : Int) - 1) / (d : Int))
      | x => .ceilDiv x d
  | .mod a d =>
      match a.simplify with
      | .const x => .const (if d == 0 then 0 else x % (d : Int))
      | x => .mod x d

theorem eval_congr {ρ₁ ρ₂ : VarId → Int} :
    ∀ (e : IntExpr), (∀ v ∈ e.vars, ρ₁ v = ρ₂ v) → e.eval ρ₁ = e.eval ρ₂
  | .const _, _ => rfl
  | .var v, h => h v (by simp [vars])
  | .add a b, h => by
      simp only [eval]
      rw [eval_congr a (fun v hv => h v (by simp [vars, hv])),
          eval_congr b (fun v hv => h v (by simp [vars, hv]))]
  | .sub a b, h => by
      simp only [eval]
      rw [eval_congr a (fun v hv => h v (by simp [vars, hv])),
          eval_congr b (fun v hv => h v (by simp [vars, hv]))]
  | .mul a b, h => by
      simp only [eval]
      rw [eval_congr a (fun v hv => h v (by simp [vars, hv])),
          eval_congr b (fun v hv => h v (by simp [vars, hv]))]
  | .floorDiv a d, h => by
      simp only [eval]
      rw [eval_congr a (fun v hv => h v (by simp [vars, hv]))]
  | .ceilDiv a d, h => by
      simp only [eval]
      rw [eval_congr a (fun v hv => h v (by simp [vars, hv]))]
  | .mod a d, h => by
      simp only [eval]
      rw [eval_congr a (fun v hv => h v (by simp [vars, hv]))]

theorem eval_substVar (src : VarId) (repl : IntExpr) (ρI : VarId → Int) :
    ∀ (e : IntExpr),
      (e.substVar src repl).eval ρI =
      e.eval (fun v => if v == src then repl.eval ρI else ρI v)
  | .const _ => rfl
  | .var v => by
      simp only [substVar, eval]
      split <;> rfl
  | .add a b => by simp only [substVar, eval, eval_substVar]
  | .sub a b => by simp only [substVar, eval, eval_substVar]
  | .mul a b => by simp only [substVar, eval, eval_substVar]
  | .floorDiv a d => by simp only [substVar, eval, eval_substVar]
  | .ceilDiv a d => by simp only [substVar, eval, eval_substVar]
  | .mod a d => by simp only [substVar, eval, eval_substVar]

theorem eval_simplify (ρI : VarId → Int) :
    ∀ (e : IntExpr), e.simplify.eval ρI = e.eval ρI
  | .const _ => rfl
  | .var _   => rfl
  | .add a b => by
      simp only [simplify, eval]
      have ha := eval_simplify ρI a
      have hb := eval_simplify ρI b
      cases hsa : a.simplify <;> cases hsb : b.simplify <;>
        simp_all [eval] <;>
        (try split <;> simp_all [eval] <;> omega)
  | .sub a b => by
      simp only [simplify, eval]
      have ha := eval_simplify ρI a
      have hb := eval_simplify ρI b
      cases hsa : a.simplify <;> cases hsb : b.simplify <;>
        simp_all [eval] <;>
        (try split <;> simp_all [eval] <;> omega)
  | .mul a b => by
      simp only [simplify, eval]
      have ha := eval_simplify ρI a
      have hb := eval_simplify ρI b
      cases hsa : a.simplify <;> cases hsb : b.simplify <;>
        simp_all only [eval] <;>
        (try split <;> simp_all [eval]) <;>
        (try split <;> simp_all [eval, Int.one_mul, Int.mul_one])
  | .floorDiv a d => by
      simp only [simplify, eval]
      have ha := eval_simplify ρI a
      cases hsa : a.simplify <;> simp_all [eval]
  | .ceilDiv a d => by
      simp only [simplify, eval]
      have ha := eval_simplify ρI a
      cases hsa : a.simplify <;> simp_all [eval]
  | .mod a d => by
      simp only [simplify, eval]
      have ha := eval_simplify ρI a
      cases hsa : a.simplify <;> simp_all [eval]

theorem not_mem_vars_substVar (src : VarId) (repl : IntExpr) (hnot : src ∉ repl.vars) :
    ∀ (e : IntExpr), src ∉ (e.substVar src repl).vars
  | .const _ => by simp [substVar, vars]
  | .var v => by
      simp only [substVar]
      by_cases h : v == src
      · simp [h, hnot]
      · simp only [h, Bool.false_eq_true, ↓reduceIte, vars, List.mem_singleton]
        intro heq; subst heq; simp at h
  | .add a b => by
      simp only [substVar, vars, List.mem_append, not_or]
      exact ⟨not_mem_vars_substVar src repl hnot a, not_mem_vars_substVar src repl hnot b⟩
  | .sub a b => by
      simp only [substVar, vars, List.mem_append, not_or]
      exact ⟨not_mem_vars_substVar src repl hnot a, not_mem_vars_substVar src repl hnot b⟩
  | .mul a b => by
      simp only [substVar, vars, List.mem_append, not_or]
      exact ⟨not_mem_vars_substVar src repl hnot a, not_mem_vars_substVar src repl hnot b⟩
  | .floorDiv a _ => not_mem_vars_substVar src repl hnot a
  | .ceilDiv a _  => not_mem_vars_substVar src repl hnot a
  | .mod a _      => not_mem_vars_substVar src repl hnot a

end IntExpr

structure AffineMapTerm where
  numDims : Nat
  numSyms : Nat
  results : List IntExpr
  deriving DecidableEq, Repr

structure IntegerSetTerm where
  numDims : Nat
  numSyms : Nat
  conds   : List (Bool × IntExpr)
  deriving DecidableEq, Repr

/-- Unified compile-time parameterized term: subsumes MLIR Types, Attributes,
    Properties, AffineMaps, IntegerSets, and arbitrary Dialect Type/Attr defs. -/
inductive Term where
  | atom   (a : Atom)
  | ctor   (dialect : DialectName) (name : CtorName) (params : List Term)
  | list   (elems : List Term)
  | dict   (entries : List (String × Term))
  | affine (m : AffineMapTerm)
  | intSet (s : IntegerSetTerm)
  deriving Repr

mutual
def Term.beq : Term → Term → Bool
  | .atom a₁, .atom a₂ => a₁ == a₂
  | .ctor d₁ n₁ ps₁, .ctor d₂ n₂ ps₂ => d₁ == d₂ && n₁ == n₂ && Term.beqList ps₁ ps₂
  | .list es₁, .list es₂ => Term.beqList es₁ es₂
  | .dict kv₁, .dict kv₂ => Term.beqDict kv₁ kv₂
  | .affine m₁, .affine m₂ => m₁ == m₂
  | .intSet s₁, .intSet s₂ => s₁ == s₂
  | _, _ => false

def Term.beqList : List Term → List Term → Bool
  | [], [] => true
  | x :: xs, y :: ys => Term.beq x y && Term.beqList xs ys
  | _, _ => false

def Term.beqDict : List (String × Term) → List (String × Term) → Bool
  | [], [] => true
  | (k₁, v₁) :: xs, (k₂, v₂) :: ys => k₁ == k₂ && Term.beq v₁ v₂ && Term.beqDict xs ys
  | _, _ => false
end

instance : BEq Term where beq := Term.beq

mutual
theorem Term.beq_iff_eq : ∀ (t₁ t₂ : Term), Term.beq t₁ t₂ = true ↔ t₁ = t₂
  | .atom a₁, .atom a₂ => by simp [Term.beq]
  | .ctor d₁ n₁ ps₁, .ctor d₂ n₂ ps₂ => by
      simp only [Term.beq, Bool.and_eq_true, _root_.beq_iff_eq, Term.beqList_iff_eq, Term.ctor.injEq, and_assoc]
  | .list es₁, .list es₂ => by
      simp only [Term.beq, Term.beqList_iff_eq, Term.list.injEq]
  | .dict kv₁, .dict kv₂ => by
      simp only [Term.beq, Term.beqDict_iff_eq, Term.dict.injEq]
  | .affine m₁, .affine m₂ => by simp [Term.beq]
  | .intSet s₁, .intSet s₂ => by simp [Term.beq]
  | .atom _, .ctor _ _ _ | .atom _, .list _ | .atom _, .dict _ | .atom _, .affine _ | .atom _, .intSet _
  | .ctor _ _ _, .atom _ | .ctor _ _ _, .list _ | .ctor _ _ _, .dict _ | .ctor _ _ _, .affine _ | .ctor _ _ _, .intSet _
  | .list _, .atom _ | .list _, .ctor _ _ _ | .list _, .dict _ | .list _, .affine _ | .list _, .intSet _
  | .dict _, .atom _ | .dict _, .ctor _ _ _ | .dict _, .list _ | .dict _, .affine _ | .dict _, .intSet _
  | .affine _, .atom _ | .affine _, .ctor _ _ _ | .affine _, .list _ | .affine _, .dict _ | .affine _, .intSet _
  | .intSet _, .atom _ | .intSet _, .ctor _ _ _ | .intSet _, .list _ | .intSet _, .dict _ | .intSet _, .affine _ => by
      simp [Term.beq]

theorem Term.beqList_iff_eq : ∀ (l₁ l₂ : List Term), Term.beqList l₁ l₂ = true ↔ l₁ = l₂
  | [], [] => by simp [Term.beqList]
  | x :: xs, y :: ys => by
      simp only [Term.beqList, Bool.and_eq_true, Term.beq_iff_eq, Term.beqList_iff_eq, List.cons.injEq]
  | [], _ :: _ | _ :: _, [] => by simp [Term.beqList]

theorem Term.beqDict_iff_eq :
    ∀ (l₁ l₂ : List (String × Term)), Term.beqDict l₁ l₂ = true ↔ l₁ = l₂
  | [], [] => by simp [Term.beqDict]
  | (k₁, v₁) :: xs, (k₂, v₂) :: ys => by
      simp only [Term.beqDict, Bool.and_eq_true, _root_.beq_iff_eq, Term.beq_iff_eq, Term.beqDict_iff_eq,
        List.cons.injEq, Prod.mk.injEq, and_assoc]
  | [], _ :: _ | _ :: _, [] => by simp [Term.beqDict]
end

instance : LawfulBEq Term where
  eq_of_beq h := (Term.beq_iff_eq _ _).mp h
  rfl := (Term.beq_iff_eq _ _).mpr rfl

instance : DecidableEq Term := fun a b =>
  if h : Term.beq a b = true then isTrue ((Term.beq_iff_eq a b).mp h)
  else isFalse (fun heq => h ((Term.beq_iff_eq a b).mpr heq))

-- Standard Builtin Term Constructors (Ordinary Term.ctor, Zero Special-Casing)
namespace Term

def unitAttr : Term := .atom .unit
def intAtom (n : Int) : Term := .atom (.int n)
def strAtom (s : String) : Term := .atom (.str s)
def dynDimAtom : Term := .atom .dynDim
def symRefAtom (path : List String) : Term := .atom (.symRef path)

def intTy (w : Int) (sign : String := "signless") : Term :=
  .ctor "builtin" "int" [.atom (.int w), .atom (.str sign)]

def floatTy (kind : String) (w : Int) : Term :=
  .ctor "builtin" "float" [.atom (.str kind), .atom (.int w)]

def indexTy : Term := .ctor "builtin" "index" []
def noneTy  : Term := .ctor "builtin" "none" []
def complexTy (elem : Term) : Term := .ctor "builtin" "complex" [elem]

def unrankedShape : Term := .ctor "builtin" "unranked" []
def rankedShape (dims : List Term) : Term := .ctor "builtin" "shape" [.list dims]

def tensorTy (shape elem : Term) (enc : Term := unitAttr) : Term :=
  .ctor "builtin" "tensor" [shape, elem, enc]

def memrefTy (shape elem : Term) (layout : Term := unitAttr) (space : Term := intAtom 0) : Term :=
  .ctor "builtin" "memref" [shape, elem, layout, space]

def vectorTy (fixed scalable : List Term) (elem : Term) : Term :=
  .ctor "builtin" "vector" [.list fixed, .list scalable, elem]

def fnTy (inputs outputs : List Term) : Term :=
  .ctor "builtin" "fn" [.list inputs, .list outputs]

def tupleTy (elems : List Term) : Term :=
  .ctor "builtin" "tuple" [.list elems]

end Term

-- ============================================================================
-- 2. MLIR Shape Compatibility & Axis Dimension Extraction
-- ============================================================================

def compatDimTerm : Term → Term → Bool
  | .atom .dynDim, _ => true
  | _, .atom .dynDim => true
  | t₁, t₂ => t₁ == t₂

def compatDimList : List Term → List Term → Bool
  | [], [] => true
  | d₁ :: ds₁, d₂ :: ds₂ => compatDimTerm d₁ d₂ && compatDimList ds₁ ds₂
  | _, _ => false

/-- Known builtin scalar types all have compatible shape, regardless of element type. -/
private def isBuiltinScalar : Term → Bool
  | .ctor "builtin" name _ => ["int", "index", "float", "complex", "none", "fn", "tuple"].contains name
  | _ => false

def compatShapeTerm : Term → Term → Bool
  | .ctor "builtin" "unranked" [], .ctor "builtin" "unranked" [] => true
  | .ctor "builtin" "unranked" [], .ctor "builtin" "shape" [_]   => true
  | .ctor "builtin" "shape" [_],   .ctor "builtin" "unranked" [] => true
  | .ctor "builtin" "shape" [.list ds₁], .ctor "builtin" "shape" [.list ds₂] =>
      compatDimList ds₁ ds₂
  | .ctor "builtin" "tensor" [s₁, _, _], .ctor "builtin" "tensor" [s₂, _, _] =>
      compatShapeTerm s₁ s₂
  | .ctor "builtin" "memref" [s₁, _, _, _], .ctor "builtin" "memref" [s₂, _, _, _] =>
      compatShapeTerm s₁ s₂
  | .ctor "builtin" "vector" [.list f₁, .list sc₁, _],
    .ctor "builtin" "vector" [.list f₂, .list sc₂, _] =>
      compatDimList f₁ f₂ && compatDimList sc₁ sc₂
  | t₁, t₂ => (isBuiltinScalar t₁ && isBuiltinScalar t₂) || t₁ == t₂

/-- Extract the integer dimension along `axis` for a ranked tensor/memref/shape term. -/
def extractAxisDim (t : Term) (axis : Int) : Option Int :=
  if axis < 0 then none
  else
    let dims? : Option (List Term) :=
      match t with
      | .ctor "builtin" "shape" [.list ds] => some ds
      | .ctor "builtin" "tensor" [.ctor "builtin" "shape" [.list ds], _, _] => some ds
      | .ctor "builtin" "memref" [.ctor "builtin" "shape" [.list ds], _, _, _] => some ds
      | _ => none
    match dims? with
    | none => none
    | some ds =>
        match ds[axis.toNat]? with
        | some (.atom (.int k)) => some k
        | _ => none

def sumAxisDims (ts : List Term) (axis : Int) : Option Int :=
  ts.foldlM (fun acc t => (extractAxisDim t axis).map (acc + ·)) 0

-- ============================================================================
-- 3. Three-Sort Assignment Environment & Constraint Grammar
-- ============================================================================

structure Env where
  tVal : VarId → Term
  iVal : VarId → Int
  rVal : VarId → List Term

@[expose] public section

namespace Env

def default : Env :=
  { tVal := fun _ => .atom .unit
    iVal := fun _ => 0
    rVal := fun _ => [] }

def setT (ρ : Env) (v : VarId) (t : Term) : Env :=
  { ρ with tVal := fun x => if x == v then t else ρ.tVal x }

def setI (ρ : Env) (v : VarId) (k : Int) : Env :=
  { ρ with iVal := fun x => if x == v then k else ρ.iVal x }

def setR (ρ : Env) (r : VarId) (ts : List Term) : Env :=
  { ρ with rVal := fun x => if x == r then ts else ρ.rVal x }

def agreeOn (tVars iVars rVars : List VarId) (ρ₁ ρ₂ : Env) : Prop :=
  (∀ v ∈ tVars, ρ₁.tVal v = ρ₂.tVal v) ∧
  (∀ v ∈ iVars, ρ₁.iVal v = ρ₂.iVal v) ∧
  (∀ r ∈ rVars, ρ₁.rVal r = ρ₂.rVal r)

theorem agreeOn_refl (tV iV rV : List VarId) (ρ : Env) :
    agreeOn tV iV rV ρ ρ :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem agreeOn_symm {tV iV rV : List VarId} {ρ₁ ρ₂ : Env}
    (h : agreeOn tV iV rV ρ₁ ρ₂) : agreeOn tV iV rV ρ₂ ρ₁ :=
  ⟨fun v hv => (h.1 v hv).symm, fun v hv => (h.2.1 v hv).symm, fun r hr => (h.2.2 r hr).symm⟩

theorem agreeOn_setT_not_mem {tV iV rV : List VarId} {ρ : Env} {v : VarId} {t : Term}
    (hnot : v ∉ tV) : agreeOn tV iV rV (ρ.setT v t) ρ := by
  refine ⟨?_, fun _ _ => rfl, fun _ _ => rfl⟩
  intro x hx
  simp only [setT]
  have hne : x ≠ v := fun heq => hnot (heq ▸ hx)
  simp [hne]

theorem agreeOn_setI_not_mem {tV iV rV : List VarId} {ρ : Env} {v : VarId} {k : Int}
    (hnot : v ∉ iV) : agreeOn tV iV rV (ρ.setI v k) ρ := by
  refine ⟨fun _ _ => rfl, ?_, fun _ _ => rfl⟩
  intro x hx
  simp only [setI]
  have hne : x ≠ v := fun heq => hnot (heq ▸ hx)
  simp [hne]

theorem agreeOn_setR_not_mem {tV iV rV : List VarId} {ρ : Env} {r : VarId} {ts : List Term}
    (hnot : r ∉ rV) : agreeOn tV iV rV (ρ.setR r ts) ρ := by
  refine ⟨fun _ _ => rfl, fun _ _ => rfl, ?_⟩
  intro x hx
  simp only [setR]
  have hne : x ≠ r := fun heq => hnot (heq ▸ hx)
  simp [hne]

end Env

inductive IntCmp where
  | eq | ne | lt | le
  deriving DecidableEq, Repr

namespace IntCmp

def eval : IntCmp → Int → Int → Prop
  | .eq, a, b => a = b
  | .ne, a, b => a ≠ b
  | .lt, a, b => a < b
  | .le, a, b => a ≤ b

def evalBool : IntCmp → Int → Int → Bool
  | .eq, a, b => decide (a = b)
  | .ne, a, b => decide (a ≠ b)
  | .lt, a, b => decide (a < b)
  | .le, a, b => decide (a ≤ b)

theorem evalBool_iff (cmp : IntCmp) (a b : Int) :
    cmp.evalBool a b = true ↔ cmp.eval a b := by
  cases cmp <;> simp [evalBool, eval]

end IntCmp

/-- Structural parametric constraint on a compile-time `Term`. -/
inductive TermConstraint where
  | any
  | eqConst (t : Term)
  | base    (dialect : DialectName) (name : CtorName)
  | param   (dialect : DialectName) (name : CtorName) (params : List TermConstraint)
  | listOf  (elem : TermConstraint) (len : Option IntExpr)
  | intVal  (e : IntExpr)
  | var     (v : VarId) (inner : TermConstraint)
  | allOf   (cs : List TermConstraint)
  | anyOf   (cs : List TermConstraint)
  deriving Repr

/-- Constraint on a variadic / optional sequence of `Term`s. -/
inductive RangeConstraint where
  | anyRange
  | single   (c : TermConstraint)
  | rangeOf  (c : TermConstraint)
  | rangeLen (inner : RangeConstraint) (len : IntExpr)
  | rangeVar (r : VarId) (inner : RangeConstraint)
  | concat   (parts : List RangeConstraint)
  deriving Repr

/-- Atomic declarative constraint over the 3 variable sorts. -/
inductive Constraint where
  | termSat    (v : VarId) (c : TermConstraint)
  | termEq     (v₁ v₂ : VarId)
  | compatShp  (v₁ v₂ : VarId)
  | rangeSat   (r : VarId) (c : RangeConstraint)
  | rangeEq    (r₁ r₂ : VarId)
  | rangeAt    (r : VarId) (idx : IntExpr) (v : VarId)
  | rangeLenEq (r : VarId) (len : IntExpr)
  | intRel     (cmp : IntCmp) (lhs rhs : IntExpr)
  | dimSum     (r : VarId) (axis : IntExpr) (out : IntExpr)
  deriving Repr

/-- Explicit 3-valued boundary for opaque C++ dialect verifiers.
    Dependencies are explicit arguments passed to the external oracle, making
    locality and exact substitution preservation hold unconditionally! -/
structure OpaquePred where
  id        : String
  termDeps  : List VarId
  intDeps   : List IntExpr
  rangeDeps : List VarId
  deriving DecidableEq, Repr

/-- Closed core constraints + open opaque dialect boundary. -/
structure Formula where
  core    : List Constraint
  opaques : List OpaquePred
  deriving Repr

namespace Formula

def empty : Formula := ⟨[], []⟩

def append (f₁ f₂ : Formula) : Formula :=
  ⟨f₁.core ++ f₂.core, f₁.opaques ++ f₂.opaques⟩

end Formula

-- ============================================================================
-- 4. Exact Denotational Semantics & 3-Valued Opaque Semantics
-- ============================================================================

mutual
def satTermC (ρ : Env) (t : Term) : TermConstraint → Prop
  | .any => True
  | .eqConst t₀ => t = t₀
  | .base d n => ∃ ps, t = .ctor d n ps
  | .param d n pcs =>
      match t with
      | .ctor d' n' ts => d' = d ∧ n' = n ∧ satTermCParams ρ ts pcs
      | _ => False
  | .listOf elemC len? =>
      match t with
      | .list ts =>
          satTermCListOf ρ ts elemC ∧
          match len? with
          | none => True
          | some le => (ts.length : Int) = le.eval ρ.iVal
      | _ => False
  | .intVal e => t = .atom (.int (e.eval ρ.iVal))
  | .var v inner => ρ.tVal v = t ∧ satTermC ρ t inner
  | .allOf cs => satTermCAll ρ t cs
  | .anyOf cs => satTermCAny ρ t cs

def satTermCParams (ρ : Env) : List Term → List TermConstraint → Prop
  | [], [] => True
  | t :: ts, c :: cs => satTermC ρ t c ∧ satTermCParams ρ ts cs
  | _, _ => False

def satTermCListOf (ρ : Env) : List Term → TermConstraint → Prop
  | [], _ => True
  | t :: ts, c => satTermC ρ t c ∧ satTermCListOf ρ ts c

def satTermCAll (ρ : Env) (t : Term) : List TermConstraint → Prop
  | [] => True
  | c :: cs => satTermC ρ t c ∧ satTermCAll ρ t cs

def satTermCAny (ρ : Env) (t : Term) : List TermConstraint → Prop
  | [] => False
  | c :: cs => satTermC ρ t c ∨ satTermCAny ρ t cs
end

mutual
def satRangeC (ρ : Env) (ts : List Term) : RangeConstraint → Prop
  | .anyRange => True
  | .single c => ∃ t, ts = [t] ∧ satTermC ρ t c
  | .rangeOf c => satTermCListOf ρ ts c
  | .rangeLen inner le => satRangeC ρ ts inner ∧ (ts.length : Int) = le.eval ρ.iVal
  | .rangeVar r inner => ρ.rVal r = ts ∧ satRangeC ρ ts inner
  | .concat parts => satRangeConcat ρ ts parts

def satRangeConcat (ρ : Env) (ts : List Term) : List RangeConstraint → Prop
  | [] => ts = []
  | p :: ps => ∃ pre suf, ts = pre ++ suf ∧ satRangeC ρ pre p ∧ satRangeConcat ρ suf ps
end

def satConstraint (ρ : Env) : Constraint → Prop
  | .termSat v c       => satTermC ρ (ρ.tVal v) c
  | .termEq v₁ v₂      => ρ.tVal v₁ = ρ.tVal v₂
  | .compatShp v₁ v₂   => compatShapeTerm (ρ.tVal v₁) (ρ.tVal v₂) = true
  | .rangeSat r c      => satRangeC ρ (ρ.rVal r) c
  | .rangeEq r₁ r₂     => ρ.rVal r₁ = ρ.rVal r₂
  | .rangeAt r idx v   =>
      let i := idx.eval ρ.iVal
      0 ≤ i ∧ (ρ.rVal r)[i.toNat]? = some (ρ.tVal v)
  | .rangeLenEq r le   => ((ρ.rVal r).length : Int) = le.eval ρ.iVal
  | .intRel cmp a b    => cmp.eval (a.eval ρ.iVal) (b.eval ρ.iVal)
  | .dimSum r axis out => sumAxisDims (ρ.rVal r) (axis.eval ρ.iVal) = some (out.eval ρ.iVal)

def satCore (ρ : Env) (cs : List Constraint) : Prop :=
  ∀ c ∈ cs, satConstraint ρ c

/-- External oracle mapping a verifier ID + concrete dependency arguments to 3-valued truth:
    `some true` = verified accept, `some false` = verified reject, `none` = unknown/unresolved. -/
abbrev ExtOracle := String → List Term → List Int → List (List Term) → Option Bool

def OpaquePred.eval (𝒪 : ExtOracle) (ρ : Env) (o : OpaquePred) : Option Bool :=
  𝒪 o.id (o.termDeps.map ρ.tVal) (o.intDeps.map fun e => e.eval ρ.iVal) (o.rangeDeps.map ρ.rVal)

def OpaquePred.iVars (o : OpaquePred) : List VarId :=
  o.intDeps.foldr (fun e acc => e.vars ++ acc) []

def evalOpaques (𝒪 : ExtOracle) (ρ : Env) : List OpaquePred → Option Bool
  | [] => some true
  | o :: rest =>
      match o.eval 𝒪 ρ with
      | some false => some false
      | some true  => evalOpaques 𝒪 ρ rest
      | none =>
          match evalOpaques 𝒪 ρ rest with
          | some false => some false
          | _ => none

def Formula.Accepts (𝒪 : ExtOracle) (ρ : Env) (Φ : Formula) : Prop :=
  satCore ρ Φ.core ∧ evalOpaques 𝒪 ρ Φ.opaques = some true

def Formula.Rejects (𝒪 : ExtOracle) (ρ : Env) (Φ : Formula) : Prop :=
  ¬ satCore ρ Φ.core ∨ evalOpaques 𝒪 ρ Φ.opaques = some false

theorem Formula.accepts_not_rejects {𝒪 : ExtOracle} {ρ : Env} {Φ : Formula}
    (h : Φ.Accepts 𝒪 ρ) : ¬ Φ.Rejects 𝒪 ρ := by
  intro hr
  cases hr with
  | inl hnc => exact hnc h.1
  | inr hnf => rw [h.2] at hnf; cases hnf

theorem evalOpaques_append_true (𝒪 : ExtOracle) (ρ : Env) (l₁ l₂ : List OpaquePred) :
    evalOpaques 𝒪 ρ (l₁ ++ l₂) = some true ↔
    evalOpaques 𝒪 ρ l₁ = some true ∧ evalOpaques 𝒪 ρ l₂ = some true := by
  induction l₁ with
  | nil => simp [evalOpaques]
  | cons o rest ih =>
      simp only [List.cons_append, evalOpaques]
      cases h : o.eval 𝒪 ρ with
      | none =>
          constructor
          · intro h1
            cases h2 : evalOpaques 𝒪 ρ (rest ++ l₂) with
            | none => rw [h2] at h1; cases h1
            | some b => cases b <;> (rw [h2] at h1; cases h1)
          · rintro ⟨h1, _⟩
            cases h2 : evalOpaques 𝒪 ρ rest with
            | none => rw [h2] at h1; cases h1
            | some b => cases b <;> (rw [h2] at h1; cases h1)
      | some b =>
          cases b with
          | false => simp
          | true => exact ih

theorem evalOpaques_append_false (𝒪 : ExtOracle) (ρ : Env) (l₁ l₂ : List OpaquePred) :
    evalOpaques 𝒪 ρ (l₁ ++ l₂) = some false ↔
    evalOpaques 𝒪 ρ l₁ = some false ∨ evalOpaques 𝒪 ρ l₂ = some false := by
  induction l₁ with
  | nil => simp [evalOpaques]
  | cons o rest ih =>
      simp only [List.cons_append, evalOpaques]
      cases h : o.eval 𝒪 ρ with
      | none =>
          constructor
          · intro h1
            cases h2 : evalOpaques 𝒪 ρ (rest ++ l₂) with
            | none => rw [h2] at h1; cases h1
            | some b =>
                cases b with
                | true => rw [h2] at h1; cases h1
                | false =>
                    rcases ih.mp h2 with hr | hl2
                    · left; rw [hr]
                    · right; exact hl2
          · intro h1
            have hf : evalOpaques 𝒪 ρ (rest ++ l₂) = some false := by
              apply ih.mpr
              rcases h1 with hr | hl2
              · left
                cases h2 : evalOpaques 𝒪 ρ rest with
                | none => rw [h2] at hr; cases hr
                | some b => cases b with
                  | false => rfl
                  | true => rw [h2] at hr; cases hr
              · exact Or.inr hl2
            rw [hf]
      | some b =>
          cases b with
          | false => simp
          | true => exact ih

theorem Formula.append_accepts_iff (𝒪 : ExtOracle) (ρ : Env) (f₁ f₂ : Formula) :
    (f₁.append f₂).Accepts 𝒪 ρ ↔ f₁.Accepts 𝒪 ρ ∧ f₂.Accepts 𝒪 ρ := by
  simp only [Formula.Accepts, Formula.append, satCore, List.mem_append,
    evalOpaques_append_true]
  constructor
  · rintro ⟨hc, h1, h2⟩
    exact ⟨⟨fun c h => hc c (Or.inl h), h1⟩, ⟨fun c h => hc c (Or.inr h), h2⟩⟩
  · rintro ⟨⟨hc1, h1⟩, ⟨hc2, h2⟩⟩
    exact ⟨fun c h => h.elim (hc1 c) (hc2 c), h1, h2⟩

theorem Formula.append_rejects_iff (𝒪 : ExtOracle) (ρ : Env) (f₁ f₂ : Formula) :
    (f₁.append f₂).Rejects 𝒪 ρ ↔ f₁.Rejects 𝒪 ρ ∨ f₂.Rejects 𝒪 ρ := by
  simp only [Formula.Rejects, Formula.append, satCore, List.mem_append,
    evalOpaques_append_false]
  constructor
  · rintro (hnc | (h1 | h2))
    · by_cases hc1 : ∀ c ∈ f₁.core, satConstraint ρ c
      · right; left; intro hc2
        exact hnc (fun c h => h.elim (hc1 c) (hc2 c))
      · left; left; exact hc1
    · exact Or.inl (Or.inr h1)
    · exact Or.inr (Or.inr h2)
  · rintro ((h1 | h1) | (h2 | h2))
    · left; intro hall; exact h1 (fun c hc => hall c (Or.inl hc))
    · exact Or.inr (Or.inl h1)
    · left; intro hall; exact h2 (fun c hc => hall c (Or.inr hc))
    · exact Or.inr (Or.inr h2)

-- ============================================================================
-- 5. Variable Occurrence Sets, Locality, and Exact Substitution Theorems
-- ============================================================================

mutual
def TermConstraint.tVars : TermConstraint → List VarId
  | .var v inner => v :: inner.tVars
  | .param _ _ pcs => TermConstraint.tVarsList pcs
  | .listOf elemC _ => elemC.tVars
  | .allOf cs => TermConstraint.tVarsList cs
  | .anyOf cs => TermConstraint.tVarsList cs
  | _ => []

def TermConstraint.tVarsList : List TermConstraint → List VarId
  | [] => []
  | c :: cs => c.tVars ++ TermConstraint.tVarsList cs
end

mutual
def TermConstraint.iVars : TermConstraint → List VarId
  | .param _ _ pcs => TermConstraint.iVarsList pcs
  | .listOf elemC len? => elemC.iVars ++ (len?.map IntExpr.vars).getD []
  | .intVal e => e.vars
  | .var _ inner => inner.iVars
  | .allOf cs => TermConstraint.iVarsList cs
  | .anyOf cs => TermConstraint.iVarsList cs
  | _ => []

def TermConstraint.iVarsList : List TermConstraint → List VarId
  | [] => []
  | c :: cs => c.iVars ++ TermConstraint.iVarsList cs
end

mutual
def RangeConstraint.tVars : RangeConstraint → List VarId
  | .anyRange => []
  | .single c => c.tVars
  | .rangeOf c => c.tVars
  | .rangeLen inner _ => inner.tVars
  | .rangeVar _ inner => inner.tVars
  | .concat parts => RangeConstraint.tVarsList parts

def RangeConstraint.tVarsList : List RangeConstraint → List VarId
  | [] => []
  | p :: ps => p.tVars ++ RangeConstraint.tVarsList ps
end

mutual
def RangeConstraint.iVars : RangeConstraint → List VarId
  | .anyRange => []
  | .single c => c.iVars
  | .rangeOf c => c.iVars
  | .rangeLen inner le => inner.iVars ++ le.vars
  | .rangeVar _ inner => inner.iVars
  | .concat parts => RangeConstraint.iVarsList parts

def RangeConstraint.iVarsList : List RangeConstraint → List VarId
  | [] => []
  | p :: ps => p.iVars ++ RangeConstraint.iVarsList ps
end

mutual
def RangeConstraint.rVars : RangeConstraint → List VarId
  | .rangeVar r inner => r :: inner.rVars
  | .rangeLen inner _ => inner.rVars
  | .concat parts => RangeConstraint.rVarsList parts
  | _ => []

def RangeConstraint.rVarsList : List RangeConstraint → List VarId
  | [] => []
  | p :: ps => p.rVars ++ RangeConstraint.rVarsList ps
end

def Constraint.tVars : Constraint → List VarId
  | .termSat v c     => v :: c.tVars
  | .termEq v₁ v₂    => [v₁, v₂]
  | .compatShp v₁ v₂ => [v₁, v₂]
  | .rangeSat _ c    => c.tVars
  | .rangeAt _ _ v   => [v]
  | _                => []

def Constraint.iVars : Constraint → List VarId
  | .termSat _ c       => c.iVars
  | .rangeSat _ c      => c.iVars
  | .rangeAt _ idx _   => idx.vars
  | .rangeLenEq _ le   => le.vars
  | .intRel _ a b      => a.vars ++ b.vars
  | .dimSum _ axis out => axis.vars ++ out.vars
  | _                  => []

def Constraint.rVars : Constraint → List VarId
  | .rangeSat r c    => r :: c.rVars
  | .rangeEq r₁ r₂   => [r₁, r₂]
  | .rangeAt r _ _   => [r]
  | .rangeLenEq r _  => [r]
  | .dimSum r _ _    => [r]
  | _                => []

-- Substitution on TermConstraint / RangeConstraint / Constraint / OpaquePred / Formula
mutual
def TermConstraint.substT (src dst : VarId) : TermConstraint → TermConstraint
  | .any => .any
  | .eqConst t => .eqConst t
  | .base d n => .base d n
  | .param d n pcs => .param d n (TermConstraint.substTList src dst pcs)
  | .listOf e len? => .listOf (e.substT src dst) len?
  | .intVal e => .intVal e
  | .var v inner => .var (if v == src then dst else v) (inner.substT src dst)
  | .allOf cs => .allOf (TermConstraint.substTList src dst cs)
  | .anyOf cs => .anyOf (TermConstraint.substTList src dst cs)

def TermConstraint.substTList (src dst : VarId) : List TermConstraint → List TermConstraint
  | [] => []
  | c :: cs => c.substT src dst :: TermConstraint.substTList src dst cs
end

mutual
def TermConstraint.substI (src : VarId) (repl : IntExpr) : TermConstraint → TermConstraint
  | .any => .any
  | .eqConst t => .eqConst t
  | .base d n => .base d n
  | .param d n pcs => .param d n (TermConstraint.substIList src repl pcs)
  | .listOf e len? => .listOf (e.substI src repl) (len?.map (fun le => le.substVar src repl))
  | .intVal e => .intVal (e.substVar src repl)
  | .var v inner => .var v (inner.substI src repl)
  | .allOf cs => .allOf (TermConstraint.substIList src repl cs)
  | .anyOf cs => .anyOf (TermConstraint.substIList src repl cs)

def TermConstraint.substIList (src : VarId) (repl : IntExpr) : List TermConstraint → List TermConstraint
  | [] => []
  | c :: cs => c.substI src repl :: TermConstraint.substIList src repl cs
end

mutual
def RangeConstraint.substT (src dst : VarId) : RangeConstraint → RangeConstraint
  | .anyRange => .anyRange
  | .single c => .single (c.substT src dst)
  | .rangeOf c => .rangeOf (c.substT src dst)
  | .rangeLen inner le => .rangeLen (inner.substT src dst) le
  | .rangeVar r inner => .rangeVar r (inner.substT src dst)
  | .concat ps => .concat (RangeConstraint.substTList src dst ps)

def RangeConstraint.substTList (src dst : VarId) : List RangeConstraint → List RangeConstraint
  | [] => []
  | p :: ps => p.substT src dst :: RangeConstraint.substTList src dst ps
end

mutual
def RangeConstraint.substI (src : VarId) (repl : IntExpr) : RangeConstraint → RangeConstraint
  | .anyRange => .anyRange
  | .single c => .single (c.substI src repl)
  | .rangeOf c => .rangeOf (c.substI src repl)
  | .rangeLen inner le => .rangeLen (inner.substI src repl) (le.substVar src repl)
  | .rangeVar r inner => .rangeVar r (inner.substI src repl)
  | .concat ps => .concat (RangeConstraint.substIList src repl ps)

def RangeConstraint.substIList (src : VarId) (repl : IntExpr) : List RangeConstraint → List RangeConstraint
  | [] => []
  | p :: ps => p.substI src repl :: RangeConstraint.substIList src repl ps
end

mutual
def RangeConstraint.substR (src dst : VarId) : RangeConstraint → RangeConstraint
  | .anyRange => .anyRange
  | .single c => .single c
  | .rangeOf c => .rangeOf c
  | .rangeLen inner le => .rangeLen (inner.substR src dst) le
  | .rangeVar r inner => .rangeVar (if r == src then dst else r) (inner.substR src dst)
  | .concat ps => .concat (RangeConstraint.substRList src dst ps)

def RangeConstraint.substRList (src dst : VarId) : List RangeConstraint → List RangeConstraint
  | [] => []
  | p :: ps => p.substR src dst :: RangeConstraint.substRList src dst ps
end

def Constraint.substT (src dst : VarId) : Constraint → Constraint
  | .termSat v c     => .termSat (if v == src then dst else v) (c.substT src dst)
  | .termEq v₁ v₂    => .termEq (if v₁ == src then dst else v₁) (if v₂ == src then dst else v₂)
  | .compatShp v₁ v₂ => .compatShp (if v₁ == src then dst else v₁) (if v₂ == src then dst else v₂)
  | .rangeSat r c    => .rangeSat r (c.substT src dst)
  | .rangeEq r₁ r₂   => .rangeEq r₁ r₂
  | .rangeAt r idx v => .rangeAt r idx (if v == src then dst else v)
  | .rangeLenEq r le => .rangeLenEq r le
  | .intRel cmp a b  => .intRel cmp a b
  | .dimSum r ax out => .dimSum r ax out

def Constraint.substI (src : VarId) (repl : IntExpr) : Constraint → Constraint
  | .termSat v c     => .termSat v (c.substI src repl)
  | .termEq v₁ v₂    => .termEq v₁ v₂
  | .compatShp v₁ v₂ => .compatShp v₁ v₂
  | .rangeSat r c    => .rangeSat r (c.substI src repl)
  | .rangeEq r₁ r₂   => .rangeEq r₁ r₂
  | .rangeAt r idx v => .rangeAt r (idx.substVar src repl) v
  | .rangeLenEq r le => .rangeLenEq r (le.substVar src repl)
  | .intRel cmp a b  => .intRel cmp (a.substVar src repl) (b.substVar src repl)
  | .dimSum r ax out => .dimSum r (ax.substVar src repl) (out.substVar src repl)

def Constraint.substR (src dst : VarId) : Constraint → Constraint
  | .termSat v c     => .termSat v c
  | .termEq v₁ v₂    => .termEq v₁ v₂
  | .compatShp v₁ v₂ => .compatShp v₁ v₂
  | .rangeSat r c    => .rangeSat (if r == src then dst else r) (c.substR src dst)
  | .rangeEq r₁ r₂   => .rangeEq (if r₁ == src then dst else r₁) (if r₂ == src then dst else r₂)
  | .rangeAt r idx v => .rangeAt (if r == src then dst else r) idx v
  | .rangeLenEq r le => .rangeLenEq (if r == src then dst else r) le
  | .intRel cmp a b  => .intRel cmp a b
  | .dimSum r ax out => .dimSum (if r == src then dst else r) ax out

-- Locality theorems: satisfaction only depends on occurring variables
mutual
theorem satTermC_congr {ρ₁ ρ₂ : Env} :
    ∀ (c : TermConstraint) (t : Term),
      (∀ v ∈ c.tVars, ρ₁.tVal v = ρ₂.tVal v) →
      (∀ v ∈ c.iVars, ρ₁.iVal v = ρ₂.iVal v) →
      (satTermC ρ₁ t c ↔ satTermC ρ₂ t c)
  | .any, _, _, _ => by simp [satTermC]
  | .eqConst _, _, _, _ => by simp [satTermC]
  | .base _ _, _, _, _ => by simp [satTermC]
  | .param d n pcs, t, ht, hi => by
      cases t with
      | ctor d' n' ts =>
          simp only [satTermC]
          exact and_congr_right fun _ => and_congr_right fun _ =>
            satTermCParams_congr pcs ts ht hi
      | _ => simp [satTermC]
  | .listOf e len?, t, ht, hi => by
      cases t with
      | list ts =>
          unfold satTermC; dsimp only
          have h1 := satTermCListOf_congr e ts ht (fun v hv => hi v (by simp [TermConstraint.iVars, hv]))
          cases len? with
          | none => exact and_congr_left fun _ => h1
          | some le =>
              dsimp only
              have h2 : le.eval ρ₁.iVal = le.eval ρ₂.iVal :=
                IntExpr.eval_congr le (fun v hv => hi v (by simp [TermConstraint.iVars, hv]))
              rw [h2]; exact and_congr_left fun _ => h1
      | _ => unfold satTermC; exact Iff.rfl
  | .intVal e, t, _, hi => by
      simp only [satTermC]
      rw [IntExpr.eval_congr e hi]
  | .var v inner, t, ht, hi => by
      simp only [satTermC]
      have hv : ρ₁.tVal v = ρ₂.tVal v := ht v (by simp [TermConstraint.tVars])
      rw [hv]
      exact and_congr_right fun _ =>
        satTermC_congr inner t (fun x hx => ht x (by simp [TermConstraint.tVars, hx])) hi
  | .allOf cs, t, ht, hi => by simp only [satTermC]; exact satTermCAll_congr cs t ht hi
  | .anyOf cs, t, ht, hi => by simp only [satTermC]; exact satTermCAny_congr cs t ht hi

theorem satTermCParams_congr {ρ₁ ρ₂ : Env} :
    ∀ (pcs : List TermConstraint) (ts : List Term),
      (∀ v ∈ TermConstraint.tVarsList pcs, ρ₁.tVal v = ρ₂.tVal v) →
      (∀ v ∈ TermConstraint.iVarsList pcs, ρ₁.iVal v = ρ₂.iVal v) →
      (satTermCParams ρ₁ ts pcs ↔ satTermCParams ρ₂ ts pcs)
  | [], [], _, _ => by simp [satTermCParams]
  | c :: cs, t :: ts, ht, hi => by
      simp only [satTermCParams]
      exact and_congr
        (satTermC_congr c t
          (fun v hv => ht v (by simp [TermConstraint.tVarsList, hv]))
          (fun v hv => hi v (by simp [TermConstraint.iVarsList, hv])))
        (satTermCParams_congr cs ts
          (fun v hv => ht v (by simp [TermConstraint.tVarsList, hv]))
          (fun v hv => hi v (by simp [TermConstraint.iVarsList, hv])))
  | [], _ :: _, _, _ => by simp [satTermCParams]
  | _ :: _, [], _, _ => by simp [satTermCParams]

theorem satTermCListOf_congr {ρ₁ ρ₂ : Env} (c : TermConstraint) :
    ∀ (ts : List Term),
      (∀ v ∈ c.tVars, ρ₁.tVal v = ρ₂.tVal v) →
      (∀ v ∈ c.iVars, ρ₁.iVal v = ρ₂.iVal v) →
      (satTermCListOf ρ₁ ts c ↔ satTermCListOf ρ₂ ts c)
  | [], _, _ => by simp [satTermCListOf]
  | t :: ts, ht, hi => by
      simp only [satTermCListOf]
      exact and_congr (satTermC_congr c t ht hi) (satTermCListOf_congr c ts ht hi)

theorem satTermCAll_congr {ρ₁ ρ₂ : Env} :
    ∀ (cs : List TermConstraint) (t : Term),
      (∀ v ∈ TermConstraint.tVarsList cs, ρ₁.tVal v = ρ₂.tVal v) →
      (∀ v ∈ TermConstraint.iVarsList cs, ρ₁.iVal v = ρ₂.iVal v) →
      (satTermCAll ρ₁ t cs ↔ satTermCAll ρ₂ t cs)
  | [], _, _, _ => by simp [satTermCAll]
  | c :: cs, t, ht, hi => by
      simp only [satTermCAll]
      exact and_congr
        (satTermC_congr c t
          (fun v hv => ht v (by simp [TermConstraint.tVarsList, hv]))
          (fun v hv => hi v (by simp [TermConstraint.iVarsList, hv])))
        (satTermCAll_congr cs t
          (fun v hv => ht v (by simp [TermConstraint.tVarsList, hv]))
          (fun v hv => hi v (by simp [TermConstraint.iVarsList, hv])))

theorem satTermCAny_congr {ρ₁ ρ₂ : Env} :
    ∀ (cs : List TermConstraint) (t : Term),
      (∀ v ∈ TermConstraint.tVarsList cs, ρ₁.tVal v = ρ₂.tVal v) →
      (∀ v ∈ TermConstraint.iVarsList cs, ρ₁.iVal v = ρ₂.iVal v) →
      (satTermCAny ρ₁ t cs ↔ satTermCAny ρ₂ t cs)
  | [], _, _, _ => by simp [satTermCAny]
  | c :: cs, t, ht, hi => by
      simp only [satTermCAny]
      exact or_congr
        (satTermC_congr c t
          (fun v hv => ht v (by simp [TermConstraint.tVarsList, hv]))
          (fun v hv => hi v (by simp [TermConstraint.iVarsList, hv])))
        (satTermCAny_congr cs t
          (fun v hv => ht v (by simp [TermConstraint.tVarsList, hv]))
          (fun v hv => hi v (by simp [TermConstraint.iVarsList, hv])))
end

mutual
theorem satRangeC_congr {ρ₁ ρ₂ : Env} :
    ∀ (rc : RangeConstraint) (ts : List Term),
      (∀ v ∈ rc.tVars, ρ₁.tVal v = ρ₂.tVal v) →
      (∀ v ∈ rc.iVars, ρ₁.iVal v = ρ₂.iVal v) →
      (∀ r ∈ rc.rVars, ρ₁.rVal r = ρ₂.rVal r) →
      (satRangeC ρ₁ ts rc ↔ satRangeC ρ₂ ts rc)
  | .anyRange, _, _, _, _ => Iff.rfl
  | .single c, ts, ht, hi, _ => by
      simp only [satRangeC]
      exact exists_congr fun t => and_congr_right fun _ => satTermC_congr c t ht hi
  | .rangeOf c, ts, ht, hi, _ => satTermCListOf_congr c ts ht hi
  | .rangeLen inner le, ts, ht, hi, hr => by
      simp only [satRangeC]
      have h1 := satRangeC_congr inner ts ht
        (fun v hv => hi v (by simp [RangeConstraint.iVars, hv])) hr
      have h2 := IntExpr.eval_congr le (fun v hv => hi v (by simp [RangeConstraint.iVars, hv]))
      rw [h2]; exact and_congr_left fun _ => h1
  | .rangeVar r inner, ts, ht, hi, hr => by
      simp only [satRangeC]
      have hrv : ρ₁.rVal r = ρ₂.rVal r := hr r (by simp [RangeConstraint.rVars])
      rw [hrv]
      exact and_congr_right fun _ =>
        satRangeC_congr inner ts ht hi (fun x hx => hr x (by simp [RangeConstraint.rVars, hx]))
  | .concat parts, ts, ht, hi, hr => satRangeConcat_congr parts ts ht hi hr

theorem satRangeConcat_congr {ρ₁ ρ₂ : Env} :
    ∀ (parts : List RangeConstraint) (ts : List Term),
      (∀ v ∈ RangeConstraint.tVarsList parts, ρ₁.tVal v = ρ₂.tVal v) →
      (∀ v ∈ RangeConstraint.iVarsList parts, ρ₁.iVal v = ρ₂.iVal v) →
      (∀ r ∈ RangeConstraint.rVarsList parts, ρ₁.rVal r = ρ₂.rVal r) →
      (satRangeConcat ρ₁ ts parts ↔ satRangeConcat ρ₂ ts parts)
  | [], _, _, _, _ => Iff.rfl
  | p :: ps, ts, ht, hi, hr => by
      simp only [satRangeConcat]
      refine exists_congr fun pre => exists_congr fun suf =>
        and_congr_right fun _ => and_congr ?_ ?_
      · exact satRangeC_congr p pre
          (fun v hv => ht v (by simp [RangeConstraint.tVarsList, hv]))
          (fun v hv => hi v (by simp [RangeConstraint.iVarsList, hv]))
          (fun r hr' => hr r (by simp [RangeConstraint.rVarsList, hr']))
      · exact satRangeConcat_congr ps suf
          (fun v hv => ht v (by simp [RangeConstraint.tVarsList, hv]))
          (fun v hv => hi v (by simp [RangeConstraint.iVarsList, hv]))
          (fun r hr' => hr r (by simp [RangeConstraint.rVarsList, hr']))
end

theorem satConstraint_congr {ρ₁ ρ₂ : Env} (c : Constraint)
    (ht : ∀ v ∈ c.tVars, ρ₁.tVal v = ρ₂.tVal v)
    (hi : ∀ v ∈ c.iVars, ρ₁.iVal v = ρ₂.iVal v)
    (hr : ∀ r ∈ c.rVars, ρ₁.rVal r = ρ₂.rVal r) :
    satConstraint ρ₁ c ↔ satConstraint ρ₂ c := by
  cases c with
  | termSat v tc =>
      simp only [satConstraint]
      have hv := ht v (by simp [Constraint.tVars])
      rw [hv]
      exact satTermC_congr tc (ρ₂.tVal v)
        (fun x hx => ht x (by simp [Constraint.tVars, hx])) hi
  | termEq v₁ v₂ =>
      simp only [satConstraint]
      rw [ht v₁ (by simp [Constraint.tVars]), ht v₂ (by simp [Constraint.tVars])]
  | compatShp v₁ v₂ =>
      simp only [satConstraint]
      rw [ht v₁ (by simp [Constraint.tVars]), ht v₂ (by simp [Constraint.tVars])]
  | rangeSat r rc =>
      simp only [satConstraint]
      have hrv := hr r (by simp [Constraint.rVars])
      rw [hrv]
      exact satRangeC_congr rc (ρ₂.rVal r) ht hi
        (fun x hx => hr x (by simp [Constraint.rVars, hx]))
  | rangeEq r₁ r₂ =>
      simp only [satConstraint]
      rw [hr r₁ (by simp [Constraint.rVars]), hr r₂ (by simp [Constraint.rVars])]
  | rangeAt r idx v =>
      simp only [satConstraint]
      rw [hr r (by simp [Constraint.rVars]),
          ht v (by simp [Constraint.tVars]),
          IntExpr.eval_congr idx hi]
  | rangeLenEq r le =>
      simp only [satConstraint]
      rw [hr r (by simp [Constraint.rVars]), IntExpr.eval_congr le hi]
  | intRel cmp a b =>
      simp only [satConstraint]
      rw [IntExpr.eval_congr a (fun v hv => hi v (by simp [Constraint.iVars, hv])),
          IntExpr.eval_congr b (fun v hv => hi v (by simp [Constraint.iVars, hv]))]
  | dimSum r axis out =>
      simp only [satConstraint]
      rw [hr r (by simp [Constraint.rVars]),
          IntExpr.eval_congr axis (fun v hv => hi v (by simp [Constraint.iVars, hv])),
          IntExpr.eval_congr out (fun v hv => hi v (by simp [Constraint.iVars, hv]))]

-- Exact Substitution Preservation Theorems
mutual
theorem satTermC_substT (src dst : VarId) (ρ : Env) :
    ∀ (c : TermConstraint) (t : Term),
      satTermC ρ t (c.substT src dst) ↔ satTermC (ρ.setT src (ρ.tVal dst)) t c
  | .any, _ => by simp [TermConstraint.substT, satTermC]
  | .eqConst _, _ => by simp [TermConstraint.substT, satTermC]
  | .base _ _, _ => by simp [TermConstraint.substT, satTermC]
  | .param d n pcs, t => by
      cases t with
      | ctor d' n' ts =>
          simp only [TermConstraint.substT, satTermC]
          exact and_congr_right fun _ => and_congr_right fun _ =>
            satTermCParams_substT src dst ρ pcs ts
      | _ => simp [TermConstraint.substT, satTermC]
  | .listOf e len?, t => by
      cases t with
      | list ts =>
          simp only [TermConstraint.substT]
          unfold satTermC
          simp only [Env.setT]
          exact and_congr_left fun _ => satTermCListOf_substT src dst ρ e ts
      | _ => simp only [TermConstraint.substT]; unfold satTermC; exact Iff.rfl
  | .intVal _, _ => by simp [TermConstraint.substT, satTermC, Env.setT]
  | .var v inner, t => by
      simp only [TermConstraint.substT, satTermC, Env.setT]
      by_cases h : v == src
      · simp only [h, ↓reduceIte]
        exact and_congr_right fun _ => satTermC_substT src dst ρ inner t
      · simp only [h, Bool.false_eq_true, ↓reduceIte]
        exact and_congr_right fun _ => satTermC_substT src dst ρ inner t
  | .allOf cs, t => by simp only [TermConstraint.substT, satTermC]; exact satTermCAll_substT src dst ρ cs t
  | .anyOf cs, t => by simp only [TermConstraint.substT, satTermC]; exact satTermCAny_substT src dst ρ cs t

theorem satTermCParams_substT (src dst : VarId) (ρ : Env) :
    ∀ (pcs : List TermConstraint) (ts : List Term),
      satTermCParams ρ ts (TermConstraint.substTList src dst pcs) ↔
      satTermCParams (ρ.setT src (ρ.tVal dst)) ts pcs
  | [], [] => by simp [TermConstraint.substTList, satTermCParams]
  | c :: cs, t :: ts => by
      simp only [TermConstraint.substTList, satTermCParams]
      exact and_congr (satTermC_substT src dst ρ c t) (satTermCParams_substT src dst ρ cs ts)
  | [], _ :: _ => by simp [TermConstraint.substTList, satTermCParams]
  | _ :: _, [] => by simp [TermConstraint.substTList, satTermCParams]

theorem satTermCListOf_substT (src dst : VarId) (ρ : Env) (c : TermConstraint) :
    ∀ (ts : List Term),
      satTermCListOf ρ ts (c.substT src dst) ↔
      satTermCListOf (ρ.setT src (ρ.tVal dst)) ts c
  | [] => by simp [satTermCListOf]
  | t :: ts => by
      simp only [satTermCListOf]
      exact and_congr (satTermC_substT src dst ρ c t) (satTermCListOf_substT src dst ρ c ts)

theorem satTermCAll_substT (src dst : VarId) (ρ : Env) :
    ∀ (cs : List TermConstraint) (t : Term),
      satTermCAll ρ t (TermConstraint.substTList src dst cs) ↔
      satTermCAll (ρ.setT src (ρ.tVal dst)) t cs
  | [], _ => by simp [TermConstraint.substTList, satTermCAll]
  | c :: cs, t => by
      simp only [TermConstraint.substTList, satTermCAll]
      exact and_congr (satTermC_substT src dst ρ c t) (satTermCAll_substT src dst ρ cs t)

theorem satTermCAny_substT (src dst : VarId) (ρ : Env) :
    ∀ (cs : List TermConstraint) (t : Term),
      satTermCAny ρ t (TermConstraint.substTList src dst cs) ↔
      satTermCAny (ρ.setT src (ρ.tVal dst)) t cs
  | [], _ => by simp [TermConstraint.substTList, satTermCAny]
  | c :: cs, t => by
      simp only [TermConstraint.substTList, satTermCAny]
      exact or_congr (satTermC_substT src dst ρ c t) (satTermCAny_substT src dst ρ cs t)
end

mutual
theorem satRangeC_substT (src dst : VarId) (ρ : Env) :
    ∀ (rc : RangeConstraint) (ts : List Term),
      satRangeC ρ ts (rc.substT src dst) ↔ satRangeC (ρ.setT src (ρ.tVal dst)) ts rc
  | .anyRange, _ => Iff.rfl
  | .single c, ts => by
      simp only [RangeConstraint.substT, satRangeC]
      exact exists_congr fun t => and_congr_right fun _ => satTermC_substT src dst ρ c t
  | .rangeOf c, ts => satTermCListOf_substT src dst ρ c ts
  | .rangeLen inner le, ts => by
      simp only [RangeConstraint.substT, satRangeC, Env.setT]
      exact and_congr_left fun _ => satRangeC_substT src dst ρ inner ts
  | .rangeVar r inner, ts => by
      simp only [RangeConstraint.substT, satRangeC, Env.setT]
      exact and_congr_right fun _ => satRangeC_substT src dst ρ inner ts
  | .concat parts, ts => satRangeConcat_substT src dst ρ parts ts

theorem satRangeConcat_substT (src dst : VarId) (ρ : Env) :
    ∀ (parts : List RangeConstraint) (ts : List Term),
      satRangeConcat ρ ts (RangeConstraint.substTList src dst parts) ↔
      satRangeConcat (ρ.setT src (ρ.tVal dst)) ts parts
  | [], _ => Iff.rfl
  | p :: ps, ts => by
      simp only [RangeConstraint.substTList, satRangeConcat]
      exact exists_congr fun pre => exists_congr fun suf =>
        and_congr_right fun _ =>
          and_congr (satRangeC_substT src dst ρ p pre) (satRangeConcat_substT src dst ρ ps suf)
end

theorem satConstraint_substT (src dst : VarId) (ρ : Env) (c : Constraint) :
    satConstraint ρ (c.substT src dst) ↔ satConstraint (ρ.setT src (ρ.tVal dst)) c := by
  cases c with
  | termSat v tc =>
      simp only [Constraint.substT, satConstraint, Env.setT]
      by_cases h : v == src
      · simp only [h, ↓reduceIte]; exact satTermC_substT src dst ρ tc (ρ.tVal dst)
      · simp only [h, Bool.false_eq_true, ↓reduceIte]; exact satTermC_substT src dst ρ tc (ρ.tVal v)
  | termEq v₁ v₂ =>
      simp only [Constraint.substT, satConstraint, Env.setT]
      by_cases h1 : v₁ == src <;> by_cases h2 : v₂ == src <;> simp [h1, h2]
  | compatShp v₁ v₂ =>
      simp only [Constraint.substT, satConstraint, Env.setT]
      by_cases h1 : v₁ == src <;> by_cases h2 : v₂ == src <;> simp [h1, h2]
  | rangeSat r rc =>
      simp only [Constraint.substT, satConstraint, Env.setT]
      exact satRangeC_substT src dst ρ rc (ρ.rVal r)
  | rangeEq _ _ => simp [Constraint.substT, satConstraint, Env.setT]
  | rangeAt r idx v =>
      simp only [Constraint.substT, satConstraint, Env.setT]
      by_cases h : v == src <;> simp [h]
  | rangeLenEq _ _ => simp [Constraint.substT, satConstraint, Env.setT]
  | intRel _ _ _ => simp [Constraint.substT, satConstraint, Env.setT]
  | dimSum _ _ _ => simp [Constraint.substT, satConstraint, Env.setT]

-- Integer substitution preservation
mutual
theorem satTermC_substI (src : VarId) (repl : IntExpr) (ρ : Env) :
    ∀ (c : TermConstraint) (t : Term),
      satTermC ρ t (c.substI src repl) ↔ satTermC (ρ.setI src (repl.eval ρ.iVal)) t c
  | .any, _ => by simp [TermConstraint.substI, satTermC]
  | .eqConst _, _ => by simp [TermConstraint.substI, satTermC]
  | .base _ _, _ => by simp [TermConstraint.substI, satTermC]
  | .param d n pcs, t => by
      cases t with
      | ctor d' n' ts =>
          simp only [TermConstraint.substI, satTermC]
          exact and_congr_right fun _ => and_congr_right fun _ =>
            satTermCParams_substI src repl ρ pcs ts
      | _ => simp [TermConstraint.substI, satTermC]
  | .listOf e len?, t => by
      cases t with
      | list ts =>
          simp only [TermConstraint.substI]
          unfold satTermC
          have h1 := satTermCListOf_substI src repl ρ e ts
          cases len? with
          | none =>
              simp only [Option.map_none]
              exact and_congr_left fun _ => h1
          | some le =>
              simp only [Option.map_some, Env.setI, IntExpr.eval_substVar]
              exact and_congr_left fun _ => h1
      | _ => simp only [TermConstraint.substI]; unfold satTermC; exact Iff.rfl
  | .intVal e, _ => by
      simp only [TermConstraint.substI, satTermC, Env.setI, IntExpr.eval_substVar]
  | .var v inner, t => by
      simp only [TermConstraint.substI, satTermC, Env.setI]
      exact and_congr_right fun _ => satTermC_substI src repl ρ inner t
  | .allOf cs, t => by simp only [TermConstraint.substI, satTermC]; exact satTermCAll_substI src repl ρ cs t
  | .anyOf cs, t => by simp only [TermConstraint.substI, satTermC]; exact satTermCAny_substI src repl ρ cs t

theorem satTermCParams_substI (src : VarId) (repl : IntExpr) (ρ : Env) :
    ∀ (pcs : List TermConstraint) (ts : List Term),
      satTermCParams ρ ts (TermConstraint.substIList src repl pcs) ↔
      satTermCParams (ρ.setI src (repl.eval ρ.iVal)) ts pcs
  | [], [] => by simp [TermConstraint.substIList, satTermCParams]
  | c :: cs, t :: ts => by
      simp only [TermConstraint.substIList, satTermCParams]
      exact and_congr (satTermC_substI src repl ρ c t) (satTermCParams_substI src repl ρ cs ts)
  | [], _ :: _ => by simp [TermConstraint.substIList, satTermCParams]
  | _ :: _, [] => by simp [TermConstraint.substIList, satTermCParams]

theorem satTermCListOf_substI (src : VarId) (repl : IntExpr) (ρ : Env) (c : TermConstraint) :
    ∀ (ts : List Term),
      satTermCListOf ρ ts (c.substI src repl) ↔
      satTermCListOf (ρ.setI src (repl.eval ρ.iVal)) ts c
  | [] => by simp [satTermCListOf]
  | t :: ts => by
      simp only [satTermCListOf]
      exact and_congr (satTermC_substI src repl ρ c t) (satTermCListOf_substI src repl ρ c ts)

theorem satTermCAll_substI (src : VarId) (repl : IntExpr) (ρ : Env) :
    ∀ (cs : List TermConstraint) (t : Term),
      satTermCAll ρ t (TermConstraint.substIList src repl cs) ↔
      satTermCAll (ρ.setI src (repl.eval ρ.iVal)) t cs
  | [], _ => by simp [TermConstraint.substIList, satTermCAll]
  | c :: cs, t => by
      simp only [TermConstraint.substIList, satTermCAll]
      exact and_congr (satTermC_substI src repl ρ c t) (satTermCAll_substI src repl ρ cs t)

theorem satTermCAny_substI (src : VarId) (repl : IntExpr) (ρ : Env) :
    ∀ (cs : List TermConstraint) (t : Term),
      satTermCAny ρ t (TermConstraint.substIList src repl cs) ↔
      satTermCAny (ρ.setI src (repl.eval ρ.iVal)) t cs
  | [], _ => by simp [TermConstraint.substIList, satTermCAny]
  | c :: cs, t => by
      simp only [TermConstraint.substIList, satTermCAny]
      exact or_congr (satTermC_substI src repl ρ c t) (satTermCAny_substI src repl ρ cs t)
end

mutual
theorem satRangeC_substI (src : VarId) (repl : IntExpr) (ρ : Env) :
    ∀ (rc : RangeConstraint) (ts : List Term),
      satRangeC ρ ts (rc.substI src repl) ↔
      satRangeC (ρ.setI src (repl.eval ρ.iVal)) ts rc
  | .anyRange, _ => Iff.rfl
  | .single c, ts => by
      simp only [RangeConstraint.substI, satRangeC]
      exact exists_congr fun t => and_congr_right fun _ => satTermC_substI src repl ρ c t
  | .rangeOf c, ts => satTermCListOf_substI src repl ρ c ts
  | .rangeLen inner le, ts => by
      simp only [RangeConstraint.substI, satRangeC, Env.setI, IntExpr.eval_substVar]
      exact and_congr_left fun _ => satRangeC_substI src repl ρ inner ts
  | .rangeVar r inner, ts => by
      simp only [RangeConstraint.substI, satRangeC, Env.setI]
      exact and_congr_right fun _ => satRangeC_substI src repl ρ inner ts
  | .concat parts, ts => satRangeConcat_substI src repl ρ parts ts

theorem satRangeConcat_substI (src : VarId) (repl : IntExpr) (ρ : Env) :
    ∀ (parts : List RangeConstraint) (ts : List Term),
      satRangeConcat ρ ts (RangeConstraint.substIList src repl parts) ↔
      satRangeConcat (ρ.setI src (repl.eval ρ.iVal)) ts parts
  | [], _ => Iff.rfl
  | p :: ps, ts => by
      simp only [RangeConstraint.substIList, satRangeConcat]
      exact exists_congr fun pre => exists_congr fun suf =>
        and_congr_right fun _ =>
          and_congr (satRangeC_substI src repl ρ p pre) (satRangeConcat_substI src repl ρ ps suf)
end

theorem satConstraint_substI (src : VarId) (repl : IntExpr) (ρ : Env) (c : Constraint) :
    satConstraint ρ (c.substI src repl) ↔
    satConstraint (ρ.setI src (repl.eval ρ.iVal)) c := by
  cases c with
  | termSat v tc =>
      simp only [Constraint.substI, satConstraint, Env.setI]
      exact satTermC_substI src repl ρ tc (ρ.tVal v)
  | termEq _ _ => simp [Constraint.substI, satConstraint, Env.setI]
  | compatShp _ _ => simp [Constraint.substI, satConstraint, Env.setI]
  | rangeSat r rc =>
      simp only [Constraint.substI, satConstraint, Env.setI]
      exact satRangeC_substI src repl ρ rc (ρ.rVal r)
  | rangeEq _ _ => simp [Constraint.substI, satConstraint, Env.setI]
  | rangeAt r idx v =>
      simp only [Constraint.substI, satConstraint, Env.setI, IntExpr.eval_substVar]
  | rangeLenEq r le =>
      simp only [Constraint.substI, satConstraint, Env.setI, IntExpr.eval_substVar]
  | intRel cmp a b =>
      simp only [Constraint.substI, satConstraint, Env.setI, IntExpr.eval_substVar]
  | dimSum r ax out =>
      simp only [Constraint.substI, satConstraint, Env.setI, IntExpr.eval_substVar]

-- Range substitution preservation
mutual
theorem satRangeC_substR (src dst : VarId) (ρ : Env) :
    ∀ (rc : RangeConstraint) (ts : List Term),
      satRangeC ρ ts (rc.substR src dst) ↔ satRangeC (ρ.setR src (ρ.rVal dst)) ts rc
  | .anyRange, _ => Iff.rfl
  | .single c, ts => by
      simp only [RangeConstraint.substR, satRangeC]
      exact exists_congr fun t => and_congr_right fun _ =>
        satTermC_congr c t (fun _ _ => rfl) (fun _ _ => rfl)
  | .rangeOf c, ts => satTermCListOf_congr c ts (fun _ _ => rfl) (fun _ _ => rfl)
  | .rangeLen inner le, ts => by
      simp only [RangeConstraint.substR, satRangeC, Env.setR]
      exact and_congr_left fun _ => satRangeC_substR src dst ρ inner ts
  | .rangeVar r inner, ts => by
      simp only [RangeConstraint.substR, satRangeC, Env.setR]
      by_cases h : r == src
      · simp only [h, ↓reduceIte]
        exact and_congr_right fun _ => satRangeC_substR src dst ρ inner ts
      · simp only [h, Bool.false_eq_true, ↓reduceIte]
        exact and_congr_right fun _ => satRangeC_substR src dst ρ inner ts
  | .concat parts, ts => satRangeConcat_substR src dst ρ parts ts

theorem satRangeConcat_substR (src dst : VarId) (ρ : Env) :
    ∀ (parts : List RangeConstraint) (ts : List Term),
      satRangeConcat ρ ts (RangeConstraint.substRList src dst parts) ↔
      satRangeConcat (ρ.setR src (ρ.rVal dst)) ts parts
  | [], _ => Iff.rfl
  | p :: ps, ts => by
      simp only [RangeConstraint.substRList, satRangeConcat]
      exact exists_congr fun pre => exists_congr fun suf =>
        and_congr_right fun _ =>
          and_congr (satRangeC_substR src dst ρ p pre) (satRangeConcat_substR src dst ρ ps suf)
end

theorem satConstraint_substR (src dst : VarId) (ρ : Env) (c : Constraint) :
    satConstraint ρ (c.substR src dst) ↔ satConstraint (ρ.setR src (ρ.rVal dst)) c := by
  cases c with
  | termSat v tc =>
      simp only [Constraint.substR, satConstraint]
      exact satTermC_congr tc (ρ.tVal v) (fun _ _ => rfl) (fun _ _ => rfl)
  | termEq _ _ => simp [Constraint.substR, satConstraint, Env.setR]
  | compatShp _ _ => simp [Constraint.substR, satConstraint, Env.setR]
  | rangeSat r rc =>
      simp only [Constraint.substR, satConstraint, Env.setR]
      by_cases h : r == src
      · simp only [h, ↓reduceIte]; exact satRangeC_substR src dst ρ rc (ρ.rVal dst)
      · simp only [h, Bool.false_eq_true, ↓reduceIte]; exact satRangeC_substR src dst ρ rc (ρ.rVal r)
  | rangeEq r₁ r₂ =>
      simp only [Constraint.substR, satConstraint, Env.setR]
      by_cases h1 : r₁ == src <;> by_cases h2 : r₂ == src <;> simp [h1, h2]
  | rangeAt r idx v =>
      simp only [Constraint.substR, satConstraint, Env.setR]
      by_cases h : r == src <;> simp [h]
  | rangeLenEq r le =>
      simp only [Constraint.substR, satConstraint, Env.setR]
      by_cases h : r == src <;> simp [h]
  | intRel _ _ _ => simp [Constraint.substR, satConstraint, Env.setR]
  | dimSum r ax out =>
      simp only [Constraint.substR, satConstraint, Env.setR]
      by_cases h : r == src <;> simp [h]

-- ============================================================================
-- 6. OpaquePred & Formula Substitution / Locality Preservation
-- ============================================================================

def OpaquePred.substT (src dst : VarId) (o : OpaquePred) : OpaquePred :=
  { o with termDeps := o.termDeps.map fun v => if v == src then dst else v }

def OpaquePred.substI (src : VarId) (repl : IntExpr) (o : OpaquePred) : OpaquePred :=
  { o with intDeps := o.intDeps.map fun e => e.substVar src repl }

def OpaquePred.substR (src dst : VarId) (o : OpaquePred) : OpaquePred :=
  { o with rangeDeps := o.rangeDeps.map fun r => if r == src then dst else r }

theorem OpaquePred.eval_substT (src dst : VarId) (𝒪 : ExtOracle) (ρ : Env) (o : OpaquePred) :
    (o.substT src dst).eval 𝒪 ρ = o.eval 𝒪 (ρ.setT src (ρ.tVal dst)) := by
  simp only [OpaquePred.eval, OpaquePred.substT, Env.setT, List.map_map]
  congr 1
  apply List.map_congr_left
  intro v _
  simp only [Function.comp_apply]
  by_cases h : v == src <;> simp [h]

theorem OpaquePred.eval_substI (src : VarId) (repl : IntExpr) (𝒪 : ExtOracle) (ρ : Env) (o : OpaquePred) :
    (o.substI src repl).eval 𝒪 ρ = o.eval 𝒪 (ρ.setI src (repl.eval ρ.iVal)) := by
  simp only [OpaquePred.eval, OpaquePred.substI, Env.setI, List.map_map]
  congr 1
  apply List.map_congr_left
  intro e _
  simp only [Function.comp_apply, IntExpr.eval_substVar]

theorem OpaquePred.eval_substR (src dst : VarId) (𝒪 : ExtOracle) (ρ : Env) (o : OpaquePred) :
    (o.substR src dst).eval 𝒪 ρ = o.eval 𝒪 (ρ.setR src (ρ.rVal dst)) := by
  simp only [OpaquePred.eval, OpaquePred.substR, Env.setR, List.map_map]
  congr 1
  apply List.map_congr_left
  intro r _
  simp only [Function.comp_apply]
  by_cases h : r == src <;> simp [h]

theorem evalOpaques_map_substT (src dst : VarId) (𝒪 : ExtOracle) (ρ : Env) (ops : List OpaquePred) :
    evalOpaques 𝒪 ρ (ops.map (OpaquePred.substT src dst)) =
    evalOpaques 𝒪 (ρ.setT src (ρ.tVal dst)) ops := by
  induction ops with
  | nil => rfl
  | cons o rest ih =>
      simp only [List.map_cons, evalOpaques, OpaquePred.eval_substT, ih]

theorem evalOpaques_map_substI (src : VarId) (repl : IntExpr) (𝒪 : ExtOracle) (ρ : Env) (ops : List OpaquePred) :
    evalOpaques 𝒪 ρ (ops.map (OpaquePred.substI src repl)) =
    evalOpaques 𝒪 (ρ.setI src (repl.eval ρ.iVal)) ops := by
  induction ops with
  | nil => rfl
  | cons o rest ih =>
      simp only [List.map_cons, evalOpaques, OpaquePred.eval_substI, ih]

theorem evalOpaques_map_substR (src dst : VarId) (𝒪 : ExtOracle) (ρ : Env) (ops : List OpaquePred) :
    evalOpaques 𝒪 ρ (ops.map (OpaquePred.substR src dst)) =
    evalOpaques 𝒪 (ρ.setR src (ρ.rVal dst)) ops := by
  induction ops with
  | nil => rfl
  | cons o rest ih =>
      simp only [List.map_cons, evalOpaques, OpaquePred.eval_substR, ih]

def Formula.substT (src dst : VarId) (f : Formula) : Formula :=
  ⟨f.core.map (Constraint.substT src dst), f.opaques.map (OpaquePred.substT src dst)⟩

def Formula.substI (src : VarId) (repl : IntExpr) (f : Formula) : Formula :=
  ⟨f.core.map (Constraint.substI src repl), f.opaques.map (OpaquePred.substI src repl)⟩

def Formula.substR (src dst : VarId) (f : Formula) : Formula :=
  ⟨f.core.map (Constraint.substR src dst), f.opaques.map (OpaquePred.substR src dst)⟩

theorem satCore_map_substT (src dst : VarId) (ρ : Env) (cs : List Constraint) :
    satCore ρ (cs.map (Constraint.substT src dst)) ↔ satCore (ρ.setT src (ρ.tVal dst)) cs := by
  simp only [satCore, List.mem_map]
  constructor
  · intro h c hc
    exact (satConstraint_substT src dst ρ c).mp (h _ ⟨c, hc, rfl⟩)
  · rintro h _ ⟨c, hc, rfl⟩
    exact (satConstraint_substT src dst ρ c).mpr (h c hc)

theorem satCore_map_substI (src : VarId) (repl : IntExpr) (ρ : Env) (cs : List Constraint) :
    satCore ρ (cs.map (Constraint.substI src repl)) ↔ satCore (ρ.setI src (repl.eval ρ.iVal)) cs := by
  simp only [satCore, List.mem_map]
  constructor
  · intro h c hc
    exact (satConstraint_substI src repl ρ c).mp (h _ ⟨c, hc, rfl⟩)
  · rintro h _ ⟨c, hc, rfl⟩
    exact (satConstraint_substI src repl ρ c).mpr (h c hc)

theorem satCore_map_substR (src dst : VarId) (ρ : Env) (cs : List Constraint) :
    satCore ρ (cs.map (Constraint.substR src dst)) ↔ satCore (ρ.setR src (ρ.rVal dst)) cs := by
  simp only [satCore, List.mem_map]
  constructor
  · intro h c hc
    exact (satConstraint_substR src dst ρ c).mp (h _ ⟨c, hc, rfl⟩)
  · rintro h _ ⟨c, hc, rfl⟩
    exact (satConstraint_substR src dst ρ c).mpr (h c hc)

theorem Formula.accepts_substT (src dst : VarId) (𝒪 : ExtOracle) (ρ : Env) (f : Formula) :
    (f.substT src dst).Accepts 𝒪 ρ ↔ f.Accepts 𝒪 (ρ.setT src (ρ.tVal dst)) := by
  simp only [Formula.Accepts, Formula.substT, satCore_map_substT, evalOpaques_map_substT]

theorem Formula.accepts_substI (src : VarId) (repl : IntExpr) (𝒪 : ExtOracle) (ρ : Env) (f : Formula) :
    (f.substI src repl).Accepts 𝒪 ρ ↔ f.Accepts 𝒪 (ρ.setI src (repl.eval ρ.iVal)) := by
  simp only [Formula.Accepts, Formula.substI, satCore_map_substI, evalOpaques_map_substI]

theorem Formula.accepts_substR (src dst : VarId) (𝒪 : ExtOracle) (ρ : Env) (f : Formula) :
    (f.substR src dst).Accepts 𝒪 ρ ↔ f.Accepts 𝒪 (ρ.setR src (ρ.rVal dst)) := by
  simp only [Formula.Accepts, Formula.substR, satCore_map_substR, evalOpaques_map_substR]

theorem Formula.rejects_substT (src dst : VarId) (𝒪 : ExtOracle) (ρ : Env) (f : Formula) :
    (f.substT src dst).Rejects 𝒪 ρ ↔ f.Rejects 𝒪 (ρ.setT src (ρ.tVal dst)) := by
  simp only [Formula.Rejects, Formula.substT, satCore_map_substT, evalOpaques_map_substT]

theorem Formula.rejects_substI (src : VarId) (repl : IntExpr) (𝒪 : ExtOracle) (ρ : Env) (f : Formula) :
    (f.substI src repl).Rejects 𝒪 ρ ↔ f.Rejects 𝒪 (ρ.setI src (repl.eval ρ.iVal)) := by
  simp only [Formula.Rejects, Formula.substI, satCore_map_substI, evalOpaques_map_substI]

theorem Formula.rejects_substR (src dst : VarId) (𝒪 : ExtOracle) (ρ : Env) (f : Formula) :
    (f.substR src dst).Rejects 𝒪 ρ ↔ f.Rejects 𝒪 (ρ.setR src (ρ.rVal dst)) := by
  simp only [Formula.Rejects, Formula.substR, satCore_map_substR, evalOpaques_map_substR]

-- ============================================================================
-- 7. Structural BEq & Soundness for TermConstraint, RangeConstraint, Constraint
-- ============================================================================

mutual
def TermConstraint.beq : TermConstraint → TermConstraint → Bool
  | .any, .any => true
  | .eqConst t₁, .eqConst t₂ => t₁ == t₂
  | .base d₁ n₁, .base d₂ n₂ => d₁ == d₂ && n₁ == n₂
  | .param d₁ n₁ ps₁, .param d₂ n₂ ps₂ =>
      d₁ == d₂ && n₁ == n₂ && TermConstraint.beqList ps₁ ps₂
  | .listOf e₁ l₁, .listOf e₂ l₂ => e₁.beq e₂ && l₁ == l₂
  | .intVal e₁, .intVal e₂ => e₁ == e₂
  | .var v₁ c₁, .var v₂ c₂ => v₁ == v₂ && c₁.beq c₂
  | .allOf cs₁, .allOf cs₂ => TermConstraint.beqList cs₁ cs₂
  | .anyOf cs₁, .anyOf cs₂ => TermConstraint.beqList cs₁ cs₂
  | _, _ => false

def TermConstraint.beqList : List TermConstraint → List TermConstraint → Bool
  | [], [] => true
  | x :: xs, y :: ys => x.beq y && TermConstraint.beqList xs ys
  | _, _ => false
end

instance : BEq TermConstraint := ⟨TermConstraint.beq⟩

mutual
theorem TermConstraint.beq_eq_true : ∀ (a b : TermConstraint), a.beq b = true → a = b
  | .any, .any, _ => rfl
  | .eqConst t₁, .eqConst t₂, h => by
      simp only [TermConstraint.beq, _root_.beq_iff_eq] at h; rw [h]
  | .base d₁ n₁, .base d₂ n₂, h => by
      simp only [TermConstraint.beq, Bool.and_eq_true, _root_.beq_iff_eq] at h
      rw [h.1, h.2]
  | .param d₁ n₁ ps₁, .param d₂ n₂ ps₂, h => by
      simp only [TermConstraint.beq, Bool.and_eq_true, _root_.beq_iff_eq] at h
      rw [h.1.1, h.1.2, TermConstraint.beqList_eq_true ps₁ ps₂ h.2]
  | .listOf e₁ l₁, .listOf e₂ l₂, h => by
      simp only [TermConstraint.beq, Bool.and_eq_true, _root_.beq_iff_eq] at h
      rw [TermConstraint.beq_eq_true e₁ e₂ h.1, h.2]
  | .intVal e₁, .intVal e₂, h => by
      simp only [TermConstraint.beq, _root_.beq_iff_eq] at h; rw [h]
  | .var v₁ c₁, .var v₂ c₂, h => by
      simp only [TermConstraint.beq, Bool.and_eq_true, _root_.beq_iff_eq] at h
      rw [h.1, TermConstraint.beq_eq_true c₁ c₂ h.2]
  | .allOf cs₁, .allOf cs₂, h => by
      simp only [TermConstraint.beq] at h
      rw [TermConstraint.beqList_eq_true cs₁ cs₂ h]
  | .anyOf cs₁, .anyOf cs₂, h => by
      simp only [TermConstraint.beq] at h
      rw [TermConstraint.beqList_eq_true cs₁ cs₂ h]
  | .any, .eqConst _, h | .any, .base _ _, h | .any, .param _ _ _, h
  | .any, .listOf _ _, h | .any, .intVal _, h | .any, .var _ _, h
  | .any, .allOf _, h | .any, .anyOf _, h
  | .eqConst _, .any, h | .eqConst _, .base _ _, h | .eqConst _, .param _ _ _, h
  | .eqConst _, .listOf _ _, h | .eqConst _, .intVal _, h | .eqConst _, .var _ _, h
  | .eqConst _, .allOf _, h | .eqConst _, .anyOf _, h
  | .base _ _, .any, h | .base _ _, .eqConst _, h | .base _ _, .param _ _ _, h
  | .base _ _, .listOf _ _, h | .base _ _, .intVal _, h | .base _ _, .var _ _, h
  | .base _ _, .allOf _, h | .base _ _, .anyOf _, h
  | .param _ _ _, .any, h | .param _ _ _, .eqConst _, h | .param _ _ _, .base _ _, h
  | .param _ _ _, .listOf _ _, h | .param _ _ _, .intVal _, h | .param _ _ _, .var _ _, h
  | .param _ _ _, .allOf _, h | .param _ _ _, .anyOf _, h
  | .listOf _ _, .any, h | .listOf _ _, .eqConst _, h | .listOf _ _, .base _ _, h
  | .listOf _ _, .param _ _ _, h | .listOf _ _, .intVal _, h | .listOf _ _, .var _ _, h
  | .listOf _ _, .allOf _, h | .listOf _ _, .anyOf _, h
  | .intVal _, .any, h | .intVal _, .eqConst _, h | .intVal _, .base _ _, h
  | .intVal _, .param _ _ _, h | .intVal _, .listOf _ _, h | .intVal _, .var _ _, h
  | .intVal _, .allOf _, h | .intVal _, .anyOf _, h
  | .var _ _, .any, h | .var _ _, .eqConst _, h | .var _ _, .base _ _, h
  | .var _ _, .param _ _ _, h | .var _ _, .listOf _ _, h | .var _ _, .intVal _, h
  | .var _ _, .allOf _, h | .var _ _, .anyOf _, h
  | .allOf _, .any, h | .allOf _, .eqConst _, h | .allOf _, .base _ _, h
  | .allOf _, .param _ _ _, h | .allOf _, .listOf _ _, h | .allOf _, .intVal _, h
  | .allOf _, .var _ _, h | .allOf _, .anyOf _, h
  | .anyOf _, .any, h | .anyOf _, .eqConst _, h | .anyOf _, .base _ _, h
  | .anyOf _, .param _ _ _, h | .anyOf _, .listOf _ _, h | .anyOf _, .intVal _, h
  | .anyOf _, .var _ _, h | .anyOf _, .allOf _, h => by
      simp [TermConstraint.beq] at h

theorem TermConstraint.beqList_eq_true :
    ∀ (xs ys : List TermConstraint), TermConstraint.beqList xs ys = true → xs = ys
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
      simp only [TermConstraint.beqList, Bool.and_eq_true] at h
      rw [TermConstraint.beq_eq_true x y h.1, TermConstraint.beqList_eq_true xs ys h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [TermConstraint.beqList] at h
end

mutual
theorem TermConstraint.beq_refl : ∀ (a : TermConstraint), a.beq a = true
  | .any => rfl
  | .eqConst t => by simp [TermConstraint.beq]
  | .base d n => by simp [TermConstraint.beq]
  | .param d n ps => by simp [TermConstraint.beq, TermConstraint.beqList_refl ps]
  | .listOf e l => by simp [TermConstraint.beq, TermConstraint.beq_refl e]
  | .intVal e => by simp [TermConstraint.beq]
  | .var v c => by simp [TermConstraint.beq, TermConstraint.beq_refl c]
  | .allOf cs => TermConstraint.beqList_refl cs
  | .anyOf cs => TermConstraint.beqList_refl cs

theorem TermConstraint.beqList_refl : ∀ (xs : List TermConstraint), TermConstraint.beqList xs xs = true
  | [] => rfl
  | x :: xs => by simp [TermConstraint.beqList, TermConstraint.beq_refl x, TermConstraint.beqList_refl xs]
end

instance : LawfulBEq TermConstraint where
  eq_of_beq h := TermConstraint.beq_eq_true _ _ h
  rfl := TermConstraint.beq_refl _

mutual
def RangeConstraint.beq : RangeConstraint → RangeConstraint → Bool
  | .anyRange, .anyRange => true
  | .single c₁, .single c₂ => c₁ == c₂
  | .rangeOf c₁, .rangeOf c₂ => c₁ == c₂
  | .rangeLen i₁ l₁, .rangeLen i₂ l₂ => i₁.beq i₂ && l₁ == l₂
  | .rangeVar r₁ i₁, .rangeVar r₂ i₂ => r₁ == r₂ && i₁.beq i₂
  | .concat ps₁, .concat ps₂ => RangeConstraint.beqList ps₁ ps₂
  | _, _ => false

def RangeConstraint.beqList : List RangeConstraint → List RangeConstraint → Bool
  | [], [] => true
  | x :: xs, y :: ys => x.beq y && RangeConstraint.beqList xs ys
  | _, _ => false
end

instance : BEq RangeConstraint := ⟨RangeConstraint.beq⟩

mutual
theorem RangeConstraint.beq_eq_true : ∀ (a b : RangeConstraint), a.beq b = true → a = b
  | .anyRange, .anyRange, _ => rfl
  | .single c₁, .single c₂, h => by simp only [RangeConstraint.beq, _root_.beq_iff_eq] at h; rw [h]
  | .rangeOf c₁, .rangeOf c₂, h => by simp only [RangeConstraint.beq, _root_.beq_iff_eq] at h; rw [h]
  | .rangeLen i₁ l₁, .rangeLen i₂ l₂, h => by
      simp only [RangeConstraint.beq, Bool.and_eq_true, _root_.beq_iff_eq] at h
      rw [RangeConstraint.beq_eq_true i₁ i₂ h.1, h.2]
  | .rangeVar r₁ i₁, .rangeVar r₂ i₂, h => by
      simp only [RangeConstraint.beq, Bool.and_eq_true, _root_.beq_iff_eq] at h
      rw [h.1, RangeConstraint.beq_eq_true i₁ i₂ h.2]
  | .concat ps₁, .concat ps₂, h => by
      simp only [RangeConstraint.beq] at h
      rw [RangeConstraint.beqList_eq_true ps₁ ps₂ h]
  | .anyRange, .single _, h | .anyRange, .rangeOf _, h | .anyRange, .rangeLen _ _, h
  | .anyRange, .rangeVar _ _, h | .anyRange, .concat _, h
  | .single _, .anyRange, h | .single _, .rangeOf _, h | .single _, .rangeLen _ _, h
  | .single _, .rangeVar _ _, h | .single _, .concat _, h
  | .rangeOf _, .anyRange, h | .rangeOf _, .single _, h | .rangeOf _, .rangeLen _ _, h
  | .rangeOf _, .rangeVar _ _, h | .rangeOf _, .concat _, h
  | .rangeLen _ _, .anyRange, h | .rangeLen _ _, .single _, h | .rangeLen _ _, .rangeOf _, h
  | .rangeLen _ _, .rangeVar _ _, h | .rangeLen _ _, .concat _, h
  | .rangeVar _ _, .anyRange, h | .rangeVar _ _, .single _, h | .rangeVar _ _, .rangeOf _, h
  | .rangeVar _ _, .rangeLen _ _, h | .rangeVar _ _, .concat _, h
  | .concat _, .anyRange, h | .concat _, .single _, h | .concat _, .rangeOf _, h
  | .concat _, .rangeLen _ _, h | .concat _, .rangeVar _ _, h => by
      simp [RangeConstraint.beq] at h

theorem RangeConstraint.beqList_eq_true :
    ∀ (xs ys : List RangeConstraint), RangeConstraint.beqList xs ys = true → xs = ys
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
      simp only [RangeConstraint.beqList, Bool.and_eq_true] at h
      rw [RangeConstraint.beq_eq_true x y h.1, RangeConstraint.beqList_eq_true xs ys h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [RangeConstraint.beqList] at h
end

mutual
theorem RangeConstraint.beq_refl : ∀ (a : RangeConstraint), a.beq a = true
  | .anyRange => rfl
  | .single c => by simp [RangeConstraint.beq]
  | .rangeOf c => by simp [RangeConstraint.beq]
  | .rangeLen i l => by simp [RangeConstraint.beq, RangeConstraint.beq_refl i]
  | .rangeVar r i => by simp [RangeConstraint.beq, RangeConstraint.beq_refl i]
  | .concat ps => RangeConstraint.beqList_refl ps

theorem RangeConstraint.beqList_refl : ∀ (xs : List RangeConstraint), RangeConstraint.beqList xs xs = true
  | [] => rfl
  | x :: xs => by simp [RangeConstraint.beqList, RangeConstraint.beq_refl x, RangeConstraint.beqList_refl xs]
end

instance : LawfulBEq RangeConstraint where
  eq_of_beq h := RangeConstraint.beq_eq_true _ _ h
  rfl := RangeConstraint.beq_refl _

def Constraint.beq : Constraint → Constraint → Bool
  | .termSat v₁ c₁, .termSat v₂ c₂ => v₁ == v₂ && c₁ == c₂
  | .termEq a₁ b₁, .termEq a₂ b₂ => a₁ == a₂ && b₁ == b₂
  | .compatShp a₁ b₁, .compatShp a₂ b₂ => a₁ == a₂ && b₁ == b₂
  | .rangeSat r₁ c₁, .rangeSat r₂ c₂ => r₁ == r₂ && c₁ == c₂
  | .rangeEq a₁ b₁, .rangeEq a₂ b₂ => a₁ == a₂ && b₁ == b₂
  | .rangeAt r₁ i₁ v₁, .rangeAt r₂ i₂ v₂ => r₁ == r₂ && i₁ == i₂ && v₁ == v₂
  | .rangeLenEq r₁ l₁, .rangeLenEq r₂ l₂ => r₁ == r₂ && l₁ == l₂
  | .intRel c₁ a₁ b₁, .intRel c₂ a₂ b₂ => c₁ == c₂ && a₁ == a₂ && b₁ == b₂
  | .dimSum r₁ a₁ o₁, .dimSum r₂ a₂ o₂ => r₁ == r₂ && a₁ == a₂ && o₁ == o₂
  | _, _ => false

instance : BEq Constraint := ⟨Constraint.beq⟩

instance : LawfulBEq Constraint where
  eq_of_beq {a b} h := by
    cases a <;> cases b <;> simp [BEq.beq, Constraint.beq] at h ⊢
    all_goals
      try (exact ⟨h.1, TermConstraint.beq_eq_true _ _ h.2⟩)
      try (exact ⟨h.1, RangeConstraint.beq_eq_true _ _ h.2⟩)
      try (exact ⟨h.1.1, h.1.2, h.2⟩)
      try (exact ⟨h.1, h.2⟩)
  rfl {a} := by
    cases a <;> simp [BEq.beq, Constraint.beq, TermConstraint.beq_refl, RangeConstraint.beq_refl]

instance : DecidableEq TermConstraint := fun a b =>
  decidable_of_iff (a == b) _root_.beq_iff_eq

instance : DecidableEq Constraint := fun a b =>
  decidable_of_iff (a == b) _root_.beq_iff_eq

deriving instance DecidableEq for Formula

end

end Essence
