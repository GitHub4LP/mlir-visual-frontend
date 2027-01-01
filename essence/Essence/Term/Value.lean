module

public import Essence.Term.Variable

/-! Compile-time values and expressions shared by projections and constraints. -/

@[expose] public section

namespace Essence

abbrev DialectName := String
abbrev CtorName    := String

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

end Essence
