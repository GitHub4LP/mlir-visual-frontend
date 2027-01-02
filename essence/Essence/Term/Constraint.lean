module

public import Essence.Term.Aggregate
public import Essence.Term.Product

/-! Atomic tests, three sorts of constraints, and formulas with external obligations. -/

@[expose] public section

namespace Essence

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

/-- Exclude a finite family of constructor heads, leaving all other terms open. -/
def Term.outside (t : Term) (heads : List (DialectName × CtorName)) : Bool :=
  match t with
  | .ctor d n _ => !heads.contains (d, n)
  | _ => true

inductive TermTest where
  | outside (heads : List (DialectName × CtorName))
  | compare (measure : TermMeasure) (cmp : IntCmp) (bound : Int)
  deriving DecidableEq, Repr

def TermTest.eval (g : TermTest) (t : Term) : Bool :=
  match g with
  | .outside hs => t.outside hs
  | .compare m cmp bound => (m.read t).any (cmp.evalBool bound)

theorem TermTest.compare_iff (m : TermMeasure) (cmp : IntCmp) (bound : Int) (t : Term) :
    (TermTest.compare m cmp bound).eval t = true ↔
    ∃ k, m.read t = some k ∧ cmp.eval bound k := by
  cases h : m.read t <;> simp [eval, h, IntCmp.evalBool_iff]

theorem TermTest.eval_ctor (g : TermTest) (d n : String) (ts : List Term) :
    g.eval (.ctor d n ts) = g.eval (.ctor d n []) := by
  cases g with
  | outside => rfl
  | compare m => cases m <;> rfl

#print axioms TermTest.compare_iff
#print axioms TermTest.eval_ctor

/-- Structural parametric constraint on a compile-time `Term`. -/
inductive TermConstraint where
  | any
  | eqConst (t : Term)
  | base    (dialect : DialectName) (name : CtorName)
  | test    (g : TermTest)
  | product (head : TermHead) (params : List TermConstraint)
  | listOf  (elem : TermConstraint) (len : Option IntExpr)
  | intVal  (e : IntExpr)
  | var     (v : VarId) (inner : TermConstraint)
  | allOf   (cs : List TermConstraint)
  | anyOf   (cs : List TermConstraint)
  deriving Repr

@[match_pattern] abbrev TermConstraint.param (d n : String) (ps : List TermConstraint) :=
  TermConstraint.product (.ctor d n) ps

@[match_pattern] abbrev TermConstraint.items (ps : List TermConstraint) :=
  TermConstraint.product .list ps

@[match_pattern] abbrev TermConstraint.outside (heads : List (DialectName × CtorName)) :
    TermConstraint := .test (.outside heads)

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
  | relate     (test : GroupRelation) (refs : List BindingRef)
  | rangeSat   (r : VarId) (c : RangeConstraint)
  | rangeEq    (r₁ r₂ : VarId)
  | rangeAt    (r : VarId) (idx : IntExpr) (v : VarId)
  | rangeLenEq (r : VarId) (len : IntExpr)
  | intRel     (cmp : IntCmp) (lhs rhs : IntExpr)
  | sum (source : BindingRef) (project : IntProjection) (out : IntExpr)
  deriving Repr

@[match_pattern] abbrev Constraint.dimSum (r : VarId) (ax out : IntExpr) :=
  Constraint.sum (.range r) (.dimension ax) out

def Constraint.compatShp (x y : VarId) : Constraint :=
  .relate { scope := .first, aspects := [.shaped, .dimensions] } [.term x, .term y]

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

def providers (f : Formula) := f.opaques.map OpaquePred.id

@[simp] theorem providers_empty (f : Formula) :
    f.providers.isEmpty = f.opaques.isEmpty := by simp [providers]

@[simp] theorem providers_append (f g : Formula) :
    (f.append g).providers = f.providers ++ g.providers := List.map_append

end Formula

end Essence
