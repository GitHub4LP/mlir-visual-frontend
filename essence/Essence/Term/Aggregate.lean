module

public import Essence.Term.Relation
public import Batteries.Data.List.Lemmas

/-! An ordered family comes from a range or a list-valued term.
    Failure to read any member leaves the sum undefined. -/

@[expose] public section
namespace Essence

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

/-- A measurement is local to the current term. Failure means the test does not apply. -/
inductive TermMeasure where
  | integer | length
  | bounded (lower upper : Int)
  deriving DecidableEq, Repr

def TermMeasure.read : TermMeasure → Term → Option Int
  | .integer, .atom (.int k) => some k
  | .bounded lo hi, .atom (.int k) => if lo ≤ k && k < hi then some k else none
  | .length, .list ts => some ts.length
  | _, _ => none

inductive IntProjection where
  | measure (m : TermMeasure)
  | dimension (axis : IntExpr)
  deriving DecidableEq, Repr

def IntProjection.map (f : IntExpr → IntExpr) : IntProjection → IntProjection
  | .measure m => .measure m
  | .dimension i => .dimension (f i)

def IntProjection.vars : IntProjection → List VarId
  | .measure _ => []
  | .dimension i => i.vars

def IntProjection.read (iv : VarId → Int) : IntProjection → Term → Option Int
  | .measure m => m.read
  | .dimension i => fun t => extractAxisDim t (i.eval iv)

def BindingRef.family (tv : VarId → Term) (rv : VarId → List Term) : BindingRef → Option (List Term)
  | .range r => some (rv r)
  | .term v => match tv v with
    | .list ts => some ts
    | _ => none

def sumOf (ts : Option (List Term)) (get : Term → Option Int) : Option Int := do
  return (← (← ts).mapM get).sum

theorem sumOf_iff (ts : Option (List Term)) (get : Term → Option Int) (n : Int) :
    sumOf ts get = some n ↔ ∃ xs ys, ts = some xs ∧
      List.Forall₂ (fun t i => get t = some i) xs ys ∧ ys.sum = n := by
  simp only [sumOf, bind, Option.bind_eq_some_iff, pure, Option.some.injEq,
    List.mapM_eq_some_iff_forall₂]
  grind

theorem BindingRef.family_rename (a b : VarId → VarId) (tv rv) (r : BindingRef) :
    (r.rename a b).family tv rv = r.family (tv ∘ a) (rv ∘ b) := by cases r <;> rfl

#print axioms sumOf_iff

end Essence
