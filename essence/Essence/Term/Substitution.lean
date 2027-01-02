module

public import Essence.Term.Constraint

/-! Rename terms and ranges and substitute integer expressions in the core and verifier arguments. -/

public section

namespace Essence

mutual
def TermConstraint.substT (src dst : VarId) : TermConstraint → TermConstraint
  | .any => .any
  | .eqConst t => .eqConst t
  | .base d n => .base d n
  | .test g => .test g
  | .product k pcs => .product k (TermConstraint.substTList src dst pcs)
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
  | .test g => .test g
  | .product k pcs => .product k (TermConstraint.substIList src repl pcs)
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
  | .relate p xs     => .relate p (xs.map (BindingRef.rename (fun v => if v == src then dst else v) id))
  | .rangeSat r c    => .rangeSat r (c.substT src dst)
  | .rangeEq r₁ r₂   => .rangeEq r₁ r₂
  | .rangeAt r idx v => .rangeAt r idx (if v == src then dst else v)
  | .rangeLenEq r le => .rangeLenEq r le
  | .intRel cmp a b  => .intRel cmp a b
  | .sum r p out => .sum (r.rename (fun x => if x == src then dst else x) id) p out

def Constraint.substI (src : VarId) (repl : IntExpr) : Constraint → Constraint
  | .termSat v c     => .termSat v (c.substI src repl)
  | .termEq v₁ v₂    => .termEq v₁ v₂
  | .relate p xs     => .relate p xs
  | .rangeSat r c    => .rangeSat r (c.substI src repl)
  | .rangeEq r₁ r₂   => .rangeEq r₁ r₂
  | .rangeAt r idx v => .rangeAt r (idx.substVar src repl) v
  | .rangeLenEq r le => .rangeLenEq r (le.substVar src repl)
  | .intRel cmp a b  => .intRel cmp (a.substVar src repl) (b.substVar src repl)
  | .sum r p out => .sum r (p.map (·.substVar src repl)) (out.substVar src repl)

def Constraint.substR (src dst : VarId) : Constraint → Constraint
  | .termSat v c     => .termSat v c
  | .termEq v₁ v₂    => .termEq v₁ v₂
  | .relate p xs     => .relate p (xs.map (BindingRef.rename id (fun v => if v == src then dst else v)))
  | .rangeSat r c    => .rangeSat (if r == src then dst else r) (c.substR src dst)
  | .rangeEq r₁ r₂   => .rangeEq (if r₁ == src then dst else r₁) (if r₂ == src then dst else r₂)
  | .rangeAt r idx v => .rangeAt (if r == src then dst else r) idx v
  | .rangeLenEq r le => .rangeLenEq (if r == src then dst else r) le
  | .intRel cmp a b  => .intRel cmp a b
  | .sum r p out => .sum (r.rename id (fun x => if x == src then dst else x)) p out

def OpaquePred.substT (src dst : VarId) (o : OpaquePred) : OpaquePred :=
  { o with termDeps := o.termDeps.map fun v => if v == src then dst else v }

def OpaquePred.substI (src : VarId) (repl : IntExpr) (o : OpaquePred) : OpaquePred :=
  { o with intDeps := o.intDeps.map fun e => e.substVar src repl }

def OpaquePred.substR (src dst : VarId) (o : OpaquePred) : OpaquePred :=
  { o with rangeDeps := o.rangeDeps.map fun r => if r == src then dst else r }

def Formula.substT (src dst : VarId) (f : Formula) : Formula :=
  ⟨f.core.map (Constraint.substT src dst), f.opaques.map (OpaquePred.substT src dst)⟩

def Formula.substI (src : VarId) (repl : IntExpr) (f : Formula) : Formula :=
  ⟨f.core.map (Constraint.substI src repl), f.opaques.map (OpaquePred.substI src repl)⟩

def Formula.substR (src dst : VarId) (f : Formula) : Formula :=
  ⟨f.core.map (Constraint.substR src dst), f.opaques.map (OpaquePred.substR src dst)⟩

end Essence
