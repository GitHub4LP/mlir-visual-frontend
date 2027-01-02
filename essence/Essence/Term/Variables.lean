module

public import Essence.Term.Constraint

/-! Syntactic support of constraints and verifier requests. -/

@[expose] public section

namespace Essence

def OpaquePred.iVars (o : OpaquePred) : List VarId :=
  o.intDeps.foldr (fun e acc => e.vars ++ acc) []

mutual
def TermConstraint.tVars : TermConstraint → List VarId
  | .var v inner => v :: inner.tVars
  | .product _ pcs => TermConstraint.tVarsList pcs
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
  | .product _ pcs => TermConstraint.iVarsList pcs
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
  | .relate _ refs   => refs.filterMap BindingRef.term?
  | .rangeSat _ c    => c.tVars
  | .rangeAt _ _ v   => [v]
  | .sum src _ _ => src.term?.toList
  | _                => []

def Constraint.iVars : Constraint → List VarId
  | .termSat _ c       => c.iVars
  | .rangeSat _ c      => c.iVars
  | .rangeAt _ idx _   => idx.vars
  | .rangeLenEq _ le   => le.vars
  | .intRel _ a b      => a.vars ++ b.vars
  | .sum _ p out => p.vars ++ out.vars
  | _                  => []

def Constraint.rVars : Constraint → List VarId
  | .rangeSat r c    => r :: c.rVars
  | .rangeEq r₁ r₂   => [r₁, r₂]
  | .relate _ refs   => refs.filterMap BindingRef.range?
  | .rangeAt r _ _   => [r]
  | .rangeLenEq r _  => [r]
  | .sum src _ _ => src.range?.toList
  | _                => []

end Essence
