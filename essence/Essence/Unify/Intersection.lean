module

public import Essence.Unify.Simplify
public import Essence.Constraints.Product

/-! Structural intersection of two term domains. A missing result witnesses disjointness. -/

public section

namespace Essence

mutual
def meetTermC : TermConstraint → TermConstraint → Option TermConstraint
  | .any, c => some c
  | c, .any => some c
  -- Lift `var` binders outward in canonical lexicographic order (deduping identical vars!)
  | .var v₁ inner₁, .var v₂ inner₂ =>
      if v₁ == v₂ then (meetTermC inner₁ inner₂).map (.var v₁)
      else if v₁ < v₂ then (meetTermC inner₁ (.var v₂ inner₂)).map (.var v₁)
      else (meetTermC (.var v₁ inner₁) inner₂).map (.var v₂)
  | .var v inner, c => (meetTermC inner c).map (.var v)
  | c, .var v inner => (meetTermC c inner).map (.var v)
  -- Distribute `anyOf` and prune contradictory branches
  | .anyOf cs, c => mkAnyOf (meetAnyLeft cs c)
  | c, .anyOf cs => mkAnyOf (meetAnyRight c cs)
  -- Trivial `allOf` cases
  | .allOf [], c => some c
  | c, .allOf [] => some c
  | .allOf [c₁], c₂ => meetTermC c₁ c₂
  | c₁, .allOf [c₂] => meetTermC c₁ c₂
  -- A closed test has no free variables. Constructor tests depend only on the head.
  | .test g, .eqConst t | .eqConst t, .test g =>
      if g.eval t then some (.eqConst t) else none
  | .test g, .base d n | .base d n, .test g =>
      if g.eval (.ctor d n []) then some (.base d n) else none
  | .test g, .product k cs | .product k cs, .test g =>
      if g.product k cs.length then some (.product k cs) else none
  | .outside hs, .outside ks => some (.outside (hs ++ ks).eraseDups)
  | .outside _, .listOf e l | .listOf e l, .outside _ => some (.listOf e l)
  | .outside _, .intVal e | .intVal e, .outside _ => some (.intVal e)
  -- Constant vs Constant
  | .eqConst t₁, .eqConst t₂ =>
      if t₁ == t₂ then some (.eqConst t₁) else none
  -- Constant vs Base
  | .eqConst (.ctor d₁ n₁ ts), .base d₂ n₂ =>
      if d₁ == d₂ && n₁ == n₂ then some (.eqConst (.ctor d₁ n₁ ts)) else none
  | .base d₂ n₂, .eqConst (.ctor d₁ n₁ ts) =>
      if d₁ == d₂ && n₁ == n₂ then some (.eqConst (.ctor d₁ n₁ ts)) else none
  | .eqConst (.atom _), .base _ _ => none
  | .eqConst (.list _), .base _ _ => none
  | .eqConst (.dict _), .base _ _ => none
  | .eqConst (.affine _), .base _ _ => none
  | .eqConst (.intSet _), .base _ _ => none
  | .base _ _, .eqConst (.atom _) => none
  | .base _ _, .eqConst (.list _) => none
  | .base _ _, .eqConst (.dict _) => none
  | .base _ _, .eqConst (.affine _) => none
  | .base _ _, .eqConst (.intSet _) => none
  | .eqConst t, .product k pcs | .product k pcs, .eqConst t =>
      match h : k.unpack t with
      | some ts =>
          have := TermHead.sizeOf_unpack h
          (meetConstParams ts pcs).map (.product k)
      | none => none
  -- Constant vs ListOf
  | .eqConst (.list ts), .listOf elemC len? =>
      match meetConstListOf ts elemC with
      | none => none
      | some _ =>
          match len? with
          | none => some (.allOf [.eqConst (.list ts), .listOf elemC none])
          | some (.const k) =>
              if (ts.length : Int) == k then
                some (.allOf [.eqConst (.list ts), .listOf elemC (some (.const k))])
              else none
          | some le => some (.allOf [.eqConst (.list ts), .listOf elemC (some le)])
  | .listOf elemC len?, .eqConst (.list ts) =>
      match meetConstListOf ts elemC with
      | none => none
      | some _ =>
          match len? with
          | none => some (.allOf [.listOf elemC none, .eqConst (.list ts)])
          | some (.const k) =>
              if (ts.length : Int) == k then
                some (.allOf [.listOf elemC (some (.const k)), .eqConst (.list ts)])
              else none
          | some le => some (.allOf [.listOf elemC (some le), .eqConst (.list ts)])
  | .eqConst (.atom _), .listOf _ _ => none
  | .eqConst (.ctor _ _ _), .listOf _ _ => none
  | .eqConst (.dict _), .listOf _ _ => none
  | .eqConst (.affine _), .listOf _ _ => none
  | .eqConst (.intSet _), .listOf _ _ => none
  | .listOf _ _, .eqConst (.atom _) => none
  | .listOf _ _, .eqConst (.ctor _ _ _) => none
  | .listOf _ _, .eqConst (.dict _) => none
  | .listOf _ _, .eqConst (.affine _) => none
  | .listOf _ _, .eqConst (.intSet _) => none
  -- Constant vs IntVal
  | .eqConst (.atom (.int k)), .intVal (.const k₂) =>
      if k == k₂ then some (.eqConst (.atom (.int k))) else none
  | .intVal (.const k₂), .eqConst (.atom (.int k)) =>
      if k == k₂ then some (.eqConst (.atom (.int k))) else none
  | .eqConst (.atom (.int k)), .intVal e =>
      some (.allOf [.eqConst (.atom (.int k)), .intVal e])
  | .intVal e, .eqConst (.atom (.int k)) =>
      some (.allOf [.intVal e, .eqConst (.atom (.int k))])
  | .eqConst (.atom (.bool _)), .intVal _ => none
  | .eqConst (.atom (.str _)), .intVal _ => none
  | .eqConst (.atom (.symRef _)), .intVal _ => none
  | .eqConst (.atom .unit), .intVal _ => none
  | .eqConst (.atom .dynDim), .intVal _ => none
  | .eqConst (.ctor _ _ _), .intVal _ => none
  | .eqConst (.list _), .intVal _ => none
  | .eqConst (.dict _), .intVal _ => none
  | .eqConst (.affine _), .intVal _ => none
  | .eqConst (.intSet _), .intVal _ => none
  | .intVal _, .eqConst (.atom (.bool _)) => none
  | .intVal _, .eqConst (.atom (.str _)) => none
  | .intVal _, .eqConst (.atom (.symRef _)) => none
  | .intVal _, .eqConst (.atom .unit) => none
  | .intVal _, .eqConst (.atom .dynDim) => none
  | .intVal _, .eqConst (.ctor _ _ _) => none
  | .intVal _, .eqConst (.list _) => none
  | .intVal _, .eqConst (.dict _) => none
  | .intVal _, .eqConst (.affine _) => none
  | .intVal _, .eqConst (.intSet _) => none
  -- Base vs Base / Param
  | .base d₁ n₁, .base d₂ n₂ =>
      if d₁ == d₂ && n₁ == n₂ then some (.base d₁ n₁) else none
  | .base d n, .product k ps | .product k ps, .base d n =>
      if k == .ctor d n then some (.product k ps) else none
  | .product k xs, .product l ys =>
      if k == l then (meetTermCParams xs ys).map (.product k) else none
  -- Disjoint structural heads: ctor vs list vs intVal
  | .base _ _, .listOf _ _ => none
  | .base _ _, .intVal _ => none
  | .param _ _ _, .listOf _ _ => none
  | .product _ _, .intVal _ => none
  | .listOf _ _, .base _ _ => none
  | .listOf _ _, .param _ _ _ => none
  | .listOf _ _, .intVal _ => none
  | .intVal _, .base _ _ => none
  | .intVal _, .product _ _ => none
  | .intVal _, .listOf _ _ => none
  -- ListOf vs ListOf (exact even on empty lists `[]`!)
  | .listOf e₁ len₁?, .listOf e₂ len₂? =>
      let eMet := match meetTermC e₁ e₂ with
        | some m => m
        | none   => .anyOf []
      match len₁?, len₂? with
      | none, l2 => some (.listOf eMet l2)
      | l1, none => some (.listOf eMet l1)
      | some l1, some l2 =>
          if l1 == l2 then some (.listOf eMet (some l1))
          else
            match l1, l2 with
            | .const k1, .const k2 => if k1 == k2 then some (.listOf eMet (some l1)) else none
            | _, _ => some (.allOf [.listOf e₁ (some l1), .listOf e₂ (some l2)])
  -- IntVal vs IntVal
  | .intVal e₁, .intVal e₂ =>
      if e₁ == e₂ then some (.intVal e₁)
      else
        match e₁, e₂ with
        | .const k₁, .const k₂ => if k₁ == k₂ then some (.intVal e₁) else none
        | _, _ => some (.allOf [.intVal e₁, .intVal e₂])
  -- Exact residual fallback for remaining `allOf` combinations (flattened & deduped!)
  | c₁, c₂ => some (mkAllOf [c₁, c₂])
termination_by c₁ c₂ => sizeOf c₁ + sizeOf c₂

def meetTermCParams : List TermConstraint → List TermConstraint → Option (List TermConstraint)
  | [], [] => some []
  | p₁ :: ps₁, p₂ :: ps₂ =>
      match meetTermC p₁ p₂, meetTermCParams ps₁ ps₂ with
      | some m, some ms => some (m :: ms)
      | _, _ => none
  | _, _ => none
termination_by ps₁ ps₂ => sizeOf ps₁ + sizeOf ps₂

def meetConstParams : List Term → List TermConstraint → Option (List TermConstraint)
  | [], [] => some []
  | t :: ts, p :: pcs =>
      match meetTermC (.eqConst t) p, meetConstParams ts pcs with
      | some m, some ms => some (m :: ms)
      | _, _ => none
  | _, _ => none
termination_by ts pcs => sizeOf ts + sizeOf pcs + 1

def meetConstListOf : List Term → TermConstraint → Option (List TermConstraint)
  | [], _ => some []
  | t :: ts, elemC =>
      match meetTermC (.eqConst t) elemC, meetConstListOf ts elemC with
      | some m, some ms => some (m :: ms)
      | _, _ => none
termination_by ts elemC => sizeOf ts + sizeOf elemC + 1

def meetAnyLeft : List TermConstraint → TermConstraint → List TermConstraint
  | [], _ => []
  | x :: xs, c =>
      match meetTermC x c with
      | some m => m :: meetAnyLeft xs c
      | none   => meetAnyLeft xs c
termination_by xs c => sizeOf xs + sizeOf c

def meetAnyRight : TermConstraint → List TermConstraint → List TermConstraint
  | _, [] => []
  | c, x :: xs =>
      match meetTermC c x with
      | some m => m :: meetAnyRight c xs
      | none   => meetAnyRight c xs
termination_by c xs => sizeOf c + sizeOf xs
end

end Essence
