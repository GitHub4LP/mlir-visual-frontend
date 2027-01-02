module

public import Essence.Query.Connection
public import Essence.IR.Partition

/-! A flat selection constrains the sum of the widths, independently
    of which group supplies the selected element. -/

@[expose] public section

namespace Essence.PortLayout

def extent (indices : List Nat) :=
  indices.foldr (fun i n => max (i + 1) n) 0

theorem extent_iff (indices : List Nat) (width : Nat) :
    extent indices ≤ width ↔ ∀ i ∈ indices, i < width := by
  unfold extent
  induction indices <;> simp [Nat.succ_le_iff, *]

def totalExpr : List IntExpr → IntExpr
  | [] => .const 0
  | [e] => e
  | e :: f :: es => .add e (totalExpr (f :: es))

theorem totalExpr_eval (es : List IntExpr) (ρ : VarId → Int) :
    (totalExpr es).eval ρ = (es.map (IntExpr.eval ρ)).sum := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    cases es <;> simp [totalExpr, IntExpr.eval, *]

/-- Fixed slots contribute one each. A lone dynamic width remains a
    difference constraint, so existing bound propagation can solve it. -/
def requireExtent (s : OpSchema) (ps : List PortSlot) (minimum : Nat) : List Constraint :=
  let extra := minimum - fixed (ps.map PortSlot.variadicity)
  if extra == 0 then [] else
  let rs := dynamic ps
  (rs.map fun r => Constraint.rangeLenEq r (s.width r)) ++
    [.intRel .le (.const extra) (totalExpr (rs.map s.width))]

theorem total_split (ps : List PortSlot) (ρ : Env)
    (fits : ∀ p ∈ ps, p.variadicity.validCount (ρ.rVal p.rangeVar).length) :
    (sizes ps ρ).sum = fixed (ps.map PortSlot.variadicity) +
      ((dynamic ps).map fun r => (ρ.rVal r).length).sum := by
  induction ps with
  | nil => simp [sizes, fixed, dynamic]
  | cons p ps ih =>
    rw [List.forall_mem_cons] at fits
    specialize ih fits.2
    cases h : p.variadicity <;>
      simp [dynamic, h, fixed, sizes, PortVariadicity.validCount] at ih fits ⊢ <;> omega

theorem requireExtent_iff (s : OpSchema) (ps : List PortSlot) (minimum : Nat) (ρ : Env)
    (fits : ∀ p ∈ ps, p.variadicity.validCount (ρ.rVal p.rangeVar).length)
    (known : ∀ r ∈ dynamic ps, (s.width r).eval ρ.iVal = (ρ.rVal r).length) :
    satCore ρ (requireExtent s ps minimum) ↔ minimum ≤ (sizes ps ρ).sum := by
  have eq : ((dynamic ps).map s.width).map (IntExpr.eval ρ.iVal) =
      ((dynamic ps).map fun r => (ρ.rVal r).length).map Int.ofNat := by
    simp only [List.map_map]
    exact List.map_congr_left fun r h => known r h
  rw [total_split ps ρ fits]
  unfold requireExtent
  dsimp only
  split
  · rename_i small
    simp only [beq_iff_eq] at small
    simp [satCore]; omega
  · rw [satCore_append]
    have ok : satCore ρ ((dynamic ps).map fun r => Constraint.rangeLenEq r (s.width r)) := by
      simp only [satCore, List.forall_mem_map, satConstraint]
      exact fun r h => (known r h).symm
    have sum (ns : List Nat) : (ns.map Int.ofNat).sum = (ns.sum : Int) := by
      induction ns <;> simp [*]
    rw [and_iff_right ok]
    simp only [satCore, List.forall_mem_singleton, satConstraint, IntExpr.eval,
      IntCmp.eval, totalExpr_eval, eq, sum]
    omega

#print axioms extent_iff
#print axioms requireExtent_iff

end Essence.PortLayout
