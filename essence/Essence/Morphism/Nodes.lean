module

public import Essence.IR.Effects
public import Essence.IR.Binding
import all Essence.IR.Effects

/-! Shared invariants for sequences of IR nodes. -/

@[expose] public section
namespace Essence

def IRBlock.patternNodes (b : IRBlock) :=
  b.nodes.filter fun n => !n.schema.mechanisms.placement.returnLike

/-- Effective recursive purity of an `IRNode` (including `RecursiveMemoryEffects` and
    `RecursivelySpeculatable` ops such as `scf.if` / `scf.for`). -/
def isNodeEffectivelyPure (n : IRNode) : Bool :=
  (effectiveEffectsNode n).isEmpty && effectiveSpecNode n == .always

theorem isNodeEffectivelyPure_iff (n : IRNode) :
    isNodeEffectivelyPure n = true ↔
      effectiveEffectsNode n = .known [] ∧ effectiveSpecNode n = .always := by
  unfold isNodeEffectivelyPure
  simp only [Bool.and_eq_true, _root_.beq_iff_eq]
  cases he : effectiveEffectsNode n with
  | unknown => simp [EffectSet.isEmpty]
  | known es =>
      cases es with
      | nil => simp [EffectSet.isEmpty]
      | cons _ _ => simp [EffectSet.isEmpty]

theorem BlockContext.nodes_append (xs ys : List IRNode) (scope : List String) :
    nodesFormula (xs ++ ys) scope = (nodesFormula xs scope).append (nodesFormula ys scope) := by
  induction xs with
  | nil => simp [nodesFormula, Formula.empty, Formula.append]
  | cons n ns ih => simp only [List.cons_append, nodesFormula, ih, Formula.append, List.append_assoc]

end Essence
