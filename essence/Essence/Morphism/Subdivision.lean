module

public import Essence.Morphism.Materialize
public import Essence.Term.Partition
public import Essence.IR.Subdivision
public import Essence.Morphism.Transform

/-! Transport both levels of the same ordered partition. The outer
    slices follow the operand slots. Inner slices follow the size field. -/

@[expose] public section

namespace Essence.Subdivision

def image? (t : Term) (widths : List Nat) : Option Term := (decode t).bind fun ns =>
  let result := Rows.resegment ns widths
  if ns.sum == widths.length && allowed result then some (encode result) else none

theorem image_read {t u : Term} {images : List (List α)}
    (ok : image? t (images.map List.length) = some u) :
    ∃ xs ys, decode t = some xs ∧ decode u = some ys ∧ xs.length = ys.length ∧
      ys.sum = images.flatten.length ∧
      ys.splitLengths images.flatten = (xs.splitLengths images).map List.flatten := by
  cases h : decode t with
  | none => simp [image?, h] at ok
  | some ns =>
    simp [image?, h, Option.ite_none_right_eq_some, Option.some.injEq] at ok
    obtain ⟨⟨size, valid⟩, rfl⟩ := ok
    have ⟨len, total⟩ := Rows.resegment_total ns (images.map List.length) (by simpa)
    exact ⟨ns, _, rfl, (decode_iff ..).mpr ⟨valid, rfl⟩, len.symm,
      by simpa [List.length_flatten] using total, Rows.resegment_read _ _ size⟩

def widthsAt (groups : List (List ValueId)) (widths : List Nat) (d : Subdivision) :=
  ((groups.map List.length).splitLengths widths)[d.slot]?

def transport? (n : IRNode) (widths : List Nat) (d : Subdivision) : Option (String × Term) := do
  let field ← n.fieldPayload d.field
  return (d.field, ← image? field (← widthsAt n.operandVals widths d))

def retained (before after : IRNode) (widths : List Nat) (d : Subdivision) : Bool :=
  (transport? before widths d).any fun (k, t) => after.fieldPayload k == some t

def update? (n : IRNode) (widths : List Nat) : Option IRNode := do
  guard (widths.length == n.operandVals.flatten.length)
  let seg := n.schema.mechanisms.segment
  if widths.all (· == 1) then some n
  else do
    guard (!seg.nestedOperandSegments || !seg.subdivisions.isEmpty)
    let edits ← seg.subdivisions.mapM (transport? n widths)
    let out := edits.foldl (fun node (k, t) => setNodeProp node k t) n
    if seg.subdivisions.all (retained n out widths) then some out else none

def resize? (n : IRNode) (pieces : List (List ValueId)) : Option IRNode := do
  let out ← update? n (pieces.map List.length)
  return { out with operandVals := TypePlan.regroup n.operandVals pieces }

def operands? (n : IRNode) (plan : TypePlan) (dom : ValueId → TermConstraint)
    (cast : OpSchema) (tag : String) : Option (IRNode × List IRNode × ValueTransfers) := do
  let vs := n.operandVals.flatten
  let out ← resize? n (plan.images tag vs)
  return (out, plan.casts tag vs dom cast true, plan.changedAt tag vs)

theorem resize_values {n pieces out} (ok : resize? n pieces = some out) :
    out.operandVals.flatten = pieces.flatten := by
  simp only [resize?, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at ok
  obtain ⟨node, changed, rfl⟩ := ok
  apply TypePlan.regroup_flatten
  by_contra ne
  simp only [update?, guard, List.length_map, beq_iff_eq, ne, ↓reduceIte] at changed
  contradiction

theorem updated_fields {n widths out} (ok : update? n widths = some out)
    (changed : ¬widths.all (· == 1)) :
    ∀ d ∈ n.schema.mechanisms.segment.subdivisions,
      ∃ t u ws, n.fieldPayload d.field = some t ∧ out.fieldPayload d.field = some u ∧
        widthsAt n.operandVals widths d = some ws ∧ image? t ws = some u := by
  unfold update? at ok
  dsimp only at ok
  have different : (widths.all (· == 1)) = false := by simpa using changed
  simp only [different, Bool.false_eq_true, ↓reduceIte, bind, Option.bind_eq_some_iff,
    Option.ite_none_right_eq_some, Option.some.injEq] at ok
  intro d mem
  obtain ⟨_, _, _, _, pairs, _, facts, rfl⟩ := ok
  have kept := List.all_eq_true.mp facts d mem
  simp only [retained, Option.any_eq_true, Prod.exists, transport?, bind, Option.bind_eq_some_iff,
    pure, Option.some.injEq, Prod.mk.injEq, beq_iff_eq] at kept
  grind

#print axioms image_read
#print axioms resize_values
#print axioms updated_fields

end Essence.Subdivision
