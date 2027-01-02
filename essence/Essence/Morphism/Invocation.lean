module

public import Essence.Morphism.SignaturePlan

/-! Extend a signature action by identity on all consumed operands and
    produced results. Positional roles survive splits and regrouping. -/

@[expose] public section

namespace Essence

def TypePlan.atSpan (plan : TypePlan) (s : Span) (n : Nat) : TypePlan :=
  s.replace (List.replicate n ⟨.any, none⟩) plan

theorem TypePlan.atSpan_selected (plan : TypePlan) (s : Span) (n : Nat)
    (fits : s.fits n) :
    (s.resize plan.length).select (plan.atSpan s n) = plan :=
  s.select_replace (by simpa using fits) plan

theorem TypePlan.atSpan_outside (plan : TypePlan) (s : Span) (n i : Nat)
    (fits : s.fits n) (size : plan.length = s.count)
    (outside : i < s.start ∨ s.start + s.count ≤ i) :
    (plan.atSpan s n)[i]?.bind (·.replacement) = none := by
  have start : s.start ≤ n := by unfold Span.fits at fits; omega
  simp only [atSpan, Span.replace, List.take_replicate, List.drop_replicate,
    Nat.min_eq_left start]
  rcases outside with h | h
  · rw [List.append_assoc, List.getElem?_append_left (by simpa)]
    simp [h]
  · rw [List.getElem?_append_right (by simp; omega)]
    simp [List.getElem?_replicate]

theorem TypePlan.atSpan_image (plan : TypePlan) (s : Span) (vs : List ValueId)
    (fits : s.fits vs.length) (size : plan.length = s.count) (tag : String)
    {i : Nat} {v : ValueId} (pos : vs[i]? = some v)
    (outside : i < s.start ∨ s.start + s.count ≤ i) :
    ((plan.atSpan s vs.length).images tag vs)[i]? = some [v] := by
  simp [images, pos, image, plan.atSpan_outside s _ _ fits size outside]

def SignaturePlan.atCall (p : SignaturePlan) (f : Forwarded) (n : IRNode) : SignaturePlan :=
  ⟨p.inputs.atSpan f.args n.operandVals.flatten.length,
   p.outputs.atSpan f.results n.resultVals.flatten.length⟩

def SignaturePlan.transport (p : SignaturePlan) (f : Forwarded) : Forwarded :=
  ⟨f.args.resize p.inputs.widths.sum, f.results.resize p.outputs.widths.sum⟩

def IRNode.directCall? (n : IRNode) : Option (List String × String × Forwarded) := do
  let (use, f) ← n.schema.mechanisms.symbol.direct?
  return (← resolveNodeSymUsePath? n use, use.propVar, f)

#print axioms TypePlan.atSpan_selected
#print axioms TypePlan.atSpan_image

end Essence
