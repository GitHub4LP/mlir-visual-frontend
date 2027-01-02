module

public import Essence.Morphism.Exit
public import Essence.Query.Refinement
public import Essence.Unify.Canonical
import all Essence.Morphism.Exit

/-! Match and splice the same retained nodes. A conditional rule additionally
    justifies every erased transfer before deriving its use-site premises. -/

@[expose] public section

namespace Essence

def IRBlock.patternNodes (b : IRBlock) :=
  b.nodes.filter fun n => !n.schema.mechanisms.placement.returnLike

/-- Only a viable definition may supply a template. Compute the requirements
    of the exact sequence that will enter the host after checking its exit. -/
def CompositeDef.template? (c : CompositeDef) (d : DerivedComposite) : Option OpSchema := do
  guard (!d.unsat && d.wellFormed)
  let [b] := c.body.blocks | none
  let .ok kept := Inline.trim c b.nodes | none
  guard (kept.all fun n => !n.schema.mechanisms.placement.returnLike)
  let uses := b.patternNodes.flatMap IRNode.environmentUses
  guard (({} : UseEnvironment).check uses != .reject)
  return { d.schema with dependencies := uses }

theorem CompositeDef.template?_viable {c : CompositeDef} {d : DerivedComposite} {s : OpSchema}
    (h : c.template? d = some s) : d.wellFormed ∧ d.unsat = false := by
  cases u : d.unsat <;> cases w : d.wellFormed <;>
    simp [template?, u, w, guard] at h ⊢ <;> cases h

#print axioms CompositeDef.template?_viable

theorem IRBlock.patternNodes_trim {b : IRBlock} {c : CompositeDef} {ns : List IRNode}
    (ok : Inline.trim c b.nodes = .ok ns)
    (kept : ns.all fun n => !n.schema.mechanisms.placement.returnLike) :
    b.patternNodes = ns := by
  have same : ns.filter (fun n => !n.schema.mechanisms.placement.returnLike) = ns :=
    List.filter_eq_self.mpr (List.all_eq_true.mp kept)
  unfold patternNodes
  unfold Inline.trim Inline.cut at ok
  split at ok
  · rw [Except.ok.inj ok, same]
  · rename_i t tail
    split at ok
    · rw [Except.ok.inj ok, same]
    rename_i ret
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    obtain ⟨xs, eq⟩ := List.getLast?_eq_some_iff.mp tail
    have h := Except.ok.inj ok
    simp [eq] at h
    subst xs
    simp [eq, List.filter_append, same, ret]

#print axioms IRBlock.patternNodes_trim

/-- Add just the missing assumptions to the source. This can schedule a
    conditional match, never certify a general replacement. -/
def sitePremises (lhs rhs : OpSchema) : List EnvironmentUse :=
  let extra := rhs.requirements.filter fun q => !lhs.requirements.contains q
  if extra.isEmpty then [] else
  let source := { lhs with dependencies := lhs.dependencies ++ extra }
  if (checkSchemaRefinement source rhs).refines then extra else []

theorem sitePremises_sound (lhs rhs : OpSchema) (h : sitePremises lhs rhs ≠ []) :
    (checkSchemaRefinement
      { lhs with dependencies := lhs.dependencies ++ sitePremises lhs rhs } rhs).refines = true := by
  simp only [sitePremises] at h ⊢
  split at h <;> try contradiction
  rename_i extra
  split at h <;> try contradiction
  rename_i ok
  simp only [extra, ok, Bool.false_eq_true, ↓reduceIte]

#print axioms sitePremises_sound

end Essence
