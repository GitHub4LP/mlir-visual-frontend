module

public import Essence.Composition.Choice
public import Essence.Constraints.Sources
public import Essence.Composition.Formula
import all Essence.Composition.Formula
import Essence.MetaTheory.Signature

/-! When an inferred tuple can be fixed before checking its consumers. -/

@[expose] public section

namespace Essence

open Composition

/-- A functional dependency in the core suffices even with unresolved predicates. -/
theorem Formula.commit_of_determined (f : Formula) (o : ExtOracle) (x y : ExtVars)
    (determined : ∀ ρ σ, satCore ρ f.core → satCore σ f.core →
      Env.agreeOnExt x ρ σ → Env.agreeOnExt y ρ σ)
    (Z : Type*) (g : Joint ExtVars.Values Z) :
    (f.joint o x y).commit.comp g.commit = ((f.joint o x y).comp g).commit := by
  revert Z g
  apply (Joint.commit_comp_iff _).mpr
  rintro _ _ _ ⟨ρ, ok, a, rfl⟩ ⟨σ, possible, b, rfl⟩
  have core : satCore σ f.core := Classical.byContradiction fun h => possible (.inl h)
  exact ExtVars.read_eq.mpr (determined ρ σ ok.1 core (ExtVars.read_eq.mp (a.trans b.symm)))

/-- A caller may commit the determined subtuple after fixing the specified
    inputs. This includes property fields when the caller observes them. -/
theorem OpSchema.commit_inferredTerms (s : OpSchema) (o : ExtOracle) (known : List VarId)
    {Z : Type*} (g : Joint ExtVars.Values Z) :
    let f := s.formula.joint o ⟨known, [], []⟩ ⟨s.inferredTerms known, [], []⟩
    f.commit.comp g.commit = (f.comp g).commit := by
  apply Formula.commit_of_determined
  exact fun ρ σ hρ hσ agree =>
    ⟨s.inferredTerms_determined known ρ σ hρ hσ agree.1, by simp, by simp⟩

#print axioms OpSchema.commit_inferredTerms

/-- Observe precisely the result type variables selected by the inference report. -/
def OpSchema.inferenceJoint (s : OpSchema) (o : ExtOracle) : Joint ExtVars.Values ExtVars.Values :=
  let inputs := s.operands.filterMap (·.elemVar?)
  let outputs := s.mechanisms.algebraic.inferableResultSlots.filterMap fun i =>
    s.results[i]?.bind (·.elemVar?)
  s.formula.joint o ⟨inputs, [], []⟩ ⟨outputs, [], []⟩

/-- The consumer observes only the reported tuple. This says nothing about
hidden results, interface registration or availability of a builder. -/
theorem derived_inference_commit (c : CompositeDef) (rounds : Nat) (o : ExtOracle)
    {Z : Type*} (g : Joint ExtVars.Values Z) :
    let f := (deriveComposite c rounds).schema.inferenceJoint o
    f.commit.comp g.commit = (f.comp g).commit := by
  apply Formula.commit_of_determined
  intro ρ σ hρ hσ agree
  refine ⟨?_, by simp, by simp⟩
  intro v hv
  obtain ⟨i, hi, value⟩ := List.mem_filterMap.mp hv
  obtain ⟨p, hp, w, hw, eq⟩ := synth_inferableResultSlot_at c rounds i hi
  change ((c.boundary.results.map Prod.fst)[i]?.bind (·.elemVar?)) = some v at value
  simp only [List.getElem?_map, hp, Option.map_some, Option.bind_some, hw, Option.some.injEq] at value
  subst v
  apply eq ρ σ hρ hσ
  simpa only [List.filterMap_map, Function.comp_def] using
    (show ∀ u ∈ (c.boundary.operands.map Prod.fst).filterMap (·.elemVar?),
      ρ.tVal u = σ.tVal u from agree.1)

end Essence
