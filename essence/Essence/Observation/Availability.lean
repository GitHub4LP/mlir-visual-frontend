module

public import Essence.Observation.Wiring
public import Essence.Constraints.Substitution

/-! Availability is inductive. A rule for a result requires the variables
    of its declared term, including field reads, in a single assignment. -/

public section
namespace Essence.Observation

open FirstOrder
variable {L : Language} {A B X : Type}

@[expose] def Reading.Known (x : Reading A) : Prop := x.value?.isSome

@[simp] theorem Reading.known_explain (x : Reading A) (why) :
    (x.explain why).Known ↔ x.Known := by cases x <;> rfl

@[simp] theorem Reading.known_map (g : A → B) (x : Reading A) :
    (x.map g).Known ↔ x.Known := by cases x <;> rfl

theorem Reading.known_gather {n : Nat} (xs : Fin n → Reading A) :
    (gather xs).Known ↔ ∀ i, (xs i).Known := by
  unfold gather Known
  split
  · exact iff_of_true rfl ‹_›
  · exact iff_of_false (by simp [value?]) ‹_›

theorem known_interpret [DecidableEq X] (op : Algebra L A) (xs : X → Reading A) (t : L.Term X) :
    (interpret op xs t).Known ↔ ∀ v ∈ t.varFinset, (xs v).Known := by
  induction t with
  | var => simp [interpret, Language.Term.varFinset]
  | func f ts ih =>
    simp only [interpret, Reading.known_map, Reading.known_gather, ih, Language.Term.varFinset,
      Finset.mem_biUnion, Finset.mem_univ, true_and]
    grind

namespace Wiring

private def available (p : Result) (ps : Bindings (Reading A)) (S : Set ValueId) :
    Input p.node.operandVals.flatten.length → Prop
  | .inl i => p.node.operandVals.flatten.get i ∈ S
  | .inr a => (ps p.node a).Known

def prerequisites (index : Index) (r : Resolver L) (ps : Bindings (Reading A)) :
    Set ValueId →o Set ValueId where
  toFun S := {v | ∃ p, index v = some p ∧ ∃ f, r p.node = some f ∧
    ∃ t, f.output p.index = .known t ∧ ∀ arg ∈ t.varFinset, available p ps S arg}
  monotone' := by
    rintro S T le v ⟨p, eq, f, hit, t, out, deps⟩
    refine ⟨p, eq, f, hit, t, out, ?_⟩
    rintro (i | a) mem
    · exact le (deps _ mem)
    · exact deps _ mem

private theorem known_step (index : Index) (r : Resolver L) (op : Algebra L A)
    (ps : Bindings (Reading A)) (v : ValueId) (read : ValueId → Reading A) :
    (step index r op ps v read).Known ↔ v ∈ prerequisites index r ps {y | (read y).Known} := by
  cases h : index v with
  | none => simp [prerequisites, h, step, Reading.Known, Reading.value?]
  | some p =>
    cases hf : r p.node with
    | none => simp [prerequisites, h, hf, step, Reading.Known, Reading.value?]
    | some f =>
      cases ht : f.output p.index with
      | pending => simp [prerequisites, h, hf, step, Outputs.apply, ht, Reading.bind, Reading.Known, Reading.value?]
      | known t =>
        simp [prerequisites, h, hf, step, Outputs.apply, ht, Reading.bind, known_interpret, available]

/-- Calls need not appear after their producers. A value is reported known
    exactly when there is evidence grounded in the inputs and declarations. -/
theorem known_run (r : Resolver L) (op : Algebra L A) (ps : Bindings (Reading A))
    {ns : List IRNode} {ins outs : List ValueId} (valid : Valid r ns ins outs)
    (xs : Fin ins.length → A) (v : ValueId) :
    let rs := results ns
    (run r op ps ns ins xs v).Known ↔
      v ∈ (Dependency.system {x | x ∈ ins} (prerequisites (locate rs) r ps) (rs.map Result.key)).lfp := by
  intro rs
  have nd := List.nodup_append.mp valid.1
  have seeds : {x | (seed ins xs x).Known} = {x | x ∈ ins} := by
    ext x
    by_cases h : x ∈ ins <;> simp [seed, List.idxOf_lt_length_iff, h, Reading.Known, Reading.value?]
  simp only [run, Reading.known_explain]
  rw [← seeds]
  refine Dependency.exact_lfp Reading.Known (seed ins xs) _ _
    (known_step (locate rs) r op ps) _ nd.2.1 ?_ v
  intro x mem k
  have back : x ∈ ins := by
    change x ∈ {x | x ∈ ins}
    rw [← seeds]
    exact k
  exact nd.2.2 x back x mem rfl

#print axioms known_interpret
#print axioms known_run

end Wiring
end Essence.Observation
