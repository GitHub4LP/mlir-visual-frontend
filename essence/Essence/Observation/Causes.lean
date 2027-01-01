module

public import Essence.Observation.Availability

/-! Identify the obligations reaching a selected result. One unresolved
    argument suffices to propagate its cause through a term. -/

public section
namespace Essence.Observation

open FirstOrder
variable {L : Language} {A B X : Type}

@[simp] theorem Reading.needs_known (a : A) : (Reading.known a).needs = [] := rfl

@[simp] theorem Reading.needs_map (g : A → B) (x : Reading A) :
    (x.map g).needs = x.needs := by cases x <;> rfl

theorem Reading.needs_gather {n} (xs : Fin n → Reading A) (m : Missing) :
    m ∈ (gather xs).needs ↔ ∃ i, m ∈ (xs i).needs := by
  unfold gather
  split
  · rename_i h
    have no (i) : (xs i).needs = [] := by
      have ready := h i
      cases hv : xs i <;> simp [hv, value?, needs] at ready ⊢
    simp [no]
  · simp [needs, List.mem_flatMap]

theorem needs_interpret [DecidableEq X] (op : Algebra L A) (xs : X → Reading A) (t : L.Term X)
    (m : Missing) :
    m ∈ (interpret op xs t).needs ↔ ∃ v ∈ t.varFinset, m ∈ (xs v).needs := by
  induction t with
  | var => simp [interpret, Language.Term.varFinset]
  | func f ts ih =>
    simp only [interpret, Reading.needs_map, Reading.needs_gather, ih, Language.Term.varFinset,
      Finset.mem_biUnion, Finset.mem_univ, true_and]
    grind

namespace Wiring

private def affected (m : Missing) (p : Result) (ps : Bindings (Reading A)) (S : Set ValueId) :
    Input p.node.operandVals.flatten.length → Prop
  | .inl i => p.node.operandVals.flatten.get i ∈ S
  | .inr a => m ∈ (ps p.node a).needs

def propagation (index : Index) (r : Resolver L) (ps : Bindings (Reading A)) (m : Missing) :
    Set ValueId →o Set ValueId where
  toFun S := {v | ∃ p, index v = some p ∧
    ((r p.node = none ∧ m = .result p.provider) ∨ ∃ f, r p.node = some f ∧
      (m ∈ (f.output p.index).needs ∨ ∃ t, f.output p.index = .known t ∧
        ∃ arg ∈ t.varFinset, affected m p ps S arg))}
  monotone' := by
    rintro S T le v ⟨p, eq, miss | ⟨f, hit, direct | ⟨t, out, arg, mem, dep⟩⟩⟩
    · exact ⟨p, eq, .inl miss⟩
    · exact ⟨p, eq, .inr ⟨f, hit, .inl direct⟩⟩
    · refine ⟨p, eq, .inr ⟨f, hit, .inr ⟨t, out, arg, mem, ?_⟩⟩⟩
      cases arg
      · exact le dep
      · exact dep

private theorem needs_step (index : Index) (r : Resolver L) (op : Algebra L A)
    (ps : Bindings (Reading A)) (m : Missing) (v) (read : ValueId → Reading A) :
    m ∈ (step index r op ps v read).needs ↔ v ∈ propagation index r ps m {y | m ∈ (read y).needs} := by
  cases h : index v with
  | none => simp [propagation, h, step, Reading.needs]
  | some p =>
    cases hf : r p.node with
    | none => simp [propagation, h, hf, step, Reading.needs]
    | some f =>
      cases ht : f.output p.index with
      | pending => simp [propagation, h, hf, step, Outputs.apply, ht, Reading.bind, Reading.needs]
      | known t =>
        simp [propagation, h, hf, step, Outputs.apply, ht, Reading.bind, needs_interpret, affected]

/-- Each reported dependency is inherited from a provider or field read,
    or comes from a reachable cycle in the current system. -/
theorem needs_run (r : Resolver L) (op : Algebra L A) (ps : Bindings (Reading A))
    {ns : List IRNode} {ins outs : List ValueId} (valid : Valid r ns ins outs)
    (xs : Fin ins.length → A) (v : ValueId) (m : Missing) :
    let rs := results ns
    let keys := rs.map Result.key
    let out := run r op ps ns ins xs v
    m ∈ out.needs ↔ v ∈ (Dependency.system ∅ (propagation (locate rs) r ps m) keys).lfp ∨
      (¬out.Known ∧ m ∈ feedback (locate rs) r keys v) := by
  intro rs keys out
  have none (x) : m ∉ (seed ins xs x).needs := by
    unfold seed
    split <;> simp [Reading.needs]
  have start : {x | m ∈ (seed ins xs x).needs} = ∅ := by ext; simp [none]
  have reach := Dependency.exact_lfp (fun a => m ∈ Reading.needs a)
    (seed ins xs) _ _ (needs_step (locate rs) r op ps m) keys (List.nodup_append.mp valid.1).2.1
    (fun x _ => none x) v
  rw [start] at reach
  rw [← reach]
  have explain (a : Reading A) (why : Unit → List Missing) :
      m ∈ (a.explain why).needs ↔ m ∈ a.needs ∨ (¬(a.explain why).Known ∧ m ∈ why ()) := by
    cases a <;> simp [Reading.Known, Reading.value?, Reading.explain, Reading.needs]
  exact explain (Dependency.expand (seed ins xs) (step (locate rs) r op ps) keys v)
    (fun _ => feedback (locate rs) r keys v)

/-- Both fixed points describe the actual published position. -/
theorem bind_evidence {r : Resolver L} {ps : Bindings (Reading Parameter)}
    {ns : List IRNode} {ins outs : List ValueId} {s : Outputs L (Input ins.length) (Fin outs.length)}
    (ok : bind r ps ns ins outs = some s) (i : Fin outs.length) :
    let index := locate (results ns)
    let keys := (results ns).map Result.key
    let params := bindParams L ins.length ps
    let v := outs.get i
    ((s.output i).Known ↔ v ∈ (Dependency.system {x | x ∈ ins} (prerequisites index r params) keys).lfp) ∧
    (∀ m, m ∈ (s.output i).needs ↔ v ∈ (Dependency.system ∅ (propagation index r params m) keys).lfp ∨
      (¬(s.output i).Known ∧ m ∈ feedback index r keys v)) := by
  unfold bind at ok
  split at ok <;> try contradiction
  rename_i valid
  cases ok
  let inputs := fun j : Fin ins.length => Language.Term.var (L := L) (Sum.inl (β := Parameter) j)
  exact ⟨known_run r (symbolic L _) (bindParams L _ ps) valid inputs _,
    needs_run r (symbolic L _) (bindParams L _ ps) valid inputs _⟩

#print axioms bind_evidence
#print axioms needs_interpret
#print axioms needs_run

end Wiring
end Essence.Observation
