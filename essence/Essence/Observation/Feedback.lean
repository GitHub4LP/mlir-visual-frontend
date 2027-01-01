module

public import Essence.Observation.Definitions
public import Essence.Composition.Paths

/-! Attribute a missing observation only to feedback on its declared reads.
    A self-use through a different result need not be recursive. -/

@[expose] public section
namespace Essence.Observation

open FirstOrder
variable {L : Language} {A B : Type}

def Reading.explain (why : Unit → List Missing) : Reading A → Reading A
  | .known a => .known a
  | .pending needs => .pending (needs ++ why ()).eraseDups

@[simp] theorem Reading.map_explain (x : Reading A) (g : A → B) (why) :
    (x.explain why).map g = (x.map g).explain why := by cases x <;> rfl

@[simp] theorem Reading.allows_explain (x : Reading A) (why) (a : A) :
    (x.explain why).allows a ↔ x.allows a := by cases x <;> rfl

namespace Wiring

abbrev Index := ValueId → Option Result

def reads (index : Index) (r : Resolver L) (v : ValueId) : List ValueId := Id.run do
  let some p := index v | return []
  let some f := r p.node | return []
  let .known t := f.output p.index | return []
  let vs := p.node.operandVals.flatten
  let vars := t.varFinsetLeft
  return (List.finRange vs.length).filterMap fun i => if i ∈ vars then some (vs.get i) else none

def feedback (index : Index) (r : Resolver L) (keys : List ValueId) (v : ValueId) :=
  let table := Dependency.pathTable keys (reads index r)
  let reach := Dependency.fetch (fun _ => []) table
  (reach v).filterMap fun x => do
    guard ((reach x).contains x)
    return Missing.feedback (← index x).provider

theorem feedback_perm (index : Index) (r : Resolver L) {xs ys : List ValueId} (p : xs.Perm ys) :
    feedback index r xs = feedback index r ys := by
  have eq : Dependency.paths xs (reads index r) = Dependency.paths ys (reads index r) :=
    Dependency.perm _ _ p
  funext v
  unfold Dependency.paths at eq
  simp only [feedback, eq]

theorem feedback_iff (index : Index) (r : Resolver L) {keys : List ValueId} (nd : keys.Nodup)
    (v : ValueId) (s : Symbol) :
    let path := Relation.TransGen (Dependency.edge keys (reads index r))
    Missing.feedback s ∈ feedback index r keys v ↔
      ∃ x, path v x ∧ path x x ∧ ∃ p, index x = some p ∧ p.provider = s := by
  have paths := Dependency.mem_paths nd (reads index r)
  unfold Dependency.paths at paths
  simp only [feedback, List.mem_filterMap, paths, guard, Option.bind_eq_bind]
  apply exists_congr
  intro x
  apply and_congr_right
  intro _
  split <;> simp_all [Option.bind_eq_some_iff]

#print axioms feedback_perm
#print axioms feedback_iff

end Wiring
end Essence.Observation
