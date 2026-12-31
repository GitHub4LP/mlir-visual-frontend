module

public import Essence.Constraints.Groups
import all Essence.Term

/-! Expose comparisons over named positions before hiding private groups.
    Keep the original checks whenever the positions are not determined. -/

public section
namespace Essence.RelationEvidence

private def binding : Constraint → Bool
  | .rangeLenEq .. | .rangeAt .. => true
  | _ => false

private def scalar (p : GroupRelation) (vs : List VarId) : Constraint :=
  .relate { p with columns := [] } (vs.map BindingRef.term)

private theorem scalar_iff (p : GroupRelation) (vs : List VarId) (ρ : Env) :
    satConstraint ρ (scalar p vs) ↔ p.check (vs.map ρ.tVal) := by
  have eq : ((vs.map BindingRef.term).map (BindingRef.values ρ.tVal ρ.rVal)).flatten =
      vs.map ρ.tVal := by
    induction vs with
    | nil => rfl
    | cons v vs ih => simp only [List.map_cons, BindingRef.values, List.flatten_cons, ih]; rfl
  rw [scalar, satConstraint, GroupRelation.checkGroups_flat _ rfl, eq]
  rfl

private def expose (tuples : List (VarId × List VarId)) : Constraint → List Constraint
  | .relate p xs =>
    match (xs.mapM (names tuples)).bind (Rows.make p.columns) with
    | some rs => rs.map (scalar p)
    | none => [.relate p xs]
  | c => [c]

private theorem expose_iff {ρ : Env} {facts : List Constraint} (h : satCore ρ facts)
    (c : Constraint) : satCore ρ (expose (rangeTuples facts) c) ↔ satConstraint ρ c := by
  cases c <;> try simp only [expose, satCore, List.mem_singleton, forall_eq]
  rename_i p xs
  cases eq : rows? facts p xs with
  | none => unfold rows? at eq; simp [eq]
  | some rs =>
    rw [rows_iff h eq]
    simp only [rows?] at eq
    simp [eq, scalar_iff]

def exposeRows (cs : List Constraint) : List Constraint :=
  if cs.any (fun c => match c with | .relate .. => true | _ => false) then
    cs.flatMap (expose (rangeTuples (cs.filter binding)))
  else cs

/-- The range witnesses used to materialize rows survive unchanged. This
    preserves every satisfying assignment, including the private bindings. -/
theorem exposeRows_iff (ρ : Env) (cs : List Constraint) :
    satCore ρ (exposeRows cs) ↔ satCore ρ cs := by
  unfold exposeRows
  split
  · let facts := cs.filter binding
    change satCore ρ (cs.flatMap (expose (rangeTuples facts))) ↔ _
    constructor
    · intro rows
      have support : satCore ρ facts := by
        intro c hc
        obtain ⟨mem, tag⟩ := List.mem_filter.mp hc
        apply rows c
        apply List.mem_flatMap.mpr
        exact ⟨c, mem, by cases c <;> simp [binding, expose] at tag ⊢⟩
      exact fun c hc => (expose_iff support c).mp
        fun d hd => rows d (List.mem_flatMap.mpr ⟨c, hc, hd⟩)
    · intro full d hd
      have support : satCore ρ facts := fun c hc => full c (List.mem_filter.mp hc).1
      obtain ⟨c, hc, mem⟩ := List.mem_flatMap.mp hd
      exact (expose_iff support c).mpr (full c hc) d mem
  · rfl

#print axioms exposeRows_iff

end Essence.RelationEvidence
