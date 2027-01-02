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
  | .rangeSat r (.rangeOf p) =>
    match tuples.lookup r with
    | some vs => vs.map (fun v => .termSat v p)
    | none => [.rangeSat r (.rangeOf p)]
  | .relate p xs =>
    match (xs.mapM (names tuples)).bind (Rows.make p.columns) with
    | some rs => rs.map (scalar p)
    | none => [.relate p xs]
  | c => [c]

private theorem expose_iff {ρ : Env} {facts : List Constraint} (h : satCore ρ facts)
    (c : Constraint) : satCore ρ (expose (rangeTuples facts) c) ↔ satConstraint ρ c := by
  cases c
  case relate p xs =>
    simp only [expose, satCore]
    cases eq : rows? facts p xs with
    | none => unfold rows? at eq; simp [eq]
    | some rs =>
      rw [rows_iff h eq]
      simp only [rows?] at eq
      simp [eq, scalar_iff]
  case rangeSat r p =>
    cases p
    case rangeOf domain =>
      cases eq : (rangeTuples facts).lookup r with
      | none => simp [expose, eq, satCore]
      | some vs =>
        have mem : (r,vs) ∈ rangeTuples facts := by
          obtain ⟨_,_,known,_⟩ := List.lookup_eq_some_iff.mp eq
          simp [known]
        simp only [expose, eq, satCore, List.forall_mem_map, satConstraint, satRangeC, rangeTuples_sound h mem]
        clear mem eq
        induction vs <;> simp_all [satTermCListOf]
    all_goals simp [expose, satCore]
  all_goals simp [expose, satCore]

def exposeRows (cs : List Constraint) : List Constraint :=
  if cs.any (fun c => match c with | .relate .. | .rangeSat _ (.rangeOf _) => true | _ => false) then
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
