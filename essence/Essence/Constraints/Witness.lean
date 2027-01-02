module

public import Essence.Constraints.Variables

/-! Bind typed witnesses once, then pass their values to a single external
    check. The surrounding formula and the domains may share variables. -/

@[expose] public section
namespace Essence

namespace OpaquePred

def reserved (q : OpaquePred) (vs : List VarId) (ds : List TermConstraint) :=
  vs ++ q.termDeps ++ ds.flatMap TermConstraint.tVars

def name (q : OpaquePred) (vs : List VarId) (ds : List TermConstraint) (i : Nat) : VarId :=
  VarId.freshPrefix (q.reserved vs ds) ++ toString i

theorem name_fresh (q : OpaquePred) (vs : List VarId) (ds : List TermConstraint) (i : Nat) :
    q.name vs ds i ∉ q.reserved vs ds := VarId.freshPrefix_not_mem _ _

def withWitnesses (q : OpaquePred) (vs : List VarId) (ds : List TermConstraint) : Formula :=
  let x := q.name vs ds
  ⟨ds.zipIdx.map (fun (d, i) => .termSat (x i) d),
   [{ q with termDeps := q.termDeps ++ (List.range ds.length).map x }]⟩

theorem accepts_withWitnesses (q : OpaquePred) (vs : List VarId) (ds : List TermConstraint)
    (o : ExtOracle) (ρ : Env) :
    (q.withWitnesses vs ds).Accepts o ρ ↔
      (∀ i d, ds[i]? = some d → satTermC ρ (ρ.tVal (q.name vs ds i)) d) ∧
      o q.id (q.termDeps.map ρ.tVal ++ (List.range ds.length).map (ρ.tVal ∘ q.name vs ds))
        (q.intDeps.map (·.eval ρ.iVal)) (q.rangeDeps.map ρ.rVal) = some true := by
  have one (p : OpaquePred) : evalOpaques o ρ [p] = some true ↔ p.eval o ρ = some true := by
    cases h : p.eval o ρ with
    | none => simp [evalOpaques, h]
    | some b => cases b <;> simp [evalOpaques, h]
  simp only [withWitnesses, Formula.Accepts, satCore, List.forall_mem_map,
    Prod.forall, List.mem_zipIdx_iff_getElem?, satConstraint, one, eval, List.map_append, List.map_map]
  exact and_congr_left' (by grind)

#print axioms name_fresh
#print axioms accepts_withWitnesses

end OpaquePred

end Essence
