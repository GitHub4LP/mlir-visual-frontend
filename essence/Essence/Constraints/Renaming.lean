module

public import Essence.Term
import all Essence.Term

/-! Reindex all variable sorts, including the arguments read by an external oracle. -/

@[expose] public section
namespace Essence

def IntExpr.mapVars (f : VarId → VarId) : IntExpr → IntExpr
  | .const k      => .const k
  | .var v        => .var (f v)
  | .add a b      => .add (a.mapVars f) (b.mapVars f)
  | .sub a b      => .sub (a.mapVars f) (b.mapVars f)
  | .mul a b      => .mul (a.mapVars f) (b.mapVars f)
  | .floorDiv a d => .floorDiv (a.mapVars f) d
  | .ceilDiv a d  => .ceilDiv (a.mapVars f) d
  | .mod a d      => .mod (a.mapVars f) d

mutual
def TermConstraint.mapVars (f : VarId → VarId) : TermConstraint → TermConstraint
  | .any => .any
  | .eqConst t => .eqConst t
  | .base d n => .base d n
  | .test g => .test g
  | .product k pcs => .product k (TermConstraint.mapVarsList f pcs)
  | .listOf e len? => .listOf (e.mapVars f) (len?.map (IntExpr.mapVars f))
  | .intVal e => .intVal (e.mapVars f)
  | .var v inner => .var (f v) (inner.mapVars f)
  | .allOf cs => .allOf (TermConstraint.mapVarsList f cs)
  | .anyOf cs => .anyOf (TermConstraint.mapVarsList f cs)

def TermConstraint.mapVarsList (f : VarId → VarId) : List TermConstraint → List TermConstraint
  | [] => []
  | c :: cs => c.mapVars f :: TermConstraint.mapVarsList f cs
end

mutual
def RangeConstraint.mapVars (f : VarId → VarId) : RangeConstraint → RangeConstraint
  | .anyRange => .anyRange
  | .single c => .single (c.mapVars f)
  | .rangeOf c => .rangeOf (c.mapVars f)
  | .rangeLen inner le => .rangeLen (inner.mapVars f) (le.mapVars f)
  | .rangeVar r inner => .rangeVar (f r) (inner.mapVars f)
  | .concat ps => .concat (RangeConstraint.mapVarsList f ps)

def RangeConstraint.mapVarsList (f : VarId → VarId) : List RangeConstraint → List RangeConstraint
  | [] => []
  | p :: ps => p.mapVars f :: RangeConstraint.mapVarsList f ps
end

def Constraint.mapVars (f : VarId → VarId) : Constraint → Constraint
  | .termSat v c     => .termSat (f v) (c.mapVars f)
  | .termEq v₁ v₂    => .termEq (f v₁) (f v₂)
  | .relate p xs => .relate p (xs.map (BindingRef.rename f f))
  | .rangeSat r c    => .rangeSat (f r) (c.mapVars f)
  | .rangeEq r₁ r₂   => .rangeEq (f r₁) (f r₂)
  | .rangeAt r idx v => .rangeAt (f r) (idx.mapVars f) (f v)
  | .rangeLenEq r le => .rangeLenEq (f r) (le.mapVars f)
  | .intRel cmp a b  => .intRel cmp (a.mapVars f) (b.mapVars f)
  | .sum r m out => .sum (r.rename f f) (m.map (·.mapVars f)) (out.mapVars f)

def OpaquePred.mapVars (f : VarId → VarId) (o : OpaquePred) : OpaquePred :=
  { id        := o.id
    termDeps  := o.termDeps.map f
    intDeps   := o.intDeps.map (IntExpr.mapVars f)
    rangeDeps := o.rangeDeps.map f }

def Formula.mapVars (f : VarId → VarId) (φ : Formula) : Formula :=
  { core    := φ.core.map (Constraint.mapVars f)
    opaques := φ.opaques.map (OpaquePred.mapVars f) }

@[simp] theorem IntExpr.mapVars_id (e : IntExpr) : e.mapVars id = e := by
  induction e <;> simp [mapVars, *]

mutual
@[simp] theorem TermConstraint.mapVars_id : ∀ c : TermConstraint, c.mapVars id = c
  | .any | .eqConst _ | .base .. | .test _ => rfl
  | .var _ c => by simp [mapVars, mapVars_id c]
  | .listOf c len => by cases len <;> simp [mapVars, mapVars_id c]
  | .intVal _ => by simp [mapVars]
  | .product _ cs | .allOf cs | .anyOf cs => by simp [mapVars, mapVarsList_id cs]

@[simp] theorem TermConstraint.mapVarsList_id : ∀ cs : List TermConstraint, mapVarsList id cs = cs
  | [] => rfl
  | c :: cs => by simp [mapVarsList, mapVars_id c, mapVarsList_id cs]
end

def Env.pull (ρ : Env) (f : VarId → VarId) : Env :=
  ⟨ρ.tVal ∘ f, ρ.iVal ∘ f, ρ.rVal ∘ f⟩

private theorem int_mapVars (p : VarId → VarId) (ρ : Env) (e : IntExpr) :
    (e.mapVars p).eval ρ.iVal = e.eval (ρ.pull p).iVal := by
  induction e <;> simp_all [IntExpr.mapVars, IntExpr.eval, Env.pull]

mutual
theorem term_mapVars (p : VarId → VarId) (ρ : Env) : ∀ (c : TermConstraint) (t : Term),
    satTermC ρ t (c.mapVars p) ↔ satTermC (ρ.pull p) t c
  | .any, _ | .eqConst _, _ | .base .., _ | .test _, _ => by simp only [TermConstraint.mapVars, satTermC]
  | .product k cs, t => by
      simp only [TermConstraint.mapVars, satTermC_product, params_mapVars p ρ cs]
  | .listOf c len, t => by
    cases t <;> cases len <;>
      simp only [TermConstraint.mapVars, satTermC, Option.map, list_mapVars p ρ c, int_mapVars]
  | .intVal e, _ => by simp only [TermConstraint.mapVars, satTermC, int_mapVars]
  | .var v c, t => by
    simp only [TermConstraint.mapVars, satTermC]
    exact and_congr Iff.rfl (term_mapVars p ρ c t)
  | .allOf cs, t => by simp only [TermConstraint.mapVars, satTermC, all_mapVars p ρ cs]
  | .anyOf cs, t => by simp only [TermConstraint.mapVars, satTermC, any_mapVars p ρ cs]

private theorem params_mapVars (p : VarId → VarId) (ρ : Env) : ∀ (cs : List TermConstraint) (ts : List Term),
    satTermCParams ρ ts (TermConstraint.mapVarsList p cs) ↔ satTermCParams (ρ.pull p) ts cs
  | [], [] | [], _ :: _ | _ :: _, [] => by simp only [TermConstraint.mapVarsList, satTermCParams]
  | c :: cs, t :: ts => by
    simp only [TermConstraint.mapVarsList, satTermCParams]
    exact and_congr (term_mapVars p ρ c t) (params_mapVars p ρ cs ts)

private theorem list_mapVars (p : VarId → VarId) (ρ : Env) (c : TermConstraint) : ∀ ts,
    satTermCListOf ρ ts (c.mapVars p) ↔ satTermCListOf (ρ.pull p) ts c
  | [] => by simp only [satTermCListOf]
  | t :: ts => by
    simp only [satTermCListOf]
    exact and_congr (term_mapVars p ρ c t) (list_mapVars p ρ c ts)

private theorem all_mapVars (p : VarId → VarId) (ρ : Env) : ∀ (cs : List TermConstraint) (t : Term),
    satTermCAll ρ t (TermConstraint.mapVarsList p cs) ↔ satTermCAll (ρ.pull p) t cs
  | [], _ => by simp only [TermConstraint.mapVarsList, satTermCAll]
  | c :: cs, t => by
    simp only [TermConstraint.mapVarsList, satTermCAll]
    exact and_congr (term_mapVars p ρ c t) (all_mapVars p ρ cs t)

private theorem any_mapVars (p : VarId → VarId) (ρ : Env) : ∀ (cs : List TermConstraint) (t : Term),
    satTermCAny ρ t (TermConstraint.mapVarsList p cs) ↔ satTermCAny (ρ.pull p) t cs
  | [], _ => by simp only [TermConstraint.mapVarsList, satTermCAny]
  | c :: cs, t => by
    simp only [TermConstraint.mapVarsList, satTermCAny]
    exact or_congr (term_mapVars p ρ c t) (any_mapVars p ρ cs t)
end

mutual
private theorem range_mapVars (p : VarId → VarId) (ρ : Env) : ∀ (c : RangeConstraint) (ts : List Term),
    satRangeC ρ ts (c.mapVars p) ↔ satRangeC (ρ.pull p) ts c
  | .anyRange, _ => Iff.rfl
  | .single c, _ => by simp only [RangeConstraint.mapVars, satRangeC, term_mapVars]
  | .rangeOf c, ts => list_mapVars p ρ c ts
  | .rangeLen c e, ts => by
    simp only [RangeConstraint.mapVars, satRangeC, int_mapVars, range_mapVars p ρ c]
  | .rangeVar r c, ts => by
    simp only [RangeConstraint.mapVars, satRangeC]
    exact and_congr Iff.rfl (range_mapVars p ρ c ts)
  | .concat cs, ts => concat_mapVars p ρ cs ts

private theorem concat_mapVars (p : VarId → VarId) (ρ : Env) : ∀ (cs : List RangeConstraint) (ts : List Term),
    satRangeConcat ρ ts (RangeConstraint.mapVarsList p cs) ↔ satRangeConcat (ρ.pull p) ts cs
  | [], _ => Iff.rfl
  | c :: cs, ts => by
    simp only [RangeConstraint.mapVarsList, satRangeConcat, range_mapVars p ρ c, concat_mapVars p ρ cs]
end

theorem evalOpaques_mapVars (p : VarId → VarId) (ρ : Env) (o : ExtOracle) (ps : List OpaquePred) : evalOpaques o ρ (ps.map (OpaquePred.mapVars p)) =
    evalOpaques o (ρ.pull p) ps := by
  induction ps with
  | nil => rfl
  | cons q qs ih =>
    have eq : (q.mapVars p).eval o ρ = q.eval o (ρ.pull p) := by
      simp only [OpaquePred.eval, OpaquePred.mapVars, List.map_map, Function.comp_def, int_mapVars]
      rfl
    simp only [List.map_cons, evalOpaques, eq, ih]

theorem Formula.satCore_mapVars (p : VarId → VarId) (ρ : Env) (f : Formula) :
    satCore ρ (f.mapVars p).core ↔ satCore (ρ.pull p) f.core := by
  have core (c : Constraint) : satConstraint ρ (c.mapVars p) ↔ satConstraint (ρ.pull p) c := by
    cases c <;> simp only [Constraint.mapVars, satConstraint, term_mapVars, range_mapVars,
      int_mapVars, BindingRef.rename_values] <;> try rfl
    rename_i r m out
    cases m <;> simp only [BindingRef.family_rename, IntProjection.map, IntProjection.read,
      int_mapVars] <;> rfl
  simp only [Formula.mapVars, satCore, List.forall_mem_map, core]

#print axioms Formula.satCore_mapVars

theorem Formula.mapVars_spec (p : VarId → VarId) (ρ : Env) (o : ExtOracle) (f : Formula) :
    ((f.mapVars p).Accepts o ρ ↔ f.Accepts o (ρ.pull p)) ∧
    ((f.mapVars p).Rejects o ρ ↔ f.Rejects o (ρ.pull p)) := by
  simp only [Formula.Accepts, Formula.Rejects, Formula.satCore_mapVars]
  simp only [Formula.mapVars, evalOpaques_mapVars, iff_self, and_self]

#print axioms Formula.mapVars_spec

end Essence
