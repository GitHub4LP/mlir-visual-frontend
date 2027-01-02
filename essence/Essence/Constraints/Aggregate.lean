module

public import Essence.Constraints.Derive
public import Essence.Constraints.Tuples
import all Essence.Term

/-! Reduce a finite sum when all the projected values are determined.
    A missing value and a known failure of a partial read are distinct. -/

public section
namespace Essence.Aggregate

def value (core : List Constraint) (v : VarId) :=
  ((TypeSource.derive core []).lookup v).bind (TypeSource.eval fun _ => none)

theorem value_forced {core ρ v t} (sat : satCore ρ core) (ok : value core v = some t) :
    ρ.tVal v = t := by
  obtain ⟨src, found, e⟩ := Option.bind_eq_some_iff.mp ok
  exact Option.some.inj ((TypeSource.forced (read := fun _ => none) found sat (by simp)).symm.trans e)

def family (core : List Constraint) : BindingRef → Option (Option (List Term))
  | .term v => (value core v).map fun t => match t with
    | .list ts => some ts
    | _ => none
  | .range r => do
    let vs ← (rangeTuples core).lookup r
    return some (← vs.mapM (value core))

theorem family_forced {core ρ b ts} (sat : satCore ρ core) (ok : family core b = some ts) :
    b.family ρ.tVal ρ.rVal = ts := by
  cases b with
  | term v =>
    obtain ⟨t, val, rfl⟩ := Option.map_eq_some_iff.mp ok
    rw [BindingRef.family, value_forced sat val]
    cases t <;> rfl
  | range r =>
    simp only [family, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at ok
    obtain ⟨vs, known, us, vals, rfl⟩ := ok
    have mem : (r,vs) ∈ rangeTuples core := by
      obtain ⟨_,_,eq,_⟩ := List.lookup_eq_some_iff.mp known
      simp [eq]
    rw [BindingRef.family, rangeTuples_sound sat mem]
    apply congrArg some
    clear known mem
    rw [List.mapM_eq_some_iff_forall₂] at vals
    induction vals with
    | nil => rfl
    | cons hit _ ih => simp [value_forced sat hit, ih]

def fact (core : List Constraint) : Constraint → Option Constraint
  | .sum b p out => do
    guard p.vars.isEmpty
    let ts ← family core b
    match sumOf ts (p.read Env.default.iVal) with
    | some v => some (.intRel .eq out (.const v))
    | none => some (.intRel .eq (.const 0) (.const 1))
  | _ => none

theorem fact_sound {core ρ c d} (sat : satCore ρ core) (mem : c ∈ core)
    (ok : fact core c = some d) : satConstraint ρ d := by
  cases c <;> try contradiction
  rename_i b p out
  have sum := sat _ mem
  simp only [satConstraint] at sum
  by_cases closed : p.vars.isEmpty
  · have same : p.read Env.default.iVal = p.read ρ.iVal := by
      cases p with
      | measure => rfl
      | dimension a =>
        simp [IntProjection.vars] at closed
        simp only [IntProjection.read, IntExpr.eval_congr (ρ₁ := Env.default.iVal) (ρ₂ := ρ.iVal)
          a (by simp [closed])]
    simp only [fact, closed, guard, ↓reduceIte, pure] at ok
    cases f : family core b with
    | none => simp [f] at ok
    | some ts =>
      rw [family_forced sat f] at sum
      simp [f, same, sum] at ok
      subst d
      simp [satConstraint, IntExpr.eval, IntCmp.eval]
  · simp [fact, guard, closed] at ok
    contradiction

#print axioms family_forced
#print axioms fact_sound

end Essence.Aggregate
