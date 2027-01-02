module

public import Essence.Constraints.Projection
public import Essence.Constraints.Quantify
public import Essence.IR.Model

/-! Select bindings, project their values, and generate ordinary schema constraints. -/

@[expose] public section

namespace Essence

inductive Selection where
  | term (v : VarId) (view : TermProjection)
  | range (r : VarId) (view : TermProjection)

namespace Selection

/-- Only a mandatory singleton has a guaranteed element binding. -/
def port (s : PortSlot) (q : TermProjection := .self) : Selection :=
  match s.variadicity, s.elemVar? with
  | .single, some v => .term v q
  | _, _ => .range s.rangeVar q

def ref : Selection → BindingRef
  | .term v _ => .term v
  | .range r _ => .range r

def values (ρ : Env) : Selection → List Term
  | .term v _ => [ρ.tVal v]
  | .range r _ => ρ.rVal r

theorem ref_values (ρ : Env) (s : Selection) :
    s.ref.values ρ.tVal ρ.rVal = s.values ρ := by cases s <;> rfl

def view : Selection → TermProjection
  | .term _ q | .range _ q => q

def tVars : Selection → List VarId
  | .term v q => v :: q.tVars
  | .range _ q => q.tVars

def check (p : TermConstraint) : Selection → Constraint
  | .term v q => .termSat v (q.pull p)
  | .range r q => .rangeSat r (.rangeOf (q.pull p))

theorem check_iff (s : Selection) (p : TermConstraint) (ρ : Env) :
    satConstraint ρ (s.check p) ↔ ∀ t ∈ s.values ρ, satTermC ρ t (s.view.pull p) := by
  cases s with
  | term => simp [values, check, view, satConstraint]
  | range r q =>
    simp only [check, values, view, satConstraint, satRangeC]
    induction ρ.rVal r <;> simp [satTermCListOf, *]

def each (xs : List Selection) (p : TermConstraint) : Formula :=
  .every xs fun s => ⟨[s.check p], []⟩

def satisfies (xs : List Selection) (p : TermConstraint) (ρ : Env) : Prop :=
  ∀ s ∈ xs, ∀ t ∈ s.values ρ, ∃ u, s.view.reads ρ t u ∧ satTermC ρ u p

theorem accepts_each (xs : List Selection) (p : TermConstraint) (o : ExtOracle) (ρ : Env) :
    (each xs p).Accepts o ρ ↔ satisfies xs p ρ := by
  rw [each, Formula.accepts_every]
  simp [Formula.Accepts, satCore, evalOpaques, check_iff,
    TermProjection.spec, satisfies]

theorem rejects_each (xs : List Selection) (p : TermConstraint) (o : ExtOracle) (ρ : Env) :
    (each xs p).Rejects o ρ ↔ ¬ satisfies xs p ρ := by
  rw [each, Formula.rejects_every]
  simp [Formula.Rejects, satCore, evalOpaques, check_iff,
    TermProjection.spec, satisfies]

/-- Binding a projected value changes the order of the quantifiers. -/
def common (xs : List Selection) (ρ : Env) (u : Term) : Prop :=
  ∀ s ∈ xs, ∀ t ∈ s.values ρ, s.view.reads ρ t u

theorem satisfies_bind (xs : List Selection) (ρ : Env) (v : VarId) :
    satisfies xs (.var v .any) ρ ↔ common xs ρ (ρ.tVal v) := by
  simp [satisfies, common, satTermC]

theorem common_setT (xs : List Selection) (ρ : Env) (v : VarId) (x u : Term)
    (h : v ∉ xs.flatMap tVars) : common xs (ρ.setT v x) u ↔ common xs ρ u := by
  refine forall_congr' fun s => forall_congr' fun hs => ?_
  have fresh : v ∉ s.tVars := fun hv => h (List.mem_flatMap.mpr ⟨s, hs, hv⟩)
  cases s with
  | term w q =>
    simp only [tVars, List.mem_cons, not_or] at fresh
    simp only [values, view, q.stable ρ v x fresh.2]
    simp [Env.setT, Ne.symm fresh.1]
  | range r q =>
    change (∀ t ∈ ρ.rVal r, q.reads (ρ.setT v x) t u) ↔ ∀ t ∈ ρ.rVal r, q.reads ρ t u
    simp only [q.stable ρ v x fresh]

/- When the declared projections are functions on the actual values, type tests
    and shared witnesses reduce to the ordinary checks on the extracted list. -/
section
variable {xs : List Selection} {ρ : Env} {get : Selection → Term → Term}
  (extract : ∀ s ∈ xs, ∀ t ∈ s.values ρ, ∀ u, s.view.reads ρ t u ↔ get s t = u)
include extract

theorem satisfies_iff_extracted (p : TermConstraint) :
    satisfies xs p ρ ↔
    ∀ u ∈ xs.flatMap (fun s => (s.values ρ).map (get s)), satTermC ρ u p := by
  simp only [satisfies, List.forall_mem_flatMap, List.forall_mem_map]
  refine forall_congr' fun s => forall_congr' fun hs =>
    forall_congr' fun t => forall_congr' fun ht => ?_
  simp [extract s hs t ht]

theorem common_iff_pairwise :
    (∃ u, common xs ρ u) ↔
    (xs.flatMap (fun s => (s.values ρ).map (get s))).Pairwise Eq := by
  have atValue (u) : common xs ρ u ↔
      ∀ v ∈ xs.flatMap (fun s => (s.values ρ).map (get s)), v = u := by
    simp only [common, List.forall_mem_flatMap, List.forall_mem_map]
    exact forall_congr' fun s => forall_congr' fun hs =>
      forall_congr' fun t => forall_congr' fun ht => extract s hs t ht u
  simp only [atValue]
  generalize xs.flatMap _ = vs
  constructor
  · rintro ⟨u, h⟩
    exact List.pairwise_of_forall_mem_list fun a ha b hb => (h a ha).trans (h b hb).symm
  · cases vs with
    | nil => exact fun _ => ⟨.atom .unit, by simp⟩
    | cons v vs =>
      intro h
      refine ⟨v, fun w hw => ?_⟩
      exact (List.mem_cons.mp hw).elim id fun hm => ((List.pairwise_cons.mp h).1 w hm).symm
end

#print axioms satisfies_iff_extracted
#print axioms common_iff_pairwise
#print axioms check_iff
#print axioms accepts_each
#print axioms rejects_each
#print axioms satisfies_bind
#print axioms common_setT

end Selection
end Essence
