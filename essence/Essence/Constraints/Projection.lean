module

public import Essence.Term.Semantics
public import Essence.Term.Variables
import Essence.Term.Locality

@[expose] public section

/-! Guarded projections generate ordinary term constraints. -/

namespace Essence

/-- A projection can have several branches or be undefined on a term.
    Its inverse image must be expressible in the existing constraint language. -/
structure TermProjection where
  tVars : List VarId
  reads : Env → Term → Term → Prop
  stable : ∀ ρ v x, v ∉ tVars → ∀ t u, reads (ρ.setT v x) t u ↔ reads ρ t u
  pull : TermConstraint → TermConstraint
  spec : ∀ ρ t p, satTermC ρ t (pull p) ↔ ∃ u, reads ρ t u ∧ satTermC ρ u p

namespace TermProjection

def self : TermProjection where
  tVars := []
  reads _ t u := t = u
  stable := by simp
  pull := id
  spec := by simp

/-- Preserve a direct binder so that ordinary unification can refine its domain. -/
def guard (domain : TermConstraint) : TermConstraint → TermConstraint
  | .any => domain
  | .var v .any => .var v domain
  | p => .allOf [domain, p]

theorem guard_iff (domain p : TermConstraint) (ρ : Env) (t : Term) :
    satTermC ρ t (guard domain p) ↔ satTermC ρ t domain ∧ satTermC ρ t p := by
  unfold guard
  split <;> simp [satTermC, satTermCAll, and_comm]

/-- Restrict a projection to the terms satisfying a domain predicate. -/
def restrict (q : TermProjection) (domain : TermConstraint) : TermProjection where
  tVars := domain.tVars ++ q.tVars
  reads ρ t u := satTermC ρ t domain ∧ q.reads ρ t u
  stable := by
    intro ρ v x fresh t u
    simp only [List.mem_append, not_or] at fresh
    exact and_congr (satTermC_congr domain t (Env.agreeOn_setT_not_mem
      (iV := []) (rV := []) fresh.1).1 (fun _ _ => rfl)) (q.stable ρ v x fresh.2 t u)
  pull p := guard domain (q.pull p)
  spec := by
    intro ρ t p
    simp only [guard_iff, q.spec, and_assoc, exists_and_left]

private theorem params_iff (ρ : Env) (ts : List Term) (l r : List TermConstraint)
    (p : TermConstraint) :
    satTermCParams ρ ts (l ++ p :: r) ↔
      ∃ u xs ys, ts = xs ++ u :: ys ∧ satTermCParams ρ xs l ∧
        satTermCParams ρ ys r ∧ satTermC ρ u p := by
  induction l generalizing ts with
  | nil =>
    constructor
    · cases ts with
      | nil => simp [satTermCParams]
      | cons x xs =>
        simp only [List.nil_append, satTermCParams]
        intro h
        exact ⟨x, [], xs, rfl, by simp [satTermCParams], h.2, h.1⟩
    · rintro ⟨u, _ | ⟨x, xs⟩, ys, rfl, h, hr, hp⟩
      · simpa [satTermCParams] using And.intro hp hr
      · simp [satTermCParams] at h
  | cons c cs ih =>
    constructor
    · cases ts with
      | nil => simp [satTermCParams]
      | cons x xs =>
        simp only [List.cons_append, satTermCParams]
        intro h
        obtain ⟨u, as, bs, rfl, hl, hr, hp⟩ := (ih xs).mp h.2
        exact ⟨u, x :: as, bs, rfl, by simpa [satTermCParams] using And.intro h.1 hl, hr, hp⟩
    · rintro ⟨u, _ | ⟨x, xs⟩, ys, rfl, h, hr, hp⟩
      · simp [satTermCParams] at h
      · simp only [List.cons_append, satTermCParams] at h ⊢
        exact ⟨h.1, (ih _).mpr ⟨u, xs, ys, rfl, h.2, hr, hp⟩⟩

/-- Select a constructor field. The surrounding predicates fix its position,
    check the other fields and enforce the exact constructor arity. -/
def component (k : TermHead) (before after : List TermConstraint) : TermProjection where
  tVars := TermConstraint.tVarsList before ++ TermConstraint.tVarsList after
  reads ρ t u := ∃ xs ys, t = k.pack (xs ++ u :: ys) ∧
    satTermCParams ρ xs before ∧ satTermCParams ρ ys after
  stable := by
    intro ρ v x fresh t u
    have eq : Env.agreeOn (TermConstraint.tVarsList before ++ TermConstraint.tVarsList after)
        [] [] (ρ.setT v x) ρ := Env.agreeOn_setT_not_mem fresh
    refine exists_congr fun xs => exists_congr fun ys => and_congr Iff.rfl (and_congr ?_ ?_)
    · exact satTermCParams_congr before xs (fun i h => eq.1 i (List.mem_append_left _ h))
        (fun _ _ => rfl)
    · exact satTermCParams_congr after ys (fun i h => eq.1 i (List.mem_append_right _ h))
        (fun _ _ => rfl)
  pull p := .product k (before ++ p :: after)
  spec := by
    intro ρ t p
    rw [satTermC_product]
    constructor
    · rintro ⟨ts, rfl, h⟩
      obtain ⟨u, xs, ys, rfl, left, right, ok⟩ := (params_iff ..).mp h
      exact ⟨u, ⟨xs, ys, rfl, left, right⟩, ok⟩
    · rintro ⟨u, ⟨xs, ys, rfl, left, right⟩, ok⟩
      exact ⟨_, rfl, (params_iff ..).mpr ⟨u, xs, ys, rfl, left, right, ok⟩⟩

abbrev field (dialect name : String) := component (.ctor dialect name)

def comp (q r : TermProjection) : TermProjection where
  tVars := q.tVars ++ r.tVars
  reads ρ t v := ∃ u, q.reads ρ t u ∧ r.reads ρ u v
  stable := by
    intro ρ v x fresh t u
    simp only [List.mem_append, not_or] at fresh
    simp only [q.stable ρ v x fresh.1, r.stable ρ v x fresh.2]
  pull := q.pull ∘ r.pull
  spec := by
    intro ρ t p
    simp only [Function.comp_apply, q.spec, r.spec]
    constructor
    · rintro ⟨u, h, v, k, hv⟩
      exact ⟨v, ⟨u, h, k⟩, hv⟩
    · rintro ⟨v, ⟨u, h, k⟩, hv⟩
      exact ⟨u, h, v, k, hv⟩

private theorem satAny_map (ρ : Env) (t : Term) (ps : List TermProjection)
    (p : TermConstraint) :
    satTermCAny ρ t (ps.map (·.pull p)) ↔ ∃ q ∈ ps, ∃ u, q.reads ρ t u ∧ satTermC ρ u p := by
  induction ps with
  | nil => simp [satTermCAny]
  | cons q qs ih => simp [satTermCAny, q.spec, ih]

/-- The set of applicable branches is supplied by the declaration. -/
def alternatives (qs : List TermProjection) : TermProjection where
  tVars := qs.flatMap (·.tVars)
  reads ρ t u := ∃ q ∈ qs, q.reads ρ t u
  stable := by
    intro ρ v x fresh t u
    exact exists_congr fun q => and_congr_right fun h =>
      q.stable ρ v x (fun hv => fresh (List.mem_flatMap.mpr ⟨q, h, hv⟩)) t u
  pull p := .anyOf (qs.map (·.pull p))
  spec := by
    intro ρ t p
    rw [satTermC, satAny_map]
    constructor
    · rintro ⟨q, h, u, r, ok⟩
      exact ⟨u, ⟨q, h, r⟩, ok⟩
    · rintro ⟨u, ⟨q, h, r⟩, ok⟩
      exact ⟨q, h, u, r, ok⟩

theorem bind_iff (q : TermProjection) (ρ : Env) (t : Term) (v : VarId) (p : TermConstraint) :
    satTermC ρ t (q.pull (.var v p)) ↔ q.reads ρ t (ρ.tVal v) ∧ satTermC ρ (ρ.tVal v) p := by
  rw [q.spec]
  simp only [satTermC]
  constructor
  · rintro ⟨u, read, rfl, ok⟩
    exact ⟨read, ok⟩
  · exact fun h => ⟨_, h.1, rfl, h.2⟩

/-- The same inverse image expresses a type test and a shared-field relation.
    Each selected group uses one common witness, including across variadic slots. -/
theorem shared_iff (q : TermProjection) (ρ : Env) (groups : List (List Term))
    (v : VarId) (p : TermConstraint) :
    (∀ ts ∈ groups, satRangeC ρ ts (.rangeOf (q.pull (.var v p)))) ↔
    ∀ ts ∈ groups, ∀ t ∈ ts, q.reads ρ t (ρ.tVal v) ∧ satTermC ρ (ρ.tVal v) p := by
  refine forall_congr' fun ts => forall_congr' fun h => ?_
  clear h
  rw [satRangeC]
  induction ts with
  | nil => simp [satTermCListOf]
  | cons t ts ih => simp [satTermCListOf, q.bind_iff, ih]

#print axioms self
#print axioms guard_iff
#print axioms restrict
#print axioms field
#print axioms comp
#print axioms alternatives
#print axioms bind_iff
#print axioms shared_iff

end TermProjection
end Essence
