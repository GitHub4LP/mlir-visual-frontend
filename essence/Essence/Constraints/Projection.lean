import Essence.Term

/-! Guarded projections generate ordinary term constraints. -/

namespace Essence

/-- A projection can have several branches or be undefined on a term.
    Its inverse image must be expressible in the existing constraint language. -/
structure TermProjection where
  reads : Env → Term → Term → Prop
  pull : TermConstraint → TermConstraint
  spec : ∀ ρ t p, satTermC ρ t (pull p) ↔ ∃ u, reads ρ t u ∧ satTermC ρ u p

namespace TermProjection

def self : TermProjection where
  reads _ t u := t = u
  pull := id
  spec := by simp

/-- Restrict a projection to the terms satisfying a domain predicate. -/
def restrict (q : TermProjection) (domain : TermConstraint) : TermProjection where
  reads ρ t u := satTermC ρ t domain ∧ q.reads ρ t u
  pull p := .allOf [domain, q.pull p]
  spec := by
    intro ρ t p
    simp only [satTermC, satTermCAll, and_true, q.spec, and_assoc, exists_and_left]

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
def field (dialect name : String) (before after : List TermConstraint) : TermProjection where
  reads ρ t u := ∃ xs ys, t = .ctor dialect name (xs ++ u :: ys) ∧
    satTermCParams ρ xs before ∧ satTermCParams ρ ys after
  pull p := .param dialect name (before ++ p :: after)
  spec := by
    intro ρ t p
    cases t <;> simp [satTermC, params_iff, and_assoc, exists_and_left, ← exists_and_right]

def comp (q r : TermProjection) : TermProjection where
  reads ρ t v := ∃ u, q.reads ρ t u ∧ r.reads ρ u v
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
  reads ρ t u := ∃ q ∈ qs, q.reads ρ t u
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
  simp [q.spec, satTermC, and_left_comm, and_comm]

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
#print axioms restrict
#print axioms field
#print axioms comp
#print axioms alternatives
#print axioms bind_iff
#print axioms shared_iff

end TermProjection
end Essence
