module

public import Essence.Constraints.Tuples
public import Essence.Constraints.Fixed
import all Essence.Term

/-! Certified refutation from partially pinned groups. A pairwise conflict
    persists when more values become known. A missing anchor cannot be skipped. -/

@[expose] public section

namespace Essence

namespace GroupRelation

theorem pairs_iff (p : GroupRelation) (h : p.scope = .pairs) (xs : List Term) :
    p.check xs = true ↔ xs.Pairwise (fun x y => p.test x y = true) := by
  cases xs <;> simp [check, h]

theorem first_iff (p : GroupRelation) (h : p.scope = .first) (x : Term) (xs : List Term) :
    p.check (x :: xs) = true ↔ ∀ y ∈ xs, p.test x y = true := by
  simp [check, h]

theorem append_iff (p : GroupRelation) (h : p.scope = .pairs) (xs ys : List Term) :
    p.check (xs ++ ys) = true ↔ p.check xs ∧ p.check ys ∧ ∀ x ∈ xs, ∀ y ∈ ys, p.test x y := by
  simp only [pairs_iff p h, List.pairwise_append]

end GroupRelation

namespace RelationEvidence

def pins (cs : List Constraint) : List (VarId × Term) :=
  cs.filterMap fun c => match c with
    | .termSat v d => d.fixed?.map (v, ·)
    | _ => none

/-- A hole can stand for one unknown value or a whole unknown segment.
    A known empty segment contributes no entries. -/
inductive Sample : List (Option Term) → List Term → Prop
  | nil : Sample [] []
  | known : Sample xs ys → Sample (some x :: xs) (x :: ys)
  | gap (us : List Term) : Sample xs ys → Sample (none :: xs) (us ++ ys)

theorem Sample.append (a : Sample xs ys) (b : Sample us vs) :
    Sample (xs ++ us) (ys ++ vs) := by
  induction a with
  | nil => exact b
  | known _ ih => exact .known ih
  | gap zs _ ih => rw [List.append_assoc]; exact .gap zs ih

theorem Sample.sublist (a : Sample xs ys) : (xs.filterMap id).Sublist ys := by
  induction a with
  | nil => exact .slnil
  | known _ ih => simp only [List.filterMap_cons, id]; exact .cons_cons _ ih
  | gap zs _ ih => simpa using (List.nil_sublist zs).append ih

def read (ts : List (VarId × Term)) (rs : List (VarId × List VarId)) :
    BindingRef → List (Option Term)
  | .term v => [ts.lookup v]
  | .range r => ((rs.lookup r).map fun vs => vs.map (ts.lookup ·)).getD [none]

private theorem found {α : Type} {l : List (VarId × α)} {v t}
    (h : l.lookup v = some t) : (v,t) ∈ l := by
  obtain ⟨_, _, rfl, _⟩ := List.lookup_eq_some_iff.mp h
  simp

/-- A variable is available for each member only when its ordered tuple is
    known. An empty tuple is different from a missing tuple. -/
def names (rs : List (VarId × List VarId)) : BindingRef → Option (List VarId)
  | .term v => some [v]
  | .range r => rs.lookup r

theorem names_sound {cs : List Constraint} {ρ : Env} (h : satCore ρ cs)
    {xs : List BindingRef} {gs : List (List VarId)}
    (known : xs.mapM (names (rangeTuples cs)) = some gs) :
    xs.map (BindingRef.values ρ.tVal ρ.rVal) = gs.map (List.map ρ.tVal) := by
  induction xs generalizing gs with
  | nil => simp at known; simp [← known]
  | cons x xs ih =>
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at known
    obtain ⟨g, first, rest, more, rfl⟩ := known
    simp only [List.map_cons, ih more, List.cons.injEq, and_true]
    cases x with
    | term v => simp [names] at first; rw [← first]; rfl
    | range r => exact rangeTuples_sound h (found first)

def rows? (cs : List Constraint) (p : GroupRelation) (xs : List BindingRef) :=
  (xs.mapM (names (rangeTuples cs))).bind (Rows.make p.columns)

theorem rows_iff {cs : List Constraint} {ρ : Env} (h : satCore ρ cs)
    {xs : List BindingRef} {rs : List (List VarId)} {p : GroupRelation}
    (found : rows? cs p xs = some rs) :
    satConstraint ρ (.relate p xs) ↔ ∀ row ∈ rs, p.check (row.map ρ.tVal) = true := by
  obtain ⟨gs, known, eq⟩ := Option.bind_eq_some_iff.mp found
  rw [satConstraint, names_sound h known, GroupRelation.checkGroups, Rows.make_map, eq]
  simp [List.all_eq_true]

#print axioms rows_iff

theorem rows_sound {cs : List Constraint} {ρ : Env} (h : satCore ρ cs)
    {xs : List BindingRef} {gs : List (List VarId)} {p : GroupRelation}
    (known : xs.mapM (names (rangeTuples cs)) = some gs)
    (ok : satConstraint ρ (.relate p xs)) :
    ∃ rs, Rows.make p.columns gs = some rs ∧ ∀ row ∈ rs, p.check (row.map ρ.tVal) = true := by
  rw [satConstraint, names_sound h known, GroupRelation.checkGroups, Rows.make_map] at ok
  cases hr : Rows.make p.columns gs <;> simp [hr, List.all_eq_true] at ok ⊢
  exact ok

theorem read_sound {cs : List Constraint} {ρ : Env} (h : satCore ρ cs) (x : BindingRef) :
    Sample (read (pins cs) (rangeTuples cs) x) (x.values ρ.tVal ρ.rVal) := by
  have term (a : VarId) : Sample [(pins cs).lookup a] [ρ.tVal a] := by
    cases e : (pins cs).lookup a with
    | none => exact .gap [ρ.tVal a] .nil
    | some b =>
      obtain ⟨c, hc, pin⟩ := List.mem_filterMap.mp (found e)
      cases c <;> try contradiction
      rename_i _ d
      obtain ⟨_, he, eq⟩ := Option.map_eq_some_iff.mp pin
      cases eq
      rw [d.fixed_sound ρ _ _ (h _ hc) he]
      exact .known .nil
  cases x with
  | term v => exact term v
  | range r =>
    cases e : (rangeTuples cs).lookup r with
    | none => simpa [read, e, BindingRef.values] using Sample.gap (ρ.rVal r) .nil
    | some xs =>
      simp only [read, e, Option.map_some, Option.getD_some, BindingRef.values,
        rangeTuples_sound h (found e)]
      clear e
      induction xs with
      | nil => exact .nil
      | cons a xs ih => exact (term a).append ih

def detects (p : GroupRelation) (xs : List (Option Term)) : Bool :=
  match p.scope, xs with
  | .first, none :: _ => false
  | _, _ => !p.check (xs.filterMap id)

theorem Sample.detects_sound {p : GroupRelation} (a : Sample xs ys)
    (ok : p.check ys) : detects p xs = false := by
  cases s : p.scope with
  | pairs =>
    have sub := ((p.pairs_iff s _).mp ok).sublist a.sublist
    simp [detects, s, (p.pairs_iff s _).mpr sub]
  | first =>
    cases a with
    | nil => simp [detects, GroupRelation.check]
    | gap => simp [detects, s]
    | known a =>
      have hs := (p.first_iff s _ _).mp ok
      simp only [detects, s, List.filterMap_cons, id, Bool.not_eq_false']
      exact (p.first_iff s _ _).mpr fun t ht => hs t (a.sublist.subset ht)

def conflict (cs : List Constraint) (p : GroupRelation) (xs : List BindingRef) : Bool :=
  let rs := rangeTuples cs
  let ts := pins cs
  if p.columns.isEmpty then detects p (xs.flatMap (read ts rs))
  else
    match xs.mapM (names rs) with
    | none => false
    | some gs =>
      match Rows.make p.columns gs with
      | none => true
      | some rows => rows.any fun row => detects p (row.map (ts.lookup ·))

theorem conflict_sound {cs : List Constraint} {ρ : Env} (h : satCore ρ cs)
    {p : GroupRelation} {xs : List BindingRef}
    (ok : satConstraint ρ (.relate p xs)) : conflict cs p xs = false := by
  dsimp only [conflict]
  split
  · rename_i flat
    have sample : Sample (xs.flatMap (read (pins cs) (rangeTuples cs)))
        (xs.flatMap (BindingRef.values ρ.tVal ρ.rVal)) := by
      clear ok
      induction xs with
      | nil => exact .nil
      | cons x xs ih => exact (read_sound h x).append ih
    rw [satConstraint, p.checkGroups_flat (List.isEmpty_iff.mp flat)] at ok
    exact sample.detects_sound (p := p) ok
  · split
    · rfl
    · rename_i gs known
      obtain ⟨rows, eq, good⟩ := rows_sound h known ok
      rw [eq]
      apply List.any_eq_false.mpr
      intro row hr
      rw [Bool.not_eq_true]
      refine Sample.detects_sound (p := p) ?_ (good row hr)
      clear hr
      induction row with
      | nil => exact .nil
      | cons v vs ih => exact (read_sound h (.term v)).append ih

#print axioms rows_sound

end RelationEvidence

def conflictsWithGroups (cs : List Constraint) : Constraint → Bool
  | .relate p xs => RelationEvidence.conflict cs p xs
  | _ => false

theorem conflictsWithGroups_sound (ρ : Env) (cs : List Constraint) (h : satCore ρ cs)
    (c : Constraint) (hc : c ∈ cs) : conflictsWithGroups cs c = false := by
  cases c <;> try rfl
  exact RelationEvidence.conflict_sound h (h _ hc)

#print axioms GroupRelation.append_iff
#print axioms conflictsWithGroups_sound

end Essence
