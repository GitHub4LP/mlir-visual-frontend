module

public import Essence.Constraints.Groups
import all Essence.Term

/-! A comparison transfers equality only on domains where its projection
    is injective. The default branch of a field projection is identity. -/

@[expose] public section

namespace Essence.GroupRelation

private theorem agrees_refl (a : Option (List Term)) : agrees a a = true := by
  cases a with
  | none => rfl
  | some xs =>
    change compatDimList xs xs = true
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [compatDimList, ih, Bool.and_true]
      unfold compatDimTerm
      split <;> simp

theorem reflexive (p : GroupRelation) (a : Term) : p.test a a = true := by
  simp only [test, List.all_eq_true]
  intro k _
  cases k <;> simp only [agrees_refl, beq_self_eq_true, Bool.or_true]

theorem of_constant (p : GroupRelation) (xs : List Term) (t : Term) (h : ∀ x ∈ xs, x = t) :
    p.check xs = true := by
  have eq (x) (hx : x ∈ xs) (y) (hy : y ∈ xs) : p.test x y = true := by
    rw [h x hx, h y hy, reflexive]
  cases s : p.scope with
  | pairs => exact (p.pairs_iff s _).mpr (List.pairwise_of_forall_mem_list eq)
  | first =>
    cases xs with
    | nil => simp [check]
    | cons x xs => exact (p.first_iff s _ _).mpr fun y hy => eq x (by simp) y (by simp [hy])

theorem against_first {p : GroupRelation} {x : Term} {xs : List Term}
    (h : p.check (x :: xs) = true) : ∀ y ∈ xs, p.test x y = true := by
  cases s : p.scope with
  | pairs => exact (List.pairwise_cons.mp ((p.pairs_iff s _).mp h)).1
  | first => exact (p.first_iff s _ _).mp h

def unshaped (p : GroupRelation) : TermConstraint → Bool
  | .product k _ => (fields p.layouts (k.pack [])).isNone
  | .base d n => (fields p.layouts (.ctor d n [])).isNone
  | .eqConst t => (fields p.layouts t).isNone
  | _ => false

private theorem unshaped_sound {p : GroupRelation} {ρ : Env} {t : Term} {d : TermConstraint}
    (ok : p.unshaped d) (sat : satTermC ρ t d) : fields p.layouts t = none := by
  cases d with
  | base d n =>
    obtain ⟨ps, rfl⟩ := (show ∃ ps, t = .ctor d n ps by simpa [satTermC] using sat)
    simpa [unshaped, fields] using ok
  | product k ps =>
    obtain ⟨_, rfl, _⟩ := (satTermC_product ..).mp sat
    cases k with
    | list => rfl
    | ctor => simpa [unshaped, TermHead.pack, fields] using ok
  | eqConst u =>
    simp only [satTermC] at sat
    simpa [sat, unshaped] using ok
  | _ => contradiction

def identityOn (p : GroupRelation) (cs : List Constraint) (xs : List VarId) : Bool :=
  p.aspects.any fun k => match k with
    | .exact => true
    | .fieldOrSelf _ => xs.all fun v => cs.any fun c => match c with
      | .termSat u d => u == v && p.unshaped d
      | _ => false
    | _ => false

theorem identityOn_sound {p : GroupRelation} {cs : List Constraint} {ρ : Env} {xs : List VarId}
    (h : satCore ρ cs) (identity : p.identityOn cs xs) {x y : VarId} (hx : x ∈ xs) (hy : y ∈ xs)
    (ok : p.test (ρ.tVal x) (ρ.tVal y)) : ρ.tVal x = ρ.tVal y := by
  obtain ⟨k, hk, he⟩ := List.any_eq_true.mp identity
  have test := List.all_eq_true.mp ok k hk
  cases k with
  | exact => simpa [read, agrees, compatDimList, compatDimTerm] using test
  | fieldOrSelf =>
    have outside (v : VarId) (hv : v ∈ xs) : fields p.layouts (ρ.tVal v) = none := by
      obtain ⟨c, hc, guard⟩ := List.any_eq_true.mp (List.all_eq_true.mp he v hv)
      cases c <;> try contradiction
      simp at guard
      obtain ⟨rfl, hd⟩ := guard
      exact unshaped_sound hd (h _ hc)
    simpa [read, agrees, compatDimList, compatDimTerm, outside x hx, outside y hy] using test
  | _ => contradiction

/-- Derive equalities within each comparison row. Known groups can name their
    members even when their types are still unknown. -/
def rowEqualities (p : GroupRelation) (cs : List Constraint) (vs : List VarId) : List Constraint :=
  if p.identityOn cs vs then
    match vs with
    | [] => []
    | x :: xs => xs.map (.termEq x ·)
  else []

def equalities (cs : List Constraint) : Constraint → List Constraint
  | .relate p refs =>
    ((RelationEvidence.rows? cs p refs).getD []).flatMap (p.rowEqualities cs)
  | _ => []

theorem equalities_sound {cs : List Constraint} {ρ : Env} (h : satCore ρ cs)
    (c : Constraint) (hc : c ∈ cs) : satCore ρ (equalities cs c) := by
  cases c <;> try exact fun _ h => False.elim (List.not_mem_nil h)
  rename_i p refs
  cases found : RelationEvidence.rows? cs p refs with
  | none => simp [equalities, found, satCore]
  | some rows =>
    simp only [satCore, equalities, found, Option.getD_some, List.forall_mem_flatMap]
    intro vs hv
    have ok := (RelationEvidence.rows_iff h found).mp (h _ hc) vs hv
    unfold rowEqualities
    split
    · rename_i ident
      cases vs with
      | nil => simp
      | cons x xs =>
        simp only [List.map_cons] at ok
        simp only [List.forall_mem_map, satConstraint]
        exact fun y hy => identityOn_sound h ident (by simp) (by simp [hy])
          (against_first ok _ (List.mem_map_of_mem hy))
    · simp

#print axioms equalities_sound
#print axioms of_constant

end Essence.GroupRelation
