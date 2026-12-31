module

public import Essence.Constraints.Groups

/-! Compatibility of partial observations means they can be combined.
    Coordinate zero records the tuple length so rank conflicts remain visible. -/

@[expose] public section

namespace Essence.GroupRelation

private def consistent (x y : Option Term) : Prop :=
  ∀ a, x = some a → ∀ b, y = some b → a = b

def known (t : Term) := if t = Term.dynDimAtom then none else some t

private theorem dim_iff (x y : Term) :
    compatDimTerm x y = true ↔ consistent (known x) (known y) := by
  unfold compatDimTerm
  split <;> simp_all [consistent, known, Term.dynDimAtom]

private theorem splitIndex (P : Nat → Prop) :
    (∀ i, P i) ↔ P 0 ∧ ∀ i, P (i+1) :=
  ⟨fun h => ⟨h 0, fun i => h (i+1)⟩, fun h i => Nat.casesOn i h.1 h.2⟩

private theorem dims_iff (xs ys : List Term) :
    compatDimList xs ys = true ↔ xs.length = ys.length ∧
      ∀ i : Nat, consistent (xs[i]?.bind known) (ys[i]?.bind known) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [compatDimList, consistent]
  | cons x xs ih =>
    cases ys with
    | nil => simp [compatDimList]
    | cons y ys =>
      simp only [compatDimList, Bool.and_eq_true, dim_iff, ih, List.length_cons, Nat.succ.injEq]
      rw [splitIndex (fun i => consistent ((x :: xs)[i]?.bind known) ((y :: ys)[i]?.bind known))]
      simp [and_left_comm]

def coordinate : Option (List Term) → Nat → Option Term
  | none, _ => none
  | some xs, 0 => some (Term.intAtom xs.length)
  | some xs, i+1 => xs[i]?.bind known

private theorem agrees_iff (x y : Option (List Term)) :
    agrees x y = true ↔ ∀ i, consistent (coordinate x i) (coordinate y i) := by
  cases x <;> cases y <;> simp [agrees, coordinate, consistent, dims_iff]
  refine Iff.trans ?_ (splitIndex _).symm
  simp [Term.intAtom, Int.ofNat_inj]

def atIndex (p : GroupRelation) (k : Aspect) (i : Nat) (x : Term) :=
  coordinate (read x (fields p.layouts x) k) i

/-- Keep the first known value on each coordinate and leave all others open. -/
def joint (p : GroupRelation) (xs : List Term) (k : Aspect) (i : Nat) :=
  (xs.filterMap (p.atIndex k i)).head?

def Extends (p : GroupRelation) (xs : List Term) (w : Aspect → Nat → Option Term) : Prop :=
  ∀ k ∈ p.aspects, ∀ i x, x ∈ xs → ∀ v, p.atIndex k i x = some v → w k i = some v

/-- The directed requirement to supply an optional field is distinct from
    compatibility on the intersection of the known coordinates. -/
theorem joint_iff (p : GroupRelation) (all : p.scope = .pairs)
    (symmetric : ∀ f, .whenSet f ∉ p.aspects) (xs : List Term) :
    p.check xs = true ↔ p.Extends xs (p.joint xs) := by
  have cmp (x y : Term) : p.test x y = true ↔
      ∀ k ∈ p.aspects, ∀ i, consistent (p.atIndex k i x) (p.atIndex k i y) := by
    simp only [test, List.all_eq_true]
    apply forall_congr' fun k => forall_congr' fun hk => ?_
    cases k <;> first | exact agrees_iff _ _ | exact False.elim (symmetric _ hk)
  rw [pairs_iff _ all]
  constructor
  · intro h k hk i x hx v hv
    have eq : (xs.filterMap (p.atIndex k i)).Pairwise Eq :=
      List.pairwise_filterMap.mpr (h.imp fun e => (cmp _ _).mp e k hk i)
    have mem := List.mem_filterMap.mpr ⟨x, hx, hv⟩
    unfold joint
    generalize xs.filterMap (p.atIndex k i) = vs at mem eq ⊢
    cases vs with
    | nil => contradiction
    | cons a vs =>
      have same := (List.mem_cons.mp mem).elim Eq.symm ((List.pairwise_cons.mp eq).1 v)
      simp [same]
  · intro h
    apply List.pairwise_of_forall_mem_list
    intro x hx y hy
    exact (cmp x y).mpr fun k hk i a ha b hb =>
      Option.some.inj ((h k hk i x hx a ha).symm.trans (h k hk i y hy b hb))

#print axioms joint_iff

end Essence.GroupRelation
