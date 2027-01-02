module

public import Essence.Constraints.Calls
public import Essence.Constraints.Tuples
public import Essence.Unify.Projection
public import Essence.Unify.Refine

/-! Equality evidence for observations, under one source assignment. -/

public section

namespace Essence

/-- Check whether `core` forces `v₁ = v₂` either via `.termEq` closure or by pinning both
    variables to the exact same concrete constant `Term`. -/
def coreForcesEq (core : List Constraint) (v₁ v₂ : VarId) : Bool :=
  if coreImpliesTermEq core v₁ v₂ then true
  else
    match lookupPortDomain core v₁, lookupPortDomain core v₂ with
    | .eqConst t₁, .eqConst t₂ => t₁ == t₂
    | _, _ => false

theorem coreForcesEq_sound (ρ : Env) (core : List Constraint) (v₁ v₂ : VarId)
    (h : coreForcesEq core v₁ v₂ = true) (hsat : satCore ρ core) :
    ρ.tVal v₁ = ρ.tVal v₂ := by
  unfold coreForcesEq at h
  split at h
  · rename_i himp; exact coreImpliesTermEq_sound ρ core v₁ v₂ himp hsat
  · have hd1 := lookupPortDomain_sound ρ core v₁ hsat
    have hd2 := lookupPortDomain_sound ρ core v₂ hsat
    cases h1 : lookupPortDomain core v₁ <;> rw [h1] at h hd1
    all_goals try cases h
    cases h2 : lookupPortDomain core v₂ <;> rw [h2] at h hd2
    all_goals try cases h
    have heq := _root_.beq_iff_eq.mp h
    simp only [satTermC] at hd1 hd2
    rw [hd1, hd2, heq]

namespace BoundaryContract

/-- A contradiction after adjoining the complement certifies the original
    integer relation. The same difference closure handles transitive bounds. -/
private def complement (a b : IntExpr) : IntCmp → Constraint
  | .eq => .intRel .ne a b
  | .ne => .intRel .eq a b
  | .le => .intRel .lt b a
  | .lt => .intRel .le b a

def forcesInt (core : List Constraint) (cmp : IntCmp) (a b : IntExpr) : Bool :=
  let cs := complement a b cmp :: core
  checkCoreContradiction cs (closeDiffEdges (extractDiffEdges cs))

theorem forcesInt_sound (core : List Constraint) (ρ : Env) (hs : satCore ρ core)
    (cmp : IntCmp) (a b : IntExpr) (h : forcesInt core cmp a b) :
    satConstraint ρ (.intRel cmp a b) := by
  apply Classical.byContradiction
  intro hn
  have hc : satConstraint ρ (complement a b cmp) := by
    cases cmp <;> simp [satConstraint, IntCmp.eval, complement] at hn ⊢ <;> omega
  have hall : satCore ρ (complement a b cmp :: core) := by
    intro c hmem
    rcases List.mem_cons.mp hmem with rfl | hp
    · exact hc
    · exact hs c hp
  unfold forcesInt at h
  rw [checkCoreContradiction_sound _ _ hall] at h
  contradiction

/-- Read the joint domain of each binding while retaining the source atoms
    for direct lookup. No assignment or oracle argument is changed. -/
def assumptions (a : BoundaryContract) : List Constraint :=
  let cs := a.formula.core
  match mergeTermSats (unpackCore cs) with
  | none => cs
  | some merged =>
    let facts := refineCoreWithDoms merged
    facts ++ dedupAdd facts cs

theorem assumptions_iff (a : BoundaryContract) (ρ : Env) :
    satCore ρ a.assumptions ↔ satCore ρ a.formula.core := by
  unfold assumptions
  dsimp only
  split
  · rfl
  · rename_i eq
    rw [satCore_dedupAdd, satCore_refineCoreWithDoms]
    have merge := mergeTermSats_spec ρ (unpackCore a.formula.core)
    rw [eq, satCore_unpackCore] at merge
    exact ⟨And.right, fun h => ⟨merge.mp h, h⟩⟩

#print axioms assumptions_iff

/-- Compare each argument under the same valuation. Length and order matter. -/
theorem same_values {α β : Type} {test : α → α → Bool} {xs ys : List α} (read : α → β)
    (sound : ∀ x y, test x y = true → read x = read y) (h : xs.isEqv ys test) :
    xs.map read = ys.map read := by
  induction xs generalizing ys with
  | nil => cases ys <;> first | rfl | contradiction
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      rw [List.isEqv_cons_cons, Bool.and_eq_true] at h
      simp only [List.map_cons, sound x y h.1, ih h.2]

def sameInt (cs : List Constraint) (x y : IntExpr) : Bool :=
  x.simplify == y.simplify || (forcesInt cs .le x y && forcesInt cs .le y x)

theorem sameInt_sound {ρ : Env} {cs : List Constraint} (h : satCore ρ cs)
    (x y : IntExpr) (eq : sameInt cs x y) : x.eval ρ.iVal = y.eval ρ.iVal := by
  simp only [sameInt, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at eq
  rcases eq with eq | ⟨le, ge⟩
  · rw [← IntExpr.eval_simplify ρ.iVal x, ← IntExpr.eval_simplify ρ.iVal y, eq]
  · exact Int.le_antisymm (forcesInt_sound _ _ h _ _ _ le) (forcesInt_sound _ _ h _ _ _ ge)

def sameRange (cs : List Constraint) (x y : VarId) : Bool :=
  Equations.linked (rangeEquations cs) x y ||
    let groups := rangeTuples cs
    groups.any fun (r, xs) =>
      r == x && groups.any fun (s, ys) => s == y && xs.isEqv ys (coreForcesEq cs)

theorem sameRange_sound {ρ : Env} {cs : List Constraint} (h : satCore ρ cs)
    (x y : VarId) (eq : sameRange cs x y) : ρ.rVal x = ρ.rVal y := by
  simp only [sameRange, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at eq
  rcases eq with eq | ⟨⟨r,xs⟩, hx, rfl, ⟨s,ys⟩, hy, rfl, ok⟩
  · exact rangeEquations_sound ρ cs h _ _ eq
  · rw [rangeTuples_sound h hx, rangeTuples_sound h hy]
    exact same_values ρ.tVal (fun _ _ e => coreForcesEq_sound ρ cs _ _ e h) ok

def sameCall (cs : List Constraint) (p q : OpaquePred) : Bool :=
  p.id == q.id && p.termDeps.isEqv q.termDeps (coreForcesEq cs) &&
    p.intDeps.isEqv q.intDeps (sameInt cs) && p.rangeDeps.isEqv q.rangeDeps (sameRange cs)

theorem sameCall_sound {ρ : Env} {cs : List Constraint} (h : satCore ρ cs)
    {p q : OpaquePred} (eq : sameCall cs p q) : p.call ρ = q.call ρ := by
  simp only [sameCall, Bool.and_eq_true, beq_iff_eq] at eq
  exact Prod.ext eq.1.1.1 (Prod.ext
    (same_values ρ.tVal (fun _ _ e => coreForcesEq_sound ρ cs _ _ e h) eq.1.1.2)
    (Prod.ext (same_values (fun x : IntExpr => x.eval ρ.iVal) (sameInt_sound h) eq.1.2)
      (same_values ρ.rVal (sameRange_sound h) eq.2)))

/-- Open calls use the proposed witness's names. Keep the entire argument
    tuple when no source request is proved to have the same value. -/
def unmatched (a t : BoundaryContract) : List OpaquePred :=
  let facts := a.assumptions
  t.formula.opaques.filter fun p => !a.formula.opaques.any (sameCall facts p)

def requiring (a : BoundaryContract) (ps : List OpaquePred) : BoundaryContract :=
  { a with formula.opaques := a.formula.opaques ++ ps }

theorem requiring_empty (a : BoundaryContract) : a.requiring [] = a := by
  simp [requiring]

/-- An open obligation strengthens the premise. It never makes the verifier
    succeed unconditionally. The opaque oracle is still arbitrary. -/
theorem requiring_entails {a t : BoundaryContract}
    (terms : a.terms = t.terms) (ranges : a.ranges = t.ranges)
    (core : ∀ ρ, satCore ρ a.formula.core → satCore ρ t.formula.core) :
    (a.requiring (a.unmatched t)).Entails t := by
  apply (entails_iff_calls ..).mpr
  intro ρ
  refine ⟨ρ, by simp only [observe, requiring, terms, ranges], fun hs => ⟨core ρ hs, ?_⟩⟩
  intro q hq
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
  apply List.mem_map.mpr
  by_cases known : a.formula.opaques.any (sameCall a.assumptions p)
  · obtain ⟨p', hp', eq⟩ := List.any_eq_true.mp known
    exact ⟨p', List.mem_append_left _ hp', (sameCall_sound ((assumptions_iff a ρ).mpr hs) eq).symm⟩
  · exact ⟨p, List.mem_append_right _ (List.mem_filter.mpr ⟨hp, by simp [known]⟩), rfl⟩

#print axioms requiring_entails
#print axioms sameCall_sound

end BoundaryContract
end Essence
