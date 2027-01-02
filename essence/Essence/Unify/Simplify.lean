module

public import Essence.Term.Semantics
public import Essence.Term.Equality

/-! Normalize nested conjunctions, alternatives and binders without changing satisfaction. -/

@[expose] public section

namespace Essence

theorem satTermCAll_iff_forall (ρ : Env) (t : Term) (cs : List TermConstraint) :
    satTermCAll ρ t cs ↔ ∀ c ∈ cs, satTermC ρ t c := by
  induction cs with
  | nil => simp [satTermCAll]
  | cons x xs ih =>
      simp only [satTermCAll, List.mem_cons, forall_eq_or_imp, ih]

theorem satTermCAny_iff_exists (ρ : Env) (t : Term) (cs : List TermConstraint) :
    satTermCAny ρ t cs ↔ ∃ c ∈ cs, satTermC ρ t c := by
  induction cs with
  | nil => simp [satTermCAny]
  | cons x xs ih =>
      simp only [satTermCAny, List.mem_cons, exists_eq_or_imp, ih]

def flattenAllOf : List TermConstraint → List TermConstraint
  | [] => []
  | .any :: cs => flattenAllOf cs
  | .allOf inner :: cs => inner ++ flattenAllOf cs
  | c :: cs => c :: flattenAllOf cs

theorem satTermCAll_append (ρ : Env) (t : Term) (a b : List TermConstraint) :
    satTermCAll ρ t (a ++ b) ↔ satTermCAll ρ t a ∧ satTermCAll ρ t b := by
  simp only [satTermCAll_iff_forall, List.mem_append]
  exact ⟨fun h => ⟨fun x hx => h x (Or.inl hx), fun x hx => h x (Or.inr hx)⟩,
         fun ⟨h1, h2⟩ x hx => hx.elim (h1 x) (h2 x)⟩

theorem satTermCAll_flattenAllOf (ρ : Env) (t : Term) (cs : List TermConstraint) :
    satTermCAll ρ t (flattenAllOf cs) ↔ satTermCAll ρ t cs := by
  induction cs with
  | nil => simp [flattenAllOf]
  | cons c rest ih =>
      cases c with
      | any => simp [flattenAllOf, satTermCAll, satTermC, ih]
      | allOf inner =>
          simp only [flattenAllOf, satTermCAll_append, satTermCAll, satTermC, ih]
      | eqConst _ | base _ _ | test _ | product _ _ | listOf _ _ | intVal _ | var _ _ | anyOf _ =>
          simp only [flattenAllOf, satTermCAll, ih]

def flattenAnyOf : List TermConstraint → List TermConstraint
  | [] => []
  | .anyOf inner :: cs => inner ++ flattenAnyOf cs
  | c :: cs => c :: flattenAnyOf cs

theorem satTermCAny_append (ρ : Env) (t : Term) (a b : List TermConstraint) :
    satTermCAny ρ t (a ++ b) ↔ satTermCAny ρ t a ∨ satTermCAny ρ t b := by
  simp only [satTermCAny_iff_exists, List.mem_append]
  exact ⟨fun ⟨x, hx, hs⟩ => hx.elim (fun ha => Or.inl ⟨x, ha, hs⟩) (fun hb => Or.inr ⟨x, hb, hs⟩),
         fun h => h.elim (fun ⟨x, ha, hs⟩ => ⟨x, Or.inl ha, hs⟩) (fun ⟨x, hb, hs⟩ => ⟨x, Or.inr hb, hs⟩)⟩

theorem satTermCAny_flattenAnyOf (ρ : Env) (t : Term) (cs : List TermConstraint) :
    satTermCAny ρ t (flattenAnyOf cs) ↔ satTermCAny ρ t cs := by
  induction cs with
  | nil => simp [flattenAnyOf]
  | cons c rest ih =>
      cases c with
      | anyOf inner =>
          simp only [flattenAnyOf, satTermCAny_append, satTermCAny, satTermC, ih]
      | any | eqConst _ | base _ _ | test _ | product _ _ | listOf _ _ | intVal _ | var _ _ | allOf _ =>
          simp only [flattenAnyOf, satTermCAny, ih]

def mkAllOf (cs : List TermConstraint) : TermConstraint :=
  match (flattenAllOf cs).eraseDups with
  | []  => .any
  | [c] => c
  | ds  => .allOf ds

theorem satTermC_mkAllOf (ρ : Env) (t : Term) (cs : List TermConstraint) :
    satTermC ρ t (mkAllOf cs) ↔ satTermCAll ρ t cs := by
  have hdd : satTermCAll ρ t (flattenAllOf cs).eraseDups ↔ satTermCAll ρ t cs := by
    rw [← satTermCAll_flattenAllOf ρ t cs]
    simp only [satTermCAll_iff_forall, List.mem_eraseDups]
  simp only [mkAllOf]
  cases h : (flattenAllOf cs).eraseDups with
  | nil => rw [h] at hdd; simpa [satTermC, satTermCAll] using hdd
  | cons c rest =>
      cases rest with
      | nil => rw [h] at hdd; simpa [satTermCAll] using hdd
      | cons c2 rest2 => rw [h] at hdd; simpa [satTermC] using hdd

def mkAnyOf (cs : List TermConstraint) : Option TermConstraint :=
  match (flattenAnyOf cs).eraseDups with
  | []  => none
  | [c] => some c
  | ds  => some (.anyOf ds)

theorem satTermC_mkAnyOf (ρ : Env) (t : Term) (cs : List TermConstraint) :
    satTermCAny ρ t cs ↔
    match mkAnyOf cs with
    | some m => satTermC ρ t m
    | none   => False := by
  have hdd : satTermCAny ρ t cs ↔ satTermCAny ρ t (flattenAnyOf cs).eraseDups := by
    rw [← satTermCAny_flattenAnyOf ρ t cs]
    simp only [satTermCAny_iff_exists, List.mem_eraseDups]
  simp only [mkAnyOf]
  cases h : (flattenAnyOf cs).eraseDups with
  | nil => rw [h] at hdd; simpa [satTermCAny] using hdd
  | cons c rest =>
      cases rest with
      | nil => rw [h] at hdd; simpa [satTermCAny] using hdd
      | cons c2 rest2 => rw [h] at hdd; simpa [satTermC] using hdd

/- Structural idempotent normalizer for `TermConstraint`: collapses duplicate
   `.var` binders, flattens & deduplicates `.allOf`/`.anyOf`, and simplifies `IntExpr`. -/
mutual
def simplifyTC : TermConstraint → TermConstraint
  | .any => .any
  | .eqConst t => .eqConst t
  | .base d n => .base d n
  | .test g => .test g
  | .product k pcs => .product k (simplifyTCList pcs)
  | .listOf e len? => .listOf (simplifyTC e) (len?.map IntExpr.simplify)
  | .intVal e => .intVal e.simplify
  | .var v inner =>
      match simplifyTC inner with
      | .var v₂ inner₂ => if v == v₂ then .var v inner₂ else .var v (.var v₂ inner₂)
      | other => .var v other
  | .allOf cs => mkAllOf (simplifyTCList cs)
  | .anyOf cs =>
      match (flattenAnyOf (simplifyTCList cs)).eraseDups with
      | [c] => c
      | ds  => .anyOf ds

def simplifyTCList : List TermConstraint → List TermConstraint
  | [] => []
  | c :: cs => simplifyTC c :: simplifyTCList cs
end

mutual
theorem satTermC_simplifyTC (ρ : Env) :
    ∀ (t : Term) (c : TermConstraint), satTermC ρ t (simplifyTC c) ↔ satTermC ρ t c
  | _, .any => Iff.rfl
  | _, .eqConst _ => Iff.rfl
  | _, .base _ _ | _, .test _ => Iff.rfl
  | t, .product k pcs => by
      simp only [simplifyTC, satTermC_product, satTermCParams_simplifyTCList ρ _ pcs]
  | t, .listOf e len? => by
      cases t with
      | list ts =>
          cases len? with
          | none =>
              simp only [simplifyTC, Option.map_none, satTermC, satTermCListOf_simplifyTC ρ ts e]
          | some le =>
              simp only [simplifyTC, Option.map_some, satTermC, satTermCListOf_simplifyTC ρ ts e,
                IntExpr.eval_simplify]
      | atom _ | ctor _ _ _ | dict _ | affine _ | intSet _ => simp [simplifyTC, satTermC]
  | t, .intVal e => by simp only [simplifyTC, satTermC, IntExpr.eval_simplify]
  | t, .var v inner => by
      have ih := satTermC_simplifyTC ρ t inner
      simp only [simplifyTC]
      cases hs : simplifyTC inner with
      | var v₂ inner₂ =>
          rw [hs] at ih
          by_cases heq : v == v₂
          · have hv : v = v₂ := _root_.beq_iff_eq.mp heq
            subst hv
            simp only [heq, ↓reduceIte, satTermC] at ih ⊢
            exact ⟨fun ⟨h1, h2⟩ => ⟨h1, ih.mp ⟨h1, h2⟩⟩,
                   fun ⟨h1, h2⟩ => ⟨h1, (ih.mpr h2).2⟩⟩
          · simp only [heq, Bool.false_eq_true, ↓reduceIte, satTermC] at ih ⊢
            exact ⟨fun ⟨h1, h2⟩ => ⟨h1, ih.mp h2⟩, fun ⟨h1, h2⟩ => ⟨h1, ih.mpr h2⟩⟩
      | any | eqConst _ | base _ _ | test _ | product _ _ | listOf _ _ | intVal _ | allOf _ | anyOf _ =>
          rw [hs] at ih
          simp only [satTermC] at ih ⊢
          exact ⟨fun ⟨h1, h2⟩ => ⟨h1, ih.mp h2⟩, fun ⟨h1, h2⟩ => ⟨h1, ih.mpr h2⟩⟩
  | t, .allOf cs => by
      simp only [simplifyTC, satTermC_mkAllOf, satTermC]
      exact satTermCAll_simplifyTCList ρ t cs
  | t, .anyOf cs => by
      have hdd : satTermCAny ρ t (flattenAnyOf (simplifyTCList cs)).eraseDups ↔ satTermCAny ρ t cs := by
        calc satTermCAny ρ t (flattenAnyOf (simplifyTCList cs)).eraseDups
          _ ↔ satTermCAny ρ t (flattenAnyOf (simplifyTCList cs)) := by
                simp only [satTermCAny_iff_exists, List.mem_eraseDups]
          _ ↔ satTermCAny ρ t (simplifyTCList cs) := satTermCAny_flattenAnyOf ρ t _
          _ ↔ satTermCAny ρ t cs := satTermCAny_simplifyTCList ρ t cs
      simp only [simplifyTC, satTermC]
      cases h : (flattenAnyOf (simplifyTCList cs)).eraseDups with
      | nil => rw [h] at hdd; simpa [satTermC, satTermCAny] using hdd
      | cons c rest =>
          cases rest with
          | nil => rw [h] at hdd; simpa [satTermCAny] using hdd
          | cons c2 rest2 => rw [h] at hdd; simpa [satTermC] using hdd

theorem satTermCParams_simplifyTCList (ρ : Env) :
    ∀ (ts : List Term) (pcs : List TermConstraint),
      satTermCParams ρ ts (simplifyTCList pcs) ↔ satTermCParams ρ ts pcs
  | [], [] => by simp [simplifyTCList, satTermCParams]
  | t :: ts, p :: pcs => by
      simp only [simplifyTCList, satTermCParams, satTermC_simplifyTC ρ t p,
        satTermCParams_simplifyTCList ρ ts pcs]
  | [], _ :: _ => by simp [simplifyTCList, satTermCParams]
  | _ :: _, [] => by simp [simplifyTCList, satTermCParams]

theorem satTermCListOf_simplifyTC (ρ : Env) :
    ∀ (ts : List Term) (e : TermConstraint),
      satTermCListOf ρ ts (simplifyTC e) ↔ satTermCListOf ρ ts e
  | [], _ => by simp [satTermCListOf]
  | t :: ts, e => by
      simp only [satTermCListOf, satTermC_simplifyTC ρ t e, satTermCListOf_simplifyTC ρ ts e]

theorem satTermCAll_simplifyTCList (ρ : Env) (t : Term) :
    ∀ (cs : List TermConstraint),
      satTermCAll ρ t (simplifyTCList cs) ↔ satTermCAll ρ t cs
  | [] => by simp [simplifyTCList, satTermCAll]
  | c :: cs => by
      simp only [simplifyTCList, satTermCAll, satTermC_simplifyTC ρ t c,
        satTermCAll_simplifyTCList ρ t cs]

theorem satTermCAny_simplifyTCList (ρ : Env) (t : Term) :
    ∀ (cs : List TermConstraint),
      satTermCAny ρ t (simplifyTCList cs) ↔ satTermCAny ρ t cs
  | [] => by simp [simplifyTCList, satTermCAny]
  | c :: cs => by
      simp only [simplifyTCList, satTermCAny, satTermC_simplifyTC ρ t c,
        satTermCAny_simplifyTCList ρ t cs]
end

end Essence
