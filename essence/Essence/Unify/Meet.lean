import Essence.Constraints.Boundary

/-!
# MLIR Essence — Boundary Equivalence & Certified `TermConstraint` Meet (`Unify/Meet.lean`)

Boundary-level equivalence (`Env.agreeOnExt`, `Formula.ExtEquiv`), structural `TermConstraint`
simplification (`simplifyTC`), and certified lattice meet (`meetTermC`, `meetTermC_spec`).
-/

namespace Essence

-- ============================================================================
-- 1. Boundary-Level Equivalence (`ExistsAccepts`, `AllReject`, `ExtEquiv`)
-- ============================================================================

theorem Env.setT_self_eq (ρ : Env) (v : VarId) (t : Term) (h : ρ.tVal v = t) :
    ρ.setT v t = ρ := by
  cases ρ with
  | mk tv iv rv =>
      simp only [Env.setT, Env.mk.injEq, and_true]
      funext x
      by_cases hx : x == v
      · have heq : x = v := _root_.beq_iff_eq.mp hx
        subst heq; simp only [beq_self_eq_true, ↓reduceIte]; exact h.symm
      · simp [hx]

theorem Env.setI_self_eq (ρ : Env) (v : VarId) (k : Int) (h : ρ.iVal v = k) :
    ρ.setI v k = ρ := by
  cases ρ with
  | mk tv iv rv =>
      simp only [Env.setI, Env.mk.injEq, true_and, and_true]
      funext x
      by_cases hx : x == v
      · have heq : x = v := _root_.beq_iff_eq.mp hx
        subst heq; simp only [beq_self_eq_true, ↓reduceIte]; exact h.symm
      · simp [hx]

theorem Env.setR_self_eq (ρ : Env) (r : VarId) (ts : List Term) (h : ρ.rVal r = ts) :
    ρ.setR r ts = ρ := by
  cases ρ with
  | mk tv iv rv =>
      simp only [Env.setR, Env.mk.injEq, true_and]
      funext x
      by_cases hx : x == r
      · have heq : x = r := _root_.beq_iff_eq.mp hx
        subst heq; simp only [beq_self_eq_true, ↓reduceIte]; exact h.symm
      · simp [hx]

theorem Formula.ExtEquiv.refl (ext : ExtVars) (Φ : Formula) : Formula.ExtEquiv ext Φ Φ :=
  ⟨fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩

theorem Formula.ExtEquiv.symm {ext : ExtVars} {Φ₁ Φ₂ : Formula}
    (h : Formula.ExtEquiv ext Φ₁ Φ₂) : Formula.ExtEquiv ext Φ₂ Φ₁ :=
  ⟨fun 𝒪 ρ => (h.1 𝒪 ρ).symm, fun 𝒪 ρ => (h.2 𝒪 ρ).symm⟩

theorem Formula.ExtEquiv.trans {ext : ExtVars} {Φ₁ Φ₂ Φ₃ : Formula}
    (h₁ : Formula.ExtEquiv ext Φ₁ Φ₂) (h₂ : Formula.ExtEquiv ext Φ₂ Φ₃) :
    Formula.ExtEquiv ext Φ₁ Φ₃ :=
  ⟨fun 𝒪 ρ => (h₁.1 𝒪 ρ).trans (h₂.1 𝒪 ρ), fun 𝒪 ρ => (h₁.2 𝒪 ρ).trans (h₂.2 𝒪 ρ)⟩

theorem Formula.ExtEquiv.of_satCore_iff {ext : ExtVars} {Φ₁ Φ₂ : Formula}
    (hcore : ∀ ρ, satCore ρ Φ₁.core ↔ satCore ρ Φ₂.core)
    (hop : Φ₁.opaques = Φ₂.opaques) :
    Formula.ExtEquiv ext Φ₁ Φ₂ := by
  constructor
  · intro 𝒪 ρ_ext
    refine exists_congr fun ρ => and_congr_right fun _ => ?_
    simp only [Formula.Accepts, hcore ρ, hop]
  · intro 𝒪 ρ_ext
    refine forall_congr' fun ρ => imp_congr_right fun _ => ?_
    simp only [Formula.Rejects, hcore ρ, hop]

theorem Formula.ExtEquiv.addImplied {ext : ExtVars} {Φ : Formula} {extra : List Constraint}
    (himp : ∀ ρ, satCore ρ Φ.core → ∀ c ∈ extra, satConstraint ρ c) :
    Formula.ExtEquiv ext Φ ⟨Φ.core ++ extra, Φ.opaques⟩ := by
  refine Formula.ExtEquiv.of_satCore_iff ?_ rfl
  intro ρ
  simp only [satCore, List.mem_append]
  constructor
  · intro h c hc
    cases hc with
    | inl h1 => exact h c h1
    | inr h2 => exact himp ρ h c h2
  · intro h c hc
    exact h c (Or.inl hc)

/-- Exactness of eliminating an internal `TermVar` equality `src = dst` (`src ∉ ext.tVars`). -/
theorem Formula.ExtEquiv.elimTermEq {ext : ExtVars} {Φ : Formula} {src dst : VarId}
    (hmem : Constraint.termEq src dst ∈ Φ.core) (hnm : src ∉ ext.tVars) :
    Formula.ExtEquiv ext Φ (Φ.substT src dst) := by
  constructor
  · intro 𝒪 ρ_ext
    constructor
    · rintro ⟨ρ, hag, hacc⟩
      have heq : ρ.tVal src = ρ.tVal dst := hacc.1 _ hmem
      refine ⟨ρ, hag, (Formula.accepts_substT src dst 𝒪 ρ Φ).mpr ?_⟩
      rwa [Env.setT_self_eq ρ src (ρ.tVal dst) heq]
    · rintro ⟨ρ, hag, hacc⟩
      refine ⟨ρ.setT src (ρ.tVal dst), Env.agreeOnExt_setT_not_mem hag hnm, ?_⟩
      exact (Formula.accepts_substT src dst 𝒪 ρ Φ).mp hacc
  · intro 𝒪 ρ_ext
    constructor
    · intro hall ρ hag
      have hrej := hall (ρ.setT src (ρ.tVal dst)) (Env.agreeOnExt_setT_not_mem hag hnm)
      exact (Formula.rejects_substT src dst 𝒪 ρ Φ).mpr hrej
    · intro hall ρ hag
      by_cases heq : ρ.tVal src = ρ.tVal dst
      · have hrej := (Formula.rejects_substT src dst 𝒪 ρ Φ).mp (hall ρ hag)
        rwa [Env.setT_self_eq ρ src (ρ.tVal dst) heq] at hrej
      · left
        intro hsat
        exact heq (hsat _ hmem)

/-- Exactness of eliminating an internal `RangeVar` equality `src = dst` (`src ∉ ext.rVars`). -/
theorem Formula.ExtEquiv.elimRangeEq {ext : ExtVars} {Φ : Formula} {src dst : VarId}
    (hmem : Constraint.rangeEq src dst ∈ Φ.core) (hnm : src ∉ ext.rVars) :
    Formula.ExtEquiv ext Φ (Φ.substR src dst) := by
  constructor
  · intro 𝒪 ρ_ext
    constructor
    · rintro ⟨ρ, hag, hacc⟩
      have heq : ρ.rVal src = ρ.rVal dst := hacc.1 _ hmem
      refine ⟨ρ, hag, (Formula.accepts_substR src dst 𝒪 ρ Φ).mpr ?_⟩
      rwa [Env.setR_self_eq ρ src (ρ.rVal dst) heq]
    · rintro ⟨ρ, hag, hacc⟩
      refine ⟨ρ.setR src (ρ.rVal dst), Env.agreeOnExt_setR_not_mem hag hnm, ?_⟩
      exact (Formula.accepts_substR src dst 𝒪 ρ Φ).mp hacc
  · intro 𝒪 ρ_ext
    constructor
    · intro hall ρ hag
      have hrej := hall (ρ.setR src (ρ.rVal dst)) (Env.agreeOnExt_setR_not_mem hag hnm)
      exact (Formula.rejects_substR src dst 𝒪 ρ Φ).mpr hrej
    · intro hall ρ hag
      by_cases heq : ρ.rVal src = ρ.rVal dst
      · have hrej := (Formula.rejects_substR src dst 𝒪 ρ Φ).mp (hall ρ hag)
        rwa [Env.setR_self_eq ρ src (ρ.rVal dst) heq] at hrej
      · left
        intro hsat
        exact heq (hsat _ hmem)

/-- Exactness of eliminating an internal `IntVar` equality `src = repl` (`src ∉ ext.iVars`). -/
theorem Formula.ExtEquiv.elimIntEq {ext : ExtVars} {Φ : Formula} {src : VarId} {repl : IntExpr}
    (hmem : Constraint.intRel .eq (.var src) repl ∈ Φ.core) (hnm : src ∉ ext.iVars) :
    Formula.ExtEquiv ext Φ (Φ.substI src repl) := by
  constructor
  · intro 𝒪 ρ_ext
    constructor
    · rintro ⟨ρ, hag, hacc⟩
      have heq : ρ.iVal src = repl.eval ρ.iVal := hacc.1 _ hmem
      refine ⟨ρ, hag, (Formula.accepts_substI src repl 𝒪 ρ Φ).mpr ?_⟩
      rwa [Env.setI_self_eq ρ src (repl.eval ρ.iVal) heq]
    · rintro ⟨ρ, hag, hacc⟩
      refine ⟨ρ.setI src (repl.eval ρ.iVal), Env.agreeOnExt_setI_not_mem hag hnm, ?_⟩
      exact (Formula.accepts_substI src repl 𝒪 ρ Φ).mp hacc
  · intro 𝒪 ρ_ext
    constructor
    · intro hall ρ hag
      have hrej := hall (ρ.setI src (repl.eval ρ.iVal)) (Env.agreeOnExt_setI_not_mem hag hnm)
      exact (Formula.rejects_substI src repl 𝒪 ρ Φ).mpr hrej
    · intro hall ρ hag
      by_cases heq : ρ.iVal src = repl.eval ρ.iVal
      · have hrej := (Formula.rejects_substI src repl 𝒪 ρ Φ).mp (hall ρ hag)
        rwa [Env.setI_self_eq ρ src (repl.eval ρ.iVal) heq] at hrej
      · left
        intro hsat
        exact heq (hsat _ hmem)

theorem Formula.ExtEquiv.elimIntEqRight {ext : ExtVars} {Φ : Formula} {src : VarId} {repl : IntExpr}
    (hmem : Constraint.intRel .eq repl (.var src) ∈ Φ.core) (hnm : src ∉ ext.iVars) :
    Formula.ExtEquiv ext Φ (Φ.substI src repl) := by
  constructor
  · intro 𝒪 ρ_ext
    constructor
    · rintro ⟨ρ, hag, hacc⟩
      have heq : ρ.iVal src = repl.eval ρ.iVal := (hacc.1 _ hmem).symm
      refine ⟨ρ, hag, (Formula.accepts_substI src repl 𝒪 ρ Φ).mpr ?_⟩
      rwa [Env.setI_self_eq ρ src (repl.eval ρ.iVal) heq]
    · rintro ⟨ρ, hag, hacc⟩
      refine ⟨ρ.setI src (repl.eval ρ.iVal), Env.agreeOnExt_setI_not_mem hag hnm, ?_⟩
      exact (Formula.accepts_substI src repl 𝒪 ρ Φ).mp hacc
  · intro 𝒪 ρ_ext
    constructor
    · intro hall ρ hag
      have hrej := hall (ρ.setI src (repl.eval ρ.iVal)) (Env.agreeOnExt_setI_not_mem hag hnm)
      exact (Formula.rejects_substI src repl 𝒪 ρ Φ).mpr hrej
    · intro hall ρ hag
      by_cases heq : ρ.iVal src = repl.eval ρ.iVal
      · have hrej := (Formula.rejects_substI src repl 𝒪 ρ Φ).mp (hall ρ hag)
        rwa [Env.setI_self_eq ρ src (repl.eval ρ.iVal) heq] at hrej
      · left
        intro hsat
        exact heq (hsat _ hmem).symm

-- ============================================================================
-- 2. Structural Parametric Lattice Meet (`meetTermC`) with Proven Exactness
-- ============================================================================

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
      | eqConst _ | base _ _ | test _ | param _ _ _ | listOf _ _ | intVal _ | var _ _ | anyOf _ =>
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
      | any | eqConst _ | base _ _ | test _ | param _ _ _ | listOf _ _ | intVal _ | var _ _ | allOf _ =>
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
  | .param d n pcs => .param d n (simplifyTCList pcs)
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
  | t, .param d n pcs => by
      cases t with
      | ctor d' n' ts =>
          simp only [simplifyTC, satTermC, satTermCParams_simplifyTCList ρ ts pcs]
      | atom _ | list _ | dict _ | affine _ | intSet _ => simp [simplifyTC, satTermC]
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
      | any | eqConst _ | base _ _ | test _ | param _ _ _ | listOf _ _ | intVal _ | allOf _ | anyOf _ =>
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

-- Structural parametric meet on `TermConstraint`, exact on all constructors and
-- polymorphic `anyOf` / `param` / `var` / `eqConst` combinations.
mutual
def meetTermC : TermConstraint → TermConstraint → Option TermConstraint
  | .any, c => some c
  | c, .any => some c
  -- Lift `var` binders outward in canonical lexicographic order (deduping identical vars!)
  | .var v₁ inner₁, .var v₂ inner₂ =>
      if v₁ == v₂ then (meetTermC inner₁ inner₂).map (.var v₁)
      else if v₁ < v₂ then (meetTermC inner₁ (.var v₂ inner₂)).map (.var v₁)
      else (meetTermC (.var v₁ inner₁) inner₂).map (.var v₂)
  | .var v inner, c => (meetTermC inner c).map (.var v)
  | c, .var v inner => (meetTermC c inner).map (.var v)
  -- Distribute `anyOf` and prune contradictory branches
  | .anyOf cs, c => mkAnyOf (meetAnyLeft cs c)
  | c, .anyOf cs => mkAnyOf (meetAnyRight c cs)
  -- Trivial `allOf` cases
  | .allOf [], c => some c
  | c, .allOf [] => some c
  | .allOf [c₁], c₂ => meetTermC c₁ c₂
  | c₁, .allOf [c₂] => meetTermC c₁ c₂
  -- A closed test has no free variables. Constructor tests depend only on the head.
  | .test g, .eqConst t | .eqConst t, .test g =>
      if g.eval t then some (.eqConst t) else none
  | .test g, .base d n | .base d n, .test g =>
      if g.eval (.ctor d n []) then some (.base d n) else none
  | .test g, .param d n cs | .param d n cs, .test g =>
      if g.eval (.ctor d n []) then some (.param d n cs) else none
  | .outside hs, .outside ks => some (.outside (hs ++ ks).eraseDups)
  | .outside _, .listOf e l | .listOf e l, .outside _ => some (.listOf e l)
  | .outside _, .intVal e | .intVal e, .outside _ => some (.intVal e)
  -- Constant vs Constant
  | .eqConst t₁, .eqConst t₂ =>
      if t₁ == t₂ then some (.eqConst t₁) else none
  -- Constant vs Base
  | .eqConst (.ctor d₁ n₁ ts), .base d₂ n₂ =>
      if d₁ == d₂ && n₁ == n₂ then some (.eqConst (.ctor d₁ n₁ ts)) else none
  | .base d₂ n₂, .eqConst (.ctor d₁ n₁ ts) =>
      if d₁ == d₂ && n₁ == n₂ then some (.eqConst (.ctor d₁ n₁ ts)) else none
  | .eqConst (.atom _), .base _ _ => none
  | .eqConst (.list _), .base _ _ => none
  | .eqConst (.dict _), .base _ _ => none
  | .eqConst (.affine _), .base _ _ => none
  | .eqConst (.intSet _), .base _ _ => none
  | .base _ _, .eqConst (.atom _) => none
  | .base _ _, .eqConst (.list _) => none
  | .base _ _, .eqConst (.dict _) => none
  | .base _ _, .eqConst (.affine _) => none
  | .base _ _, .eqConst (.intSet _) => none
  -- Constant vs Param (recursive unification of concrete term against parametric pattern!)
  | .eqConst (.ctor d₁ n₁ ts), .param d₂ n₂ pcs =>
      if d₁ == d₂ && n₁ == n₂ then
        (meetConstParams ts pcs).map (.param d₁ n₁)
      else none
  | .param d₂ n₂ pcs, .eqConst (.ctor d₁ n₁ ts) =>
      if d₁ == d₂ && n₁ == n₂ then
        (meetConstParams ts pcs).map (.param d₁ n₁)
      else none
  | .eqConst (.atom _), .param _ _ _ => none
  | .eqConst (.list _), .param _ _ _ => none
  | .eqConst (.dict _), .param _ _ _ => none
  | .eqConst (.affine _), .param _ _ _ => none
  | .eqConst (.intSet _), .param _ _ _ => none
  | .param _ _ _, .eqConst (.atom _) => none
  | .param _ _ _, .eqConst (.list _) => none
  | .param _ _ _, .eqConst (.dict _) => none
  | .param _ _ _, .eqConst (.affine _) => none
  | .param _ _ _, .eqConst (.intSet _) => none
  -- Constant vs ListOf
  | .eqConst (.list ts), .listOf elemC len? =>
      match meetConstListOf ts elemC with
      | none => none
      | some _ =>
          match len? with
          | none => some (.allOf [.eqConst (.list ts), .listOf elemC none])
          | some (.const k) =>
              if (ts.length : Int) == k then
                some (.allOf [.eqConst (.list ts), .listOf elemC (some (.const k))])
              else none
          | some le => some (.allOf [.eqConst (.list ts), .listOf elemC (some le)])
  | .listOf elemC len?, .eqConst (.list ts) =>
      match meetConstListOf ts elemC with
      | none => none
      | some _ =>
          match len? with
          | none => some (.allOf [.listOf elemC none, .eqConst (.list ts)])
          | some (.const k) =>
              if (ts.length : Int) == k then
                some (.allOf [.listOf elemC (some (.const k)), .eqConst (.list ts)])
              else none
          | some le => some (.allOf [.listOf elemC (some le), .eqConst (.list ts)])
  | .eqConst (.atom _), .listOf _ _ => none
  | .eqConst (.ctor _ _ _), .listOf _ _ => none
  | .eqConst (.dict _), .listOf _ _ => none
  | .eqConst (.affine _), .listOf _ _ => none
  | .eqConst (.intSet _), .listOf _ _ => none
  | .listOf _ _, .eqConst (.atom _) => none
  | .listOf _ _, .eqConst (.ctor _ _ _) => none
  | .listOf _ _, .eqConst (.dict _) => none
  | .listOf _ _, .eqConst (.affine _) => none
  | .listOf _ _, .eqConst (.intSet _) => none
  -- Constant vs IntVal
  | .eqConst (.atom (.int k)), .intVal (.const k₂) =>
      if k == k₂ then some (.eqConst (.atom (.int k))) else none
  | .intVal (.const k₂), .eqConst (.atom (.int k)) =>
      if k == k₂ then some (.eqConst (.atom (.int k))) else none
  | .eqConst (.atom (.int k)), .intVal e =>
      some (.allOf [.eqConst (.atom (.int k)), .intVal e])
  | .intVal e, .eqConst (.atom (.int k)) =>
      some (.allOf [.intVal e, .eqConst (.atom (.int k))])
  | .eqConst (.atom (.bool _)), .intVal _ => none
  | .eqConst (.atom (.str _)), .intVal _ => none
  | .eqConst (.atom (.symRef _)), .intVal _ => none
  | .eqConst (.atom .unit), .intVal _ => none
  | .eqConst (.atom .dynDim), .intVal _ => none
  | .eqConst (.ctor _ _ _), .intVal _ => none
  | .eqConst (.list _), .intVal _ => none
  | .eqConst (.dict _), .intVal _ => none
  | .eqConst (.affine _), .intVal _ => none
  | .eqConst (.intSet _), .intVal _ => none
  | .intVal _, .eqConst (.atom (.bool _)) => none
  | .intVal _, .eqConst (.atom (.str _)) => none
  | .intVal _, .eqConst (.atom (.symRef _)) => none
  | .intVal _, .eqConst (.atom .unit) => none
  | .intVal _, .eqConst (.atom .dynDim) => none
  | .intVal _, .eqConst (.ctor _ _ _) => none
  | .intVal _, .eqConst (.list _) => none
  | .intVal _, .eqConst (.dict _) => none
  | .intVal _, .eqConst (.affine _) => none
  | .intVal _, .eqConst (.intSet _) => none
  -- Base vs Base / Param
  | .base d₁ n₁, .base d₂ n₂ =>
      if d₁ == d₂ && n₁ == n₂ then some (.base d₁ n₁) else none
  | .base d₁ n₁, .param d₂ n₂ pcs =>
      if d₁ == d₂ && n₁ == n₂ then some (.param d₂ n₂ pcs) else none
  | .param d₁ n₁ pcs, .base d₂ n₂ =>
      if d₁ == d₂ && n₁ == n₂ then some (.param d₁ n₁ pcs) else none
  -- Param vs Param (recursive zip-meet!)
  | .param d₁ n₁ pcs₁, .param d₂ n₂ pcs₂ =>
      if d₁ == d₂ && n₁ == n₂ then
        (meetTermCParams pcs₁ pcs₂).map (.param d₁ n₁)
      else none
  -- Disjoint structural heads: ctor vs list vs intVal
  | .base _ _, .listOf _ _ => none
  | .base _ _, .intVal _ => none
  | .param _ _ _, .listOf _ _ => none
  | .param _ _ _, .intVal _ => none
  | .listOf _ _, .base _ _ => none
  | .listOf _ _, .param _ _ _ => none
  | .listOf _ _, .intVal _ => none
  | .intVal _, .base _ _ => none
  | .intVal _, .param _ _ _ => none
  | .intVal _, .listOf _ _ => none
  -- ListOf vs ListOf (exact even on empty lists `[]`!)
  | .listOf e₁ len₁?, .listOf e₂ len₂? =>
      let eMet := match meetTermC e₁ e₂ with
        | some m => m
        | none   => .anyOf []
      match len₁?, len₂? with
      | none, l2 => some (.listOf eMet l2)
      | l1, none => some (.listOf eMet l1)
      | some l1, some l2 =>
          if l1 == l2 then some (.listOf eMet (some l1))
          else
            match l1, l2 with
            | .const k1, .const k2 => if k1 == k2 then some (.listOf eMet (some l1)) else none
            | _, _ => some (.allOf [.listOf e₁ (some l1), .listOf e₂ (some l2)])
  -- IntVal vs IntVal
  | .intVal e₁, .intVal e₂ =>
      if e₁ == e₂ then some (.intVal e₁)
      else
        match e₁, e₂ with
        | .const k₁, .const k₂ => if k₁ == k₂ then some (.intVal e₁) else none
        | _, _ => some (.allOf [.intVal e₁, .intVal e₂])
  -- Exact residual fallback for remaining `allOf` combinations (flattened & deduped!)
  | c₁, c₂ => some (mkAllOf [c₁, c₂])
termination_by c₁ c₂ => sizeOf c₁ + sizeOf c₂

def meetTermCParams : List TermConstraint → List TermConstraint → Option (List TermConstraint)
  | [], [] => some []
  | p₁ :: ps₁, p₂ :: ps₂ =>
      match meetTermC p₁ p₂, meetTermCParams ps₁ ps₂ with
      | some m, some ms => some (m :: ms)
      | _, _ => none
  | _, _ => none
termination_by ps₁ ps₂ => sizeOf ps₁ + sizeOf ps₂

def meetConstParams : List Term → List TermConstraint → Option (List TermConstraint)
  | [], [] => some []
  | t :: ts, p :: pcs =>
      match meetTermC (.eqConst t) p, meetConstParams ts pcs with
      | some m, some ms => some (m :: ms)
      | _, _ => none
  | _, _ => none
termination_by ts pcs => sizeOf ts + sizeOf pcs + 1

def meetConstListOf : List Term → TermConstraint → Option (List TermConstraint)
  | [], _ => some []
  | t :: ts, elemC =>
      match meetTermC (.eqConst t) elemC, meetConstListOf ts elemC with
      | some m, some ms => some (m :: ms)
      | _, _ => none
termination_by ts elemC => sizeOf ts + sizeOf elemC + 1

def meetAnyLeft : List TermConstraint → TermConstraint → List TermConstraint
  | [], _ => []
  | x :: xs, c =>
      match meetTermC x c with
      | some m => m :: meetAnyLeft xs c
      | none   => meetAnyLeft xs c
termination_by xs c => sizeOf xs + sizeOf c

def meetAnyRight : TermConstraint → List TermConstraint → List TermConstraint
  | _, [] => []
  | c, x :: xs =>
      match meetTermC c x with
      | some m => m :: meetAnyRight c xs
      | none   => meetAnyRight c xs
termination_by c xs => sizeOf c + sizeOf xs
end

-- Helper lemmas for `satTermCListOf`
theorem satTermCListOf_and (ρ : Env) (e₁ e₂ m : TermConstraint)
    (hm : ∀ t, (satTermC ρ t e₁ ∧ satTermC ρ t e₂) ↔ satTermC ρ t m) :
    ∀ ts, (satTermCListOf ρ ts e₁ ∧ satTermCListOf ρ ts e₂) ↔ satTermCListOf ρ ts m
  | [] => by simp [satTermCListOf]
  | t :: ts => by
      simp only [satTermCListOf]
      have h1 := hm t
      have h2 := satTermCListOf_and ρ e₁ e₂ m hm ts
      exact ⟨fun ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ => ⟨h1.mp ⟨a1, b1⟩, h2.mp ⟨a2, b2⟩⟩,
             fun ⟨m1, m2⟩ =>
               let ⟨a1, b1⟩ := h1.mpr m1
               let ⟨a2, b2⟩ := h2.mpr m2
               ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩⟩

theorem satTermCListOf_empty_iff (ρ : Env) (e₁ e₂ : TermConstraint)
    (hunsat : ∀ t, ¬ (satTermC ρ t e₁ ∧ satTermC ρ t e₂)) :
    ∀ ts, (satTermCListOf ρ ts e₁ ∧ satTermCListOf ρ ts e₂) ↔ satTermCListOf ρ ts (.anyOf [])
  | [] => by simp [satTermCListOf]
  | t :: ts => by
      simp only [satTermCListOf, satTermC, satTermCAny]
      constructor
      · rintro ⟨⟨h1, _⟩, ⟨h2, _⟩⟩; exact False.elim (hunsat t ⟨h1, h2⟩)
      · rintro ⟨hfalse, _⟩; exact False.elim hfalse

-- Small propositional combinators (zero Mathlib dependency!)
private theorem var_meet_left_iff {P Q R M : Prop}
    (ih : (Q ∧ R) ↔ M) : ((P ∧ Q) ∧ R) ↔ (P ∧ M) :=
  ⟨fun ⟨⟨hp, hq⟩, hr⟩ => ⟨hp, ih.mp ⟨hq, hr⟩⟩,
   fun ⟨hp, hm⟩ => let ⟨hq, hr⟩ := ih.mpr hm; ⟨⟨hp, hq⟩, hr⟩⟩

private theorem var_meet_left_none_iff {P Q R : Prop}
    (ih : (Q ∧ R) ↔ False) : ((P ∧ Q) ∧ R) ↔ False :=
  ⟨fun ⟨⟨_, hq⟩, hr⟩ => ih.mp ⟨hq, hr⟩, False.elim⟩

private theorem var_meet_right_iff {P Q R M : Prop}
    (ih : (P ∧ R) ↔ M) : (P ∧ (Q ∧ R)) ↔ (Q ∧ M) :=
  ⟨fun ⟨hp, ⟨hq, hr⟩⟩ => ⟨hq, ih.mp ⟨hp, hr⟩⟩,
   fun ⟨hq, hm⟩ => let ⟨hp, hr⟩ := ih.mpr hm; ⟨hp, ⟨hq, hr⟩⟩⟩

private theorem var_meet_right_none_iff {P Q R : Prop}
    (ih : (P ∧ R) ↔ False) : (P ∧ (Q ∧ R)) ↔ False :=
  ⟨fun ⟨hp, ⟨_, hr⟩⟩ => ih.mp ⟨hp, hr⟩, False.elim⟩

private theorem satTermC_anyOf (ρ : Env) (t : Term) (cs : List TermConstraint) :
    satTermC ρ t (.anyOf cs) = satTermCAny ρ t cs := by
  simp [satTermC]

-- Exactness proof for `meetTermC` and its mutual helpers!
mutual
theorem meetTermC_spec (ρ : Env) (t : Term) :
    ∀ (c₁ c₂ : TermConstraint),
      (satTermC ρ t c₁ ∧ satTermC ρ t c₂) ↔
      match meetTermC c₁ c₂ with
      | some m => satTermC ρ t m
      | none   => False
  | .any, c => by simp [meetTermC, satTermC]
  | .eqConst t₀, .any => by simp [meetTermC, satTermC]
  | .base d n, .any => by simp [meetTermC, satTermC]
  | .test g, .any => by simp [meetTermC, satTermC]
  | .param d n pcs, .any => by simp [meetTermC, satTermC]
  | .listOf e l, .any => by simp [meetTermC, satTermC]
  | .intVal e, .any => by simp [meetTermC, satTermC]
  | .var v inner, .any => by simp [meetTermC, satTermC]
  | .allOf cs, .any => by simp [meetTermC, satTermC]
  | .anyOf cs, .any => by simp [meetTermC, satTermC]
  -- var left (non-any right)
  | .var v inner, .eqConst t₂ => by
      simp only [meetTermC]
      have ih := meetTermC_spec ρ t inner (.eqConst t₂)
      simp only [satTermC] at ih ⊢
      cases hm : meetTermC inner (.eqConst t₂) with
      | none => rw [hm] at ih; simp only [Option.map_none]; exact var_meet_left_none_iff ih
      | some m => rw [hm] at ih; simp only [Option.map_some, satTermC]; exact var_meet_left_iff ih
  | .var v inner, .base d n => by
      simp only [meetTermC]
      have ih := meetTermC_spec ρ t inner (.base d n)
      simp only [satTermC] at ih ⊢
      cases hm : meetTermC inner (.base d n) with
      | none => rw [hm] at ih; simp only [Option.map_none]; exact var_meet_left_none_iff ih
      | some m => rw [hm] at ih; simp only [Option.map_some, satTermC]; exact var_meet_left_iff ih
  | .var v inner, .test g => by
      simp only [meetTermC]
      have ih := meetTermC_spec ρ t inner (.test g)
      simp only [satTermC] at ih ⊢
      cases hm : meetTermC inner (.test g) with
      | none => rw [hm] at ih; simp only [Option.map_none]; exact var_meet_left_none_iff ih
      | some m => rw [hm] at ih; simp only [Option.map_some, satTermC]; exact var_meet_left_iff ih
  | .var v inner, .param d n pcs => by
      simp only [meetTermC]
      have ih := meetTermC_spec ρ t inner (.param d n pcs)
      simp only [satTermC] at ih ⊢
      cases hm : meetTermC inner (.param d n pcs) with
      | none => rw [hm] at ih; simp only [Option.map_none]; exact var_meet_left_none_iff ih
      | some m => rw [hm] at ih; simp only [Option.map_some, satTermC]; exact var_meet_left_iff ih
  | .var v inner, .listOf e l => by
      simp only [meetTermC]
      have ih := meetTermC_spec ρ t inner (.listOf e l)
      simp only [satTermC] at ih ⊢
      cases hm : meetTermC inner (.listOf e l) with
      | none => rw [hm] at ih; simp only [Option.map_none]; exact var_meet_left_none_iff ih
      | some m => rw [hm] at ih; simp only [Option.map_some, satTermC]; exact var_meet_left_iff ih
  | .var v inner, .intVal e => by
      simp only [meetTermC]
      have ih := meetTermC_spec ρ t inner (.intVal e)
      simp only [satTermC] at ih ⊢
      cases hm : meetTermC inner (.intVal e) with
      | none => rw [hm] at ih; simp only [Option.map_none]; exact var_meet_left_none_iff ih
      | some m => rw [hm] at ih; simp only [Option.map_some, satTermC]; exact var_meet_left_iff ih
  | .var v inner, .var v₂ inner₂ => by
      unfold meetTermC
      by_cases heq : v == v₂
      · have hv : v = v₂ := _root_.beq_iff_eq.mp heq
        subst hv
        simp only [heq, ↓reduceIte]
        have ih := meetTermC_spec ρ t inner inner₂
        simp only [satTermC] at ih ⊢
        cases hm : meetTermC inner inner₂ with
        | none =>
            rw [hm] at ih; simp only [Option.map_none]
            exact ⟨fun ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ => ih.mp ⟨h1, h2⟩, False.elim⟩
        | some m =>
            rw [hm] at ih; simp only [Option.map_some, satTermC]
            exact ⟨fun ⟨⟨hv1, h1⟩, ⟨_, h2⟩⟩ => ⟨hv1, ih.mp ⟨h1, h2⟩⟩,
                   fun ⟨hv1, hm'⟩ => let ⟨h1, h2⟩ := ih.mpr hm'; ⟨⟨hv1, h1⟩, ⟨hv1, h2⟩⟩⟩
      · simp only [heq, Bool.false_eq_true, ↓reduceIte]
        by_cases hlt : v < v₂
        · simp only [hlt, ↓reduceIte]
          have ih := meetTermC_spec ρ t inner (.var v₂ inner₂)
          simp only [satTermC] at ih ⊢
          cases hm : meetTermC inner (.var v₂ inner₂) with
          | none => rw [hm] at ih; simp only [Option.map_none]; exact var_meet_left_none_iff ih
          | some m => rw [hm] at ih; simp only [Option.map_some, satTermC]; exact var_meet_left_iff ih
        · simp only [hlt, ↓reduceIte]
          have ih := meetTermC_spec ρ t (.var v inner) inner₂
          simp only [satTermC] at ih ⊢
          cases hm : meetTermC (.var v inner) inner₂ with
          | none => rw [hm] at ih; simp only [Option.map_none]; exact var_meet_right_none_iff ih
          | some m => rw [hm] at ih; simp only [Option.map_some, satTermC]; exact var_meet_right_iff ih
  | .var v inner, .allOf cs => by
      simp only [meetTermC]
      have ih := meetTermC_spec ρ t inner (.allOf cs)
      simp only [satTermC] at ih ⊢
      cases hm : meetTermC inner (.allOf cs) with
      | none => rw [hm] at ih; simp only [Option.map_none]; exact var_meet_left_none_iff ih
      | some m => rw [hm] at ih; simp only [Option.map_some, satTermC]; exact var_meet_left_iff ih
  | .var v inner, .anyOf cs => by
      simp only [meetTermC]
      have ih := meetTermC_spec ρ t inner (.anyOf cs)
      simp only [satTermC] at ih ⊢
      cases hm : meetTermC inner (.anyOf cs) with
      | none => rw [hm] at ih; simp only [Option.map_none]; exact var_meet_left_none_iff ih
      | some m => rw [hm] at ih; simp only [Option.map_some, satTermC]; exact var_meet_left_iff ih
  -- var right (non-any, non-var left)
  | .eqConst t₁, .var v inner => by
      simp only [meetTermC]
      have ih := meetTermC_spec ρ t (.eqConst t₁) inner
      simp only [satTermC] at ih ⊢
      cases hm : meetTermC (.eqConst t₁) inner with
      | none => rw [hm] at ih; simp only [Option.map_none]; exact var_meet_right_none_iff ih
      | some m => rw [hm] at ih; simp only [Option.map_some, satTermC]; exact var_meet_right_iff ih
  | .base d n, .var v inner => by
      simp only [meetTermC]
      have ih := meetTermC_spec ρ t (.base d n) inner
      simp only [satTermC] at ih ⊢
      cases hm : meetTermC (.base d n) inner with
      | none => rw [hm] at ih; simp only [Option.map_none]; exact var_meet_right_none_iff ih
      | some m => rw [hm] at ih; simp only [Option.map_some, satTermC]; exact var_meet_right_iff ih
  | .test g, .var v inner => by
      simp only [meetTermC]
      have ih := meetTermC_spec ρ t (.test g) inner
      simp only [satTermC] at ih ⊢
      cases hm : meetTermC (.test g) inner with
      | none => rw [hm] at ih; simp only [Option.map_none]; exact var_meet_right_none_iff ih
      | some m => rw [hm] at ih; simp only [Option.map_some, satTermC]; exact var_meet_right_iff ih
  | .param d n pcs, .var v inner => by
      simp only [meetTermC]
      have ih := meetTermC_spec ρ t (.param d n pcs) inner
      simp only [satTermC] at ih ⊢
      cases hm : meetTermC (.param d n pcs) inner with
      | none => rw [hm] at ih; simp only [Option.map_none]; exact var_meet_right_none_iff ih
      | some m => rw [hm] at ih; simp only [Option.map_some, satTermC]; exact var_meet_right_iff ih
  | .listOf e l, .var v inner => by
      simp only [meetTermC]
      have ih := meetTermC_spec ρ t (.listOf e l) inner
      simp only [satTermC] at ih ⊢
      cases hm : meetTermC (.listOf e l) inner with
      | none => rw [hm] at ih; simp only [Option.map_none]; exact var_meet_right_none_iff ih
      | some m => rw [hm] at ih; simp only [Option.map_some, satTermC]; exact var_meet_right_iff ih
  | .intVal e, .var v inner => by
      simp only [meetTermC]
      have ih := meetTermC_spec ρ t (.intVal e) inner
      simp only [satTermC] at ih ⊢
      cases hm : meetTermC (.intVal e) inner with
      | none => rw [hm] at ih; simp only [Option.map_none]; exact var_meet_right_none_iff ih
      | some m => rw [hm] at ih; simp only [Option.map_some, satTermC]; exact var_meet_right_iff ih
  | .allOf cs, .var v inner => by
      simp only [meetTermC]
      have ih := meetTermC_spec ρ t (.allOf cs) inner
      simp only [satTermC] at ih ⊢
      cases hm : meetTermC (.allOf cs) inner with
      | none => rw [hm] at ih; simp only [Option.map_none]; exact var_meet_right_none_iff ih
      | some m => rw [hm] at ih; simp only [Option.map_some, satTermC]; exact var_meet_right_iff ih
  | .anyOf cs, .var v inner => by
      simp only [meetTermC]
      have ih := meetTermC_spec ρ t (.anyOf cs) inner
      simp only [satTermC] at ih ⊢
      cases hm : meetTermC (.anyOf cs) inner with
      | none => rw [hm] at ih; simp only [Option.map_none]; exact var_meet_right_none_iff ih
      | some m => rw [hm] at ih; simp only [Option.map_some, satTermC]; exact var_meet_right_iff ih
  -- anyOf left
  | .anyOf cs, .eqConst t₂ => by
      simp only [meetTermC, satTermC_anyOf]; rw [← satTermC_mkAnyOf]; exact meetAnyLeft_spec ρ t cs (.eqConst t₂)
  | .anyOf cs, .base d n => by
      simp only [meetTermC, satTermC_anyOf]; rw [← satTermC_mkAnyOf]; exact meetAnyLeft_spec ρ t cs (.base d n)
  | .anyOf cs, .test g => by
      simp only [meetTermC, satTermC_anyOf]; rw [← satTermC_mkAnyOf]; exact meetAnyLeft_spec ρ t cs (.test g)
  | .anyOf cs, .param d n pcs => by
      simp only [meetTermC, satTermC_anyOf]; rw [← satTermC_mkAnyOf]; exact meetAnyLeft_spec ρ t cs (.param d n pcs)
  | .anyOf cs, .listOf e l => by
      simp only [meetTermC, satTermC_anyOf]; rw [← satTermC_mkAnyOf]; exact meetAnyLeft_spec ρ t cs (.listOf e l)
  | .anyOf cs, .intVal e => by
      simp only [meetTermC, satTermC_anyOf]; rw [← satTermC_mkAnyOf]; exact meetAnyLeft_spec ρ t cs (.intVal e)
  | .anyOf cs, .allOf cs₂ => by
      simp only [meetTermC, satTermC_anyOf]; rw [← satTermC_mkAnyOf]; exact meetAnyLeft_spec ρ t cs (.allOf cs₂)
  | .anyOf cs, .anyOf cs₂ => by
      have h := meetAnyLeft_spec ρ t cs (.anyOf cs₂)
      rw [satTermC_anyOf] at h
      simp only [meetTermC, satTermC_anyOf]; rw [← satTermC_mkAnyOf]; exact h
  -- anyOf right
  | .eqConst t₁, .anyOf cs => by
      simp only [meetTermC, satTermC_anyOf]; rw [← satTermC_mkAnyOf]; exact meetAnyRight_spec ρ t (.eqConst t₁) cs
  | .base d n, .anyOf cs => by
      simp only [meetTermC, satTermC_anyOf]; rw [← satTermC_mkAnyOf]; exact meetAnyRight_spec ρ t (.base d n) cs
  | .test g, .anyOf cs => by
      simp only [meetTermC, satTermC_anyOf]; rw [← satTermC_mkAnyOf]; exact meetAnyRight_spec ρ t (.test g) cs
  | .param d n pcs, .anyOf cs => by
      simp only [meetTermC, satTermC_anyOf]; rw [← satTermC_mkAnyOf]; exact meetAnyRight_spec ρ t (.param d n pcs) cs
  | .listOf e l, .anyOf cs => by
      simp only [meetTermC, satTermC_anyOf]; rw [← satTermC_mkAnyOf]; exact meetAnyRight_spec ρ t (.listOf e l) cs
  | .intVal e, .anyOf cs => by
      simp only [meetTermC, satTermC_anyOf]; rw [← satTermC_mkAnyOf]; exact meetAnyRight_spec ρ t (.intVal e) cs
  | .allOf cs₁, .anyOf cs₂ => by
      simp only [meetTermC, satTermC_anyOf]; rw [← satTermC_mkAnyOf]; exact meetAnyRight_spec ρ t (.allOf cs₁) cs₂
  -- allOf left / right
  | .allOf [], .eqConst t₂ => by simp [meetTermC, satTermC, satTermCAll]
  | .allOf [], .base d n => by simp [meetTermC, satTermC, satTermCAll]
  | .allOf [], .test g => by simp [meetTermC, satTermC, satTermCAll]
  | .allOf [], .param d n pcs => by simp [meetTermC, satTermC, satTermCAll]
  | .allOf [], .listOf e l => by simp [meetTermC, satTermC, satTermCAll]
  | .allOf [], .intVal e => by simp [meetTermC, satTermC, satTermCAll]
  | .allOf [], .allOf cs => by simp [meetTermC, satTermC, satTermCAll]
  | .eqConst t₁, .allOf [] => by simp [meetTermC, satTermC, satTermCAll]
  | .base d n, .allOf [] => by simp [meetTermC, satTermC, satTermCAll]
  | .test g, .allOf [] => by simp [meetTermC, satTermC, satTermCAll]
  | .param d n pcs, .allOf [] => by simp [meetTermC, satTermC, satTermCAll]
  | .listOf e l, .allOf [] => by simp [meetTermC, satTermC, satTermCAll]
  | .intVal e, .allOf [] => by simp [meetTermC, satTermC, satTermCAll]
  | .allOf (_ :: _ :: _), .allOf [] => by simp [meetTermC, satTermC, satTermCAll]
  | .allOf [c₁], .eqConst t₂ => by
      have h := meetTermC_spec ρ t c₁ (.eqConst t₂)
      simp only [meetTermC, satTermC, satTermCAll, and_true] at h ⊢; exact h
  | .allOf [c₁], .base d n => by
      have h := meetTermC_spec ρ t c₁ (.base d n)
      simp only [meetTermC, satTermC, satTermCAll, and_true] at h ⊢; exact h
  | .allOf [c₁], .test g => by
      have h := meetTermC_spec ρ t c₁ (.test g)
      simp only [meetTermC, satTermC, satTermCAll, and_true] at h ⊢; exact h
  | .allOf [c₁], .param d n pcs => by
      have h := meetTermC_spec ρ t c₁ (.param d n pcs)
      simp only [meetTermC, satTermC, satTermCAll, and_true] at h ⊢; exact h
  | .allOf [c₁], .listOf e l => by
      have h := meetTermC_spec ρ t c₁ (.listOf e l)
      simp only [meetTermC, satTermC, satTermCAll, and_true] at h ⊢; exact h
  | .allOf [c₁], .intVal e => by
      have h := meetTermC_spec ρ t c₁ (.intVal e)
      simp only [meetTermC, satTermC, satTermCAll, and_true] at h ⊢; exact h
  | .allOf [c₁], .allOf [] => by simp [meetTermC, satTermC, satTermCAll]
  | .allOf [c₁], .allOf (x :: xs) => by
      have h := meetTermC_spec ρ t c₁ (.allOf (x :: xs))
      simp only [meetTermC, satTermC, satTermCAll, and_true] at h ⊢; exact h
  | .eqConst t₁, .allOf [c₂] => by
      have h := meetTermC_spec ρ t (.eqConst t₁) c₂
      simp only [meetTermC, satTermC, satTermCAll, and_true] at h ⊢; exact h
  | .base d n, .allOf [c₂] => by
      have h := meetTermC_spec ρ t (.base d n) c₂
      simp only [meetTermC, satTermC, satTermCAll, and_true] at h ⊢; exact h
  | .test g, .allOf [c₂] => by
      have h := meetTermC_spec ρ t (.test g) c₂
      simp only [meetTermC, satTermC, satTermCAll, and_true] at h ⊢; exact h
  | .param d n pcs, .allOf [c₂] => by
      have h := meetTermC_spec ρ t (.param d n pcs) c₂
      simp only [meetTermC, satTermC, satTermCAll, and_true] at h ⊢; exact h
  | .listOf e l, .allOf [c₂] => by
      have h := meetTermC_spec ρ t (.listOf e l) c₂
      simp only [meetTermC, satTermC, satTermCAll, and_true] at h ⊢; exact h
  | .intVal e, .allOf [c₂] => by
      have h := meetTermC_spec ρ t (.intVal e) c₂
      simp only [meetTermC, satTermC, satTermCAll, and_true] at h ⊢; exact h
  | .allOf (a :: b :: rest), .allOf [c₂] => by
      have h := meetTermC_spec ρ t (.allOf (a :: b :: rest)) c₂
      simp only [meetTermC, satTermC, satTermCAll, and_true] at h ⊢; exact h
  | .allOf (a :: b :: rest), .eqConst t₂ => by simp [meetTermC, satTermC_mkAllOf, satTermCAll]
  | .allOf (a :: b :: rest), .base d n => by simp [meetTermC, satTermC_mkAllOf, satTermCAll]
  | .allOf (a :: b :: rest), .test g => by simp [meetTermC, satTermC_mkAllOf, satTermCAll]
  | .allOf (a :: b :: rest), .param d n pcs => by simp [meetTermC, satTermC_mkAllOf, satTermCAll]
  | .allOf (a :: b :: rest), .listOf e l => by simp [meetTermC, satTermC_mkAllOf, satTermCAll]
  | .allOf (a :: b :: rest), .intVal e => by simp [meetTermC, satTermC_mkAllOf, satTermCAll]
  | .allOf (a :: b :: rest), .allOf (x :: y :: rs) => by simp [meetTermC, satTermC_mkAllOf, satTermCAll]
  | .eqConst t₁, .allOf (x :: y :: rs) => by simp [meetTermC, satTermC_mkAllOf, satTermCAll]
  | .base d n, .allOf (x :: y :: rs) => by simp [meetTermC, satTermC_mkAllOf, satTermCAll]
  | .test g, .allOf (x :: y :: rs) => by simp [meetTermC, satTermC_mkAllOf, satTermCAll]
  | .param d n pcs, .allOf (x :: y :: rs) => by simp [meetTermC, satTermC_mkAllOf, satTermCAll]
  | .listOf e l, .allOf (x :: y :: rs) => by simp [meetTermC, satTermC_mkAllOf, satTermCAll]
  | .intVal e, .allOf (x :: y :: rs) => by simp [meetTermC, satTermC_mkAllOf, satTermCAll]
  | .test g, .eqConst u | .eqConst u, .test g => by
      cases hu : g.eval u <;> simp [meetTermC, hu, satTermC] <;> grind
  | .test g, .base d n | .base d n, .test g
  | .test g, .param d n cs | .param d n cs, .test g => by
      cases h : g.eval (.ctor d n []) <;> cases t <;>
        simp [meetTermC, h, satTermC, TermTest.eval_ctor] <;> grind
  | .test g, .test k => by
      cases g <;> cases k <;> try (simp [meetTermC, satTermC_mkAllOf, satTermCAll]; done)
      cases t <;> simp [meetTermC, satTermC, TermTest.eval, Term.outside, TermConstraint.outside]
  | .test g, .listOf e l | .listOf e l, .test g
  | .test g, .intVal e | .intVal e, .test g => by
      cases g with
      | outside => cases t <;> simp [meetTermC, satTermC, TermTest.eval, Term.outside]
      | compare => simp [meetTermC, satTermC_mkAllOf, satTermCAll]
  -- eqConst vs eqConst
  | .eqConst t₁, .eqConst t₂ => by
      simp only [meetTermC, satTermC]
      by_cases h : t₁ == t₂
      · have heq : t₁ = t₂ := _root_.beq_iff_eq.mp h
        subst heq; simp [satTermC]
      · simp only [h, Bool.false_eq_true, ↓reduceIte]
        constructor
        · rintro ⟨rfl, rfl⟩; exact h (_root_.beq_iff_eq.mpr rfl)
        · exact False.elim
  -- eqConst vs base
  | .eqConst (.ctor d₁ n₁ ts), .base d₂ n₂ => by
      simp only [meetTermC, satTermC]
      by_cases h : d₁ == d₂ && n₁ == n₂
      · simp only [h, ↓reduceIte, satTermC]
        simp only [Bool.and_eq_true, _root_.beq_iff_eq] at h
        rcases h with ⟨rfl, rfl⟩
        exact ⟨fun ⟨h1, _⟩ => h1, fun h1 => ⟨h1, ⟨ts, h1⟩⟩⟩
      · simp only [h, Bool.false_eq_true, ↓reduceIte]
        constructor
        · rintro ⟨rfl, ⟨ps, hp⟩⟩
          injection hp with hd hn _
          exact h (by simp [hd, hn])
        · exact False.elim
  | .base d₂ n₂, .eqConst (.ctor d₁ n₁ ts) => by
      simp only [meetTermC, satTermC]
      by_cases h : d₁ == d₂ && n₁ == n₂
      · simp only [h, ↓reduceIte, satTermC]
        simp only [Bool.and_eq_true, _root_.beq_iff_eq] at h
        rcases h with ⟨rfl, rfl⟩
        exact ⟨fun ⟨_, h2⟩ => h2, fun h2 => ⟨⟨ts, h2⟩, h2⟩⟩
      · simp only [h, Bool.false_eq_true, ↓reduceIte]
        constructor
        · rintro ⟨⟨ps, hp⟩, rfl⟩
          injection hp with hd hn _
          exact h (by simp [hd, hn])
        · exact False.elim
  | .eqConst (.atom _), .base _ _ => by
      simp only [meetTermC, satTermC]; exact ⟨fun ⟨h1, ⟨_, h2⟩⟩ => (by rw [h1] at h2; cases h2), False.elim⟩
  | .eqConst (.list _), .base _ _ => by
      simp only [meetTermC, satTermC]; exact ⟨fun ⟨h1, ⟨_, h2⟩⟩ => (by rw [h1] at h2; cases h2), False.elim⟩
  | .eqConst (.dict _), .base _ _ => by
      simp only [meetTermC, satTermC]; exact ⟨fun ⟨h1, ⟨_, h2⟩⟩ => (by rw [h1] at h2; cases h2), False.elim⟩
  | .eqConst (.affine _), .base _ _ => by
      simp only [meetTermC, satTermC]; exact ⟨fun ⟨h1, ⟨_, h2⟩⟩ => (by rw [h1] at h2; cases h2), False.elim⟩
  | .eqConst (.intSet _), .base _ _ => by
      simp only [meetTermC, satTermC]; exact ⟨fun ⟨h1, ⟨_, h2⟩⟩ => (by rw [h1] at h2; cases h2), False.elim⟩
  | .base _ _, .eqConst (.atom _) => by
      simp only [meetTermC, satTermC]; exact ⟨fun ⟨⟨_, h2⟩, h1⟩ => (by rw [h1] at h2; cases h2), False.elim⟩
  | .base _ _, .eqConst (.list _) => by
      simp only [meetTermC, satTermC]; exact ⟨fun ⟨⟨_, h2⟩, h1⟩ => (by rw [h1] at h2; cases h2), False.elim⟩
  | .base _ _, .eqConst (.dict _) => by
      simp only [meetTermC, satTermC]; exact ⟨fun ⟨⟨_, h2⟩, h1⟩ => (by rw [h1] at h2; cases h2), False.elim⟩
  | .base _ _, .eqConst (.affine _) => by
      simp only [meetTermC, satTermC]; exact ⟨fun ⟨⟨_, h2⟩, h1⟩ => (by rw [h1] at h2; cases h2), False.elim⟩
  | .base _ _, .eqConst (.intSet _) => by
      simp only [meetTermC, satTermC]; exact ⟨fun ⟨⟨_, h2⟩, h1⟩ => (by rw [h1] at h2; cases h2), False.elim⟩
  -- eqConst vs param
  | .eqConst (.ctor d₁ n₁ ts), .param d₂ n₂ pcs => by
      simp only [meetTermC]
      by_cases h : d₁ == d₂ && n₁ == n₂
      · simp only [h, ↓reduceIte]
        simp only [Bool.and_eq_true, _root_.beq_iff_eq] at h
        rcases h with ⟨rfl, rfl⟩
        cases hm : meetConstParams ts pcs with
        | none =>
            simp only [Option.map_none]
            constructor
            · rintro ⟨h1, h2⟩
              simp only [satTermC] at h1; subst h1
              simp only [satTermC, true_and] at h2
              have hspec := meetConstParams_spec ρ ts ts pcs
              rw [hm] at hspec
              exact hspec.mp ⟨rfl, h2⟩
            · exact False.elim
        | some ms =>
            simp only [Option.map_some]
            cases t with
            | ctor d' n' ts' =>
                simp only [satTermC]
                have hspec := meetConstParams_spec ρ ts' ts pcs
                rw [hm] at hspec
                constructor
                · rintro ⟨heq, _, _, hp⟩
                  injection heq with hd hn hts
                  subst hd; subst hn; subst hts
                  exact ⟨rfl, rfl, hspec.mp ⟨rfl, hp⟩⟩
                · rintro ⟨rfl, rfl, hms⟩
                  obtain ⟨rfl, hp⟩ := hspec.mpr hms
                  exact ⟨rfl, rfl, rfl, hp⟩
            | _ => simp [satTermC]
      · simp only [h, Bool.false_eq_true, ↓reduceIte]
        constructor
        · rintro ⟨h1, h2⟩
          simp only [satTermC] at h1; subst h1
          simp only [satTermC] at h2
          exact h (by simp [h2.1, h2.2.1])
        · exact False.elim
  | .param d₂ n₂ pcs, .eqConst (.ctor d₁ n₁ ts) => by
      simp only [meetTermC]
      by_cases h : d₁ == d₂ && n₁ == n₂
      · simp only [h, ↓reduceIte]
        simp only [Bool.and_eq_true, _root_.beq_iff_eq] at h
        rcases h with ⟨rfl, rfl⟩
        cases hm : meetConstParams ts pcs with
        | none =>
            simp only [Option.map_none]
            constructor
            · rintro ⟨h2, h1⟩
              simp only [satTermC] at h1; subst h1
              simp only [satTermC, true_and] at h2
              have hspec := meetConstParams_spec ρ ts ts pcs
              rw [hm] at hspec
              exact hspec.mp ⟨rfl, h2⟩
            · exact False.elim
        | some ms =>
            simp only [Option.map_some]
            cases t with
            | ctor d' n' ts' =>
                simp only [satTermC]
                have hspec := meetConstParams_spec ρ ts' ts pcs
                rw [hm] at hspec
                constructor
                · rintro ⟨⟨_, _, hp⟩, heq⟩
                  injection heq with hd hn hts
                  subst hd; subst hn; subst hts
                  exact ⟨rfl, rfl, hspec.mp ⟨rfl, hp⟩⟩
                · rintro ⟨rfl, rfl, hms⟩
                  obtain ⟨rfl, hp⟩ := hspec.mpr hms
                  exact ⟨⟨rfl, rfl, hp⟩, rfl⟩
            | _ => simp [satTermC]
      · simp only [h, Bool.false_eq_true, ↓reduceIte]
        constructor
        · rintro ⟨h2, h1⟩
          simp only [satTermC] at h1; subst h1
          simp only [satTermC] at h2
          exact h (by simp [h2.1, h2.2.1])
        · exact False.elim
  | .eqConst (.atom _), .param _ _ _ => by
      simp only [meetTermC]; exact ⟨fun ⟨h1, h2⟩ => (by simp only [satTermC] at h1; subst h1; simp only [satTermC] at h2), False.elim⟩
  | .eqConst (.list _), .param _ _ _ => by
      simp only [meetTermC]; exact ⟨fun ⟨h1, h2⟩ => (by simp only [satTermC] at h1; subst h1; simp only [satTermC] at h2), False.elim⟩
  | .eqConst (.dict _), .param _ _ _ => by
      simp only [meetTermC]; exact ⟨fun ⟨h1, h2⟩ => (by simp only [satTermC] at h1; subst h1; simp only [satTermC] at h2), False.elim⟩
  | .eqConst (.affine _), .param _ _ _ => by
      simp only [meetTermC]; exact ⟨fun ⟨h1, h2⟩ => (by simp only [satTermC] at h1; subst h1; simp only [satTermC] at h2), False.elim⟩
  | .eqConst (.intSet _), .param _ _ _ => by
      simp only [meetTermC]; exact ⟨fun ⟨h1, h2⟩ => (by simp only [satTermC] at h1; subst h1; simp only [satTermC] at h2), False.elim⟩
  | .param _ _ _, .eqConst (.atom _) => by
      simp only [meetTermC]; exact ⟨fun ⟨h2, h1⟩ => (by simp only [satTermC] at h1; subst h1; simp only [satTermC] at h2), False.elim⟩
  | .param _ _ _, .eqConst (.list _) => by
      simp only [meetTermC]; exact ⟨fun ⟨h2, h1⟩ => (by simp only [satTermC] at h1; subst h1; simp only [satTermC] at h2), False.elim⟩
  | .param _ _ _, .eqConst (.dict _) => by
      simp only [meetTermC]; exact ⟨fun ⟨h2, h1⟩ => (by simp only [satTermC] at h1; subst h1; simp only [satTermC] at h2), False.elim⟩
  | .param _ _ _, .eqConst (.affine _) => by
      simp only [meetTermC]; exact ⟨fun ⟨h2, h1⟩ => (by simp only [satTermC] at h1; subst h1; simp only [satTermC] at h2), False.elim⟩
  | .param _ _ _, .eqConst (.intSet _) => by
      simp only [meetTermC]; exact ⟨fun ⟨h2, h1⟩ => (by simp only [satTermC] at h1; subst h1; simp only [satTermC] at h2), False.elim⟩
  -- eqConst vs listOf
  | .eqConst (.list ts), .listOf elemC len? => by
      unfold meetTermC
      cases hm : meetConstListOf ts elemC with
      | none =>
          constructor
          · rintro ⟨h1, h2⟩
            simp only [satTermC] at h1; subst h1
            unfold satTermC at h2; dsimp only at h2
            exact meetConstListOf_none ρ ts elemC hm h2.1
          · exact False.elim
      | some _ =>
          cases len? with
          | none => simp [satTermC, satTermCAll]
          | some le =>
              cases le with
              | const k =>
                  by_cases hk : (ts.length : Int) == k
                  · simp [hk, satTermC, satTermCAll]
                  · simp only [hk, Bool.false_eq_true, ↓reduceIte]
                    constructor
                    · rintro ⟨h1, h2⟩
                      simp only [satTermC] at h1; subst h1
                      unfold satTermC at h2; dsimp only [IntExpr.eval] at h2
                      exact hk (_root_.beq_iff_eq.mpr h2.2)
                    · exact False.elim
              | var _ | add _ _ | sub _ _ | mul _ _ | floorDiv _ _ | ceilDiv _ _ | mod _ _ =>
                  simp [satTermC, satTermCAll]
  | .listOf elemC len?, .eqConst (.list ts) => by
      unfold meetTermC
      cases hm : meetConstListOf ts elemC with
      | none =>
          constructor
          · rintro ⟨h2, h1⟩
            simp only [satTermC] at h1; subst h1
            unfold satTermC at h2; dsimp only at h2
            exact meetConstListOf_none ρ ts elemC hm h2.1
          · exact False.elim
      | some _ =>
          cases len? with
          | none => simp [satTermC, satTermCAll]
          | some le =>
              cases le with
              | const k =>
                  by_cases hk : (ts.length : Int) == k
                  · simp [hk, satTermC, satTermCAll]
                  · simp only [hk, Bool.false_eq_true, ↓reduceIte]
                    constructor
                    · rintro ⟨h2, h1⟩
                      simp only [satTermC] at h1; subst h1
                      unfold satTermC at h2; dsimp only [IntExpr.eval] at h2
                      exact hk (_root_.beq_iff_eq.mpr h2.2)
                    · exact False.elim
              | var _ | add _ _ | sub _ _ | mul _ _ | floorDiv _ _ | ceilDiv _ _ | mod _ _ =>
                  simp [satTermC, satTermCAll]
  | .eqConst (.atom _), .listOf _ _ => by
      simp only [meetTermC]; exact ⟨fun ⟨h1, h2⟩ => (by simp only [satTermC] at h1; subst h1; simp only [satTermC] at h2), False.elim⟩
  | .eqConst (.ctor _ _ _), .listOf _ _ => by
      simp only [meetTermC]; exact ⟨fun ⟨h1, h2⟩ => (by simp only [satTermC] at h1; subst h1; simp only [satTermC] at h2), False.elim⟩
  | .eqConst (.dict _), .listOf _ _ => by
      simp only [meetTermC]; exact ⟨fun ⟨h1, h2⟩ => (by simp only [satTermC] at h1; subst h1; simp only [satTermC] at h2), False.elim⟩
  | .eqConst (.affine _), .listOf _ _ => by
      simp only [meetTermC]; exact ⟨fun ⟨h1, h2⟩ => (by simp only [satTermC] at h1; subst h1; simp only [satTermC] at h2), False.elim⟩
  | .eqConst (.intSet _), .listOf _ _ => by
      simp only [meetTermC]; exact ⟨fun ⟨h1, h2⟩ => (by simp only [satTermC] at h1; subst h1; simp only [satTermC] at h2), False.elim⟩
  | .listOf _ _, .eqConst (.atom _) => by
      simp only [meetTermC]; exact ⟨fun ⟨h2, h1⟩ => (by simp only [satTermC] at h1; subst h1; simp only [satTermC] at h2), False.elim⟩
  | .listOf _ _, .eqConst (.ctor _ _ _) => by
      simp only [meetTermC]; exact ⟨fun ⟨h2, h1⟩ => (by simp only [satTermC] at h1; subst h1; simp only [satTermC] at h2), False.elim⟩
  | .listOf _ _, .eqConst (.dict _) => by
      simp only [meetTermC]; exact ⟨fun ⟨h2, h1⟩ => (by simp only [satTermC] at h1; subst h1; simp only [satTermC] at h2), False.elim⟩
  | .listOf _ _, .eqConst (.affine _) => by
      simp only [meetTermC]; exact ⟨fun ⟨h2, h1⟩ => (by simp only [satTermC] at h1; subst h1; simp only [satTermC] at h2), False.elim⟩
  | .listOf _ _, .eqConst (.intSet _) => by
      simp only [meetTermC]; exact ⟨fun ⟨h2, h1⟩ => (by simp only [satTermC] at h1; subst h1; simp only [satTermC] at h2), False.elim⟩
  -- eqConst vs intVal
  | .eqConst (.atom (.int k)), .intVal (.const k₂) => by
      simp only [meetTermC, satTermC, IntExpr.eval]
      by_cases h : k == k₂
      · have heq : k = k₂ := _root_.beq_iff_eq.mp h; subst heq; simp [satTermC]
      · simp only [h, Bool.false_eq_true, ↓reduceIte]
        constructor
        · rintro ⟨rfl, h2⟩; injection h2 with ha; injection ha with hk; exact h (_root_.beq_iff_eq.mpr hk)
        · exact False.elim
  | .intVal (.const k₂), .eqConst (.atom (.int k)) => by
      simp only [meetTermC, satTermC, IntExpr.eval]
      by_cases h : k == k₂
      · have heq : k = k₂ := _root_.beq_iff_eq.mp h; subst heq; simp [satTermC]
      · simp only [h, Bool.false_eq_true, ↓reduceIte]
        constructor
        · rintro ⟨h2, rfl⟩; injection h2 with ha; injection ha with hk; exact h (_root_.beq_iff_eq.mpr hk)
        · exact False.elim
  | .eqConst (.atom (.int k)), .intVal (.var v) => by simp [meetTermC, satTermC, satTermCAll]
  | .eqConst (.atom (.int k)), .intVal (.add a b) => by simp [meetTermC, satTermC, satTermCAll]
  | .eqConst (.atom (.int k)), .intVal (.sub a b) => by simp [meetTermC, satTermC, satTermCAll]
  | .eqConst (.atom (.int k)), .intVal (.mul a b) => by simp [meetTermC, satTermC, satTermCAll]
  | .eqConst (.atom (.int k)), .intVal (.floorDiv a d) => by simp [meetTermC, satTermC, satTermCAll]
  | .eqConst (.atom (.int k)), .intVal (.ceilDiv a d) => by simp [meetTermC, satTermC, satTermCAll]
  | .eqConst (.atom (.int k)), .intVal (.mod a d) => by simp [meetTermC, satTermC, satTermCAll]
  | .intVal (.var v), .eqConst (.atom (.int k)) => by simp [meetTermC, satTermC, satTermCAll]
  | .intVal (.add a b), .eqConst (.atom (.int k)) => by simp [meetTermC, satTermC, satTermCAll]
  | .intVal (.sub a b), .eqConst (.atom (.int k)) => by simp [meetTermC, satTermC, satTermCAll]
  | .intVal (.mul a b), .eqConst (.atom (.int k)) => by simp [meetTermC, satTermC, satTermCAll]
  | .intVal (.floorDiv a d), .eqConst (.atom (.int k)) => by simp [meetTermC, satTermC, satTermCAll]
  | .intVal (.ceilDiv a d), .eqConst (.atom (.int k)) => by simp [meetTermC, satTermC, satTermCAll]
  | .intVal (.mod a d), .eqConst (.atom (.int k)) => by simp [meetTermC, satTermC, satTermCAll]
  | .eqConst (.atom (.bool _)), .intVal _ => by
      simp only [meetTermC, satTermC]; exact ⟨fun ⟨h1, h2⟩ => (by rw [h1] at h2; cases h2), False.elim⟩
  | .eqConst (.atom (.str _)), .intVal _ => by
      simp only [meetTermC, satTermC]; exact ⟨fun ⟨h1, h2⟩ => (by rw [h1] at h2; cases h2), False.elim⟩
  | .eqConst (.atom (.symRef _)), .intVal _ => by
      simp only [meetTermC, satTermC]; exact ⟨fun ⟨h1, h2⟩ => (by rw [h1] at h2; cases h2), False.elim⟩
  | .eqConst (.atom .unit), .intVal _ => by
      simp only [meetTermC, satTermC]; exact ⟨fun ⟨h1, h2⟩ => (by rw [h1] at h2; cases h2), False.elim⟩
  | .eqConst (.atom .dynDim), .intVal _ => by
      simp only [meetTermC, satTermC]; exact ⟨fun ⟨h1, h2⟩ => (by rw [h1] at h2; cases h2), False.elim⟩
  | .eqConst (.ctor _ _ _), .intVal _ => by
      simp only [meetTermC, satTermC]; exact ⟨fun ⟨h1, h2⟩ => (by rw [h1] at h2; cases h2), False.elim⟩
  | .eqConst (.list _), .intVal _ => by
      simp only [meetTermC, satTermC]; exact ⟨fun ⟨h1, h2⟩ => (by rw [h1] at h2; cases h2), False.elim⟩
  | .eqConst (.dict _), .intVal _ => by
      simp only [meetTermC, satTermC]; exact ⟨fun ⟨h1, h2⟩ => (by rw [h1] at h2; cases h2), False.elim⟩
  | .eqConst (.affine _), .intVal _ => by
      simp only [meetTermC, satTermC]; exact ⟨fun ⟨h1, h2⟩ => (by rw [h1] at h2; cases h2), False.elim⟩
  | .eqConst (.intSet _), .intVal _ => by
      simp only [meetTermC, satTermC]; exact ⟨fun ⟨h1, h2⟩ => (by rw [h1] at h2; cases h2), False.elim⟩
  | .intVal _, .eqConst (.atom (.bool _)) => by
      simp only [meetTermC, satTermC]; exact ⟨fun ⟨h2, h1⟩ => (by rw [h1] at h2; cases h2), False.elim⟩
  | .intVal _, .eqConst (.atom (.str _)) => by
      simp only [meetTermC, satTermC]; exact ⟨fun ⟨h2, h1⟩ => (by rw [h1] at h2; cases h2), False.elim⟩
  | .intVal _, .eqConst (.atom (.symRef _)) => by
      simp only [meetTermC, satTermC]; exact ⟨fun ⟨h2, h1⟩ => (by rw [h1] at h2; cases h2), False.elim⟩
  | .intVal _, .eqConst (.atom .unit) => by
      simp only [meetTermC, satTermC]; exact ⟨fun ⟨h2, h1⟩ => (by rw [h1] at h2; cases h2), False.elim⟩
  | .intVal _, .eqConst (.atom .dynDim) => by
      simp only [meetTermC, satTermC]; exact ⟨fun ⟨h2, h1⟩ => (by rw [h1] at h2; cases h2), False.elim⟩
  | .intVal _, .eqConst (.ctor _ _ _) => by
      simp only [meetTermC, satTermC]; exact ⟨fun ⟨h2, h1⟩ => (by rw [h1] at h2; cases h2), False.elim⟩
  | .intVal _, .eqConst (.list _) => by
      simp only [meetTermC, satTermC]; exact ⟨fun ⟨h2, h1⟩ => (by rw [h1] at h2; cases h2), False.elim⟩
  | .intVal _, .eqConst (.dict _) => by
      simp only [meetTermC, satTermC]; exact ⟨fun ⟨h2, h1⟩ => (by rw [h1] at h2; cases h2), False.elim⟩
  | .intVal _, .eqConst (.affine _) => by
      simp only [meetTermC, satTermC]; exact ⟨fun ⟨h2, h1⟩ => (by rw [h1] at h2; cases h2), False.elim⟩
  | .intVal _, .eqConst (.intSet _) => by
      simp only [meetTermC, satTermC]; exact ⟨fun ⟨h2, h1⟩ => (by rw [h1] at h2; cases h2), False.elim⟩
  -- base vs base / param
  | .base d₁ n₁, .base d₂ n₂ => by
      simp only [meetTermC, satTermC]
      by_cases h : d₁ == d₂ && n₁ == n₂
      · simp only [h, ↓reduceIte, satTermC]
        simp only [Bool.and_eq_true, _root_.beq_iff_eq] at h
        rcases h with ⟨rfl, rfl⟩
        exact ⟨fun ⟨a, _⟩ => a, fun a => ⟨a, a⟩⟩
      · simp only [h, Bool.false_eq_true, ↓reduceIte]
        constructor
        · rintro ⟨⟨ps₁, hp₁⟩, ⟨ps₂, hp₂⟩⟩
          rw [hp₁] at hp₂; injection hp₂ with hd hn _; exact h (by simp [hd, hn])
        · exact False.elim
  | .base d₁ n₁, .param d₂ n₂ pcs => by
      simp only [meetTermC]
      by_cases h : d₁ == d₂ && n₁ == n₂
      · simp only [h, ↓reduceIte]
        simp only [Bool.and_eq_true, _root_.beq_iff_eq] at h
        rcases h with ⟨rfl, rfl⟩
        cases t with
        | ctor d' n' ts =>
            simp only [satTermC]
            constructor
            · rintro ⟨_, h2⟩; exact h2
            · rintro ⟨rfl, rfl, hp⟩; exact ⟨⟨ts, rfl⟩, rfl, rfl, hp⟩
        | _ => simp [satTermC]
      · simp only [h, Bool.false_eq_true, ↓reduceIte]
        cases t with
        | ctor d' n' ts =>
            simp only [satTermC]
            constructor
            · rintro ⟨⟨_, heq⟩, rfl, rfl, _⟩
              injection heq with hd hn _; exact h (by simp [hd, hn])
            · exact False.elim
        | _ => simp [satTermC]
  | .param d₁ n₁ pcs, .base d₂ n₂ => by
      simp only [meetTermC]
      by_cases h : d₁ == d₂ && n₁ == n₂
      · simp only [h, ↓reduceIte]
        simp only [Bool.and_eq_true, _root_.beq_iff_eq] at h
        rcases h with ⟨rfl, rfl⟩
        cases t with
        | ctor d' n' ts =>
            simp only [satTermC]
            constructor
            · rintro ⟨h1, _⟩; exact h1
            · rintro ⟨rfl, rfl, hp⟩; exact ⟨⟨rfl, rfl, hp⟩, ⟨ts, rfl⟩⟩
        | _ => simp [satTermC]
      · simp only [h, Bool.false_eq_true, ↓reduceIte]
        cases t with
        | ctor d' n' ts =>
            simp only [satTermC]
            constructor
            · rintro ⟨⟨rfl, rfl, _⟩, ⟨_, heq⟩⟩
              injection heq with hd hn _; exact h (by simp [hd, hn])
            · exact False.elim
        | _ => simp [satTermC]
  -- param vs param
  | .param d₁ n₁ pcs₁, .param d₂ n₂ pcs₂ => by
      simp only [meetTermC]
      by_cases h : d₁ == d₂ && n₁ == n₂
      · simp only [h, ↓reduceIte]
        simp only [Bool.and_eq_true, _root_.beq_iff_eq] at h
        rcases h with ⟨rfl, rfl⟩
        cases hm : meetTermCParams pcs₁ pcs₂ with
        | none =>
            simp only [Option.map_none]
            cases t with
            | ctor d' n' ts =>
                simp only [satTermC]
                constructor
                · rintro ⟨⟨rfl, rfl, hp1⟩, ⟨_, _, hp2⟩⟩
                  have hspec := meetTermCParams_spec ρ ts pcs₁ pcs₂
                  rw [hm] at hspec; exact hspec.mp ⟨hp1, hp2⟩
                · exact False.elim
            | _ => simp [satTermC]
        | some ms =>
            simp only [Option.map_some]
            cases t with
            | ctor d' n' ts =>
                simp only [satTermC]
                have hspec := meetTermCParams_spec ρ ts pcs₁ pcs₂
                rw [hm] at hspec
                constructor
                · rintro ⟨⟨rfl, rfl, hp1⟩, ⟨_, _, hp2⟩⟩
                  exact ⟨rfl, rfl, hspec.mp ⟨hp1, hp2⟩⟩
                · rintro ⟨rfl, rfl, hms⟩
                  obtain ⟨hp1, hp2⟩ := hspec.mpr hms
                  exact ⟨⟨rfl, rfl, hp1⟩, ⟨rfl, rfl, hp2⟩⟩
            | _ => simp [satTermC]
      · simp only [h, Bool.false_eq_true, ↓reduceIte]
        cases t with
        | ctor d' n' ts =>
            simp only [satTermC]
            constructor
            · rintro ⟨⟨rfl, rfl, _⟩, ⟨hd, hn, _⟩⟩; exact h (by simp [hd, hn])
            · exact False.elim
        | _ => simp [satTermC]
  -- Disjoint structural heads
  | .base _ _, .listOf _ _ => by cases t <;> simp [meetTermC, satTermC]
  | .base _ _, .intVal _ => by cases t <;> simp [meetTermC, satTermC]
  | .param _ _ _, .listOf _ _ => by cases t <;> simp [meetTermC, satTermC]
  | .param _ _ _, .intVal _ => by cases t <;> simp [meetTermC, satTermC]
  | .listOf _ _, .base _ _ => by cases t <;> simp [meetTermC, satTermC]
  | .listOf _ _, .param _ _ _ => by cases t <;> simp [meetTermC, satTermC]
  | .listOf _ _, .intVal _ => by cases t <;> simp [meetTermC, satTermC]
  | .intVal _, .base _ _ => by cases t <;> simp [meetTermC, satTermC]
  | .intVal _, .param _ _ _ => by cases t <;> simp [meetTermC, satTermC]
  | .intVal _, .listOf _ _ => by cases t <;> simp [meetTermC, satTermC]
  -- listOf vs listOf
  | .listOf e₁ len₁?, .listOf e₂ len₂? => by
      unfold meetTermC; dsimp only
      have helem : ∀ ts, (satTermCListOf ρ ts e₁ ∧ satTermCListOf ρ ts e₂) ↔
          satTermCListOf ρ ts (match meetTermC e₁ e₂ with | some m => m | none => .anyOf []) := by
        cases hm : meetTermC e₁ e₂ with
        | some m =>
            exact satTermCListOf_and ρ e₁ e₂ m fun x => by
              have h := meetTermC_spec ρ x e₁ e₂; rw [hm] at h; exact h
        | none =>
            exact satTermCListOf_empty_iff ρ e₁ e₂ fun x => by
              have h := meetTermC_spec ρ x e₁ e₂; rw [hm] at h; exact h.mp
      cases len₁? with
      | none =>
          cases t with
          | list ts =>
              unfold satTermC; dsimp only
              have hts := helem ts
              cases len₂? with
              | none =>
                  dsimp only
                  exact ⟨fun ⟨⟨a, _⟩, ⟨b, _⟩⟩ => ⟨hts.mp ⟨a, b⟩, trivial⟩,
                         fun ⟨m, _⟩ => let ⟨a, b⟩ := hts.mpr m; ⟨⟨a, trivial⟩, ⟨b, trivial⟩⟩⟩
              | some l2 =>
                  dsimp only
                  exact ⟨fun ⟨⟨a, _⟩, ⟨b, hl⟩⟩ => ⟨hts.mp ⟨a, b⟩, hl⟩,
                         fun ⟨m, hl⟩ => let ⟨a, b⟩ := hts.mpr m; ⟨⟨a, trivial⟩, ⟨b, hl⟩⟩⟩
          | _ => unfold satTermC; exact ⟨fun ⟨h, _⟩ => h, fun h => ⟨h, h⟩⟩
      | some l1 =>
          cases len₂? with
          | none =>
              cases t with
              | list ts =>
                  unfold satTermC; dsimp only
                  have hts := helem ts
                  exact ⟨fun ⟨⟨a, hl⟩, ⟨b, _⟩⟩ => ⟨hts.mp ⟨a, b⟩, hl⟩,
                         fun ⟨m, hl⟩ => let ⟨a, b⟩ := hts.mpr m; ⟨⟨a, hl⟩, ⟨b, trivial⟩⟩⟩
              | _ => unfold satTermC; exact ⟨fun ⟨h, _⟩ => h, fun h => ⟨h, h⟩⟩
          | some l2 =>
              by_cases hl : l1 == l2
              · simp only [hl, ↓reduceIte]
                have heq : l1 = l2 := _root_.beq_iff_eq.mp hl
                subst heq
                cases t with
                | list ts =>
                    unfold satTermC; dsimp only
                    have hts := helem ts
                    exact ⟨fun ⟨⟨a, hlen⟩, ⟨b, _⟩⟩ => ⟨hts.mp ⟨a, b⟩, hlen⟩,
                           fun ⟨m, hlen⟩ => let ⟨a, b⟩ := hts.mpr m; ⟨⟨a, hlen⟩, ⟨b, hlen⟩⟩⟩
                | _ => unfold satTermC; exact ⟨fun ⟨h, _⟩ => h, fun h => ⟨h, h⟩⟩
              · simp only [hl, Bool.false_eq_true, ↓reduceIte]
                cases l1 <;> cases l2 <;> try (simp [satTermC, satTermCAll]; done)
                rename_i k1 k2
                by_cases hk : k1 == k2
                · exfalso; exact hl (_root_.beq_iff_eq.mpr (congrArg IntExpr.const (_root_.beq_iff_eq.mp hk)))
                · simp only [hk, Bool.false_eq_true, ↓reduceIte]
                  cases t with
                  | list ts =>
                      unfold satTermC; dsimp only [IntExpr.eval]
                      constructor
                      · rintro ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
                        exact hk (_root_.beq_iff_eq.mpr (h1.symm.trans h2))
                      · exact False.elim
                  | _ => unfold satTermC; exact ⟨fun ⟨h, _⟩ => h, False.elim⟩
  -- intVal vs intVal
  | .intVal e₁, .intVal e₂ => by
      unfold meetTermC
      by_cases he : e₁ == e₂
      · have heq : e₁ = e₂ := _root_.beq_iff_eq.mp he; subst heq; simp [satTermC]
      · simp only [he, Bool.false_eq_true, ↓reduceIte]
        cases e₁ <;> cases e₂ <;> try (simp [satTermC, satTermCAll]; done)
        rename_i k1 k2
        by_cases hk : k1 == k2
        · exfalso; exact he (_root_.beq_iff_eq.mpr (congrArg IntExpr.const (_root_.beq_iff_eq.mp hk)))
        · simp only [hk, Bool.false_eq_true, ↓reduceIte, satTermC, IntExpr.eval]
          constructor
          · rintro ⟨rfl, h2⟩; injection h2 with ha; injection ha with heq
            exact hk (_root_.beq_iff_eq.mpr heq)
          · exact False.elim
termination_by c₁ c₂ => sizeOf c₁ + sizeOf c₂

theorem meetTermCParams_spec (ρ : Env) :
    ∀ (ts : List Term) (pcs₁ pcs₂ : List TermConstraint),
      (satTermCParams ρ ts pcs₁ ∧ satTermCParams ρ ts pcs₂) ↔
      match meetTermCParams pcs₁ pcs₂ with
      | some ms => satTermCParams ρ ts ms
      | none    => False
  | [], [], [] => by simp [meetTermCParams, satTermCParams]
  | t :: ts, p₁ :: ps₁, p₂ :: ps₂ => by
      simp only [meetTermCParams, satTermCParams]
      have h1 := meetTermC_spec ρ t p₁ p₂
      have h2 := meetTermCParams_spec ρ ts ps₁ ps₂
      cases hm1 : meetTermC p₁ p₂ with
      | none =>
          rw [hm1] at h1
          exact ⟨fun ⟨⟨a1, _⟩, ⟨b1, _⟩⟩ => h1.mp ⟨a1, b1⟩, False.elim⟩
      | some m =>
          rw [hm1] at h1
          cases hm2 : meetTermCParams ps₁ ps₂ with
          | none =>
              rw [hm2] at h2
              exact ⟨fun ⟨⟨_, a2⟩, ⟨_, b2⟩⟩ => h2.mp ⟨a2, b2⟩, False.elim⟩
          | some ms =>
              rw [hm2] at h2
              simp only [satTermCParams]
              exact ⟨fun ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ => ⟨h1.mp ⟨a1, b1⟩, h2.mp ⟨a2, b2⟩⟩,
                     fun ⟨m1, m2⟩ =>
                       let ⟨a1, b1⟩ := h1.mpr m1
                       let ⟨a2, b2⟩ := h2.mpr m2
                       ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩⟩
  | [], _ :: _, _ => by
      simp only [satTermCParams, false_and]
      cases hm : meetTermCParams (_ :: _) _ with
      | none => exact Iff.rfl
      | some ms =>
          cases ms with
          | nil =>
              exfalso
              rename_i p0 ps0 pcs2
              cases pcs2 with
              | nil => simp [meetTermCParams] at hm
              | cons q0 qs0 =>
                  simp only [meetTermCParams] at hm
                  cases h1 : meetTermC p0 q0 <;> cases h2 : meetTermCParams ps0 qs0 <;> simp [h1, h2] at hm
          | cons _ _ => simp [satTermCParams]
  | [], [], _ :: _ => by simp [meetTermCParams, satTermCParams]
  | _ :: _, [], _ => by
      simp only [satTermCParams, false_and]
      cases hm : meetTermCParams [] _ with
      | none => exact Iff.rfl
      | some ms =>
          rename_i pcs2
          cases pcs2 with
          | nil => simp [meetTermCParams] at hm; subst hm; simp [satTermCParams]
          | cons _ _ => simp [meetTermCParams] at hm
  | _ :: _, _ :: _, [] => by simp [meetTermCParams, satTermCParams]
termination_by _ pcs₁ pcs₂ => sizeOf pcs₁ + sizeOf pcs₂

theorem meetConstParams_spec (ρ : Env) :
    ∀ (ts' ts : List Term) (pcs : List TermConstraint),
      (ts' = ts ∧ satTermCParams ρ ts' pcs) ↔
      match meetConstParams ts pcs with
      | some ms => satTermCParams ρ ts' ms
      | none    => False
  | [], [], [] => by simp [meetConstParams, satTermCParams]
  | t' :: ts', t :: ts, p :: pcs => by
      simp only [meetConstParams, satTermCParams, List.cons.injEq]
      have h1 := meetTermC_spec ρ t' (.eqConst t) p
      simp only [satTermC] at h1
      have h2 := meetConstParams_spec ρ ts' ts pcs
      cases hm1 : meetTermC (.eqConst t) p with
      | none =>
          rw [hm1] at h1
          exact ⟨fun ⟨⟨ht, _⟩, ⟨hp, _⟩⟩ => h1.mp ⟨ht, hp⟩, False.elim⟩
      | some m =>
          rw [hm1] at h1
          cases hm2 : meetConstParams ts pcs with
          | none =>
              rw [hm2] at h2
              exact ⟨fun ⟨⟨_, hts⟩, ⟨_, hps⟩⟩ => h2.mp ⟨hts, hps⟩, False.elim⟩
          | some ms =>
              rw [hm2] at h2
              simp only [satTermCParams]
              exact ⟨fun ⟨⟨ht, hts⟩, ⟨hp, hps⟩⟩ => ⟨h1.mp ⟨ht, hp⟩, h2.mp ⟨hts, hps⟩⟩,
                     fun ⟨m1, m2⟩ =>
                       let ⟨ht, hp⟩ := h1.mpr m1
                       let ⟨hts, hps⟩ := h2.mpr m2
                       ⟨⟨ht, hts⟩, ⟨hp, hps⟩⟩⟩
  | [], _ :: _, _ => by
      simp only [reduceCtorEq, false_and]
      cases hm : meetConstParams (_ :: _) _ with
      | none => exact Iff.rfl
      | some ms =>
          cases ms with
          | nil =>
              exfalso
              rename_i t₀ ts₀ pcs₀
              cases pcs₀ with
              | nil => simp [meetConstParams] at hm
              | cons p₀ ps₀ =>
                  simp only [meetConstParams] at hm
                  cases h1 : meetTermC (.eqConst t₀) p₀ <;> cases h2 : meetConstParams ts₀ ps₀ <;> simp [h1, h2] at hm
          | cons _ _ => simp [satTermCParams]
  | _ :: _, [], _ => by
      simp only [List.cons_ne_nil, false_and]
      cases hm : meetConstParams [] _ with
      | none => exact Iff.rfl
      | some ms =>
          rename_i pcs₀
          cases pcs₀ with
          | nil => simp [meetConstParams] at hm; subst hm; simp [satTermCParams]
          | cons _ _ => simp [meetConstParams] at hm
  | [], [], _ :: _ => by simp [meetConstParams, satTermCParams]
  | _ :: _, _ :: _, [] => by simp [meetConstParams, satTermCParams]
termination_by _ ts pcs => sizeOf ts + sizeOf pcs + 1

theorem meetConstListOf_none (ρ : Env) :
    ∀ (ts : List Term) (elemC : TermConstraint),
      meetConstListOf ts elemC = none → ¬ satTermCListOf ρ ts elemC
  | [], _, h => by simp [meetConstListOf] at h
  | t :: ts, elemC, h => by
      simp only [meetConstListOf] at h
      intro hlist
      simp only [satTermCListOf] at hlist
      rcases hlist with ⟨h1, h2⟩
      have hs := meetTermC_spec ρ t (.eqConst t) elemC
      simp only [satTermC, true_and] at hs
      cases hm1 : meetTermC (.eqConst t) elemC with
      | none => rw [hm1] at hs; exact hs.mp h1
      | some _ =>
          rw [hm1] at h
          cases hm2 : meetConstListOf ts elemC with
          | none => exact meetConstListOf_none ρ ts elemC hm2 h2
          | some _ => rw [hm2] at h; cases h
termination_by ts elemC => sizeOf ts + sizeOf elemC + 1

theorem meetAnyLeft_spec (ρ : Env) (t : Term) :
    ∀ (cs : List TermConstraint) (c : TermConstraint),
      (satTermCAny ρ t cs ∧ satTermC ρ t c) ↔ satTermCAny ρ t (meetAnyLeft cs c)
  | [], _ => by simp [meetAnyLeft, satTermCAny]
  | x :: xs, c => by
      simp only [meetAnyLeft, satTermCAny]
      have h1 := meetTermC_spec ρ t x c
      have h2 := meetAnyLeft_spec ρ t xs c
      cases hm : meetTermC x c with
      | none =>
          rw [hm] at h1
          exact ⟨fun ⟨hx, hc⟩ => hx.elim (fun h => False.elim (h1.mp ⟨h, hc⟩)) (fun h => h2.mp ⟨h, hc⟩),
                 fun hr => let ⟨hxs, hc⟩ := h2.mpr hr; ⟨Or.inr hxs, hc⟩⟩
      | some m =>
          rw [hm] at h1
          simp only [satTermCAny]
          exact ⟨fun ⟨hx, hc⟩ => hx.elim (fun h => Or.inl (h1.mp ⟨h, hc⟩)) (fun h => Or.inr (h2.mp ⟨h, hc⟩)),
                 fun hr => hr.elim
                   (fun h => let ⟨hx, hc⟩ := h1.mpr h; ⟨Or.inl hx, hc⟩)
                   (fun h => let ⟨hxs, hc⟩ := h2.mpr h; ⟨Or.inr hxs, hc⟩)⟩
termination_by cs c => sizeOf cs + sizeOf c

theorem meetAnyRight_spec (ρ : Env) (t : Term) :
    ∀ (c : TermConstraint) (cs : List TermConstraint),
      (satTermC ρ t c ∧ satTermCAny ρ t cs) ↔ satTermCAny ρ t (meetAnyRight c cs)
  | _, [] => by simp [meetAnyRight, satTermCAny]
  | c, x :: xs => by
      simp only [meetAnyRight, satTermCAny]
      have h1 := meetTermC_spec ρ t c x
      have h2 := meetAnyRight_spec ρ t c xs
      cases hm : meetTermC c x with
      | none =>
          rw [hm] at h1
          exact ⟨fun ⟨hc, hx⟩ => hx.elim (fun h => False.elim (h1.mp ⟨hc, h⟩)) (fun h => h2.mp ⟨hc, h⟩),
                 fun hr => let ⟨hc, hxs⟩ := h2.mpr hr; ⟨hc, Or.inr hxs⟩⟩
      | some m =>
          rw [hm] at h1
          simp only [satTermCAny]
          exact ⟨fun ⟨hc, hx⟩ => hx.elim (fun h => Or.inl (h1.mp ⟨hc, h⟩)) (fun h => Or.inr (h2.mp ⟨hc, h⟩)),
                 fun hr => hr.elim
                   (fun h => let ⟨hc, hx⟩ := h1.mpr h; ⟨hc, Or.inl hx⟩)
                   (fun h => let ⟨hc, hxs⟩ := h2.mpr h; ⟨hc, Or.inr hxs⟩)⟩
termination_by c cs => sizeOf c + sizeOf cs
end


end Essence
