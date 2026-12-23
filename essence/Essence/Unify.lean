import Essence.Term
import Essence.IR

/-!
# MLIR Essence Metamodel — Canonical Principal-Signature Unifier & Typeclass Synthesizer

Implements:
1. Boundary-preserving equivalence (`ExistsAccepts`, `AllReject`, `ExtEquiv`) with exact
   `TermVar` / `RangeVar` / `IntVar` equality elimination across BOTH declarative constraints
   and 3-valued `OpaquePred` boundaries.
2. Structural parametric lattice meet (`meetTermC`) with proven exactness (`meetTermC_spec`).
3. Polymorphic cross-branch implication extraction (`implicationsOfTermC`) with proven soundness.
4. Core simplification, `RangeAt`/`RangeSat` propagation, per-variable merging, and
   difference-constraint (`IntVar`) closure with negative-cycle `Unsat` detection.
5. Principal-signature projection & 6-family MLIR Typeclass synthesis (`deriveComposite`).
-/

namespace Essence

-- ============================================================================
-- 1. Boundary-Level Equivalence (`ExistsAccepts`, `AllReject`, `ExtEquiv`)
-- ============================================================================

def Env.agreeOnExt (ext : ExtVars) (ρ₁ ρ₂ : Env) : Prop :=
  Env.agreeOn ext.tVars ext.iVars ext.rVars ρ₁ ρ₂

theorem Env.agreeOnExt_refl (ext : ExtVars) (ρ : Env) : Env.agreeOnExt ext ρ ρ :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem Env.agreeOnExt_setT_not_mem {ext : ExtVars} {ρ₁ ρ₂ : Env} {v : VarId} {t : Term}
    (h : Env.agreeOnExt ext ρ₁ ρ₂) (hnm : v ∉ ext.tVars) :
    Env.agreeOnExt ext ρ₁ (ρ₂.setT v t) := by
  refine ⟨?_, h.2.1, h.2.2⟩
  intro x hx
  have hne : x ≠ v := fun heq => hnm (heq ▸ hx)
  rw [h.1 x hx]
  simp [Env.setT, hne]

theorem Env.agreeOnExt_setI_not_mem {ext : ExtVars} {ρ₁ ρ₂ : Env} {v : VarId} {k : Int}
    (h : Env.agreeOnExt ext ρ₁ ρ₂) (hnm : v ∉ ext.iVars) :
    Env.agreeOnExt ext ρ₁ (ρ₂.setI v k) := by
  refine ⟨h.1, ?_, h.2.2⟩
  intro x hx
  have hne : x ≠ v := fun heq => hnm (heq ▸ hx)
  rw [h.2.1 x hx]
  simp [Env.setI, hne]

theorem Env.agreeOnExt_setR_not_mem {ext : ExtVars} {ρ₁ ρ₂ : Env} {r : VarId} {ts : List Term}
    (h : Env.agreeOnExt ext ρ₁ ρ₂) (hnm : r ∉ ext.rVars) :
    Env.agreeOnExt ext ρ₁ (ρ₂.setR r ts) := by
  refine ⟨h.1, h.2.1, ?_⟩
  intro x hx
  have hne : x ≠ r := fun heq => hnm (heq ▸ hx)
  rw [h.2.2 x hx]
  simp [Env.setR, hne]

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

/-- Boundary-level existential acceptance: some internal assignment extending `ρ_ext` accepts. -/
def Formula.ExistsAccepts (ext : ExtVars) (𝒪 : ExtOracle) (ρ_ext : Env) (Φ : Formula) : Prop :=
  ∃ ρ, Env.agreeOnExt ext ρ_ext ρ ∧ Φ.Accepts 𝒪 ρ

/-- Boundary-level universal rejection: every internal assignment extending `ρ_ext` rejects. -/
def Formula.AllReject (ext : ExtVars) (𝒪 : ExtOracle) (ρ_ext : Env) (Φ : Formula) : Prop :=
  ∀ ρ, Env.agreeOnExt ext ρ_ext ρ → Φ.Rejects 𝒪 ρ

/-- Exact boundary equivalence across ALL external oracles `𝒪` and ALL external environments. -/
def Formula.ExtEquiv (ext : ExtVars) (Φ₁ Φ₂ : Formula) : Prop :=
  (∀ 𝒪 ρ_ext, Φ₁.ExistsAccepts ext 𝒪 ρ_ext ↔ Φ₂.ExistsAccepts ext 𝒪 ρ_ext) ∧
  (∀ 𝒪 ρ_ext, Φ₁.AllReject ext 𝒪 ρ_ext ↔ Φ₂.AllReject ext 𝒪 ρ_ext)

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

def dedupTC : List TermConstraint → List TermConstraint
  | [] => []
  | c :: cs => if cs.contains c then dedupTC cs else c :: dedupTC cs

theorem mem_dedupTC (x : TermConstraint) (cs : List TermConstraint) :
    x ∈ dedupTC cs ↔ x ∈ cs := by
  induction cs with
  | nil => simp [dedupTC]
  | cons c rest ih =>
      simp only [dedupTC]
      by_cases h : rest.contains c
      · simp only [h, ↓reduceIte, ih, List.mem_cons]
        have hmem : c ∈ rest := List.contains_iff_mem.mp h
        exact ⟨Or.inr, fun hx => hx.elim (fun heq => heq ▸ hmem) id⟩
      · simp only [h, Bool.false_eq_true, ↓reduceIte, List.mem_cons, ih]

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
      | eqConst _ | base _ _ | param _ _ _ | listOf _ _ | intVal _ | var _ _ | anyOf _ =>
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
      | any | eqConst _ | base _ _ | param _ _ _ | listOf _ _ | intVal _ | var _ _ | allOf _ =>
          simp only [flattenAnyOf, satTermCAny, ih]

def mkAllOf (cs : List TermConstraint) : TermConstraint :=
  match dedupTC (flattenAllOf cs) with
  | []  => .any
  | [c] => c
  | ds  => .allOf ds

theorem satTermC_mkAllOf (ρ : Env) (t : Term) (cs : List TermConstraint) :
    satTermC ρ t (mkAllOf cs) ↔ satTermCAll ρ t cs := by
  have hdd : satTermCAll ρ t (dedupTC (flattenAllOf cs)) ↔ satTermCAll ρ t cs := by
    rw [← satTermCAll_flattenAllOf ρ t cs]
    simp only [satTermCAll_iff_forall, mem_dedupTC]
  simp only [mkAllOf]
  cases h : dedupTC (flattenAllOf cs) with
  | nil => rw [h] at hdd; simpa [satTermC, satTermCAll] using hdd
  | cons c rest =>
      cases rest with
      | nil => rw [h] at hdd; simpa [satTermCAll] using hdd
      | cons c2 rest2 => rw [h] at hdd; simpa [satTermC] using hdd

def mkAnyOf (cs : List TermConstraint) : Option TermConstraint :=
  match dedupTC (flattenAnyOf cs) with
  | []  => none
  | [c] => some c
  | ds  => some (.anyOf ds)

theorem satTermC_mkAnyOf (ρ : Env) (t : Term) (cs : List TermConstraint) :
    satTermCAny ρ t cs ↔
    match mkAnyOf cs with
    | some m => satTermC ρ t m
    | none   => False := by
  have hdd : satTermCAny ρ t cs ↔ satTermCAny ρ t (dedupTC (flattenAnyOf cs)) := by
    rw [← satTermCAny_flattenAnyOf ρ t cs]
    simp only [satTermCAny_iff_exists, mem_dedupTC]
  simp only [mkAnyOf]
  cases h : dedupTC (flattenAnyOf cs) with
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
  | .param d n pcs => .param d n (simplifyTCList pcs)
  | .listOf e len? => .listOf (simplifyTC e) (len?.map IntExpr.simplify)
  | .intVal e => .intVal e.simplify
  | .var v inner =>
      match simplifyTC inner with
      | .var v₂ inner₂ => if v == v₂ then .var v inner₂ else .var v (.var v₂ inner₂)
      | other => .var v other
  | .allOf cs => mkAllOf (simplifyTCList cs)
  | .anyOf cs =>
      match dedupTC (flattenAnyOf (simplifyTCList cs)) with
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
  | _, .base _ _ => Iff.rfl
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
      | any | eqConst _ | base _ _ | param _ _ _ | listOf _ _ | intVal _ | allOf _ | anyOf _ =>
          rw [hs] at ih
          simp only [satTermC] at ih ⊢
          exact ⟨fun ⟨h1, h2⟩ => ⟨h1, ih.mp h2⟩, fun ⟨h1, h2⟩ => ⟨h1, ih.mpr h2⟩⟩
  | t, .allOf cs => by
      simp only [simplifyTC, satTermC_mkAllOf, satTermC]
      exact satTermCAll_simplifyTCList ρ t cs
  | t, .anyOf cs => by
      have hdd : satTermCAny ρ t (dedupTC (flattenAnyOf (simplifyTCList cs))) ↔ satTermCAny ρ t cs := by
        calc satTermCAny ρ t (dedupTC (flattenAnyOf (simplifyTCList cs)))
          _ ↔ satTermCAny ρ t (flattenAnyOf (simplifyTCList cs)) := by
                simp only [satTermCAny_iff_exists, mem_dedupTC]
          _ ↔ satTermCAny ρ t (simplifyTCList cs) := satTermCAny_flattenAnyOf ρ t _
          _ ↔ satTermCAny ρ t cs := satTermCAny_simplifyTCList ρ t cs
      simp only [simplifyTC, satTermC]
      cases h : dedupTC (flattenAnyOf (simplifyTCList cs)) with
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
  | .allOf [], .param d n pcs => by simp [meetTermC, satTermC, satTermCAll]
  | .allOf [], .listOf e l => by simp [meetTermC, satTermC, satTermCAll]
  | .allOf [], .intVal e => by simp [meetTermC, satTermC, satTermCAll]
  | .allOf [], .allOf cs => by simp [meetTermC, satTermC, satTermCAll]
  | .eqConst t₁, .allOf [] => by simp [meetTermC, satTermC, satTermCAll]
  | .base d n, .allOf [] => by simp [meetTermC, satTermC, satTermCAll]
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
  | .allOf (a :: b :: rest), .param d n pcs => by simp [meetTermC, satTermC_mkAllOf, satTermCAll]
  | .allOf (a :: b :: rest), .listOf e l => by simp [meetTermC, satTermC_mkAllOf, satTermCAll]
  | .allOf (a :: b :: rest), .intVal e => by simp [meetTermC, satTermC_mkAllOf, satTermCAll]
  | .allOf (a :: b :: rest), .allOf (x :: y :: rs) => by simp [meetTermC, satTermC_mkAllOf, satTermCAll]
  | .eqConst t₁, .allOf (x :: y :: rs) => by simp [meetTermC, satTermC_mkAllOf, satTermCAll]
  | .base d n, .allOf (x :: y :: rs) => by simp [meetTermC, satTermC_mkAllOf, satTermCAll]
  | .param d n pcs, .allOf (x :: y :: rs) => by simp [meetTermC, satTermC_mkAllOf, satTermCAll]
  | .listOf e l, .allOf (x :: y :: rs) => by simp [meetTermC, satTermC_mkAllOf, satTermCAll]
  | .intVal e, .allOf (x :: y :: rs) => by simp [meetTermC, satTermC_mkAllOf, satTermCAll]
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

-- ============================================================================
-- 3. Polymorphic Implication Extraction (`implicationsOfTermC`)
-- ============================================================================

mutual
def collectTopVars : TermConstraint → List VarId
  | .var v inner => v :: collectTopVars inner
  | .allOf cs    => collectTopVarsList cs
  | _            => []

def collectTopVarsList : List TermConstraint → List VarId
  | [] => []
  | c :: cs => collectTopVars c ++ collectTopVarsList cs
end

mutual
def collectTopIntExprs : TermConstraint → List IntExpr
  | .intVal e                 => [e]
  | .eqConst (.atom (.int k)) => [.const k]
  | .var _ inner              => collectTopIntExprs inner
  | .allOf cs                 => collectTopIntExprsList cs
  | _                         => []

def collectTopIntExprsList : List TermConstraint → List IntExpr
  | [] => []
  | c :: cs => collectTopIntExprs c ++ collectTopIntExprsList cs
end

mutual
theorem satTermC_collectTopVars (ρ : Env) (t : Term) :
    ∀ (c : TermConstraint), satTermC ρ t c → ∀ v ∈ collectTopVars c, ρ.tVal v = t
  | .var v inner, h, x, hx => by
      simp only [satTermC] at h
      rcases h with ⟨hv, hi⟩
      simp only [collectTopVars, List.mem_cons] at hx
      cases hx with
      | inl h => subst h; exact hv
      | inr h => exact satTermC_collectTopVars ρ t inner hi x h
  | .allOf cs, hall, x, hx => satTermC_collectTopVarsList ρ t cs (by simpa [satTermC] using hall) x hx
  | .any, _, _, hx | .eqConst _, _, _, hx | .base _ _, _, _, hx
  | .param _ _ _, _, _, hx | .listOf _ _, _, _, hx | .intVal _, _, _, hx
  | .anyOf _, _, _, hx => by simp [collectTopVars] at hx

theorem satTermC_collectTopVarsList (ρ : Env) (t : Term) :
    ∀ (cs : List TermConstraint), satTermCAll ρ t cs → ∀ v ∈ collectTopVarsList cs, ρ.tVal v = t
  | [], _, _, hx => by simp [collectTopVarsList] at hx
  | c :: cs, h, x, hx => by
      simp only [satTermCAll] at h
      rcases h with ⟨h1, h2⟩
      simp only [collectTopVarsList, List.mem_append] at hx
      cases hx with
      | inl hx1 => exact satTermC_collectTopVars ρ t c h1 x hx1
      | inr hx2 => exact satTermC_collectTopVarsList ρ t cs h2 x hx2
end

mutual
theorem satTermC_collectTopIntExprs (ρ : Env) (t : Term) :
    ∀ (c : TermConstraint), satTermC ρ t c →
      ∀ e ∈ collectTopIntExprs c, t = .atom (.int (e.eval ρ.iVal))
  | .intVal e, h, x, hx => by
      simp only [collectTopIntExprs, List.mem_singleton] at hx
      subst hx; simp only [satTermC] at h; exact h
  | .eqConst (.atom (.int k)), h, x, hx => by
      simp only [collectTopIntExprs, List.mem_singleton] at hx
      subst hx; simp only [satTermC, IntExpr.eval] at h ⊢; exact h
  | .var _ inner, h, x, hx => by
      simp only [satTermC] at h
      exact satTermC_collectTopIntExprs ρ t inner h.2 x hx
  | .allOf cs, hall, x, hx => satTermC_collectTopIntExprsList ρ t cs (by simpa [satTermC] using hall) x hx
  | .any, _, _, hx | .eqConst (.atom (.bool _)), _, _, hx | .eqConst (.atom (.str _)), _, _, hx
  | .eqConst (.atom (.symRef _)), _, _, hx | .eqConst (.atom .unit), _, _, hx
  | .eqConst (.atom .dynDim), _, _, hx | .eqConst (.ctor _ _ _), _, _, hx
  | .eqConst (.list _), _, _, hx | .eqConst (.dict _), _, _, hx
  | .eqConst (.affine _), _, _, hx | .eqConst (.intSet _), _, _, hx
  | .base _ _, _, _, hx | .param _ _ _, _, _, hx | .listOf _ _, _, _, hx
  | .anyOf _, _, _, hx => by simp [collectTopIntExprs] at hx

theorem satTermC_collectTopIntExprsList (ρ : Env) (t : Term) :
    ∀ (cs : List TermConstraint), satTermCAll ρ t cs →
      ∀ e ∈ collectTopIntExprsList cs, t = .atom (.int (e.eval ρ.iVal))
  | [], _, _, hx => by simp [collectTopIntExprsList] at hx
  | c :: cs, h, x, hx => by
      simp only [satTermCAll] at h
      rcases h with ⟨h1, h2⟩
      simp only [collectTopIntExprsList, List.mem_append] at hx
      cases hx with
      | inl hx1 => exact satTermC_collectTopIntExprs ρ t c h1 x hx1
      | inr hx2 => exact satTermC_collectTopIntExprsList ρ t cs h2 x hx2
end

def pairwiseTermEqs : List VarId → List Constraint
  | [] => []
  | v0 :: vs => vs.map (Constraint.termEq v0)

def pairwiseIntEqs : List IntExpr → List Constraint
  | [] => []
  | e0 :: es => es.map (Constraint.intRel .eq e0)

theorem pairwiseTermEqs_sound (ρ : Env) (t : Term) (vs : List VarId)
    (h : ∀ v ∈ vs, ρ.tVal v = t) :
    ∀ c ∈ pairwiseTermEqs vs, satConstraint ρ c := by
  cases vs with
  | nil => intro c hc; simp [pairwiseTermEqs] at hc
  | cons v0 rest =>
      intro c hc
      simp only [pairwiseTermEqs, List.mem_map] at hc
      rcases hc with ⟨v, hv, rfl⟩
      simp only [satConstraint]
      rw [h v0 (by simp), h v (by simp [hv])]

theorem pairwiseIntEqs_sound (ρ : Env) (t : Term) (es : List IntExpr)
    (h : ∀ e ∈ es, t = .atom (.int (e.eval ρ.iVal))) :
    ∀ c ∈ pairwiseIntEqs es, satConstraint ρ c := by
  cases es with
  | nil => intro c hc; simp [pairwiseIntEqs] at hc
  | cons e0 rest =>
      intro c hc
      simp only [pairwiseIntEqs, List.mem_map] at hc
      rcases hc with ⟨e, he, rfl⟩
      simp only [satConstraint, IntCmp.eval]
      have h1 := h e0 (by simp)
      have h2 := h e (by simp [he])
      rw [h1] at h2
      injection h2 with ha
      injection ha

def listIntersectC (a b : List Constraint) : List Constraint :=
  a.filter fun c => b.contains c

-- Extract sound logical consequences from a `TermConstraint`, including across `anyOf`
-- branches via exact intersection (enabling polymorphic container unification such as
-- `arith.extsi → arith.addi` without any ad-hoc rules!).
mutual
def implicationsOfTermC : TermConstraint → List Constraint
  | .var v inner =>
      let eqs := pairwiseTermEqs (v :: collectTopVars inner)
      let ieqs := pairwiseIntEqs (collectTopIntExprs inner)
      let selfSat := match inner with
        | .any => []
        | _    => [Constraint.termSat v inner]
      selfSat ++ eqs ++ ieqs ++ implicationsOfTermC inner
  | .param _ _ pcs => implicationsOfTermCParams pcs
  | .allOf cs =>
      pairwiseTermEqs (collectTopVarsList cs) ++
      pairwiseIntEqs (collectTopIntExprsList cs) ++
      implicationsOfTermCAll cs
  | .anyOf [] => []
  | .anyOf (c :: cs) => implicationsOfTermCAny (implicationsOfTermC c) cs
  | _ => []

def implicationsOfTermCParams : List TermConstraint → List Constraint
  | [] => []
  | p :: ps => implicationsOfTermC p ++ implicationsOfTermCParams ps

def implicationsOfTermCAll : List TermConstraint → List Constraint
  | [] => []
  | c :: cs => implicationsOfTermC c ++ implicationsOfTermCAll cs

def implicationsOfTermCAny (acc : List Constraint) : List TermConstraint → List Constraint
  | [] => acc
  | c :: cs => implicationsOfTermCAny (listIntersectC acc (implicationsOfTermC c)) cs
end

theorem mem_listIntersectC {c : Constraint} {a b : List Constraint} :
    c ∈ listIntersectC a b ↔ c ∈ a ∧ c ∈ b := by
  simp only [listIntersectC, List.mem_filter, List.contains_iff_mem]

theorem implicationsOfTermCAny_subset_acc (acc : List Constraint) (cs : List TermConstraint) :
    ∀ ic ∈ implicationsOfTermCAny acc cs, ic ∈ acc := by
  induction cs generalizing acc with
  | nil => intro ic h; exact h
  | cons c rest ih =>
      intro ic h
      have h1 := ih (listIntersectC acc (implicationsOfTermC c)) ic h
      exact (mem_listIntersectC.mp h1).1

theorem implicationsOfTermCAny_subset_mem (acc : List Constraint) (cs : List TermConstraint)
    (c : TermConstraint) (hc : c ∈ cs) :
    ∀ ic ∈ implicationsOfTermCAny acc cs, ic ∈ implicationsOfTermC c := by
  induction cs generalizing acc with
  | nil => cases hc
  | cons hd tl ih =>
      intro ic hic
      simp only [List.mem_cons] at hc
      cases hc with
      | inl heq =>
          subst heq
          have h1 := implicationsOfTermCAny_subset_acc (listIntersectC acc (implicationsOfTermC c)) tl ic hic
          exact (mem_listIntersectC.mp h1).2
      | inr htl =>
          exact ih (listIntersectC acc (implicationsOfTermC hd)) htl ic hic

-- (`satTermCAny_iff_exists` proved in Section 2 above)

mutual
theorem implicationsOfTermC_sound (ρ : Env) :
    ∀ (t : Term) (c : TermConstraint),
      satTermC ρ t c → ∀ ic ∈ implicationsOfTermC c, satConstraint ρ ic
  | t, .var v inner, h, ic, hic => by
      simp only [satTermC] at h
      rcases h with ⟨hv, hi⟩
      simp only [implicationsOfTermC, List.mem_append] at hic
      rcases hic with ((hself | heq) | hieq) | hrec
      · cases inner <;> simp at hself
        all_goals subst hself; simp only [satConstraint, hv]; exact hi
      · exact pairwiseTermEqs_sound ρ t (v :: collectTopVars inner) (fun x hx => by
          simp only [List.mem_cons] at hx
          cases hx with
          | inl h => subst h; exact hv
          | inr h => exact satTermC_collectTopVars ρ t inner hi x h) ic heq
      · exact pairwiseIntEqs_sound ρ t (collectTopIntExprs inner)
          (satTermC_collectTopIntExprs ρ t inner hi) ic hieq
      · exact implicationsOfTermC_sound ρ t inner hi ic hrec
  | .ctor _ _ ts, .param _ _ pcs, h, ic, hic => by
      simp only [satTermC] at h
      exact implicationsOfTermCParams_sound ρ ts pcs h.2.2 ic hic
  | .atom _, .param _ _ _, h, _, _ => by simp [satTermC] at h
  | .list _, .param _ _ _, h, _, _ => by simp [satTermC] at h
  | .dict _, .param _ _ _, h, _, _ => by simp [satTermC] at h
  | .affine _, .param _ _ _, h, _, _ => by simp [satTermC] at h
  | .intSet _, .param _ _ _, h, _, _ => by simp [satTermC] at h
  | t, .allOf cs, hall, ic, hic => by
      have hall' : satTermCAll ρ t cs := by simpa [satTermC] using hall
      simp only [implicationsOfTermC, List.mem_append] at hic
      rcases hic with (heq | hieq) | hrec
      · exact pairwiseTermEqs_sound ρ t (collectTopVarsList cs)
          (satTermC_collectTopVarsList ρ t cs hall') ic heq
      · exact pairwiseIntEqs_sound ρ t (collectTopIntExprsList cs)
          (satTermC_collectTopIntExprsList ρ t cs hall') ic hieq
      · exact implicationsOfTermCAll_sound ρ t cs hall' ic hrec
  | _, .anyOf [], h, _, _ => by simp [satTermC, satTermCAny] at h
  | t, .anyOf (c :: cs), hany, ic, hic => by
      simp only [satTermC, satTermCAny] at hany
      cases hany with
      | inl hc =>
          have hmem := implicationsOfTermCAny_subset_acc (implicationsOfTermC c) cs ic hic
          exact implicationsOfTermC_sound ρ t c hc ic hmem
      | inr hcs =>
          obtain ⟨c', hc'mem, hc'sat⟩ := (satTermCAny_iff_exists ρ t cs).mp hcs
          have hmem := implicationsOfTermCAny_subset_mem (implicationsOfTermC c) cs c' hc'mem ic hic
          exact implicationsOfTermC_sound ρ t c' hc'sat ic hmem
  | _, .any, _, _, hic | _, .eqConst _, _, _, hic | _, .base _ _, _, _, hic
  | _, .listOf _ _, _, _, hic | _, .intVal _, _, _, hic => by
      simp [implicationsOfTermC] at hic

theorem implicationsOfTermCParams_sound (ρ : Env) :
    ∀ (ts : List Term) (pcs : List TermConstraint),
      satTermCParams ρ ts pcs → ∀ ic ∈ implicationsOfTermCParams pcs, satConstraint ρ ic
  | [], [], _, _, hic => by simp [implicationsOfTermCParams] at hic
  | t :: ts, p :: pcs, h, ic, hic => by
      simp only [satTermCParams] at h
      rcases h with ⟨h1, h2⟩
      simp only [implicationsOfTermCParams, List.mem_append] at hic
      cases hic with
      | inl h => exact implicationsOfTermC_sound ρ t p h1 ic h
      | inr h => exact implicationsOfTermCParams_sound ρ ts pcs h2 ic h
  | [], _ :: _, h, _, _ => by simp [satTermCParams] at h
  | _ :: _, [], h, _, _ => by simp [satTermCParams] at h

theorem implicationsOfTermCAll_sound (ρ : Env) (t : Term) :
    ∀ (cs : List TermConstraint),
      satTermCAll ρ t cs → ∀ ic ∈ implicationsOfTermCAll cs, satConstraint ρ ic
  | [], _, _, hic => by simp [implicationsOfTermCAll] at hic
  | c :: cs, h, ic, hic => by
      simp only [satTermCAll] at h
      rcases h with ⟨h1, h2⟩
      simp only [implicationsOfTermCAll, List.mem_append] at hic
      cases hic with
      | inl h => exact implicationsOfTermC_sound ρ t c h1 ic h
      | inr h => exact implicationsOfTermCAll_sound ρ t cs h2 ic h
end

-- ============================================================================
-- 4. Core Unpacking, Merging (`meetTermC`) & Range/Eq Propagation
-- ============================================================================

def unpackOne : Constraint → List Constraint
  | .termSat v tc =>
      match simplifyTC tc with
      | .any          => []
      | .allOf cs     => cs.map (Constraint.termSat v)
      | .var u inner  => [.termEq u v, .termSat v inner]
      | other         => [.termSat v other]
  | .termEq v₁ v₂              => if v₁ == v₂ then [] else [.termEq v₁ v₂]
  | .rangeEq r₁ r₂             => if r₁ == r₂ then [] else [.rangeEq r₁ r₂]
  | .intRel cmp a b            =>
      let a' := a.simplify
      let b' := b.simplify
      match a', b' with
      | .const k₁, .const k₂ =>
          if cmp.evalBool k₁ k₂ then [] else [.intRel cmp a' b']
      | _, _ => [.intRel cmp a' b']
  | .rangeLenEq r le           => [.rangeLenEq r le.simplify]
  | .rangeAt r idx v           => [.rangeAt r idx.simplify v]
  | .dimSum r ax out           => [.dimSum r ax.simplify out.simplify]
  | other                      => [other]

def unpackCore (cs : List Constraint) : List Constraint :=
  cs.foldr (fun c acc => unpackOne c ++ acc) []

theorem satCore_unpackOne (ρ : Env) (c : Constraint) :
    satCore ρ (unpackOne c) ↔ satConstraint ρ c := by
  cases c with
  | termSat v tc =>
      simp only [unpackOne, satConstraint]
      have hs := satTermC_simplifyTC ρ (ρ.tVal v) tc
      cases htc : simplifyTC tc with
      | any =>
          rw [htc] at hs; simp only [satTermC] at hs
          simp only [satCore, List.not_mem_nil, false_implies]
          exact ⟨fun _ => hs.mp trivial, fun _ _ => trivial⟩
      | allOf ds =>
          rw [htc] at hs; simp only [satTermC, satTermCAll_iff_forall] at hs
          rw [← hs]
          simp only [satCore, List.mem_map, satConstraint]
          exact ⟨fun h d hd => h (Constraint.termSat v d) ⟨d, hd, rfl⟩,
                 fun h c ⟨d, hd, hEq⟩ => hEq ▸ h d hd⟩
      | var u inner =>
          rw [htc] at hs; simp only [satTermC] at hs
          rw [← hs]
          simp only [satCore, List.mem_cons, List.not_mem_nil, or_false,
            forall_eq_or_imp, forall_eq, satConstraint]
      | eqConst _ | base _ _ | param _ _ _ | listOf _ _ | intVal _ | anyOf _ =>
          rw [htc] at hs
          simp only [satCore, List.mem_singleton, forall_eq, satConstraint]
          exact hs
  | termEq v₁ v₂ =>
      simp only [unpackOne, satConstraint]
      by_cases h : v₁ == v₂
      · have heq : v₁ = v₂ := _root_.beq_iff_eq.mp h; subst heq; simp [satCore]
      · simp [h, satCore, satConstraint]
  | rangeEq r₁ r₂ =>
      simp only [unpackOne, satConstraint]
      by_cases h : r₁ == r₂
      · have heq : r₁ = r₂ := _root_.beq_iff_eq.mp h; subst heq; simp [satCore]
      · simp [h, satCore, satConstraint]
  | intRel cmp a b =>
      simp only [unpackOne]
      have ha : a.simplify.eval ρ.iVal = a.eval ρ.iVal := IntExpr.eval_simplify ρ.iVal a
      have hb : b.simplify.eval ρ.iVal = b.eval ρ.iVal := IntExpr.eval_simplify ρ.iVal b
      cases ha' : a.simplify <;> cases hb' : b.simplify
      all_goals
        try (simp only [satCore, List.mem_singleton, forall_eq, satConstraint, ← ha', ← hb', ha, hb]; done)
      rename_i k1 k2
      by_cases hk : cmp.evalBool k1 k2
      · simp only [hk, ↓reduceIte, satCore, List.not_mem_nil, false_implies, satConstraint]
        have he := (IntCmp.evalBool_iff cmp k1 k2).mp hk
        exact ⟨fun _ => by rw [← ha, ← hb, ha', hb']; exact he, fun _ _ => trivial⟩
      · simp only [hk, Bool.false_eq_true, ↓reduceIte, satCore, List.mem_singleton, forall_eq,
          satConstraint, ← ha', ← hb', ha, hb]
  | rangeLenEq r le =>
      simp only [unpackOne, satCore, List.mem_singleton, forall_eq, satConstraint, IntExpr.eval_simplify]
  | rangeAt r idx v =>
      simp only [unpackOne, satCore, List.mem_singleton, forall_eq, satConstraint, IntExpr.eval_simplify]
  | dimSum r ax out =>
      simp only [unpackOne, satCore, List.mem_singleton, forall_eq, satConstraint, IntExpr.eval_simplify]
  | compatShp _ _ | rangeSat _ _ =>
      simp [unpackOne, satCore]

theorem satCore_append (ρ : Env) (a b : List Constraint) :
    satCore ρ (a ++ b) ↔ satCore ρ a ∧ satCore ρ b := by
  simp only [satCore, List.mem_append]
  constructor
  · intro h; exact ⟨fun c hc => h c (Or.inl hc), fun c hc => h c (Or.inr hc)⟩
  · rintro ⟨h1, h2⟩ c (hc | hc); exact h1 c hc; exact h2 c hc

theorem satCore_unpackCore (ρ : Env) (cs : List Constraint) :
    satCore ρ (unpackCore cs) ↔ satCore ρ cs := by
  induction cs with
  | nil => simp [unpackCore, satCore]
  | cons c rest ih =>
      simp only [unpackCore, List.foldr_cons, satCore_append, satCore_unpackOne]
      simp only [unpackCore] at ih
      rw [ih]
      simp only [satCore, List.mem_cons, forall_eq_or_imp]

/-- Merge all `termSat v tc` constraints per variable `v` via `meetTermC`. -/
def insertTermSatMap (v : VarId) (tc : TermConstraint) :
    List (VarId × TermConstraint) → Option (List (VarId × TermConstraint))
  | [] => some [(v, simplifyTC tc)]
  | (u, cur) :: rest =>
      if u == v then
        if cur == tc then some ((u, cur) :: rest)
        else (meetTermC cur tc).map fun m => (u, simplifyTC m) :: rest
      else
        (insertTermSatMap v tc rest).map fun r => (u, cur) :: r

def satTermMap (ρ : Env) (m : List (VarId × TermConstraint)) : Prop :=
  ∀ p ∈ m, satTermC ρ (ρ.tVal p.1) p.2

theorem insertTermSatMap_spec (ρ : Env) (v : VarId) (tc : TermConstraint)
    (m : List (VarId × TermConstraint)) :
    (satTermC ρ (ρ.tVal v) tc ∧ satTermMap ρ m) ↔
    match insertTermSatMap v tc m with
    | some m' => satTermMap ρ m'
    | none    => False := by
  induction m with
  | nil =>
      simp only [insertTermSatMap, satTermMap, List.mem_singleton, forall_eq,
        List.not_mem_nil, false_implies, satTermC_simplifyTC]
      exact ⟨fun ⟨h, _⟩ => h, fun h => ⟨h, fun _ => trivial⟩⟩
  | cons hd tl ih =>
      rcases hd with ⟨u, cur⟩
      simp only [insertTermSatMap]
      by_cases huv : u == v
      · have heq : u = v := _root_.beq_iff_eq.mp huv
        subst heq
        simp only [huv, ↓reduceIte]
        by_cases hsame : cur == tc
        · have hce : cur = tc := _root_.beq_iff_eq.mp hsame
          subst hce
          simp only [hsame, ↓reduceIte, satTermMap, List.mem_cons, forall_eq_or_imp]
          exact ⟨fun ⟨_, hcur, htl⟩ => ⟨hcur, htl⟩, fun ⟨hcur, htl⟩ => ⟨hcur, hcur, htl⟩⟩
        · simp only [hsame, Bool.false_eq_true, ↓reduceIte]
          have hm := meetTermC_spec ρ (ρ.tVal u) cur tc
          cases hres : meetTermC cur tc with
          | none =>
              rw [hres] at hm
              simp only [Option.map_none]
              exact ⟨fun ⟨h1, h2⟩ => hm.mp ⟨h2 (u, cur) (by simp), h1⟩, False.elim⟩
          | some mc =>
              rw [hres] at hm
              simp only [Option.map_some, satTermMap, List.mem_cons, forall_eq_or_imp, satTermC_simplifyTC]
              exact ⟨fun ⟨h1, ⟨hcur, htl⟩⟩ => ⟨hm.mp ⟨hcur, h1⟩, htl⟩,
                     fun ⟨hmc, htl⟩ => let ⟨hcur, h1⟩ := hm.mpr hmc; ⟨h1, ⟨hcur, htl⟩⟩⟩
      · simp only [huv, Bool.false_eq_true, ↓reduceIte]
        cases hres : insertTermSatMap v tc tl with
        | none =>
            rw [hres] at ih
            simp only [Option.map_none, satTermMap, List.mem_cons, forall_eq_or_imp] at ih ⊢
            exact ⟨fun ⟨h1, ⟨_, htl⟩⟩ => ih.mp ⟨h1, htl⟩, False.elim⟩
        | some tl' =>
            rw [hres] at ih
            simp only [Option.map_some, satTermMap, List.mem_cons, forall_eq_or_imp] at ih ⊢
            exact ⟨fun ⟨h1, ⟨hcur, htl⟩⟩ => ⟨hcur, ih.mp ⟨h1, htl⟩⟩,
                   fun ⟨hcur, htl'⟩ => let ⟨h1, htl⟩ := ih.mpr htl'; ⟨h1, ⟨hcur, htl⟩⟩⟩

def mergeTermSatsLoop :
    List Constraint → List (VarId × TermConstraint) → List Constraint →
    Option (List (VarId × TermConstraint) × List Constraint)
  | [], tmap, others => some (tmap, others.reverse)
  | .termSat v tc :: rest, tmap, others =>
      match insertTermSatMap v tc tmap with
      | none => none
      | some tmap' => mergeTermSatsLoop rest tmap' others
  | c :: rest, tmap, others =>
      mergeTermSatsLoop rest tmap (c :: others)

def mergeTermSats (cs : List Constraint) : Option (List Constraint) :=
  (mergeTermSatsLoop cs [] []).map fun (tmap, others) =>
    tmap.map (fun (v, tc) => Constraint.termSat v tc) ++ others

theorem mergeTermSatsLoop_spec (ρ : Env) (cs : List Constraint)
    (tmap : List (VarId × TermConstraint)) (others : List Constraint) :
    (satCore ρ cs ∧ satTermMap ρ tmap ∧ satCore ρ others) ↔
    match mergeTermSatsLoop cs tmap others with
    | some (tm, os) => satTermMap ρ tm ∧ satCore ρ os
    | none          => False := by
  induction cs generalizing tmap others with
  | nil =>
      simp only [mergeTermSatsLoop, satCore, List.mem_reverse]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨fun _ hc => (by cases hc), h⟩⟩
  | cons c rest ih =>
      have hother := ih tmap (c :: others)
      cases c with
      | termSat v tc =>
          simp only [mergeTermSatsLoop]
          have hins := insertTermSatMap_spec ρ v tc tmap
          cases h1 : insertTermSatMap v tc tmap with
          | none =>
              rw [h1] at hins
              exact ⟨fun ⟨hc, htm, _⟩ => hins.mp ⟨hc (Constraint.termSat v tc) (by simp), htm⟩, False.elim⟩
          | some tmap' =>
              rw [h1] at hins
              have h2 := ih tmap' others
              have hc_iff : satCore ρ (Constraint.termSat v tc :: rest) ↔
                  satTermC ρ (ρ.tVal v) tc ∧ satCore ρ rest := by
                simp only [satCore, List.mem_cons, forall_eq_or_imp, satConstraint]
              rw [hc_iff]
              refine Iff.trans ?_ h2
              exact ⟨fun ⟨⟨hv, hr⟩, ⟨htm, ho⟩⟩ => ⟨hr, hins.mp ⟨hv, htm⟩, ho⟩,
                     fun ⟨hr, htm', ho⟩ => let ⟨hv, htm⟩ := hins.mpr htm'; ⟨⟨hv, hr⟩, ⟨htm, ho⟩⟩⟩
      | termEq _ _ | compatShp _ _ | rangeSat _ _ | rangeEq _ _
      | rangeAt _ _ _ | rangeLenEq _ _ | intRel _ _ _ | dimSum _ _ _ =>
          simp only [mergeTermSatsLoop]
          simp only [satCore, List.mem_cons, forall_eq_or_imp] at hother ⊢
          refine Iff.trans ?_ hother
          exact ⟨fun ⟨⟨hc, hr⟩, ⟨htm, ho⟩⟩ => ⟨hr, htm, ⟨hc, ho⟩⟩,
                 fun ⟨hr, htm, ⟨hc, ho⟩⟩ => ⟨⟨hc, hr⟩, ⟨htm, ho⟩⟩⟩

theorem mergeTermSats_spec (ρ : Env) (cs : List Constraint) :
    satCore ρ cs ↔
    match mergeTermSats cs with
    | some cs' => satCore ρ cs'
    | none     => False := by
  simp only [mergeTermSats]
  have h := mergeTermSatsLoop_spec ρ cs [] []
  have hnil1 : satTermMap ρ [] := fun _ hx => by cases hx
  have hnil2 : satCore ρ [] := fun _ hx => by cases hx
  have hsimp : satCore ρ cs ↔
      match mergeTermSatsLoop cs [] [] with
      | some (tm, os) => satTermMap ρ tm ∧ satCore ρ os
      | none          => False :=
    ⟨fun hc => h.mp ⟨hc, hnil1, hnil2⟩, fun hr => (h.mpr hr).1⟩
  cases hl : mergeTermSatsLoop cs [] [] with
  | none => rw [hl] at hsimp; simp only [Option.map_none]; exact hsimp
  | some p =>
      rcases p with ⟨tm, os⟩
      rw [hl] at hsimp
      simp only [Option.map_some, satCore_append]
      have htm : satCore ρ (tm.map fun x => Constraint.termSat x.1 x.2) ↔ satTermMap ρ tm := by
        simp only [satCore, satTermMap, List.mem_map]
        constructor
        · intro h1 x hx; exact h1 _ ⟨x, hx, rfl⟩
        · rintro h1 _ ⟨x, hx, rfl⟩; exact h1 x hx
      rw [htm]; exact hsimp

theorem satTermCListOf_getElem? (ρ : Env) (ts : List Term) (tc : TermConstraint) (i : Nat) (t : Term)
    (hlist : satTermCListOf ρ ts tc) (hget : ts[i]? = some t) :
    satTermC ρ t tc := by
  induction ts generalizing i with
  | nil => simp at hget
  | cons hd tl ih =>
      simp only [satTermCListOf] at hlist
      cases i with
      | zero => simp at hget; subst hget; exact hlist.1
      | succ k => simp at hget; exact ih k hlist.2 hget

def dedupAdd (existing extra : List Constraint) : List Constraint :=
  extra.filter fun c => !existing.contains c

def propTermSatOne : Constraint → List Constraint
  | .termSat _ tc => implicationsOfTermC tc
  | _ => []

def propRangeAtEqOne (cs : List Constraint) : Constraint → List Constraint
  | .rangeAt r1 (.const i1) v1 =>
      cs.filterMap fun c2 =>
        match c2 with
        | .rangeAt r2 (.const i2) v2 =>
            if r1 == r2 && i1 == i2 && v1 != v2 then some (Constraint.termEq v1 v2) else none
        | _ => none
  | _ => []

def propRangeSatOne (cs : List Constraint) : Constraint → List Constraint
  | .rangeSat r1 (.rangeOf tc) =>
      cs.filterMap fun c2 =>
        match c2 with
        | .rangeAt r2 _ v => if r1 == r2 then some (Constraint.termSat v tc) else none
        | _ => none
  | .rangeSat r1 (.single tc) =>
      Constraint.rangeLenEq r1 (.const 1) ::
      cs.filterMap fun c2 =>
        match c2 with
        | .rangeAt r2 (.const 0) v => if r1 == r2 then some (Constraint.termSat v tc) else none
        | _ => none
  | _ => []

def propTermEqOne (cs : List Constraint) : Constraint → List Constraint
  | .termEq v1 v2 =>
      cs.filterMap fun c2 =>
        match c2 with
        | .termSat u tc =>
            if u == v1 then some (Constraint.termSat v2 tc)
            else if u == v2 then some (Constraint.termSat v1 tc)
            else none
        | _ => none
  | _ => []

def propagateDerived (cs : List Constraint) : List Constraint :=
  let fromTermSat := cs.foldr (fun c acc => propTermSatOne c ++ acc) []
  let fromRangeAtEq := cs.foldr (fun c acc => propRangeAtEqOne cs c ++ acc) []
  let fromRangeSat := cs.foldr (fun c acc => propRangeSatOne cs c ++ acc) []
  let fromTermEq := cs.foldr (fun c acc => propTermEqOne cs c ++ acc) []
  dedupAdd cs (fromTermSat ++ fromRangeAtEq ++ fromRangeSat ++ fromTermEq)

theorem foldr_append_mem {α β : Type} (f : α → List β) (xs : List α) (y : β) :
    y ∈ xs.foldr (fun a acc => f a ++ acc) [] ↔ ∃ a ∈ xs, y ∈ f a := by
  induction xs with
  | nil => simp
  | cons hd tl ih =>
      simp only [List.foldr_cons, List.mem_append, List.mem_cons, ih]
      constructor
      · rintro (h | ⟨a, ha, hy⟩)
        · exact ⟨hd, Or.inl rfl, h⟩
        · exact ⟨a, Or.inr ha, hy⟩
      · rintro ⟨a, rfl | ha, hy⟩
        · exact Or.inl hy
        · exact Or.inr ⟨a, ha, hy⟩

theorem propagateDerived_sound (ρ : Env) (cs : List Constraint) (hsat : satCore ρ cs) :
    ∀ c ∈ propagateDerived cs, satConstraint ρ c := by
  intro c hc
  simp only [propagateDerived, dedupAdd, List.mem_filter, List.mem_append] at hc
  rcases hc with ⟨(((h1 | h2) | h3) | h4), _⟩
  · obtain ⟨c0, hc0, hmem⟩ := (foldr_append_mem propTermSatOne cs c).mp h1
    cases c0 with
    | termSat v tc =>
        exact implicationsOfTermC_sound ρ (ρ.tVal v) tc (hsat _ hc0) c hmem
    | _ => simp [propTermSatOne] at hmem
  · obtain ⟨c1, hc1, hmem⟩ := (foldr_append_mem (propRangeAtEqOne cs) cs c).mp h2
    cases c1 with
    | rangeAt r1 idx1 v1 =>
        cases idx1 with
        | const i1 =>
            simp only [propRangeAtEqOne, List.mem_filterMap] at hmem
            rcases hmem with ⟨c2, hc2, hopt⟩
            cases c2 with
            | rangeAt r2 idx2 v2 =>
                cases idx2 with
                | const i2 =>
                    by_cases hcond : r1 == r2 && i1 == i2 && v1 != v2
                    · simp only [hcond, ↓reduceIte, Option.some.injEq] at hopt
                      subst hopt
                      simp only [Bool.and_eq_true, _root_.beq_iff_eq] at hcond
                      rcases hcond with ⟨⟨rfl, rfl⟩, _⟩
                      have hsat1 := hsat _ hc1
                      have hsat2 := hsat _ hc2
                      simp only [satConstraint, IntExpr.eval] at hsat1 hsat2 ⊢
                      have heq : some (ρ.tVal v1) = some (ρ.tVal v2) := hsat1.2.symm.trans hsat2.2
                      injection heq
                    · simp [hcond] at hopt
                | _ => cases hopt
            | _ => cases hopt
        | _ => simp [propRangeAtEqOne] at hmem
    | _ => simp [propRangeAtEqOne] at hmem
  · obtain ⟨c1, hc1, hmem⟩ := (foldr_append_mem (propRangeSatOne cs) cs c).mp h3
    cases c1 with
    | rangeSat r1 rc1 =>
        cases rc1 with
        | rangeOf tc =>
            simp only [propRangeSatOne, List.mem_filterMap] at hmem
            rcases hmem with ⟨c2, hc2, hopt⟩
            cases c2 with
            | rangeAt r2 idx2 v =>
                by_cases hreq : r1 == r2
                · simp only [hreq, ↓reduceIte, Option.some.injEq] at hopt
                  subst hopt
                  have hr : r1 = r2 := _root_.beq_iff_eq.mp hreq; subst hr
                  have hsat1 := hsat _ hc1
                  have hsat2 := hsat _ hc2
                  simp only [satConstraint, satRangeC] at hsat1 hsat2 ⊢
                  exact satTermCListOf_getElem? ρ (ρ.rVal r1) tc (idx2.eval ρ.iVal).toNat (ρ.tVal v)
                    hsat1 hsat2.2
                · simp [hreq] at hopt
            | _ => cases hopt
        | single tc =>
            simp only [propRangeSatOne, List.mem_cons, List.mem_filterMap] at hmem
            rcases hmem with rfl | ⟨c2, hc2, hopt⟩
            · have hsat1 := hsat _ hc1
              simp only [satConstraint, satRangeC, IntExpr.eval] at hsat1 ⊢
              rcases hsat1 with ⟨t, ht, _⟩
              rw [ht]; rfl
            · cases c2 with
              | rangeAt r2 idx2 v =>
                  cases idx2 with
                  | const i2 =>
                      cases i2 with
                      | ofNat n =>
                          cases n with
                          | zero =>
                              change (if r1 == r2 then some (Constraint.termSat v tc) else none) = some c at hopt
                              by_cases hreq : r1 == r2
                              · simp only [hreq, ↓reduceIte, Option.some.injEq] at hopt
                                subst hopt
                                have hr : r1 = r2 := _root_.beq_iff_eq.mp hreq; subst hr
                                have hsat1 := hsat _ hc1
                                have hsat2 := hsat _ hc2
                                simp only [satConstraint, satRangeC, IntExpr.eval] at hsat1 hsat2 ⊢
                                rcases hsat1 with ⟨t, ht, htc⟩
                                rw [ht] at hsat2
                                simp at hsat2
                                rw [← hsat2]; exact htc
                              · simp [hreq] at hopt
                          | succ _ => cases hopt
                      | negSucc _ => cases hopt
                  | _ => cases hopt
              | _ => cases hopt
        | _ => simp [propRangeSatOne] at hmem
    | _ => simp [propRangeSatOne] at hmem
  · obtain ⟨c1, hc1, hmem⟩ := (foldr_append_mem (propTermEqOne cs) cs c).mp h4
    cases c1 with
    | termEq v1 v2 =>
        have heq : ρ.tVal v1 = ρ.tVal v2 := hsat _ hc1
        simp only [propTermEqOne, List.mem_filterMap] at hmem
        rcases hmem with ⟨c2, hc2, hopt⟩
        cases c2 with
        | termSat u tc =>
            by_cases hu1 : u == v1
            · simp only [hu1, ↓reduceIte, Option.some.injEq] at hopt
              subst hopt
              have hu : u = v1 := _root_.beq_iff_eq.mp hu1; subst hu
              have hsat2 := hsat _ hc2
              simp only [satConstraint] at hsat2 ⊢
              rwa [← heq]
            · simp only [hu1, Bool.false_eq_true, ↓reduceIte] at hopt
              by_cases hu2 : u == v2
              · simp only [hu2, ↓reduceIte, Option.some.injEq] at hopt
                subst hopt
                have hu : u = v2 := _root_.beq_iff_eq.mp hu2; subst hu
                have hsat2 := hsat _ hc2
                simp only [satConstraint] at hsat2 ⊢
                rwa [heq]
              · simp [hu2] at hopt
        | _ => cases hopt
    | _ => simp [propTermEqOne] at hmem

-- ============================================================================
-- 5. Difference-Constraint Closure (`IntVar`) & Sound Contradiction Checker
-- ============================================================================

def zeroNode : VarId := "$0"

/-- Weighted difference edge `(u, v, w)` denoting `val(u) - val(v) ≤ w`,
    where `val("$0") = 0` and `val(x) = ρ.iVal x` for `x ≠ "$0"`. -/
abbrev DiffEdge := VarId × VarId × Int

def evalDiffNode (ρ : Env) (v : VarId) : Int :=
  if v == zeroNode then 0 else ρ.iVal v

def diffEdgeHolds (ρ : Env) (e : DiffEdge) : Prop :=
  evalDiffNode ρ e.1 - evalDiffNode ρ e.2.1 ≤ e.2.2

/-- Extract sound difference edges from `Constraint.intRel` constraints. -/
def extractDiffEdgesOne : Constraint → List DiffEdge
  | .intRel cmp (.var u) (.var v) =>
      if u == zeroNode || v == zeroNode then []
      else
        match cmp with
        | .lt => [(u, v, -1)]
        | .le => [(u, v, 0)]
        | .eq => [(u, v, 0), (v, u, 0)]
        | .ne => []
  | .intRel cmp (.var u) (.const k) =>
      if u == zeroNode then []
      else
        match cmp with
        | .lt => [(u, zeroNode, k - 1)]
        | .le => [(u, zeroNode, k)]
        | .eq => [(u, zeroNode, k), (zeroNode, u, -k)]
        | .ne => []
  | .intRel cmp (.const k) (.var u) =>
      if u == zeroNode then []
      else
        match cmp with
        | .lt => [(zeroNode, u, -(k + 1))]
        | .le => [(zeroNode, u, -k)]
        | .eq => [(u, zeroNode, k), (zeroNode, u, -k)]
        | .ne => []
  | _ => []

def extractDiffEdges (cs : List Constraint) : List DiffEdge :=
  cs.foldr (fun c acc => extractDiffEdgesOne c ++ acc) []

theorem extractDiffEdgesOne_sound (ρ : Env) (c : Constraint) (hsat : satConstraint ρ c) :
    ∀ e ∈ extractDiffEdgesOne c, diffEdgeHolds ρ e := by
  intro e he
  cases c with
  | intRel cmp a b =>
      cases a with
      | const k =>
          cases b with
          | var u =>
              simp only [extractDiffEdgesOne] at he
              by_cases hz : u == zeroNode
              · simp [hz] at he
              · simp only [hz, Bool.false_eq_true, ↓reduceIte] at he
                simp only [satConstraint, IntExpr.eval] at hsat
                cases cmp <;> simp [IntCmp.eval] at hsat he
                · rcases he with rfl | rfl <;>
                  simp [diffEdgeHolds, evalDiffNode, hz] <;> omega
                · subst he; simp [diffEdgeHolds, evalDiffNode, hz]; omega
                · subst he; simp [diffEdgeHolds, evalDiffNode, hz]; omega
          | _ => simp [extractDiffEdgesOne] at he
      | var u =>
          cases b with
          | const k =>
              simp only [extractDiffEdgesOne] at he
              by_cases hz : u == zeroNode
              · simp [hz] at he
              · simp only [hz, Bool.false_eq_true, ↓reduceIte] at he
                simp only [satConstraint, IntExpr.eval] at hsat
                cases cmp <;> simp [IntCmp.eval] at hsat he
                · rcases he with rfl | rfl <;>
                  simp [diffEdgeHolds, evalDiffNode, hz] <;> omega
                · subst he; simp [diffEdgeHolds, evalDiffNode, hz]; omega
                · subst he; simp [diffEdgeHolds, evalDiffNode, hz]; omega
          | var v =>
              simp only [extractDiffEdgesOne] at he
              by_cases hz : u == zeroNode || v == zeroNode
              · simp [hz] at he
              · simp only [hz, Bool.false_eq_true, ↓reduceIte] at he
                simp only [Bool.or_eq_true, not_or] at hz
                have hu : (u == zeroNode) = false := Bool.eq_false_iff.mpr hz.1
                have hv : (v == zeroNode) = false := Bool.eq_false_iff.mpr hz.2
                simp only [satConstraint, IntExpr.eval] at hsat
                cases cmp <;> simp [IntCmp.eval] at hsat he
                · rcases he with rfl | rfl <;>
                  simp [diffEdgeHolds, evalDiffNode, hu, hv] <;> omega
                · subst he; simp [diffEdgeHolds, evalDiffNode, hu, hv]; omega
                · subst he; simp [diffEdgeHolds, evalDiffNode, hu, hv]; omega
          | _ => simp [extractDiffEdgesOne] at he
      | _ => simp [extractDiffEdgesOne] at he
  | _ => simp [extractDiffEdgesOne] at he

theorem extractDiffEdges_sound (ρ : Env) (cs : List Constraint) (hsat : satCore ρ cs) :
    ∀ e ∈ extractDiffEdges cs, diffEdgeHolds ρ e := by
  intro e he
  obtain ⟨c, hc, hme⟩ := (foldr_append_mem extractDiffEdgesOne cs e).mp he
  exact extractDiffEdgesOne_sound ρ c (hsat c hc) e hme

def tightenEdge (u v : VarId) (w : Int) : List DiffEdge → List DiffEdge
  | [] => [(u, v, w)]
  | (u', v', w') :: rest =>
      if u' == u && v' == v then
        (u', v', min w w') :: rest
      else
        (u', v', w') :: tightenEdge u v w rest

theorem tightenEdge_sound (ρ : Env) (u v : VarId) (w : Int) (es : List DiffEdge)
    (hw : diffEdgeHolds ρ (u, v, w)) (hes : ∀ e ∈ es, diffEdgeHolds ρ e) :
    ∀ e ∈ tightenEdge u v w es, diffEdgeHolds ρ e := by
  induction es with
  | nil =>
      intro e he; simp only [tightenEdge, List.mem_singleton] at he; subst he; exact hw
  | cons hd tl ih =>
      rcases hd with ⟨u', v', w'⟩
      intro e he
      simp only [tightenEdge] at he
      by_cases hcond : u' == u && v' == v
      · simp only [hcond, ↓reduceIte, List.mem_cons] at he
        simp only [Bool.and_eq_true, _root_.beq_iff_eq] at hcond
        rcases hcond with ⟨rfl, rfl⟩
        cases he with
        | inl heq =>
            subst heq
            have hhd := hes (u', v', w') (by simp)
            simp only [diffEdgeHolds] at hw hhd ⊢
            exact Int.le_min.mpr ⟨hw, hhd⟩
        | inr htl => exact hes e (by simp [htl])
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at he
        cases he with
        | inl heq => subst heq; exact hes _ (by simp)
        | inr htl => exact ih (fun x hx => hes x (by simp [hx])) e htl

def relaxEdgesOnce (es : List DiffEdge) : List DiffEdge :=
  es.foldl (fun acc (u, k, w1) =>
    es.foldl (fun acc2 (k2, v, w2) =>
      if k == k2 then tightenEdge u v (w1 + w2) acc2 else acc2) acc) es

theorem relaxEdgesOnce_sound (ρ : Env) (es : List DiffEdge)
    (hes : ∀ e ∈ es, diffEdgeHolds ρ e) :
    ∀ e ∈ relaxEdgesOnce es, diffEdgeHolds ρ e := by
  have hinner : ∀ (u k : VarId) (w1 : Int), diffEdgeHolds ρ (u, k, w1) →
      ∀ (ys acc : List DiffEdge),
        (∀ y ∈ ys, diffEdgeHolds ρ y) →
        (∀ x ∈ acc, diffEdgeHolds ρ x) →
        ∀ e ∈ ys.foldl (fun acc2 (k2, v, w2) =>
          if k == k2 then tightenEdge u v (w1 + w2) acc2 else acc2) acc,
          diffEdgeHolds ρ e := by
    intro u k w1 hw1 ys
    induction ys with
    | nil => intro acc _ hacc e he; exact hacc e he
    | cons y rest ih =>
        rcases y with ⟨k2, v, w2⟩
        intro acc hys hacc e he
        apply ih _ (fun z hz => hys z (by simp [hz])) _ e he
        by_cases hk : k == k2
        · simp only [hk, ↓reduceIte]
          have hkeq : k = k2 := _root_.beq_iff_eq.mp hk; subst hkeq
          have hw2 := hys (k, v, w2) (by simp)
          apply tightenEdge_sound ρ u v (w1 + w2) acc _ hacc
          simp only [diffEdgeHolds] at hw1 hw2 ⊢; omega
        · simp only [hk, Bool.false_eq_true, ↓reduceIte]; exact hacc
  have houter : ∀ (xs acc : List DiffEdge),
      (∀ x ∈ xs, diffEdgeHolds ρ x) →
      (∀ y ∈ acc, diffEdgeHolds ρ y) →
      ∀ e ∈ xs.foldl (fun acc (u, k, w1) =>
        es.foldl (fun acc2 (k2, v, w2) =>
          if k == k2 then tightenEdge u v (w1 + w2) acc2 else acc2) acc) acc,
        diffEdgeHolds ρ e := by
    intro xs
    induction xs with
    | nil => intro acc _ hacc e he; exact hacc e he
    | cons x rest ih =>
        rcases x with ⟨u, k, w1⟩
        intro acc hxs hacc e he
        apply ih _ (fun z hz => hxs z (by simp [hz])) _ e he
        exact hinner u k w1 (hxs (u, k, w1) (by simp)) es acc hes hacc
  exact houter es es hes hes

def closeDiffEdges (edges : List DiffEdge) : List DiffEdge :=
  let init := edges.foldl (fun acc (u, v, w) => tightenEdge u v w acc) []
  let rec loop : Nat → List DiffEdge → List DiffEdge
    | 0, cur => cur
    | k + 1, cur =>
        let nxt := relaxEdgesOnce cur
        if nxt == cur then cur else loop k nxt
  loop (init.length + 1) init

theorem closeDiffEdges_sound (ρ : Env) (edges : List DiffEdge)
    (hes : ∀ e ∈ edges, diffEdgeHolds ρ e) :
    ∀ e ∈ closeDiffEdges edges, diffEdgeHolds ρ e := by
  have hinit : ∀ (xs acc : List DiffEdge),
      (∀ x ∈ xs, diffEdgeHolds ρ x) →
      (∀ y ∈ acc, diffEdgeHolds ρ y) →
      ∀ e ∈ xs.foldl (fun acc (u, v, w) => tightenEdge u v w acc) acc,
        diffEdgeHolds ρ e := by
    intro xs
    induction xs with
    | nil => intro acc _ hacc e he; exact hacc e he
    | cons x rest ih =>
        rcases x with ⟨u, v, w⟩
        intro acc hxs hacc e he
        apply ih _ (fun z hz => hxs z (by simp [hz])) _ e he
        exact tightenEdge_sound ρ u v w acc (hxs (u, v, w) (by simp)) hacc
  have hloop : ∀ (k : Nat) (cur : List DiffEdge),
      (∀ x ∈ cur, diffEdgeHolds ρ x) →
      ∀ e ∈ closeDiffEdges.loop k cur, diffEdgeHolds ρ e := by
    intro k
    induction k with
    | zero => intro cur hcur e he; exact hcur e he
    | succ n ih =>
        intro cur hcur e he
        simp only [closeDiffEdges.loop] at he
        split at he
        · exact hcur e he
        · exact ih (relaxEdgesOnce cur) (relaxEdgesOnce_sound ρ cur hcur) e he
  exact hloop _ _ (hinit edges [] hes (fun _ h => by cases h))

def hasNegCycle (es : List DiffEdge) : Bool :=
  es.any fun (u, v, w) => u == v && w < 0

theorem hasNegCycle_unsat (ρ : Env) (es : List DiffEdge)
    (hes : ∀ e ∈ es, diffEdgeHolds ρ e) (hneg : hasNegCycle es = true) : False := by
  simp only [hasNegCycle, List.any_eq_true, Bool.and_eq_true, _root_.beq_iff_eq, decide_eq_true_eq] at hneg
  rcases hneg with ⟨⟨u, v, w⟩, hmem, huv, hlt⟩
  dsimp only at huv hlt
  subst huv
  have hh := hes (u, u, w) hmem
  simp only [diffEdgeHolds] at hh
  omega

/-- Sound core contradiction checker across all 3 constraint sorts. -/
def checkCoreContradiction (cs : List Constraint) (closedDiff : List DiffEdge) : Bool :=
  let emptyAny := cs.any fun c =>
    match c with
    | .termSat _ (.anyOf []) => true
    | _ => false
  let badInt := cs.any fun c =>
    match c with
    | .intRel cmp (.const k₁) (.const k₂) => !cmp.evalBool k₁ k₂
    | _ => false
  let badRangeLen := cs.any fun c1 =>
    match c1 with
    | .rangeLenEq r1 (.const k1) =>
        decide (k1 < 0) ||
        cs.any fun c2 =>
          match c2 with
          | .rangeLenEq r2 (.const k2) => r1 == r2 && k1 != k2
          | .rangeAt r2 (.const i2) _  => r1 == r2 && (decide (i2 < 0) || decide (i2 ≥ k1))
          | _ => false
    | _ => false
  emptyAny || badInt || badRangeLen || hasNegCycle closedDiff

theorem checkCoreContradiction_sound (ρ : Env) (cs : List Constraint)
    (hsat : satCore ρ cs) :
    checkCoreContradiction cs (closeDiffEdges (extractDiffEdges cs)) = false := by
  cases h : checkCoreContradiction cs (closeDiffEdges (extractDiffEdges cs)) with
  | false => rfl
  | true =>
      exfalso
      simp only [checkCoreContradiction, Bool.or_eq_true] at h
      rcases h with ((h1 | h2) | h3) | h4
      · simp only [List.any_eq_true] at h1
        rcases h1 with ⟨c, hc, hcb⟩
        cases c with
        | termSat v tc =>
            cases tc with
            | anyOf ds =>
                cases ds with
                | nil =>
                    have hs := hsat _ hc
                    simp only [satConstraint, satTermC, satTermCAny] at hs
                | cons _ _ => simp at hcb
            | _ => simp at hcb
        | _ => simp at hcb
      · simp only [List.any_eq_true] at h2
        rcases h2 with ⟨c, hc, hcb⟩
        cases c with
        | intRel cmp a b =>
            cases a <;> cases b <;> simp at hcb
            rename_i k1 k2
            have hs := hsat _ hc
            simp only [satConstraint, IntExpr.eval] at hs
            have ht := (IntCmp.evalBool_iff cmp k1 k2).mpr hs
            rw [ht] at hcb; cases hcb
        | _ => simp at hcb
      · simp only [List.any_eq_true] at h3
        rcases h3 with ⟨c1, hc1, h1b⟩
        cases c1 with
        | rangeLenEq r1 le1 =>
            cases le1 with
            | const k1 =>
                simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at h1b
                have hs1 := hsat _ hc1
                simp only [satConstraint, IntExpr.eval] at hs1
                rcases h1b with hneg | ⟨c2, hc2, h2b⟩
                · omega
                · cases c2 with
                  | rangeLenEq r2 le2 =>
                      cases le2 with
                      | const k2 =>
                          simp only [Bool.and_eq_true, _root_.beq_iff_eq, bne_iff_ne] at h2b
                          rcases h2b with ⟨rfl, hne⟩
                          have hs2 := hsat _ hc2
                          simp only [satConstraint, IntExpr.eval] at hs2
                          exact hne (hs1.symm.trans hs2)
                      | _ => simp at h2b
                  | rangeAt r2 idx2 v2 =>
                      cases idx2 with
                      | const i2 =>
                          simp only [Bool.and_eq_true, _root_.beq_iff_eq, Bool.or_eq_true,
                            decide_eq_true_eq] at h2b
                          rcases h2b with ⟨rfl, hlt | hge⟩
                          · have hs2 := hsat _ hc2
                            simp only [satConstraint, IntExpr.eval] at hs2
                            omega
                          · have hs2 := hsat _ hc2
                            simp only [satConstraint, IntExpr.eval] at hs2
                            rcases hs2 with ⟨hi0, hget⟩
                            have hltlen : i2.toNat < (ρ.rVal r1).length := by
                              cases hopt : (ρ.rVal r1)[i2.toNat]? with
                              | none => rw [hopt] at hget; cases hget
                              | some _ => exact (List.getElem?_eq_some_iff.mp hopt).1
                            omega
                      | _ => simp at h2b
                  | _ => simp at h2b
            | _ => simp at h1b
        | _ => simp at h1b
      · exact hasNegCycle_unsat ρ _ (closeDiffEdges_sound ρ _ (extractDiffEdges_sound ρ cs hsat)) h4

-- ============================================================================
-- 6. Internal Equality Elimination Passes & Canonical Fixed-Point Loop
-- ============================================================================

def pickTermElim? (ext : ExtVars) (cs : List Constraint) : Option (VarId × VarId) :=
  cs.findSome? fun c =>
    match c with
    | .termEq v₁ v₂ =>
        if v₁ == v₂ then none
        else
          let ext1 := ext.tVars.contains v₁
          let ext2 := ext.tVars.contains v₂
          if !ext1 && ext2 then some (v₁, v₂)
          else if ext1 && !ext2 then some (v₂, v₁)
          else if !ext1 && !ext2 then some (v₁, v₂)
          else none
    | _ => none

def pickRangeElim? (ext : ExtVars) (cs : List Constraint) : Option (VarId × VarId) :=
  cs.findSome? fun c =>
    match c with
    | .rangeEq r₁ r₂ =>
        if r₁ == r₂ then none
        else
          let ext1 := ext.rVars.contains r₁
          let ext2 := ext.rVars.contains r₂
          if !ext1 && ext2 then some (r₁, r₂)
          else if ext1 && !ext2 then some (r₂, r₁)
          else if !ext1 && !ext2 then some (r₁, r₂)
          else none
    | _ => none

def pickIntElim? (ext : ExtVars) (cs : List Constraint) : Option (VarId × IntExpr × Bool) :=
  cs.findSome? fun c =>
    match c with
    | .intRel .eq (.var v) (.var u) =>
        if v == u then none
        else
          let extv := ext.iVars.contains v
          let extu := ext.iVars.contains u
          if !extv && extu then some (v, .var u, true)
          else if extv && !extu then some (u, .var v, false)
          else if !extv && !extu then some (v, .var u, true)
          else none
    | .intRel .eq (.var v) repl =>
        if !ext.iVars.contains v && !repl.vars.contains v then some (v, repl, true)
        else none
    | .intRel .eq repl (.var v) =>
        if !ext.iVars.contains v && !repl.vars.contains v then some (v, repl, false)
        else none
    | _ => none

theorem pickTermElim_sound (ext : ExtVars) (Φ : Formula) (src dst : VarId)
    (h : pickTermElim? ext Φ.core = some (src, dst)) :
    Formula.ExtEquiv ext Φ (Φ.substT src dst) := by
  simp only [pickTermElim?, List.findSome?_eq_some_iff] at h
  rcases h with ⟨l1, c, l2, hsplit, hsome, _⟩
  have hmem : c ∈ Φ.core := by rw [hsplit]; simp
  cases c with
  | termEq v₁ v₂ =>
      simp only at hsome
      by_cases heq : v₁ == v₂
      · simp [heq] at hsome
      · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hsome
        cases e1 : ext.tVars.contains v₁ <;> cases e2 : ext.tVars.contains v₂
        · simp only [e1, e2, Bool.not_false, Bool.and_false, Bool.false_and, Bool.and_self,
            Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsome
          rcases hsome with ⟨rfl, rfl⟩
          have hnm : v₁ ∉ ext.tVars := fun hm => by
            have := List.contains_iff_mem.mpr hm; rw [this] at e1; cases e1
          exact Formula.ExtEquiv.elimTermEq hmem hnm
        · simp only [e1, e2, Bool.not_false, Bool.and_self, ↓reduceIte, Option.some.injEq,
            Prod.mk.injEq] at hsome
          rcases hsome with ⟨rfl, rfl⟩
          have hnm : v₁ ∉ ext.tVars := fun hm => by
            have := List.contains_iff_mem.mpr hm; rw [this] at e1; cases e1
          exact Formula.ExtEquiv.elimTermEq hmem hnm
        · simp only [e1, e2, Bool.not_true, Bool.not_false, Bool.and_self,
            Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsome
          rcases hsome with ⟨rfl, rfl⟩
          have hnm : v₂ ∉ ext.tVars := fun hm => by
            have := List.contains_iff_mem.mpr hm; rw [this] at e2; cases e2
          have hswap : Formula.ExtEquiv ext Φ ⟨Constraint.termEq v₂ v₁ :: Φ.core, Φ.opaques⟩ := by
            refine Formula.ExtEquiv.of_satCore_iff ?_ rfl
            intro ρ
            simp only [satCore, List.mem_cons, forall_eq_or_imp, satConstraint]
            exact ⟨fun hs => ⟨(hs _ hmem).symm, hs⟩, And.right⟩
          have helim := Formula.ExtEquiv.elimTermEq
            (Φ := ⟨Constraint.termEq v₂ v₁ :: Φ.core, Φ.opaques⟩)
            (src := v₂) (dst := v₁) (by simp) hnm
          have hdrop : Formula.ExtEquiv ext
              (Formula.substT v₂ v₁ ⟨Constraint.termEq v₂ v₁ :: Φ.core, Φ.opaques⟩)
              (Φ.substT v₂ v₁) := by
            refine Formula.ExtEquiv.of_satCore_iff ?_ rfl
            intro ρ
            simp only [Formula.substT, List.map_cons, Constraint.substT, beq_self_eq_true,
              ↓reduceIte, satCore, List.mem_cons, forall_eq_or_imp, satConstraint]
            by_cases hd : v₁ == v₂ <;> simp [hd]
          exact hswap.trans (helim.trans hdrop)
        · simp only [e1, e2, Bool.not_true, Bool.false_and, Bool.and_false, Bool.false_eq_true,
            ↓reduceIte] at hsome
          cases hsome
  | _ => simp at hsome

theorem pickRangeElim_sound (ext : ExtVars) (Φ : Formula) (src dst : VarId)
    (h : pickRangeElim? ext Φ.core = some (src, dst)) :
    Formula.ExtEquiv ext Φ (Φ.substR src dst) := by
  simp only [pickRangeElim?, List.findSome?_eq_some_iff] at h
  rcases h with ⟨l1, c, l2, hsplit, hsome, _⟩
  have hmem : c ∈ Φ.core := by rw [hsplit]; simp
  cases c with
  | rangeEq r₁ r₂ =>
      simp only at hsome
      by_cases heq : r₁ == r₂
      · simp [heq] at hsome
      · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hsome
        cases e1 : ext.rVars.contains r₁ <;> cases e2 : ext.rVars.contains r₂
        · simp only [e1, e2, Bool.not_false, Bool.and_false, Bool.false_and, Bool.and_self,
            Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsome
          rcases hsome with ⟨rfl, rfl⟩
          have hnm : r₁ ∉ ext.rVars := fun hm => by
            have := List.contains_iff_mem.mpr hm; rw [this] at e1; cases e1
          exact Formula.ExtEquiv.elimRangeEq hmem hnm
        · simp only [e1, e2, Bool.not_false, Bool.and_self, ↓reduceIte, Option.some.injEq,
            Prod.mk.injEq] at hsome
          rcases hsome with ⟨rfl, rfl⟩
          have hnm : r₁ ∉ ext.rVars := fun hm => by
            have := List.contains_iff_mem.mpr hm; rw [this] at e1; cases e1
          exact Formula.ExtEquiv.elimRangeEq hmem hnm
        · simp only [e1, e2, Bool.not_true, Bool.not_false, Bool.and_self,
            Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsome
          rcases hsome with ⟨rfl, rfl⟩
          have hnm : r₂ ∉ ext.rVars := fun hm => by
            have := List.contains_iff_mem.mpr hm; rw [this] at e2; cases e2
          have hswap : Formula.ExtEquiv ext Φ ⟨Constraint.rangeEq r₂ r₁ :: Φ.core, Φ.opaques⟩ := by
            refine Formula.ExtEquiv.of_satCore_iff ?_ rfl
            intro ρ
            simp only [satCore, List.mem_cons, forall_eq_or_imp, satConstraint]
            exact ⟨fun hs => ⟨(hs _ hmem).symm, hs⟩, And.right⟩
          have helim := Formula.ExtEquiv.elimRangeEq
            (Φ := ⟨Constraint.rangeEq r₂ r₁ :: Φ.core, Φ.opaques⟩)
            (src := r₂) (dst := r₁) (by simp) hnm
          have hdrop : Formula.ExtEquiv ext
              (Formula.substR r₂ r₁ ⟨Constraint.rangeEq r₂ r₁ :: Φ.core, Φ.opaques⟩)
              (Φ.substR r₂ r₁) := by
            refine Formula.ExtEquiv.of_satCore_iff ?_ rfl
            intro ρ
            simp only [Formula.substR, List.map_cons, Constraint.substR, beq_self_eq_true,
              ↓reduceIte, satCore, List.mem_cons, forall_eq_or_imp, satConstraint]
            by_cases hd : r₁ == r₂ <;> simp [hd]
          exact hswap.trans (helim.trans hdrop)
        · simp only [e1, e2, Bool.not_true, Bool.false_and, Bool.and_false, Bool.false_eq_true,
            ↓reduceIte] at hsome
          cases hsome
  | _ => simp at hsome

theorem pickIntElim_sound (ext : ExtVars) (Φ : Formula) (src : VarId) (repl : IntExpr) (isLeft : Bool)
    (h : pickIntElim? ext Φ.core = some (src, repl, isLeft)) :
    Formula.ExtEquiv ext Φ (Φ.substI src repl) := by
  simp only [pickIntElim?, List.findSome?_eq_some_iff] at h
  rcases h with ⟨l1, c, l2, hsplit, hsome, _⟩
  have hmem : c ∈ Φ.core := by rw [hsplit]; simp
  cases c with
  | intRel cmp a b =>
      cases cmp with
      | ne | lt | le => simp at hsome
      | eq =>
          cases a with
          | var v =>
              cases b with
              | var u =>
                  simp only at hsome
                  by_cases heq : v == u
                  · simp [heq] at hsome
                  · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hsome
                    cases e1 : ext.iVars.contains v <;> cases e2 : ext.iVars.contains u
                    · simp only [e1, e2, Bool.not_false, Bool.and_false, Bool.false_and, Bool.and_self,
                        Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsome
                      rcases hsome with ⟨rfl, rfl, _⟩
                      have hnm : v ∉ ext.iVars := fun hm => by
                        have := List.contains_iff_mem.mpr hm; rw [this] at e1; cases e1
                      exact Formula.ExtEquiv.elimIntEq hmem hnm
                    · simp only [e1, e2, Bool.not_false, Bool.and_self, ↓reduceIte, Option.some.injEq,
                        Prod.mk.injEq] at hsome
                      rcases hsome with ⟨rfl, rfl, _⟩
                      have hnm : v ∉ ext.iVars := fun hm => by
                        have := List.contains_iff_mem.mpr hm; rw [this] at e1; cases e1
                      exact Formula.ExtEquiv.elimIntEq hmem hnm
                    · simp only [e1, e2, Bool.not_true, Bool.not_false, Bool.and_self,
                        Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsome
                      rcases hsome with ⟨rfl, rfl, _⟩
                      have hnm : u ∉ ext.iVars := fun hm => by
                        have := List.contains_iff_mem.mpr hm; rw [this] at e2; cases e2
                      exact Formula.ExtEquiv.elimIntEqRight hmem hnm
                    · simp only [e1, e2, Bool.not_true, Bool.false_and, Bool.and_false,
                        Bool.false_eq_true, ↓reduceIte] at hsome
                      cases hsome
              | _ =>
                  simp only at hsome
                  split at hsome
                  · rename_i hcond
                    simp only [Option.some.injEq, Prod.mk.injEq] at hsome
                    rcases hsome with ⟨rfl, rfl, _⟩
                    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
                    have hnm : v ∉ ext.iVars := fun hm => by
                      have := List.contains_iff_mem.mpr hm; rw [this] at hcond; cases hcond.1
                    exact Formula.ExtEquiv.elimIntEq hmem hnm
                  · cases hsome
          | _ =>
              cases b with
              | var v =>
                  simp only at hsome
                  split at hsome
                  · rename_i hcond
                    simp only [Option.some.injEq, Prod.mk.injEq] at hsome
                    rcases hsome with ⟨rfl, rfl, _⟩
                    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
                    have hnm : v ∉ ext.iVars := fun hm => by
                      have := List.contains_iff_mem.mpr hm; rw [this] at hcond; cases hcond.1
                    exact Formula.ExtEquiv.elimIntEqRight hmem hnm
                  · cases hsome
              | _ => simp at hsome
  | _ => simp at hsome

def elimLoop (ext : ExtVars) : Nat → Formula → Formula
  | 0, Φ => Φ
  | k + 1, Φ =>
      let Φ0 : Formula := ⟨unpackCore Φ.core, Φ.opaques⟩
      match pickTermElim? ext Φ0.core with
      | some (src, dst) => elimLoop ext k (Φ0.substT src dst)
      | none =>
          match pickRangeElim? ext Φ0.core with
          | some (src, dst) => elimLoop ext k (Φ0.substR src dst)
          | none =>
              match pickIntElim? ext Φ0.core with
              | some (src, repl, _) => elimLoop ext k (Φ0.substI src repl)
              | none => Φ0

theorem elimLoop_extEquiv (ext : ExtVars) :
    ∀ (k : Nat) (Φ : Formula), Formula.ExtEquiv ext Φ (elimLoop ext k Φ)
  | 0, Φ => Formula.ExtEquiv.refl ext Φ
  | k + 1, Φ => by
      simp only [elimLoop]
      have h0 : Formula.ExtEquiv ext Φ ⟨unpackCore Φ.core, Φ.opaques⟩ :=
        Formula.ExtEquiv.of_satCore_iff (fun ρ => (satCore_unpackCore ρ Φ.core).symm) rfl
      cases ht : pickTermElim? ext (unpackCore Φ.core) with
      | some p =>
          rcases p with ⟨src, dst⟩
          have h1 := pickTermElim_sound ext ⟨unpackCore Φ.core, Φ.opaques⟩ src dst ht
          exact h0.trans (h1.trans (elimLoop_extEquiv ext k _))
      | none =>
          cases hr : pickRangeElim? ext (unpackCore Φ.core) with
          | some p =>
              rcases p with ⟨src, dst⟩
              have h1 := pickRangeElim_sound ext ⟨unpackCore Φ.core, Φ.opaques⟩ src dst hr
              exact h0.trans (h1.trans (elimLoop_extEquiv ext k _))
          | none =>
              cases hi : pickIntElim? ext (unpackCore Φ.core) with
              | some p =>
                  rcases p with ⟨src, repl, isL⟩
                  have h1 := pickIntElim_sound ext ⟨unpackCore Φ.core, Φ.opaques⟩ src repl isL hi
                  exact h0.trans (h1.trans (elimLoop_extEquiv ext k _))
              | none => exact h0

-- ============================================================================
-- 6b. Contextual Refinement of Nested `.var` Binders Across `anyOf` Branches
-- ============================================================================

mutual
private def tcHasVar : TermConstraint → Bool
  | .var _ _ => true
  | .param _ _ pcs => tcHasVarList pcs
  | .listOf e _ => tcHasVar e
  | .allOf cs => tcHasVarList cs
  | .anyOf cs => tcHasVarList cs
  | _ => false

private def tcHasVarList : List TermConstraint → Bool
  | [] => false
  | c :: cs => tcHasVar c || tcHasVarList cs
end

private def isCompactNoVarDom (d : TermConstraint) : Bool :=
  if tcHasVar d then false
  else match d with
    | .any => false
    | .anyOf cs => cs.length ≤ 6
    | .allOf cs => cs.length ≤ 6
    | _ => true

private def lookupCoreDom (cs : List Constraint) (v : VarId) : TermConstraint :=
  match cs.find? (fun c => match c with | .termSat u _ => u == v | _ => false) with
  | some (.termSat _ tc) => tc
  | _ => .any

private theorem lookupCoreDom_sound (ρ : Env) (cs : List Constraint) (v : VarId)
    (hsat : satCore ρ cs) :
    satTermC ρ (ρ.tVal v) (lookupCoreDom cs v) := by
  unfold lookupCoreDom
  cases h : cs.find? (fun c => match c with | .termSat u _ => u == v | _ => false) with
  | none => simp [satTermC]
  | some c =>
      have hmem := List.mem_of_find?_eq_some h
      have hpred := List.find?_some h
      cases c with
      | termSat u tc =>
          simp only [_root_.beq_iff_eq] at hpred
          subst hpred
          exact hsat _ hmem
      | _ => simp at hpred

mutual
/-- Contextually refine nested `.var v inner` binders inside `tc` (including inside
    polymorphic `anyOf` branches!) by meeting `inner` with `doms v` whenever `doms v`
    is a compact var-free domain, pruning contradictory branches soundly. -/
def refineTermCWithDoms (doms : VarId → TermConstraint) : TermConstraint → Option TermConstraint
  | .any => some .any
  | .eqConst t => some (.eqConst t)
  | .base d n => some (.base d n)
  | .intVal e => some (.intVal e)
  | .param d n pcs => (refineTermCParams doms pcs).map (.param d n)
  | .listOf e len? =>
      match refineTermCWithDoms doms e with
      | some e' => some (.listOf e' len?)
      | none    => some (.listOf (.anyOf []) len?)
  | .var v inner =>
      match refineTermCWithDoms doms inner with
      | none => none
      | some inner' =>
          let dv := doms v
          if isCompactNoVarDom dv && inner' != dv then
            (meetTermC inner' dv).map (.var v)
          else
            some (.var v inner')
  | .allOf cs => (refineTermCParams doms cs).map mkAllOf
  | .anyOf cs => mkAnyOf (refineTermCAny doms cs)
termination_by c => sizeOf c

def refineTermCParams (doms : VarId → TermConstraint) :
    List TermConstraint → Option (List TermConstraint)
  | [] => some []
  | c :: cs =>
      match refineTermCWithDoms doms c, refineTermCParams doms cs with
      | some c', some cs' => some (c' :: cs')
      | _, _ => none
termination_by cs => sizeOf cs

def refineTermCAny (doms : VarId → TermConstraint) :
    List TermConstraint → List TermConstraint
  | [] => []
  | c :: cs =>
      match refineTermCWithDoms doms c with
      | some c' => c' :: refineTermCAny doms cs
      | none    => refineTermCAny doms cs
termination_by cs => sizeOf cs
end

mutual
private theorem refineTermCWithDoms_imp (doms : VarId → TermConstraint) (ρ : Env) :
    ∀ (c c' : TermConstraint), refineTermCWithDoms doms c = some c' →
      ∀ t, satTermC ρ t c' → satTermC ρ t c
  | .any, _, h, _, _ => by simp [satTermC]
  | .eqConst t₀, c', h, t, hsat => by
      simp only [refineTermCWithDoms, Option.some.injEq] at h; subst h; exact hsat
  | .base d n, c', h, t, hsat => by
      simp only [refineTermCWithDoms, Option.some.injEq] at h; subst h; exact hsat
  | .intVal e, c', h, t, hsat => by
      simp only [refineTermCWithDoms, Option.some.injEq] at h; subst h; exact hsat
  | .param d n pcs, c', h, t, hsat => by
      simp only [refineTermCWithDoms] at h
      cases hp : refineTermCParams doms pcs with
      | none => simp [hp] at h
      | some pcs' =>
          simp only [hp, Option.map_some, Option.some.injEq] at h
          subst h
          cases t with
          | ctor d' n' ts =>
              simp only [satTermC] at hsat ⊢
              exact ⟨hsat.1, hsat.2.1, refineTermCParams_imp doms ρ pcs pcs' hp ts hsat.2.2⟩
          | _ => simp [satTermC] at hsat
  | .listOf e len?, c', h, t, hsat => by
      simp only [refineTermCWithDoms] at h
      cases he : refineTermCWithDoms doms e with
      | some e' =>
          simp only [he, Option.some.injEq] at h
          subst h
          cases t with
          | list ts =>
              unfold satTermC at hsat ⊢
              dsimp only at hsat ⊢
              refine ⟨?_, hsat.2⟩
              have hl : ∀ xs, satTermCListOf ρ xs e' → satTermCListOf ρ xs e := by
                intro xs
                induction xs with
                | nil => intro _; simp [satTermCListOf]
                | cons x xs ih =>
                    intro hx; simp only [satTermCListOf] at hx ⊢
                    exact ⟨refineTermCWithDoms_imp doms ρ e e' he x hx.1, ih hx.2⟩
              exact hl ts hsat.1
          | _ => unfold satTermC at hsat; cases hsat
      | none =>
          simp only [he, Option.some.injEq] at h
          subst h
          cases t with
          | list ts =>
              unfold satTermC at hsat ⊢
              dsimp only at hsat ⊢
              refine ⟨?_, hsat.2⟩
              cases ts with
              | nil => simp [satTermCListOf]
              | cons x xs =>
                  have hx := hsat.1
                  simp only [satTermCListOf, satTermC, satTermCAny] at hx
                  exact False.elim hx.1
          | _ => unfold satTermC at hsat; cases hsat
  | .var v inner, c', h, t, hsat => by
      simp only [refineTermCWithDoms] at h
      cases hi : refineTermCWithDoms doms inner with
      | none => simp [hi] at h
      | some inner' =>
          simp only [hi] at h
          by_cases hcond : (isCompactNoVarDom (doms v) && inner' != doms v) = true
          · simp only [hcond, ↓reduceIte] at h
            cases hm : meetTermC inner' (doms v) with
            | none => simp [hm] at h
            | some m =>
                simp only [hm, Option.map_some, Option.some.injEq] at h
                subst h
                simp only [satTermC] at hsat ⊢
                have hspec := (meetTermC_spec ρ t inner' (doms v)).mpr (by rw [hm]; exact hsat.2)
                exact ⟨hsat.1, refineTermCWithDoms_imp doms ρ inner inner' hi t hspec.1⟩
          · simp only [hcond, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
            subst h
            simp only [satTermC] at hsat ⊢
            exact ⟨hsat.1, refineTermCWithDoms_imp doms ρ inner inner' hi t hsat.2⟩
  | .allOf cs, c', h, t, hsat => by
      simp only [refineTermCWithDoms] at h
      cases hp : refineTermCParams doms cs with
      | none => simp [hp] at h
      | some cs' =>
          simp only [hp, Option.map_some, Option.some.injEq] at h
          subst h
          have hall : satTermCAll ρ t cs' := (satTermC_mkAllOf ρ t cs').mp hsat
          simp only [satTermC]
          exact refineTermCAll_imp doms ρ cs cs' hp t hall
  | .anyOf cs, c', h, t, hsat => by
      simp only [refineTermCWithDoms] at h
      have hany : satTermCAny ρ t (refineTermCAny doms cs) :=
        (satTermC_mkAnyOf ρ t (refineTermCAny doms cs)).mpr (by rw [h]; exact hsat)
      simp only [satTermC]
      exact refineTermCAny_imp doms ρ cs t hany
termination_by c => sizeOf c

private theorem refineTermCParams_imp (doms : VarId → TermConstraint) (ρ : Env) :
    ∀ (cs cs' : List TermConstraint), refineTermCParams doms cs = some cs' →
      ∀ ts, satTermCParams ρ ts cs' → satTermCParams ρ ts cs
  | [], cs', h, ts, hsat => by
      simp only [refineTermCParams, Option.some.injEq] at h; subst h; exact hsat
  | c :: cs, cs', h, ts, hsat => by
      simp only [refineTermCParams] at h
      cases h1 : refineTermCWithDoms doms c with
      | none => simp [h1] at h
      | some c1 =>
          cases h2 : refineTermCParams doms cs with
          | none => simp [h1, h2] at h
          | some cs1 =>
              simp only [h1, h2, Option.some.injEq] at h; subst h
              cases ts with
              | nil => simp [satTermCParams] at hsat
              | cons t ts' =>
                  simp only [satTermCParams] at hsat ⊢
                  exact ⟨refineTermCWithDoms_imp doms ρ c c1 h1 t hsat.1,
                    refineTermCParams_imp doms ρ cs cs1 h2 ts' hsat.2⟩
termination_by cs => sizeOf cs

private theorem refineTermCAll_imp (doms : VarId → TermConstraint) (ρ : Env) :
    ∀ (cs cs' : List TermConstraint), refineTermCParams doms cs = some cs' →
      ∀ t, satTermCAll ρ t cs' → satTermCAll ρ t cs
  | [], cs', h, _, _ => by simp [satTermCAll]
  | c :: cs, cs', h, t, hsat => by
      simp only [refineTermCParams] at h
      cases h1 : refineTermCWithDoms doms c with
      | none => simp [h1] at h
      | some c1 =>
          cases h2 : refineTermCParams doms cs with
          | none => simp [h1, h2] at h
          | some cs1 =>
              simp only [h1, h2, Option.some.injEq] at h; subst h
              simp only [satTermCAll] at hsat ⊢
              exact ⟨refineTermCWithDoms_imp doms ρ c c1 h1 t hsat.1,
                refineTermCAll_imp doms ρ cs cs1 h2 t hsat.2⟩
termination_by cs => sizeOf cs

private theorem refineTermCAny_imp (doms : VarId → TermConstraint) (ρ : Env) :
    ∀ (cs : List TermConstraint) (t : Term),
      satTermCAny ρ t (refineTermCAny doms cs) → satTermCAny ρ t cs
  | [], _, hsat => by simpa [refineTermCAny] using hsat
  | c :: cs, t, hsat => by
      simp only [refineTermCAny] at hsat
      cases h1 : refineTermCWithDoms doms c with
      | none =>
          simp only [h1] at hsat
          simp only [satTermCAny]
          exact Or.inr (refineTermCAny_imp doms ρ cs t hsat)
      | some c1 =>
          simp only [h1, satTermCAny] at hsat
          simp only [satTermCAny]
          cases hsat with
          | inl hc => exact Or.inl (refineTermCWithDoms_imp doms ρ c c1 h1 t hc)
          | inr hr => exact Or.inr (refineTermCAny_imp doms ρ cs t hr)
termination_by cs => sizeOf cs
end

mutual
private theorem refineTermCWithDoms_complete (doms : VarId → TermConstraint) (ρ : Env)
    (hdom : ∀ v, satTermC ρ (ρ.tVal v) (doms v)) :
    ∀ (c : TermConstraint) (t : Term), satTermC ρ t c →
      match refineTermCWithDoms doms c with
      | some c' => satTermC ρ t c'
      | none    => False
  | .any, _, _ => by simp [refineTermCWithDoms, satTermC]
  | .eqConst t₀, _, hsat => by simpa [refineTermCWithDoms] using hsat
  | .base d n, _, hsat => by simpa [refineTermCWithDoms] using hsat
  | .intVal e, _, hsat => by simpa [refineTermCWithDoms] using hsat
  | .param d n pcs, t, hsat => by
      cases t with
      | ctor d' n' ts =>
          simp only [satTermC] at hsat
          rcases hsat with ⟨rfl, rfl, hps⟩
          have hp := refineTermCParams_complete doms ρ hdom pcs ts hps
          simp only [refineTermCWithDoms]
          cases h : refineTermCParams doms pcs with
          | none => rw [h] at hp; exact hp
          | some pcs' =>
              simp only [h] at hp
              simp only [Option.map_some, satTermC]
              exact ⟨trivial, trivial, hp⟩
      | _ => simp [satTermC] at hsat
  | .listOf e len?, t, hsat => by
      cases t with
      | list ts =>
          unfold satTermC at hsat
          dsimp only at hsat
          simp only [refineTermCWithDoms]
          cases he : refineTermCWithDoms doms e with
          | some e' =>
              unfold satTermC; dsimp only
              refine ⟨?_, hsat.2⟩
              have hl : ∀ xs, satTermCListOf ρ xs e → satTermCListOf ρ xs e' := by
                intro xs
                induction xs with
                | nil => intro _; simp [satTermCListOf]
                | cons x xs ih =>
                    intro hx; simp only [satTermCListOf] at hx ⊢
                    have h1 := refineTermCWithDoms_complete doms ρ hdom e x hx.1
                    rw [he] at h1
                    exact ⟨h1, ih hx.2⟩
              exact hl ts hsat.1
          | none =>
              unfold satTermC; dsimp only
              refine ⟨?_, hsat.2⟩
              cases ts with
              | nil => simp [satTermCListOf]
              | cons x xs =>
                  have hx := hsat.1
                  simp only [satTermCListOf] at hx
                  have h1 := refineTermCWithDoms_complete doms ρ hdom e x hx.1
                  rw [he] at h1
                  exact False.elim h1
      | _ => unfold satTermC at hsat; cases hsat
  | .var v inner, t, hsat => by
      simp only [satTermC] at hsat
      rcases hsat with ⟨hvt, hi⟩
      have hih := refineTermCWithDoms_complete doms ρ hdom inner t hi
      simp only [refineTermCWithDoms]
      cases h1 : refineTermCWithDoms doms inner with
      | none => rw [h1] at hih; exact hih
      | some inner' =>
          rw [h1] at hih
          by_cases hcond : (isCompactNoVarDom (doms v) && inner' != doms v) = true
          · simp only [hcond, ↓reduceIte]
            have hdv : satTermC ρ t (doms v) := hvt ▸ hdom v
            have hm := (meetTermC_spec ρ t inner' (doms v)).mp ⟨hih, hdv⟩
            cases h2 : meetTermC inner' (doms v) with
            | none => rw [h2] at hm; exact hm
            | some m =>
                rw [h2] at hm
                simp only [Option.map_some, satTermC]
                exact ⟨hvt, hm⟩
          · simp only [hcond, Bool.false_eq_true, ↓reduceIte, satTermC]
            exact ⟨hvt, hih⟩
  | .allOf cs, t, hsat => by
      simp only [satTermC] at hsat
      have ha := refineTermCAll_complete doms ρ hdom cs t hsat
      simp only [refineTermCWithDoms]
      cases h : refineTermCParams doms cs with
      | none => simp only [h] at ha
      | some cs' =>
          simp only [h] at ha
          simp only [Option.map_some]
          exact (satTermC_mkAllOf ρ t cs').mpr ha
  | .anyOf cs, t, hsat => by
      simp only [satTermC] at hsat
      have ha := refineTermCAny_complete doms ρ hdom cs t hsat
      simp only [refineTermCWithDoms]
      exact (satTermC_mkAnyOf ρ t (refineTermCAny doms cs)).mp ha
termination_by c => sizeOf c

private theorem refineTermCParams_complete (doms : VarId → TermConstraint) (ρ : Env)
    (hdom : ∀ v, satTermC ρ (ρ.tVal v) (doms v)) :
    ∀ (cs : List TermConstraint) (ts : List Term), satTermCParams ρ ts cs →
      match refineTermCParams doms cs with
      | some cs' => satTermCParams ρ ts cs'
      | none     => False
  | [], ts, hsat => by simpa [refineTermCParams] using hsat
  | c :: cs, ts, hsat => by
      cases ts with
      | nil => simp [satTermCParams] at hsat
      | cons t ts' =>
          simp only [satTermCParams] at hsat
          have h1 := refineTermCWithDoms_complete doms ρ hdom c t hsat.1
          have h2 := refineTermCParams_complete doms ρ hdom cs ts' hsat.2
          simp only [refineTermCParams]
          cases hc : refineTermCWithDoms doms c with
          | none => simp only [hc] at h1
          | some c1 =>
              simp only [hc] at h1
              cases hcs : refineTermCParams doms cs with
              | none => simp only [hcs] at h2
              | some cs1 =>
                  simp only [hcs] at h2
                  simp only [satTermCParams]
                  exact ⟨h1, h2⟩
termination_by cs => sizeOf cs

private theorem refineTermCAll_complete (doms : VarId → TermConstraint) (ρ : Env)
    (hdom : ∀ v, satTermC ρ (ρ.tVal v) (doms v)) :
    ∀ (cs : List TermConstraint) (t : Term), satTermCAll ρ t cs →
      match refineTermCParams doms cs with
      | some cs' => satTermCAll ρ t cs'
      | none     => False
  | [], _, _ => by simp [refineTermCParams, satTermCAll]
  | c :: cs, t, hsat => by
      simp only [satTermCAll] at hsat
      have h1 := refineTermCWithDoms_complete doms ρ hdom c t hsat.1
      have h2 := refineTermCAll_complete doms ρ hdom cs t hsat.2
      simp only [refineTermCParams]
      cases hc : refineTermCWithDoms doms c with
      | none => simp only [hc] at h1
      | some c1 =>
          simp only [hc] at h1
          cases hcs : refineTermCParams doms cs with
          | none => simp only [hcs] at h2
          | some cs1 =>
              simp only [hcs] at h2
              simp only [satTermCAll]
              exact ⟨h1, h2⟩
termination_by cs => sizeOf cs

private theorem refineTermCAny_complete (doms : VarId → TermConstraint) (ρ : Env)
    (hdom : ∀ v, satTermC ρ (ρ.tVal v) (doms v)) :
    ∀ (cs : List TermConstraint) (t : Term), satTermCAny ρ t cs →
      satTermCAny ρ t (refineTermCAny doms cs)
  | [], _, hsat => by simpa [refineTermCAny] using hsat
  | c :: cs, t, hsat => by
      simp only [satTermCAny] at hsat
      simp only [refineTermCAny]
      cases hsat with
      | inl hc =>
          have h1 := refineTermCWithDoms_complete doms ρ hdom c t hc
          cases hr : refineTermCWithDoms doms c with
          | none => simp only [hr] at h1
          | some c1 => simp only [hr] at h1; simp only [satTermCAny]; exact Or.inl h1
      | inr hrest =>
          have h2 := refineTermCAny_complete doms ρ hdom cs t hrest
          cases refineTermCWithDoms doms c with
          | none => exact h2
          | some _ => simp only [satTermCAny]; exact Or.inr h2
termination_by cs => sizeOf cs
end

private def refineConstraintWithDoms (doms : VarId → TermConstraint) : Constraint → Constraint
  | .termSat v tc =>
      match refineTermCWithDoms doms tc with
      | some tc' => .termSat v tc'
      | none     => .termSat v (.anyOf [])
  | other => other

/-- Refine every `.termSat` constraint in `cs` against the known var-free domains in `cs`. -/
def refineCoreWithDoms (cs : List Constraint) : List Constraint :=
  cs.map (refineConstraintWithDoms (lookupCoreDom cs))

theorem satCore_refineCoreWithDoms (ρ : Env) (cs : List Constraint) :
    satCore ρ (refineCoreWithDoms cs) ↔ satCore ρ cs := by
  constructor
  · intro href c hc
    have hmem : refineConstraintWithDoms (lookupCoreDom cs) c ∈ refineCoreWithDoms cs :=
      List.mem_map_of_mem hc
    have hsat := href _ hmem
    cases c with
    | termSat v tc =>
        simp only [refineConstraintWithDoms] at hsat
        cases hr : refineTermCWithDoms (lookupCoreDom cs) tc with
        | none =>
            simp only [hr, satConstraint, satTermC, satTermCAny] at hsat
        | some tc' =>
            simp only [hr, satConstraint] at hsat ⊢
            exact refineTermCWithDoms_imp (lookupCoreDom cs) ρ tc tc' hr (ρ.tVal v) hsat
    | termEq _ _ | compatShp _ _ | rangeSat _ _ | rangeEq _ _
    | rangeAt _ _ _ | rangeLenEq _ _ | intRel _ _ _ | dimSum _ _ _ =>
        simpa [refineConstraintWithDoms] using hsat
  · intro hsat c' hc'
    unfold refineCoreWithDoms at hc'
    rw [List.mem_map] at hc'
    obtain ⟨c, hc, rfl⟩ := hc'
    have hsc := hsat c hc
    have hdom : ∀ v, satTermC ρ (ρ.tVal v) (lookupCoreDom cs v) :=
      fun v => lookupCoreDom_sound ρ cs v hsat
    cases c with
    | termSat v tc =>
        simp only [refineConstraintWithDoms]
        have hcomp := refineTermCWithDoms_complete (lookupCoreDom cs) ρ hdom tc (ρ.tVal v) hsc
        cases hr : refineTermCWithDoms (lookupCoreDom cs) tc with
        | none => simp only [hr] at hcomp
        | some tc' => simp only [hr] at hcomp; exact hcomp
    | termEq _ _ | compatShp _ _ | rangeSat _ _ | rangeEq _ _
    | rangeAt _ _ _ | rangeLenEq _ _ | intRel _ _ _ | dimSum _ _ _ =>
        simpa [refineConstraintWithDoms] using hsc

structure CanonicalResult where
  formula   : Formula
  unsat     : Bool
  diffEdges : List DiffEdge
  deriving Repr

def canonRound (ext : ExtVars) (Φ : Formula) : Formula × Bool :=
  let Φ1 := elimLoop ext (Φ.core.length + 16) Φ
  let core2 := unpackCore Φ1.core
  match mergeTermSats core2 with
  | none => (Φ1, true)
  | some core3 =>
      let core3b := refineCoreWithDoms core3
      let extra := propagateDerived core3b
      let Φ4 : Formula := ⟨core3b ++ extra, Φ1.opaques⟩
      let Φ5 := elimLoop ext (Φ4.core.length + 16) Φ4
      let core6 := unpackCore Φ5.core
      match mergeTermSats core6 with
      | none => (Φ5, true)
      | some core7 =>
          let core7b := refineCoreWithDoms core7
          let diff := closeDiffEdges (extractDiffEdges core7b)
          let uns := checkCoreContradiction core7b diff
          (⟨core7b, Φ5.opaques⟩, uns)

theorem canonRound_spec (ext : ExtVars) (Φ : Formula) :
    Formula.ExtEquiv ext Φ (canonRound ext Φ).1 ∧
    ((canonRound ext Φ).2 = true → ∀ ρ, ¬ satCore ρ (canonRound ext Φ).1.core) := by
  unfold canonRound
  dsimp only
  have h1 := elimLoop_extEquiv ext (Φ.core.length + 16) Φ
  generalize hΦ1 : elimLoop ext (Φ.core.length + 16) Φ = Φ1 at h1 ⊢
  cases hm1 : mergeTermSats (unpackCore Φ1.core) with
  | none =>
      refine ⟨h1, fun _ ρ hsat => ?_⟩
      have hspec := mergeTermSats_spec ρ (unpackCore Φ1.core)
      rw [hm1] at hspec
      exact hspec.mp ((satCore_unpackCore ρ Φ1.core).mpr hsat)
  | some core3 =>
      dsimp only
      have h13 : Formula.ExtEquiv ext Φ1 ⟨core3, Φ1.opaques⟩ := by
        refine Formula.ExtEquiv.of_satCore_iff ?_ rfl
        intro ρ
        have hm := mergeTermSats_spec ρ (unpackCore Φ1.core)
        rw [hm1] at hm
        exact (satCore_unpackCore ρ Φ1.core).symm.trans hm
      have h33b : Formula.ExtEquiv ext ⟨core3, Φ1.opaques⟩ ⟨refineCoreWithDoms core3, Φ1.opaques⟩ :=
        Formula.ExtEquiv.of_satCore_iff (fun ρ => (satCore_refineCoreWithDoms ρ core3).symm) rfl
      have h34 : Formula.ExtEquiv ext ⟨refineCoreWithDoms core3, Φ1.opaques⟩
          ⟨refineCoreWithDoms core3 ++ propagateDerived (refineCoreWithDoms core3), Φ1.opaques⟩ :=
        Formula.ExtEquiv.addImplied (fun ρ hsat => propagateDerived_sound ρ (refineCoreWithDoms core3) hsat)
      have h45 := elimLoop_extEquiv ext
        ((refineCoreWithDoms core3 ++ propagateDerived (refineCoreWithDoms core3)).length + 16)
        ⟨refineCoreWithDoms core3 ++ propagateDerived (refineCoreWithDoms core3), Φ1.opaques⟩
      generalize hΦ5 : elimLoop ext
        ((refineCoreWithDoms core3 ++ propagateDerived (refineCoreWithDoms core3)).length + 16)
        ⟨refineCoreWithDoms core3 ++ propagateDerived (refineCoreWithDoms core3), Φ1.opaques⟩ = Φ5 at h45 ⊢
      cases hm2 : mergeTermSats (unpackCore Φ5.core) with
      | none =>
          dsimp only
          refine ⟨h1.trans (h13.trans (h33b.trans (h34.trans h45))), fun _ ρ hsat => ?_⟩
          have hspec := mergeTermSats_spec ρ (unpackCore Φ5.core)
          rw [hm2] at hspec
          exact hspec.mp ((satCore_unpackCore ρ Φ5.core).mpr hsat)
      | some core7 =>
          dsimp only
          have h57 : Formula.ExtEquiv ext Φ5 ⟨core7, Φ5.opaques⟩ := by
            refine Formula.ExtEquiv.of_satCore_iff ?_ rfl
            intro ρ
            have hm := mergeTermSats_spec ρ (unpackCore Φ5.core)
            rw [hm2] at hm
            exact (satCore_unpackCore ρ Φ5.core).symm.trans hm
          have h77b : Formula.ExtEquiv ext ⟨core7, Φ5.opaques⟩ ⟨refineCoreWithDoms core7, Φ5.opaques⟩ :=
            Formula.ExtEquiv.of_satCore_iff (fun ρ => (satCore_refineCoreWithDoms ρ core7).symm) rfl
          refine ⟨h1.trans (h13.trans (h33b.trans (h34.trans (h45.trans (h57.trans h77b))))), ?_⟩
          intro huns ρ hsat
          have hcf := checkCoreContradiction_sound ρ (refineCoreWithDoms core7) hsat
          rw [huns] at hcf; cases hcf

def canonLoop (ext : ExtVars) : Nat → Formula → Formula × Bool
  | 0, Φ => (Φ, false)
  | k + 1, Φ =>
      let (Φ', uns) := canonRound ext Φ
      if uns then (Φ', true)
      else if Φ'.core == Φ.core then (Φ', false)
      else canonLoop ext k Φ'

theorem canonLoop_spec (ext : ExtVars) :
    ∀ (k : Nat) (Φ : Formula),
      Formula.ExtEquiv ext Φ (canonLoop ext k Φ).1 ∧
      ((canonLoop ext k Φ).2 = true → ∀ ρ, ¬ satCore ρ (canonLoop ext k Φ).1.core)
  | 0, Φ => ⟨Formula.ExtEquiv.refl ext Φ, fun h => by cases h⟩
  | k + 1, Φ => by
      simp only [canonLoop]
      have ⟨heq, huns⟩ := canonRound_spec ext Φ
      cases hr : canonRound ext Φ with
      | mk Φ' uns =>
          rw [hr] at heq huns
          dsimp only at heq huns
          cases uns with
          | true => exact ⟨heq, huns⟩
          | false =>
              dsimp only
              by_cases hfix : Φ'.core == Φ.core
              · simp only [hfix, ↓reduceIte]
                exact ⟨heq, fun h => by cases h⟩
              · simp only [hfix, Bool.false_eq_true, ↓reduceIte]
                have ⟨heq2, huns2⟩ := canonLoop_spec ext k Φ'
                exact ⟨heq.trans heq2, huns2⟩

def canonicalize (ext : ExtVars) (Φ : Formula) (rounds : Nat := 8) : CanonicalResult :=
  let (Φ', uns) := canonLoop ext rounds Φ
  let diff := closeDiffEdges (extractDiffEdges Φ'.core)
  let unsFinal := uns || checkCoreContradiction Φ'.core diff
  { formula := Φ', unsat := unsFinal, diffEdges := diff }

theorem canonicalize_extEquiv (ext : ExtVars) (Φ : Formula) (rounds : Nat := 8) :
    Formula.ExtEquiv ext Φ (canonicalize ext Φ rounds).formula :=
  (canonLoop_spec ext rounds Φ).1

theorem canonicalize_unsat_sound (ext : ExtVars) (Φ : Formula) (rounds : Nat := 8)
    (huns : (canonicalize ext Φ rounds).unsat = true) :
    ∀ ρ, ¬ satCore ρ (canonicalize ext Φ rounds).formula.core := by
  simp only [canonicalize, Bool.or_eq_true] at huns
  intro ρ hsat
  cases huns with
  | inl h1 => exact (canonLoop_spec ext rounds Φ).2 h1 ρ hsat
  | inr h2 =>
      have hcf := checkCoreContradiction_sound ρ (canonLoop ext rounds Φ).1.core hsat
      rw [h2] at hcf; cases hcf

theorem canonicalize_unsat_orig_no_accept (ext : ExtVars) (Φ : Formula) (rounds : Nat := 8)
    (huns : (canonicalize ext Φ rounds).unsat = true) :
    ∀ 𝒪 ρ, ¬ Φ.Accepts 𝒪 ρ := by
  intro 𝒪 ρ hacc
  have hex : Φ.ExistsAccepts ext 𝒪 ρ := ⟨ρ, Env.agreeOnExt_refl ext ρ, hacc⟩
  have hex' := ((canonicalize_extEquiv ext Φ rounds).1 𝒪 ρ).mp hex
  rcases hex' with ⟨ρ', _, hacc'⟩
  exact canonicalize_unsat_sound ext Φ rounds huns ρ' hacc'.1

theorem canonicalize_diffEdges_sound (ext : ExtVars) (Φ : Formula) (rounds : Nat := 8)
    (ρ : Env) (hsat : satCore ρ (canonicalize ext Φ rounds).formula.core) :
    ∀ e ∈ (canonicalize ext Φ rounds).diffEdges, diffEdgeHolds ρ e :=
  closeDiffEdges_sound ρ _ (extractDiffEdges_sound ρ _ hsat)

-- ============================================================================
-- 7. Principal-Signature Projections & 6-Family Typeclass Synthesis
-- ============================================================================

structure PortProjection where
  slotName : String
  varId    : VarId
  domain   : TermConstraint
  deriving Repr

structure InterPortEq where
  lhs : VarId
  rhs : VarId
  deriving DecidableEq, Repr

structure IntBoundProjection where
  varId  : VarId
  lower? : Option Int
  upper? : Option Int
  deriving DecidableEq, Repr

structure IntOrderProjection where
  lhs    : VarId
  rhs    : VarId
  strict : Bool
  deriving DecidableEq, Repr

def lookupPortDomain (cs : List Constraint) (v : VarId) : TermConstraint :=
  match cs.find? (fun c => match c with | .termSat u _ => u == v | _ => false) with
  | some (.termSat _ tc) => tc
  | _ => .any

theorem lookupPortDomain_sound (ρ : Env) (cs : List Constraint) (v : VarId)
    (hsat : satCore ρ cs) :
    satTermC ρ (ρ.tVal v) (lookupPortDomain cs v) := by
  simp only [lookupPortDomain]
  cases h : cs.find? (fun c => match c with | .termSat u _ => u == v | _ => false) with
  | none => simp [satTermC]
  | some c =>
      have hmem := List.mem_of_find?_eq_some h
      have hpred := List.find?_some h
      cases c with
      | termSat u tc =>
          simp only [_root_.beq_iff_eq] at hpred
          subst hpred
          exact hsat _ hmem
      | _ => simp at hpred

def extractInterPortEqs (ext : ExtVars) (cs : List Constraint) : List InterPortEq :=
  cs.filterMap fun c =>
    match c with
    | .termEq v₁ v₂ =>
        if ext.tVars.contains v₁ && ext.tVars.contains v₂ && v₁ != v₂ then
          some ⟨v₁, v₂⟩
        else none
    | _ => none

theorem extractInterPortEqs_sound (ρ : Env) (ext : ExtVars) (cs : List Constraint)
    (hsat : satCore ρ cs) :
    ∀ eq ∈ extractInterPortEqs ext cs, ρ.tVal eq.lhs = ρ.tVal eq.rhs := by
  intro eq heq
  simp only [extractInterPortEqs, List.mem_filterMap] at heq
  rcases heq with ⟨c, hc, hopt⟩
  cases c with
  | termEq v₁ v₂ =>
      by_cases hcond : ext.tVars.contains v₁ && ext.tVars.contains v₂ && v₁ != v₂
      · simp only [hcond, ↓reduceIte, Option.some.injEq] at hopt
        subst hopt; exact hsat _ hc
      · simp only [hcond] at hopt; cases hopt
  | _ => cases hopt

def extractIntOrders (edges : List DiffEdge) : List IntOrderProjection :=
  edges.filterMap fun (u, v, w) =>
    if u != zeroNode && v != zeroNode && u != v then
      if w ≤ -1 then some ⟨u, v, true⟩
      else if w == 0 then some ⟨u, v, false⟩
      else none
    else none

theorem extractIntOrders_sound (ρ : Env) (edges : List DiffEdge)
    (hes : ∀ e ∈ edges, diffEdgeHolds ρ e) :
    ∀ ord ∈ extractIntOrders edges,
      if ord.strict then ρ.iVal ord.lhs < ρ.iVal ord.rhs
      else ρ.iVal ord.lhs ≤ ρ.iVal ord.rhs := by
  intro ord hord
  simp only [extractIntOrders, List.mem_filterMap] at hord
  rcases hord with ⟨⟨u, v, w⟩, hmem, hopt⟩
  by_cases hcond : u != zeroNode && v != zeroNode && u != v
  · simp only [hcond, ↓reduceIte] at hopt
    simp only [Bool.and_eq_true, bne_iff_ne] at hcond
    have hu : (u == zeroNode) = false := Bool.eq_false_iff.mpr (fun h => hcond.1.1 (_root_.beq_iff_eq.mp h))
    have hv : (v == zeroNode) = false := Bool.eq_false_iff.mpr (fun h => hcond.1.2 (_root_.beq_iff_eq.mp h))
    have hh := hes (u, v, w) hmem
    simp only [diffEdgeHolds, evalDiffNode, hu, hv, Bool.false_eq_true, ↓reduceIte] at hh
    split at hopt
    · rename_i hlt; injection hopt with h; subst h; simp only [↓reduceIte]; omega
    · split at hopt
      · rename_i h0; injection hopt with h; subst h; simp only [Bool.false_eq_true, ↓reduceIte]
        have hw : w = 0 := _root_.beq_iff_eq.mp h0; omega
      · cases hopt
  · simp [hcond] at hopt

def extractIntBounds (edges : List DiffEdge) : List IntBoundProjection :=
  let vars := (edges.foldl (fun acc (u, v, _) =>
    let a1 := if u != zeroNode && !acc.contains u then u :: acc else acc
    if v != zeroNode && !a1.contains v then v :: a1 else a1) []).reverse
  vars.map fun v =>
    let lo? := edges.foldl (fun best (a, b, w) =>
      if a == zeroNode && b == v then
        match best with
        | none => some (-w)
        | some cur => some (max cur (-w))
      else best) none
    let hi? := edges.foldl (fun best (a, b, w) =>
      if a == v && b == zeroNode then
        match best with
        | none => some w
        | some cur => some (min cur w)
      else best) none
    ⟨v, lo?, hi?⟩

def allVarsTermEq (vars : List VarId) (cs : List Constraint) : Bool :=
  match vars with
  | [] => false
  | v0 :: rest =>
      rest.all fun v =>
        v == v0 ||
        cs.contains (.termEq v v0) ||
        cs.contains (.termEq v0 v)

theorem allVarsTermEq_sound (ρ : Env) (vars : List VarId) (cs : List Constraint)
    (hsat : satCore ρ cs) (hall : allVarsTermEq vars cs = true) :
    ∀ v₁ ∈ vars, ∀ v₂ ∈ vars, ρ.tVal v₁ = ρ.tVal v₂ := by
  cases vars with
  | nil => simp [allVarsTermEq] at hall
  | cons v0 rest =>
      simp only [allVarsTermEq, List.all_eq_true, Bool.or_eq_true, _root_.beq_iff_eq,
        List.contains_iff_mem] at hall
      have h0 : ∀ v ∈ v0 :: rest, ρ.tVal v = ρ.tVal v0 := by
        intro v hv
        simp only [List.mem_cons] at hv
        cases hv with
        | inl h => subst h; rfl
        | inr hr =>
            rcases hall v hr with (rfl | hm1) | hm2
            · rfl
            · exact hsat _ hm1
            · exact (hsat _ hm2).symm
      intro v₁ h1 v₂ h2
      rw [h0 v₁ h1, h0 v₂ h2]

def findTermRep (cs : List Constraint) (v : VarId) : VarId :=
  match cs.find? (fun c => match c with | .termEq x _ => x == v | _ => false) with
  | some (.termEq _ r) => r
  | _ => v

theorem findTermRep_sound (ρ : Env) (cs : List Constraint) (v : VarId)
    (hsat : satCore ρ cs) :
    ρ.tVal v = ρ.tVal (findTermRep cs v) := by
  unfold findTermRep
  cases h : cs.find? (fun c => match c with | .termEq x _ => x == v | _ => false) with
  | none => rfl
  | some c =>
      have hmem := List.mem_of_find?_eq_some h
      have hpred := List.find?_some h
      cases c with
      | termEq x r =>
          simp only [_root_.beq_iff_eq] at hpred
          subst hpred
          exact hsat _ hmem
      | _ => simp at hpred

def coreTermVarsEq (cs : List Constraint) (u v : VarId) : Bool :=
  u == v ||
  cs.contains (.termEq u v) ||
  cs.contains (.termEq v u) ||
  findTermRep cs u == findTermRep cs v

theorem coreTermVarsEq_sound (ρ : Env) (cs : List Constraint) (u v : VarId)
    (hsat : satCore ρ cs) (heq : coreTermVarsEq cs u v = true) :
    ρ.tVal u = ρ.tVal v := by
  simp only [coreTermVarsEq, Bool.or_eq_true, _root_.beq_iff_eq, List.contains_iff_mem] at heq
  rcases heq with ((rfl | h1) | h2) | hrep
  · rfl
  · exact hsat _ h1
  · exact (hsat _ h2).symm
  · rw [findTermRep_sound ρ cs u hsat, findTermRep_sound ρ cs v hsat, hrep]

def detectInferableResults (b : CompositeBoundary) (cs : List Constraint) : List Nat :=
  let opVars := b.operands.filterMap fun p => p.1.elemVar?
  (b.results.zipIdx).filterMap fun ((slot, _), idx) =>
    match slot.elemVar? with
    | none => none
    | some rv =>
        let eqOp := opVars.any fun ov =>
          ov == rv || cs.contains (.termEq ov rv) || cs.contains (.termEq rv ov)
        let isConst := match lookupPortDomain cs rv with
          | .eqConst _ => true
          | _ => false
        if eqOp || isConst then some idx else none

structure DerivedComposite where
  schema        : OpSchema
  unsat         : Bool
  wellFormed    : Bool
  wfDiagnostics : List WFDiagnostic := []
  portDomains   : List PortProjection
  interPortEqs  : List InterPortEq
  intBounds     : List IntBoundProjection
  intOrders     : List IntOrderProjection
  localAllocs   : List ValueId
  escapingVals  : List ValueId
  deriving Repr

/-- Master Composite Derivation (`deriveComposite`):
    1. Builds exact inlined formula (`compositeInlinedFormula c`);
    2. Canonicalizes with exact residual retention (`canonicalize`);
    3. Projects port domains, inter-port equalities, `IntVar` bounds & transitive orders;
    4. Synthesizes all 6 orthogonal MLIR Mechanism families (Placement, Flow, Symbol,
       Effect+Escape+Speculatability+Pure, Segment, Algebraic). -/
def deriveComposite (c : CompositeDef) (rounds : Nat := 8) : DerivedComposite :=
  let ext := c.extVars
  let inlined := compositeInlinedFormula c
  let canon := canonicalize ext inlined rounds
  -- Family 1: Placement (`IsolatedFromAbove`)
  let boundInputs := c.boundary.operands.foldl (fun acc (_, vs) => acc ++ vs) []
  let freeCaps := collectFreeCapturesRegion boundInputs c.body
  let isIso := freeCaps.isEmpty
  -- Family 2: Flow
  let flowMech : FlowMech := { isRegionBranchTerminator := false, regionBranches := [] }
  -- Family 3: Symbol Scoping (unresolved external symbol uses!)
  let unresolvedSyms := collectUnresolvedSymUsesRegion c.boundary.isSymbolTable c.body
  let symMech : SymbolMech :=
    { isSymbolTable := c.boundary.isSymbolTable
      symbolDef?    := none
      symbolNameVar := none
      symbolUses    := unresolvedSyms }
  -- Family 4: Fine-grained Recursive Effects + Escape Closure + Speculatability + Pure
  let rawEffects := effectiveEffectsRegion c.body
  let localAllocs := collectLocalAllocs rawEffects boundInputs
  let boundaryOutputs := c.boundary.results.foldl (fun acc (_, vs) => acc ++ vs) []
  let escapeEdges := collectEscapeEdgesRegion c.body
  let escapingVals := computeEscapingValues escapeEdges boundaryOutputs
  let netEffects := eliminateLocalEffects rawEffects localAllocs escapingVals
  let netSpec := effectiveSpecRegion c.body
  let effMech : EffectMech :=
    { effects                := netEffects
      recursiveMemoryEffects := false
      speculatability        := netSpec
      aliasing               := [] }
  -- Family 5: Segment Layout
  let numVarOps := (c.boundary.operands.filter fun p => p.1.variadicity != .single).length
  let numVarRes := (c.boundary.results.filter fun p => p.1.variadicity != .single).length
  let segMech : SegmentMech :=
    { attrSizedOperandSegments := numVarOps > 1
      attrSizedResultSegments  := numVarRes > 1 }
  -- Family 6: Algebraic & Inference (`SameOperandsAndResultType`, `InferTypeOpInterface`)
  let allSingle :=
    c.boundary.operands.all (fun p => p.1.variadicity == .single && p.1.elemVar?.isSome) &&
    c.boundary.results.all (fun p => p.1.variadicity == .single && p.1.elemVar?.isSome) &&
    !c.boundary.operands.isEmpty && !c.boundary.results.isEmpty
  let singlePortVars :=
    c.boundary.operands.filterMap (fun p => p.1.elemVar?) ++
    c.boundary.results.filterMap (fun p => p.1.elemVar?)
  let sameType := allSingle && allVarsTermEq singlePortVars canon.formula.core
  let inferable := detectInferableResults c.boundary canon.formula.core
  let algMech : AlgebraicMech :=
    { sameOperandsAndResultType := sameType
      inferableResultSlots      := inferable }
  -- Family 7: High-Level OpInterface Synthesis (`InferShapedType`, `Bufferizable`, `DestinationStyle`)
  let isInferShaped :=
    !c.boundary.results.isEmpty && inferable.length == c.boundary.results.length
  let isBufSafe := netEffects.isEmpty
  let dpsTailOps := c.boundary.operands.drop (c.boundary.operands.length - c.boundary.results.length)
  let isDPS :=
    !c.boundary.results.isEmpty &&
    c.boundary.operands.length >= c.boundary.results.length &&
    (dpsTailOps.zip c.boundary.results).all fun (opP, resP) =>
      match opP.1.elemVar?, resP.1.elemVar? with
      | some ov, some rv => coreTermVarsEq canon.formula.core ov rv
      | _, _ => false
  let ifaceMech : InterfaceMech :=
    { isDestinationStyle := isDPS
      isBufferizable     := isBufSafe
      isInferShapedType  := isInferShaped }
  -- Port projections
  let opProjs := c.boundary.operands.filterMap fun (slot, _) =>
    slot.elemVar?.map fun v => ⟨slot.name, v, lookupPortDomain canon.formula.core v⟩
  let resProjs := c.boundary.results.filterMap fun (slot, _) =>
    slot.elemVar?.map fun v => ⟨slot.name, v, lookupPortDomain canon.formula.core v⟩
  let propProjs := c.boundary.properties.map fun (pslot, _) =>
    ⟨pslot.name, pslot.termVar, lookupPortDomain canon.formula.core pslot.termVar⟩
  let derivedSchema : OpSchema :=
    { dialect    := c.dialect
      name       := c.name
      operands   := c.boundary.operands.map Prod.fst
      results    := c.boundary.results.map Prod.fst
      properties := c.boundary.properties.map Prod.fst
      regions    := c.boundary.regions.map Prod.fst
      successors := c.boundary.successors
      formula    := canon.formula
      mechanisms :=
        { placement  := { isolatedFromAbove := isIso }
          flow       := flowMech
          symbol     := symMech
          effect     := effMech
          segment    := segMech
          algebraic  := algMech
          interfaces := ifaceMech } }
  let wfRep := diagnoseCompositeWF c
  { schema        := derivedSchema
    unsat         := canon.unsat
    wellFormed    := wfRep.wellFormed
    wfDiagnostics := wfRep.diagnostics
    portDomains   := opProjs ++ resProjs ++ propProjs
    interPortEqs  := extractInterPortEqs ext canon.formula.core
    intBounds     := extractIntBounds canon.diffEdges
    intOrders     := extractIntOrders canon.diffEdges
    localAllocs   := localAllocs
    escapingVals  := escapingVals }

end Essence
