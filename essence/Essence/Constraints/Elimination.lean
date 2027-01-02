module

public import Essence.Constraints.Boundary
public import Essence.Term.Substitution
import Essence.Term.SubstitutionLaws

/-! Eliminate hidden variables using equalities entailed by the whole core. -/

public section

namespace Essence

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

namespace Formula.ExtEquiv

variable {ext : ExtVars} {f g : Formula}

/-- A change of assignment preserves the boundary if it preserves the public
    values and fixes every solution of the original core. External checks may
    still be undecided. Both judgments must commute with the change. -/
theorem of_update (u : Env → Env)
    (visible : ∀ {ρ σ}, Env.agreeOnExt ext ρ σ → Env.agreeOnExt ext ρ (u σ))
    (fixed : ∀ ρ, satCore ρ f.core → u ρ = ρ)
    (yes : ∀ o ρ, g.Accepts o ρ ↔ f.Accepts o (u ρ))
    (no : ∀ o ρ, g.Rejects o ρ ↔ f.Rejects o (u ρ)) :
    ExtEquiv ext f g := by
  constructor
  · intro o δ
    constructor
    · rintro ⟨ρ, same, h⟩
      exact ⟨ρ, same, (yes o ρ).mpr (by rwa [fixed ρ h.1])⟩
    · rintro ⟨ρ, same, h⟩
      exact ⟨u ρ, visible same, (yes o ρ).mp h⟩
  · intro o δ
    constructor
    · exact fun h ρ same => (no o ρ).mpr (h _ (visible same))
    · intro h ρ same
      by_cases core : satCore ρ f.core
      · have bad := (no o ρ).mp (h ρ same)
        rwa [fixed ρ core] at bad
      · exact Or.inl core

#print axioms of_update

theorem elimTerm {src dst : VarId}
    (eq : ∀ ρ, satCore ρ f.core → ρ.tVal src = ρ.tVal dst) (hidden : src ∉ ext.tVars) :
    ExtEquiv ext f (f.substT src dst) :=
  of_update (fun ρ => ρ.setT src (ρ.tVal dst))
    (fun h => Env.agreeOnExt_setT_not_mem h hidden)
    (fun ρ core => Env.setT_self_eq ρ src _ (eq ρ core))
    (fun o ρ => Formula.accepts_substT src dst o ρ f)
    (fun o ρ => Formula.rejects_substT src dst o ρ f)

theorem elimTermEq {Φ : Formula} {src dst : VarId}
    (hmem : Constraint.termEq src dst ∈ Φ.core) (hnm : src ∉ ext.tVars) :
    ExtEquiv ext Φ (Φ.substT src dst) :=
  elimTerm (fun _ h => h _ hmem) hnm

theorem elimRange {src dst : VarId}
    (eq : ∀ ρ, satCore ρ f.core → ρ.rVal src = ρ.rVal dst) (hidden : src ∉ ext.rVars) :
    ExtEquiv ext f (f.substR src dst) :=
  of_update (fun ρ => ρ.setR src (ρ.rVal dst))
    (fun h => Env.agreeOnExt_setR_not_mem h hidden)
    (fun ρ core => Env.setR_self_eq ρ src _ (eq ρ core))
    (fun o ρ => Formula.accepts_substR src dst o ρ f)
    (fun o ρ => Formula.rejects_substR src dst o ρ f)

theorem elimRangeEq {Φ : Formula} {src dst : VarId}
    (hmem : Constraint.rangeEq src dst ∈ Φ.core) (hnm : src ∉ ext.rVars) :
    ExtEquiv ext Φ (Φ.substR src dst) :=
  elimRange (fun _ h => h _ hmem) hnm

theorem elimInt {src : VarId} {repl : IntExpr}
    (eq : ∀ ρ, satCore ρ f.core → ρ.iVal src = repl.eval ρ.iVal) (hidden : src ∉ ext.iVars) :
    ExtEquiv ext f (f.substI src repl) :=
  of_update (fun ρ => ρ.setI src (repl.eval ρ.iVal))
    (fun h => Env.agreeOnExt_setI_not_mem h hidden)
    (fun ρ core => Env.setI_self_eq ρ src _ (eq ρ core))
    (fun o ρ => Formula.accepts_substI src repl o ρ f)
    (fun o ρ => Formula.rejects_substI src repl o ρ f)

theorem elimIntEq {Φ : Formula} {src : VarId} {repl : IntExpr}
    (hmem : Constraint.intRel .eq (.var src) repl ∈ Φ.core) (hnm : src ∉ ext.iVars) :
    ExtEquiv ext Φ (Φ.substI src repl) :=
  elimInt (fun _ h => h _ hmem) hnm

theorem elimIntEqRight {Φ : Formula} {src : VarId} {repl : IntExpr}
    (hmem : Constraint.intRel .eq repl (.var src) ∈ Φ.core) (hnm : src ∉ ext.iVars) :
    ExtEquiv ext Φ (Φ.substI src repl) :=
  elimInt (fun _ h => (h _ hmem).symm) hnm

end Formula.ExtEquiv

end Essence
