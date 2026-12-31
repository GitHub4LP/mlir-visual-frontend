module

public import Essence.IR

/-! Visible bindings and formula dependencies, independent of constraint solving. -/

@[expose] public section

namespace Essence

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

/-- Add only constraints absent from the existing conjunction. -/
def dedupAdd (existing extra : List Constraint) : List Constraint :=
  extra.filter fun c => !existing.contains c

theorem satCore_dedupAdd (ρ : Env) (cs extra : List Constraint) :
    satCore ρ (cs ++ dedupAdd cs extra) ↔ satCore ρ cs ∧ satCore ρ extra := by
  simp [satCore, dedupAdd]
  grind

theorem dedupAdd_twice (cs extra : List Constraint) :
    dedupAdd (cs ++ dedupAdd cs extra) extra = [] := by
  simp [dedupAdd, List.filter_eq_nil_iff]
  grind

/-- All variables read by a formula, including the arguments supplied to hooks. -/
def Formula.support (f : Formula) : ExtVars :=
  ⟨f.core.flatMap Constraint.tVars ++ f.opaques.flatMap (·.termDeps),
   f.core.flatMap Constraint.iVars ++ f.opaques.flatMap (·.iVars),
   f.core.flatMap Constraint.rVars ++ f.opaques.flatMap (·.rangeDeps)⟩

theorem Formula.agreeOn_append {f g : Formula} {ρ σ : Env} :
    Env.agreeOnExt (f.append g).support ρ σ ↔
      Env.agreeOnExt f.support ρ σ ∧ Env.agreeOnExt g.support ρ σ := by
  simp only [Env.agreeOnExt, Env.agreeOn, support, append, List.flatMap_append,
    List.mem_append, or_imp, forall_and]
  grind

#print axioms Formula.agreeOn_append

theorem Formula.congr_support (f : Formula) (o : ExtOracle) {ρ σ : Env}
    (h : Env.agreeOnExt f.support ρ σ) :
    (f.Accepts o ρ ↔ f.Accepts o σ) ∧ (f.Rejects o ρ ↔ f.Rejects o σ) := by
  obtain ⟨ht, hi, hr⟩ := h
  have core : satCore ρ f.core ↔ satCore σ f.core := by
    apply forall_congr' fun c => forall_congr' fun hc => satConstraint_congr c ?_ ?_ ?_
    · exact fun v hv => ht v (List.mem_append_left _ (List.mem_flatMap.mpr ⟨c, hc, hv⟩))
    · exact fun v hv => hi v (List.mem_append_left _ (List.mem_flatMap.mpr ⟨c, hc, hv⟩))
    · exact fun v hv => hr v (List.mem_append_left _ (List.mem_flatMap.mpr ⟨c, hc, hv⟩))
  have args (p : OpaquePred) (hp : p ∈ f.opaques) : p.eval o ρ = p.eval o σ := by
    unfold OpaquePred.eval
    congr 1
    · exact List.map_congr_left fun v hv => ht v (List.mem_append_right _ (List.mem_flatMap.mpr ⟨p, hp, hv⟩))
    · apply List.map_congr_left
      intro e he
      apply IntExpr.eval_congr
      intro v hv
      apply hi v (List.mem_append_right _ (List.mem_flatMap.mpr ⟨p, hp, ?_⟩))
      unfold OpaquePred.iVars
      generalize p.intDeps = es at he ⊢
      induction es with
      | nil => contradiction
      | cons x xs ih =>
        rcases List.mem_cons.mp he with rfl | he
        · exact List.mem_append_left _ hv
        · exact List.mem_append_right _ (ih he)
    · exact List.map_congr_left fun v hv => hr v (List.mem_append_right _ (List.mem_flatMap.mpr ⟨p, hp, hv⟩))
  have ops : evalOpaques o ρ f.opaques = evalOpaques o σ f.opaques := by
    generalize f.opaques = ps at args ⊢
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      simp only [evalOpaques, args p (by simp), ih (fun q hq => args q (by simp [hq]))]
  simp only [Accepts, Rejects, core, ops, iff_self, and_self]

structure BoundaryContract where
  terms : List VarId
  ranges : List VarId
  formula : Formula

/-- Ports are positional. Observe the same named signature variables on both
    sides of a refinement, including when uses are reordered or removed. -/
def OpSchema.contractOn (s : OpSchema) (uses : List SymbolUseSpec)
    (ports : List PortSlot := s.operands ++ s.results) : BoundaryContract :=
  { terms := ports.filterMap (·.elemVar?) ++ s.properties.flatMap (·.variables) ++
      uses.filterMap (·.sigVar?)
    ranges := ports.map (·.rangeVar) ++ s.regions.flatMap (fun r => [r.entryArgRange, r.yieldedRange]) ++
      s.successors.map (·.argRange)
    formula := s.formula }

def OpSchema.contract (s : OpSchema) := s.contractOn s.mechanisms.symbol.symbolUses

end Essence
