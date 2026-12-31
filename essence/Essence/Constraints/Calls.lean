module

public import Essence.Constraints.Transfer

/-! The observations of an external verifier are the actual calls it receives.
    A single assignment must work for every interpretation of these calls. -/

@[expose] public section

namespace Essence

abbrev OracleCall := String × List Term × List Int × List (List Term)

def OpaquePred.call (ρ : Env) (p : OpaquePred) : OracleCall :=
  (p.id, p.termDeps.map ρ.tVal, p.intDeps.map (·.eval ρ.iVal), p.rangeDeps.map ρ.rVal)

def Formula.calls (f : Formula) (ρ : Env) := f.opaques.map (OpaquePred.call ρ)

private def answer (o : ExtOracle) (q : OracleCall) := o q.1 q.2.1 q.2.2.1 q.2.2.2

private theorem all_true (o : ExtOracle) (ρ : Env) (ps : List OpaquePred) :
    evalOpaques o ρ ps = some true ↔ ∀ q ∈ ps.map (OpaquePred.call ρ), answer o q = some true := by
  induction ps with
  | nil => simp [evalOpaques]
  | cons p ps ih =>
    rw [← List.singleton_append, evalOpaques_append_true, List.map_append, List.forall_mem_append, ih]
    change (_ ∧ _) ↔ (∀ q ∈ [p.call ρ], answer o q = some true) ∧ _
    simp only [List.forall_mem_singleton, evalOpaques]
    change _ ↔ p.eval o ρ = some true ∧ _
    cases p.eval o ρ with
    | none => simp
    | some b => cases b <;> simp

private theorem any_false (o : ExtOracle) (ρ : Env) (ps : List OpaquePred) :
    evalOpaques o ρ ps = some false ↔ ∃ q ∈ ps.map (OpaquePred.call ρ), answer o q = some false := by
  induction ps with
  | nil => simp [evalOpaques]
  | cons p ps ih =>
    rw [← List.singleton_append, evalOpaques_append_false, ih]
    simp only [List.singleton_append, List.map_cons, List.mem_cons, or_and_right, exists_or, exists_eq_left, evalOpaques]
    change _ ↔ p.eval o ρ = some false ∨ _
    cases p.eval o ρ with
    | none => simp
    | some b => cases b <;> simp

/-- Necessity uses the oracle accepting exactly the source calls. It
    distinguishes any extra request, even with a repeated verifier ID. -/
theorem Formula.transfer_iff_calls (a b : Formula) (ρ σ : Env) :
    (∀ o, (a.Accepts o ρ → b.Accepts o σ) ∧ (b.Rejects o σ → a.Rejects o ρ)) ↔
    (satCore ρ a.core → satCore σ b.core ∧ b.calls σ ⊆ a.calls ρ) := by
  constructor
  · intro h ha
    let o : ExtOracle := fun k ts is rs => some (decide ((k, ts, is, rs) ∈ a.calls ρ))
    have ok (q : OracleCall) : answer o q = some true ↔ q ∈ a.calls ρ := by
      simp [o, answer]
    have hb := (h o).1 ⟨ha, (all_true ..).mpr fun q hq => (ok q).mpr hq⟩
    exact ⟨hb.1, fun q hq => (ok q).mp ((all_true ..).mp hb.2 q hq)⟩
  · intro h o
    constructor
    · rintro ⟨ha, yes⟩
      exact ⟨(h ha).1, (all_true ..).mpr fun q hq => (all_true ..).mp yes q ((h ha).2 hq)⟩
    · intro no
      by_cases ha : satCore ρ a.core
      · obtain ⟨q, hq, bad⟩ := (any_false ..).mp (no.resolve_left (fun hn => hn (h ha).1))
        exact Or.inr ((any_false ..).mpr ⟨q, (h ha).2 hq, bad⟩)
      · exact Or.inl ha

theorem BoundaryContract.entails_iff_calls (a b : BoundaryContract) :
    a.Entails b ↔ ∀ ρ, ∃ σ, a.observe ρ = b.observe σ ∧
      (satCore ρ a.formula.core → satCore σ b.formula.core ∧ b.formula.calls σ ⊆ a.formula.calls ρ) := by
  simp only [Entails, Formula.transfer_iff_calls]

#print axioms Formula.transfer_iff_calls
#print axioms BoundaryContract.entails_iff_calls

end Essence
