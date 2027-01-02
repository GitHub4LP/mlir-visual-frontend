module

public import Essence.Query.Comparison

/-! Compare two formulas after hiding private witnesses, with one fixed
    interpretation of every opaque predicate in each comparison. -/

@[expose] public section

namespace Essence.Formula

def projectOn (f : Formula) (e : ExtVars) : BoundaryContract :=
  ⟨e.tVars, e.rVars, (canonicalize e f).formula⟩

private theorem transfer {a b : Formula} {e : ExtVars} (ints : e.iVars = [])
    (imp : (a.projectOn e).Entails (b.projectOn e)) (o : ExtOracle) (ρ : Env) :
    (a.ExistsAccepts e o ρ → b.ExistsAccepts e o ρ) ∧
    (b.AllReject e o ρ → a.AllReject e o ρ) := by
  have lift (τ σ : Env) (h : Env.agreeOnExt e ρ τ)
      (same : (a.projectOn e).observe τ = (b.projectOn e).observe σ) :
      Env.agreeOnExt e ρ σ := by
    have t : e.tVars.map τ.tVal = e.tVars.map σ.tVal := congrArg Prod.fst same
    have r : e.rVars.map τ.rVal = e.rVars.map σ.rVal := congrArg Prod.snd same
    exact ⟨fun v hv => (h.1 v hv).trans (List.map_inj_left.mp t v hv), by simp [ints],
      fun v hv => (h.2.2 v hv).trans (List.map_inj_left.mp r v hv)⟩
  have s := canonicalize_extEquiv e a
  have d := canonicalize_extEquiv e b
  rw [s.1 o ρ, s.2 o ρ, d.1 o ρ, d.2 o ρ]
  constructor
  · rintro ⟨τ, keep, ok⟩
    obtain ⟨σ, obs, step⟩ := imp τ
    exact ⟨σ, lift τ σ keep obs, (step o).1 ok⟩
  · intro bad τ keep
    obtain ⟨σ, obs, step⟩ := imp τ
    exact (step o).2 (bad σ (lift τ σ keep obs))

def compareOn (a b : Formula) (e : ExtVars) : Verdict :=
  let x := a.projectOn e
  let y := b.projectOn e
  if e.iVars.isEmpty then Verdict.and (x.check y) (y.check x) else .unknown

theorem compareOn_accept {a b : Formula} {e : ExtVars}
    (ok : a.compareOn b e = .accept) : a.ExtEquiv e b := by
  unfold compareOn at ok
  dsimp only at ok
  split at ok <;> try contradiction
  rename_i empty
  have ints := List.isEmpty_iff.mp empty
  obtain ⟨ab, ba⟩ := Verdict.and_accept_iff.mp ok
  have fwd := transfer (a := a) (b := b) ints (BoundaryContract.check_accept _ _ ab)
  have rev := transfer (a := b) (b := a) ints (BoundaryContract.check_accept _ _ ba)
  exact ⟨fun o ρ => ⟨(fwd o ρ).1, (rev o ρ).1⟩, fun o ρ => ⟨(rev o ρ).2, (fwd o ρ).2⟩⟩

#print axioms compareOn_accept

end Essence.Formula
