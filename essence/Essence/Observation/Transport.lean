module

public import Essence.Observation.Rewire
public import Essence.Composition.Formula
import all Essence.Observation.Rewire
import all Essence.Composition.Formula

/-! Lift a positional transfer back to the original joint assignment relations. -/

@[expose] public section

namespace Essence

theorem Formula.Transfers.preserves_joint {f g : Formula} {link : Env → Env → Prop}
    {x y u v : ExtVars} (transfer : f.Transfers g link id)
    (same : ∀ ρ σ, link ρ σ → x.read ρ = u.read σ ∧ y.read ρ = v.read σ) (o : ExtOracle) :
    (f.joint o x y).Preserves (g.joint o u v) := by
  constructor
  · rintro ⟨_, _⟩ ⟨ρ, h, rfl, rfl⟩
    obtain ⟨σ, eq, proof⟩ := transfer ρ
    exact ⟨σ, (proof o).1 h, (same _ _ eq).1.symm, (same _ _ eq).2.symm⟩
  · rintro ⟨_, _⟩ ⟨ρ, h, rfl, rfl⟩
    obtain ⟨σ, eq, proof⟩ := transfer ρ
    exact ⟨σ, mt (proof o).2 h, (same _ _ eq).1.symm, (same _ _ eq).2.symm⟩

namespace Observation

open FirstOrder

variable {L : Language} {a b : Summary L}

namespace Summary

def inputVars (s : Summary L) {n} (σ : Fin n → Fin s.inputs.sum) : ExtVars :=
  ⟨List.ofFn (s.inputName ∘ σ) ++ s.signatureVars, [], []⟩

def outputVars (s : Summary L) {m} (τ : Fin m → Fin s.outputs.sum) : ExtVars :=
  ⟨List.ofFn (s.outputName ∘ τ), [], []⟩

theorem visible (s : Summary L) {n m} (σ : Fin n → Fin s.inputs.sum)
    (τ : Fin m → Fin s.outputs.sum) :
    Formula.Visible s.publicVars (s.inputVars σ) (s.outputVars τ) := by
  intro ρ δ agree
  refine ⟨?_, by simp [ExtVars.append, inputVars, outputVars],
    by simp [ExtVars.append, inputVars, outputVars]⟩
  intro v hv
  apply agree.1
  simp only [ExtVars.append, inputVars, outputVars, publicVars, List.mem_append,
    List.mem_ofFn, Function.comp_apply] at hv ⊢
  rcases hv with (⟨i, rfl⟩ | h) | ⟨j, rfl⟩
  · exact .inl (.inl ⟨_, rfl⟩)
  · exact .inr h
  · exact .inl (.inr ⟨_, rfl⟩)

end Summary

/-- Acceptance and non-rejection transfer on the full selected tuple.
    This conclusion refers to the schema before canonicalization. -/
theorem Rewire.Transfers.joint {w : Rewire a b} (ok : w.Transfers) (o : ExtOracle) :
    (a.instanceConstraints.joint o (a.inputVars w.inputs) (a.outputVars w.outputs)).Preserves
      (b.instanceConstraints.joint o (b.inputVars id) (b.outputVars id)) := by
  rw [a.constraints_exact.joint_eq o (a.visible w.inputs w.outputs),
      b.constraints_exact.joint_eq o (b.visible id id)]
  refine ok.2.preserves_joint ?_ o
  rintro ρ σ ⟨inputs, outputs, other⟩
  simp [Summary.inputVars, Summary.outputVars, ExtVars.read, Function.comp_def,
    inputs, outputs, other]

end Observation
end Essence
