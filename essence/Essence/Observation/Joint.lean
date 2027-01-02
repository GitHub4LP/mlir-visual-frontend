module

public import Essence.Observation.Rewire
import all Essence.Observation.Rewire

/-! One static witness supplies the parameters of the observation law.
    A failed projection has the same interpretation on both sides. -/

@[expose] public section

namespace Essence.Observation

open FirstOrder
variable {L : Language} {M : Type} {a b : Summary L}

def Summary.read (s : Summary L) (ρ : Env) : TypeSource.Inputs :=
  fun v =>
    let x := nsVar s.instanceNode.id v
    if s.signatureVars.contains x then some (ρ.tVal x) else none

theorem Summary.read_field (s : Summary L) (ρ : Env) (v) (h : v ∈ fields s.schema) :
    s.read ρ v = some (ρ.tVal (nsVar s.instanceNode.id v)) := by
  have visible : nsVar s.instanceNode.id v ∈ s.signatureVars := by
    apply List.mem_map.mpr
    exact ⟨v, List.mem_append_left _ (List.mem_append_right _ h), rfl⟩
  simp [read, visible]

def Summary.atAssignment (s : Summary L) (ρ : Env) (encode : Option Term → M)
    (x : Fin s.inputs.sum → M) : Input s.inputs.sum → M :=
  Sum.elim x (fun src => encode (src.eval (s.read ρ)))

namespace Rewire
variable {w : Rewire a b} {ρ σ : Env}

theorem Transfers.read (h : w.Transfers) (same : w.Matches ρ σ) : a.read ρ = b.read σ := by
  have eq := same.2.2
  rw [h.1] at eq
  funext v
  let key := nsVar a.instanceNode.id v
  change (if a.signatureVars.contains key then some (ρ.tVal key) else none) =
    (if b.signatureVars.contains key then some (σ.tVal key) else none)
  rw [h.1]
  split
  · rename_i visible
    exact congrArg some (List.map_inj_left.mp eq key (List.contains_iff_mem.mp visible))
  · rfl

variable [L.Structure M] [∀ n, DecidableEq (L.Functions n)]

/-- Under the stated laws and pending premises, one target assignment
    witnesses every type and each selected result for all completions. -/
theorem joint_assignment {laws : Laws L} {depth : Nat}
    (valid : laws.Holds M) (types : w.check = .accept) (ρ : Env)
    (encode : Option Term → M) (x : Fin a.inputs.sum → M)
    (proof : (w.explain laws depth).Valid (fun p => p.claim.Realize (a.atAssignment ρ encode x))) :
    ∃ σ, w.Matches ρ σ ∧
      (∀ o, (a.constraints.Accepts o ρ → b.constraints.Accepts o σ) ∧
        (b.constraints.Rejects o σ → a.constraints.Rejects o ρ)) ∧
      ∀ u v, a.observations.admits (a.atAssignment ρ encode x) u →
        b.observations.admits (b.atAssignment σ encode (x ∘ w.inputs)) v → v = u ∘ w.outputs := by
  have h := sound valid types proof
  obtain ⟨σ, same, contract⟩ := h.1.2 ρ
  refine ⟨σ, same, contract, fun u v ha hb => h.agree ha ?_⟩
  have inputs : a.atAssignment ρ encode x ∘ w.arguments =
      b.atAssignment σ encode (x ∘ w.inputs) := by
    funext arg
    cases arg <;> simp [Summary.atAssignment, arguments, h.1.read same]
  rw [inputs]
  exact hb

#print axioms Summary.read_field
#print axioms Transfers.read
#print axioms joint_assignment

end Rewire
end Essence.Observation
