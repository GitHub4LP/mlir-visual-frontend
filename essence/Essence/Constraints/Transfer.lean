module

public import Essence.Constraints.Boundary

@[expose] public section

namespace Essence

/-- Joint refinement of two complete formulas. The relation describes the
    observations that survive. One witness must work for every interpretation
    in the family, including interpretations that leave a hook undecided. -/
def Formula.Transfers {ι : Type} (a b : Formula) (link : Env → Env → Prop)
    (interpret : ι → ExtOracle) : Prop :=
  ∀ ρ, ∃ σ, link ρ σ ∧ ∀ i,
    (a.Accepts (interpret i) ρ → b.Accepts (interpret i) σ) ∧
    (b.Rejects (interpret i) σ → a.Rejects (interpret i) ρ)

namespace Formula.Transfers
variable {a b c : Formula} {R S : Env → Env → Prop} {ι : Type} {o : ι → ExtOracle}

/-- Both steps must use the same intermediate assignment. -/
theorem comp {T : Env → Env → Prop} (h : a.Transfers b R o) (k : b.Transfers c S o)
    (join : ∀ ρ σ δ, R ρ σ → S σ δ → T ρ δ) : a.Transfers c T o := by
  intro ρ
  obtain ⟨σ, r, ab⟩ := h ρ
  obtain ⟨δ, s, bc⟩ := k σ
  exact ⟨δ, join ρ σ δ r s, fun i => ⟨(bc i).1 ∘ (ab i).1, (ab i).2 ∘ (bc i).2⟩⟩

/-- A generic proof applies under additional local assumptions about hooks.
    The converse would silently promote a conditional result to a universal one. -/
theorem restrict {κ : Type} (h : a.Transfers b R o) (f : κ → ι) :
    a.Transfers b R (o ∘ f) := by
  intro ρ
  obtain ⟨σ, r, ok⟩ := h ρ
  exact ⟨σ, r, fun i => ok (f i)⟩

end Formula.Transfers

namespace BoundaryContract

def observe (c : BoundaryContract) (ρ : Env) : List Term × List (List Term) :=
  (c.terms.map ρ.tVal, c.ranges.map ρ.rVal)

/-- Each source assignment must have a target assignment with the same
    boundary. Acceptance travels forward and rejection travels backward
    for every interpretation of the remaining opaque predicates. -/
def Entails (a b : BoundaryContract) : Prop :=
  ∀ ρ, ∃ σ, a.observe ρ = b.observe σ ∧ ∀ o,
    (a.formula.Accepts o ρ → b.formula.Accepts o σ) ∧
    (b.formula.Rejects o σ → a.formula.Rejects o ρ)

theorem entails_iff_transfers (a b : BoundaryContract) :
    a.Entails b ↔ a.formula.Transfers b.formula (fun ρ σ => a.observe ρ = b.observe σ) id :=
  Iff.rfl

end BoundaryContract
end Essence
