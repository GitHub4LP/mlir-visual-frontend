module

public import Essence.Composition.Joint
public import Essence.Contract
public import Essence.Unify.Canonical
import Essence.Term.Append
import Essence.MetaTheory.Principal

/-! Exact composition of formula observations, with one witness for all shared reads. -/

public section

namespace Essence.Formula

open Composition ExtVars

private def observe (p : Env → Prop) (x y : ExtVars) : SetRel Values Values :=
  {(a, b) | ∃ ρ, p ρ ∧ x.read ρ = a ∧ y.read ρ = b}

/-- Input and output lists select ordered observations, including repeated names. -/
def joint (f : Formula) (o : ExtOracle) (x y : ExtVars) : Joint Values Values where
  accepted := observe (f.Accepts o) x y
  possible := observe (fun ρ => ¬ f.Rejects o ρ) x y
  sound := by
    rintro ⟨_, _⟩ ⟨ρ, h, l, r⟩
    exact ⟨ρ, accepts_not_rejects h, l, r⟩

/-- Include outer observations in the cut, even if a clause does not read them. -/
def separator (f g : Formula) (x z : ExtVars) : ExtVars :=
  (f.support.append x).shared (g.support.append z)

private theorem observe_append (f g : Formula) (x z : ExtVars) (p : Formula → Env → Prop)
    (locality : ∀ h ρ σ, Env.agreeOnExt h.support ρ σ → p h ρ → p h σ)
    (both : ∀ ρ, p (f.append g) ρ ↔ p f ρ ∧ p g ρ) :
    let y := separator f g x z
    observe (p (f.append g)) x z = (observe (p f) x y).comp (observe (p g) y z) := by
  intro y
  apply Set.ext
  rintro ⟨a, c⟩
  constructor
  · rintro ⟨ρ, h, l, r⟩
    obtain ⟨hf, hg⟩ := (both ρ).mp h
    exact ⟨y.read ρ, ⟨ρ, hf, l, rfl⟩, ⟨ρ, hg, rfl, r⟩⟩
  · rintro ⟨b, ⟨ρ, hf, l, m⟩, ⟨σ, hg, n, r⟩⟩
    have same : Env.agreeOnExt y ρ σ := read_eq.mp (m.trans n.symm)
    obtain ⟨τ, left, right⟩ := Env.join_iff.mpr same
    obtain ⟨hf', hx⟩ := Env.agreeOnExt_append.mp left
    obtain ⟨hg', hz⟩ := Env.agreeOnExt_append.mp right
    exact ⟨τ, (both τ).mpr ⟨locality f ρ τ hf' hf, locality g σ τ hg' hg⟩,
      (read_eq.mpr hx).symm.trans l, (read_eq.mpr hz).symm.trans r⟩

/-- Splitting the actual constraint conjunction at the computed cut loses no information. -/
theorem joint_append (f g : Formula) (o : ExtOracle) (x z : ExtVars) :
    let y := separator f g x z
    (f.append g).joint o x z = (f.joint o x y).comp (g.joint o y z) := by
  apply Joint.ext
  · exact observe_append f g x z (fun h => h.Accepts o)
      (fun h _ _ e => (h.congr_support o e).1.mp) (fun ρ => append_accepts_iff o ρ f g)
  · exact observe_append f g x z (fun h ρ => ¬ h.Rejects o ρ)
      (fun h _ _ e => mt (h.congr_support o e).2.mpr)
      (fun ρ => by rw [append_rejects_iff, not_or])

/-- Both observations depend only on the public names retained by derivation. -/
def Visible (ext x z : ExtVars) : Prop :=
  ∀ ⦃ρ σ⦄, Env.agreeOnExt ext ρ σ → Env.agreeOnExt (x.append z) ρ σ

private theorem observe_congr {ext x z : ExtVars} (vis : Visible ext x z)
    {p q : Env → Prop} (h : ∀ ρ, (∃ σ, Env.agreeOnExt ext ρ σ ∧ p σ) ↔
      ∃ σ, Env.agreeOnExt ext ρ σ ∧ q σ) : observe p x z = observe q x z := by
  have lift {r s : Env → Prop} (step : ∀ ρ, (∃ σ, Env.agreeOnExt ext ρ σ ∧ r σ) →
      ∃ σ, Env.agreeOnExt ext ρ σ ∧ s σ) : observe r x z ⊆ observe s x z := by
    rintro ⟨_, _⟩ ⟨ρ, hr, l, rfl⟩
    obtain ⟨σ, same, hs⟩ := step ρ ⟨ρ, Env.agreeOnExt_refl ext ρ, hr⟩
    obtain ⟨hx, hz⟩ := Env.agreeOnExt_append.mp (vis same)
    exact ⟨σ, hs, (read_eq.mpr hx).symm.trans l, (read_eq.mpr hz).symm⟩
  exact Set.Subset.antisymm (lift fun ρ => (h ρ).mp) (lift fun ρ => (h ρ).mpr)

theorem ExtEquiv.joint_eq {ext x z : ExtVars} {f g : Formula} (h : ExtEquiv ext f g)
    (o : ExtOracle) (vis : Visible ext x z) : f.joint o x z = g.joint o x z := by
  apply Joint.ext
  · exact observe_congr vis (p := f.Accepts o) (q := g.Accepts o) (h.1 o)
  · apply observe_congr vis
    intro ρ
    simpa only [AllReject, not_forall, exists_prop] using not_congr (h.2 o ρ)

/-- A derived schema can replace the body and its bindings at any public cut. -/
theorem derived_joint (c : CompositeDef) (rounds : Nat) (o : ExtOracle)
    {x z : ExtVars} (vis : Visible c.extVars x z) :
    let f := regionFormula c.body
    let y := separator f c.bindingFormula x z
    (deriveComposite c rounds).schema.formula.joint o x z =
      (f.joint o x y).comp (c.bindingFormula.joint o y z) := by
  exact ((composite_inline_extEquiv c rounds).joint_eq o vis).symm.trans
    (joint_append _ _ o x z)

end Essence.Formula
