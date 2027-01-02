module

public import Essence.Constraints.Guard
public import Essence.Constraints.Fixed
import Essence.Unify.MeetSpec

/-! Merge projections on the same observation. Only shared readings
    or a proved separator can select a source for a disjunction. -/

public section
namespace Essence.TermPath

abbrev Bindings := List (VarId × TermPath)

@[expose] def Correct (ρ : Env) (t : Term) (ps : Bindings) :=
  ∀ v p, (v, p) ∈ ps → p.read t = some (ρ.tVal v)

private def join (a b : TermConstraint) (p q : TermPath) : Option TermPath :=
  if p == q then some p
  else if (meetTermC a.guardOf b).isNone then some (.branch a.guardOf p q)
  else if (meetTermC b.guardOf a).isNone then some (.branch b.guardOf q p)
  else none

private theorem separate {a b : TermConstraint} {p q : TermPath} {ρ t u}
    (apart : (meetTermC a.guardOf b).isNone)
    (h : (satTermC ρ t a ∧ p.read t = some u) ∨ (satTermC ρ t b ∧ q.read t = some u)) :
    (branch a.guardOf p q).read t = some u := by
  rw [read]
  split
  · rename_i selected
    rcases h with yes | ⟨other, _⟩
    · exact yes.2
    · have both := (meetTermC_spec ρ t a.guardOf b).mp
        ⟨((TermConstraint.includes_iff ρ _ _).mp selected).2, other⟩
      rw [Option.isNone_iff_eq_none.mp apart] at both
      contradiction
  · rcases h with ⟨yes, _⟩ | no
    · exact False.elim (by apply ‹¬_›; exact TermConstraint.guard_includes ρ yes)
    · exact no.2

private theorem join_sound {a b : TermConstraint} {p q r : TermPath} {ρ t u}
    (chosen : join a b p q = some r)
    (h : (satTermC ρ t a ∧ p.read t = some u) ∨ (satTermC ρ t b ∧ q.read t = some u)) :
    r.read t = some u := by
  unfold join at chosen
  split at chosen
  · rename_i eq
    cases chosen
    have := beq_iff_eq.mp eq
    subst q
    exact h.elim And.right And.right
  split at chosen
  · cases chosen
    exact separate (by assumption) h
  split at chosen
  · cases chosen
    exact separate (by assumption) h.symm
  contradiction

def merge (a b : TermConstraint) (xs ys : Bindings) : Bindings :=
  xs.filterMap fun (v, p) => do
    let q ← ys.lookup v
    return (v, ← join a b p q)

theorem merge_sound {a b : TermConstraint} {xs ys : Bindings} {ρ t}
    (h : (satTermC ρ t a ∧ Correct ρ t xs) ∨ (satTermC ρ t b ∧ Correct ρ t ys)) :
    Correct ρ t (merge a b xs ys) := by
  intro v r mem
  obtain ⟨⟨w, p⟩, left, ok⟩ := List.mem_filterMap.mp mem
  simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at ok
  obtain ⟨q, right, _, choice, rfl, rfl⟩ := ok
  obtain ⟨_, _, rfl, _⟩ := List.lookup_eq_some_iff.mp right
  exact join_sound choice (h.imp (fun x => ⟨x.1, x.2 _ _ left⟩)
    (fun x => ⟨x.1, x.2 _ _ (by simp)⟩))

#print axioms merge_sound

end Essence.TermPath
