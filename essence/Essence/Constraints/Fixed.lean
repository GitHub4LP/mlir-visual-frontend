module

public import Essence.Term
import all Essence.Term
import all Essence.Term.Value

/-! A constructor is pinned when its fields are pinned. This survives
    intersection with a structural type constraint. -/

@[expose] public section

namespace Essence.TermConstraint

mutual
def fixed? : TermConstraint → Option Term
  | .eqConst t => some t
  | .intVal (.const i) => some (.atom (.int i))
  | .param d n ps => (fixedParams? ps).map (.ctor d n)
  | .var _ inner => fixed? inner
  | _ => none

def fixedParams? : List TermConstraint → Option (List Term)
  | [] => some []
  | c :: cs => return (← fixed? c) :: (← fixedParams? cs)
end

mutual
theorem fixed_sound (ρ : Env) : ∀ (c : TermConstraint) (t u : Term),
    satTermC ρ t c → fixed? c = some u → t = u
  | .eqConst _, _, _, h, e => by
    simp [satTermC] at h
    exact Eq.trans h (Option.some.inj e)
  | .intVal i, _, _, h, e => by
    cases i <;> try contradiction
    simp only [satTermC, IntExpr.eval] at h
    exact Eq.trans h (Option.some.inj e)
  | .param d n ps, t, _, h, e => by
    obtain ⟨ts, ok, rfl⟩ := Option.map_eq_some_iff.mp e
    cases t <;> simp [satTermC] at h
    obtain ⟨rfl, rfl, sat⟩ := h
    rw [fixedParams_sound ρ ps _ _ sat ok]
  | .var _ inner, t, u, h, e => by
    rw [satTermC] at h
    exact fixed_sound ρ inner t u h.2 e
  | .any, _, _, _, e | .base .., _, _, _, e | .test .., _, _, _, e
  | .listOf .., _, _, _, e | .allOf .., _, _, _, e | .anyOf .., _, _, _, e => by contradiction

theorem fixedParams_sound (ρ : Env) : ∀ (cs : List TermConstraint) (ts us : List Term),
    satTermCParams ρ ts cs → fixedParams? cs = some us → ts = us
  | [], [], _, _, e => Option.some.inj e
  | c :: cs, t :: ts, _, h, e => by
    simp only [fixedParams?, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at e
    obtain ⟨u, hu, us, hus, rfl⟩ := e
    simp only [satTermCParams] at h
    rw [fixed_sound ρ c t u h.1 hu, fixedParams_sound ρ cs ts us h.2 hus]
  | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ => by simp [satTermCParams] at h
end

#print axioms fixed_sound

end Essence.TermConstraint
