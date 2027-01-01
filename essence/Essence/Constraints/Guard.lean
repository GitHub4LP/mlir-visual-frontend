module

public import Essence.Constraints.Membership
import all Essence.Term

/-! Forget reads of the current assignment, retaining a necessary condition
    on the observed term alone. It licenses case analysis, not acceptance. -/

@[expose] public section
namespace Essence.TermConstraint

mutual
def guardOf : TermConstraint → TermConstraint
  | .var _ d => guardOf d
  | .product k ps => .product k (guards ps)
  | .allOf cs => .allOf (guards cs)
  | .anyOf cs => .anyOf (guards cs)
  | .listOf d len => .listOf (guardOf d) (len.filter fun e => e.vars.isEmpty)
  | .intVal e => if e.vars.isEmpty then .intVal e else .any
  | d => d

def guards : List TermConstraint → List TermConstraint
  | [] => []
  | d :: ds => guardOf d :: guards ds
end

mutual
theorem guard_closed : ∀ c : TermConstraint, c.guardOf.tVars = [] ∧ c.guardOf.iVars = []
  | .var _ d => guard_closed d
  | .product _ cs | .allOf cs | .anyOf cs => guards_closed cs
  | .listOf d len => by
    have h := guard_closed d
    cases len <;> simp [guardOf, tVars, iVars, h]
    rename_i e
    cases eq : e.vars <;> simp [Option.filter, eq]
  | .intVal e => by unfold guardOf; split <;> simp_all [iVars, tVars]
  | .any | .eqConst _ | .test _ | .base .. => by simp [guardOf, tVars, iVars]

theorem guards_closed : ∀ ds, tVarsList (guards ds) = [] ∧ iVarsList (guards ds) = []
  | [] => by simp [guards, tVarsList, iVarsList]
  | d :: ds => by simp [guards, tVarsList, iVarsList, guard_closed d, guards_closed ds]
end

variable (ρ : Env)

mutual
theorem guarded : ∀ (d : TermConstraint) t, satTermC ρ t d → satTermC ρ t d.guardOf
  | .var _ c, t, h => by rw [satTermC] at h; exact guarded c t h.2
  | .product k ps, _, h => by
    obtain ⟨ts, rfl, sat⟩ := (satTermC_product ..).mp h
    exact (satTermC_product ..).mpr ⟨ts, rfl, guarded_params ps ts sat⟩
  | .allOf cs, t, h => by
    simp only [guardOf, satTermC] at h ⊢
    exact guarded_all cs t h
  | .anyOf cs, t, h => by
    simp only [guardOf, satTermC] at h ⊢
    exact guarded_any cs t h
  | .listOf d len, t, h => by
    rw [guardOf]
    cases t <;> unfold satTermC at h ⊢ <;> dsimp only at h ⊢ <;> try contradiction
    refine ⟨guarded_list d _ h.1, ?_⟩
    cases len with
    | none => trivial
    | some e =>
      cases eq : e.vars
      · simpa [Option.filter, eq] using h.2
      · simp [Option.filter, eq]
  | .intVal e, _, h => by unfold guardOf; split <;> simp_all [satTermC]
  | .any, _, h | .eqConst _, _, h | .test _, _, h | .base .., _, h => h

theorem guarded_params : ∀ cs ts, satTermCParams ρ ts cs → satTermCParams ρ ts (guards cs)
  | [], _, h => h
  | _ :: _, [], h => by simp [satTermCParams] at h
  | c :: cs, t :: ts, h => by
    simp only [guards, satTermCParams] at h ⊢
    exact ⟨guarded c t h.1, guarded_params cs ts h.2⟩

theorem guarded_list : ∀ d ts, satTermCListOf ρ ts d → satTermCListOf ρ ts d.guardOf
  | _, [], _ => by simp [satTermCListOf]
  | d, t :: ts, h => by
    simp only [satTermCListOf] at h ⊢
    exact ⟨guarded d t h.1, guarded_list d ts h.2⟩

theorem guarded_all : ∀ cs t, satTermCAll ρ t cs → satTermCAll ρ t (guards cs)
  | [], _, h => h
  | c :: cs, t, h => by
    simp only [guards, satTermCAll] at h ⊢
    exact ⟨guarded c t h.1, guarded_all cs t h.2⟩

theorem guarded_any : ∀ cs t, satTermCAny ρ t cs → satTermCAny ρ t (guards cs)
  | [], _, h => h
  | c :: cs, t, h => by
    simp only [guards, satTermCAny] at h ⊢
    exact h.imp (guarded c t) (guarded_any cs t)
end

theorem guard_includes {d t} (h : satTermC ρ t d) : d.guardOf.includes t :=
  (includes_iff ρ _ _).mpr ⟨by simp [closed, guard_closed d], guarded ρ d t h⟩

#print axioms guard_includes

end Essence.TermConstraint
