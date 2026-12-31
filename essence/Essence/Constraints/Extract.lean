module

public import Essence.Constraints.TypeSource
import all Essence.Term

/-! Read the same constructor constraints in the opposite direction. -/

@[expose] public section

namespace Essence.TypeSource

mutual
def extract (base : TypeSource) : TermConstraint → Table
  | .var v inner => (v, base) :: extract base inner
  | .param d n ps => extractParams base d n 0 ps
  | .allOf cs => extractAll base cs
  | _ => []

def extractParams (base : TypeSource) (d n : String) (i : Nat) : List TermConstraint → Table
  | [] => []
  | c :: cs => extract (.field d n i base) c ++ extractParams base d n (i+1) cs

def extractAll (base : TypeSource) : List TermConstraint → Table
  | [] => []
  | c :: cs => extract base c ++ extractAll base cs
end

variable {ρ : Env} {read : Inputs}

mutual
theorem extract_sound : ∀ (c : TermConstraint) (t : Term) (base : TypeSource),
    satTermC ρ t c → base.eval read = some t → Valid ρ read (extract base c)
  | .var v inner, t, base, h, eq => by
    rw [satTermC] at h
    intro w src hw
    rcases List.mem_cons.mp hw with same | mem
    · cases same
      exact eq.trans (congrArg some h.1.symm)
    · exact extract_sound inner t base h.2 eq w src mem
  | .param d n ps, t, base, h, eq => by
    cases t <;> simp [satTermC] at h
    obtain ⟨rfl, rfl, sat⟩ := h
    exact extractParams_sound ps _ base _ _ [] sat eq
  | .allOf cs, t, base, h, eq => by
    rw [satTermC] at h
    exact extractAll_sound cs t base h eq
  | .any, _, _, _, _ | .base .., _, _, _, _ | .eqConst .., _, _, _, _
  | .test .., _, _, _, _ | .listOf .., _, _, _, _ | .intVal .., _, _, _, _
  | .anyOf .., _, _, _, _ => by simp [extract, Valid]

theorem extractParams_sound : ∀ cs ts (base : TypeSource) d n (pre : List Term),
    satTermCParams ρ ts cs → base.eval read = some (.ctor d n (pre ++ ts)) →
    Valid ρ read (extractParams base d n pre.length cs)
  | [], _, _, _, _, _, _, _ => by simp [extractParams, Valid]
  | _ :: _, [], _, _, _, _, h, _ => by simp [satTermCParams] at h
  | c :: cs, t :: ts, base, d, n, pre, h, eq => by
    rw [satTermCParams] at h
    rw [extractParams, valid_append]
    refine ⟨extract_sound c t _ h.1 ?_, ?_⟩
    · simp [eval, eq, guard]
    · simpa using extractParams_sound cs ts base d n (pre ++ [t]) h.2 (by simpa using eq)

theorem extractAll_sound : ∀ cs t (base : TypeSource),
    satTermCAll ρ t cs → base.eval read = some t → Valid ρ read (extractAll base cs)
  | [], _, _, _, _ => by simp [extractAll, Valid]
  | c :: cs, t, base, h, eq => by
    rw [satTermCAll] at h
    exact valid_append.mpr ⟨extract_sound c t base h.1 eq, extractAll_sound cs t base h.2 eq⟩
end

#print axioms extract_sound

end Essence.TypeSource
