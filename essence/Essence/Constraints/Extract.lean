module

public import Essence.Constraints.Branches
import all Essence.Term

/-! Recover bound variables by projecting a supplied term. -/

public section
namespace Essence.TermPath

mutual
def paths : TermConstraint → Bindings
  | .var v inner => (v, .here) :: paths inner
  | .product k ps => fields k 0 ps
  | .allOf cs => together cs
  | .anyOf cs => alternatives cs
  | _ => []

def fields (k : TermHead) (i : Nat) : List TermConstraint → Bindings
  | [] => []
  | c :: cs => (paths c).map (fun (v, p) => (v, .field k i p)) ++ fields k (i+1) cs

def together : List TermConstraint → Bindings
  | [] => []
  | c :: cs => paths c ++ together cs

def alternatives : List TermConstraint → Bindings
  | [] => []
  | [c] => paths c
  | c :: d :: cs => merge c (.anyOf (d :: cs)) (paths c) (alternatives (d :: cs))
end

variable {ρ : Env}

theorem correct_append {t xs ys} :
    Correct ρ t (xs ++ ys) ↔ Correct ρ t xs ∧ Correct ρ t ys := by
  simp only [Correct, List.mem_append, or_imp, forall_and]

mutual
theorem paths_sound : ∀ c t, satTermC ρ t c → Correct ρ t (paths c)
  | .var v inner, t, h => by
    rw [satTermC] at h
    intro w p hw
    rcases List.mem_cons.mp hw with same | old
    · cases same
      simp [read, h.1]
    · exact paths_sound inner t h.2 _ _ old
  | .product k ps, _, h => by
    obtain ⟨ts, rfl, sat⟩ := (satTermC_product ..).mp h
    exact fields_sound ps ts k [] sat
  | .allOf cs, t, h => by
    rw [satTermC] at h
    exact together_sound cs t h
  | .anyOf cs, t, h => by
    rw [satTermC] at h
    exact alternatives_sound cs t h
  | .any, _, _ | .base .., _, _ | .eqConst .., _, _ | .test .., _, _
  | .listOf .., _, _ | .intVal .., _, _ => by simp [paths, Correct]

theorem fields_sound : ∀ cs ts (k : TermHead) (pre : List Term),
    satTermCParams ρ ts cs → Correct ρ (k.pack (pre ++ ts)) (fields k pre.length cs)
  | [], _, _, _, _ => by simp [fields, Correct]
  | _ :: _, [], _, _, h => by simp [satTermCParams] at h
  | c :: cs, t :: ts, k, pre, h => by
    rw [satTermCParams] at h
    rw [fields, correct_append]
    refine ⟨?_, by simpa using fields_sound cs ts k (pre ++ [t]) h.2⟩
    intro v p mem
    obtain ⟨⟨w, q⟩, hit, eq⟩ := List.mem_map.mp mem
    cases eq
    simpa [read] using paths_sound c t h.1 v q hit

theorem together_sound : ∀ cs t, satTermCAll ρ t cs → Correct ρ t (together cs)
  | [], _, _ => by simp [together, Correct]
  | c :: cs, t, h => by
    rw [satTermCAll] at h
    exact correct_append.mpr ⟨paths_sound c t h.1, together_sound cs t h.2⟩

theorem alternatives_sound : ∀ cs t, satTermCAny ρ t cs → Correct ρ t (alternatives cs)
  | [], _, h => by simp [satTermCAny] at h
  | [c], t, h => by
    simp [satTermCAny] at h
    exact paths_sound c t h
  | c :: d :: cs, t, h => by
    rw [satTermCAny] at h
    rw [alternatives]
    apply merge_sound
    exact h.imp (fun h => ⟨h, paths_sound c t h⟩)
      (fun h => ⟨by rw [satTermC]; exact h, alternatives_sound (d :: cs) t h⟩)
end

/-- Two guaranteed reads of one path agree before any other field has
    been determined. Generate a star, with one representative per path. -/
def equalities (d : TermConstraint) : List Constraint :=
  let ps := paths d
  ps.filterMap fun (v, p) => do
    let other ← ps.find? (·.2 == p)
    guard (v != other.1)
    return .termEq other.1 v

theorem equalities_sound {t d} (sat : satTermC ρ t d) : satCore ρ (equalities d) := by
  intro c mem
  obtain ⟨⟨v, p⟩, seen, ok⟩ := List.mem_filterMap.mp mem
  simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at ok
  obtain ⟨⟨w, q⟩, found, _, _, rfl⟩ := ok
  have same : q = p := by simpa using List.find?_some found
  subst q
  have good := paths_sound d t sat
  exact Option.some.inj ((good w p (List.mem_of_find?_eq_some found)).symm.trans (good v p seen))

#print axioms paths_sound
#print axioms equalities_sound

end Essence.TermPath

namespace Essence.TypeSource

def extract (base : TypeSource) (c : TermConstraint) : Table :=
  (TermPath.paths c).map (fun (v, p) => (v, base.through p))

theorem extract_sound {ρ : Env} {read : Inputs} (c t base)
    (sat : satTermC ρ t c) (eq : eval read base = some t) : Valid ρ read (extract base c) := by
  intro v src mem
  obtain ⟨⟨w, p⟩, hit, same⟩ := List.mem_map.mp mem
  cases same
  rw [through_eval, eq, Option.bind_some]
  exact TermPath.paths_sound c t sat v p hit

#print axioms extract_sound

end Essence.TypeSource
