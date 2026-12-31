module

public import Essence.Environment
import all Essence.Environment

/-! Completion means extending the same open owner path for all uses.
    Interface and layout evidence stay fixed. -/

public section
namespace Essence

private def EnvironmentUse.alternatives : EnvironmentUse → List String
  | .owner _ test _ => test.allowed
  | _ => []

namespace UseEnvironment

def finish (e : UseEnvironment) (tail : List String) : UseEnvironment :=
  { e with closed := true, scope.owners := e.scope.owners ++ tail }

/-- A missing provider can remain unknown. The only choices made here are
    the owners outside the given lexical prefix. -/
theorem completion_iff (e : UseEnvironment) (qs : List EnvironmentUse) :
    e.check qs ≠ .reject ↔ ∃ tail, (e.closed = true → tail = []) ∧
      ∀ q ∈ qs, q.resolve (e.finish tail) ≠ .reject := by
  rw [check_ne_reject_iff, consistent_iff]
  constructor
  · rintro ⟨⟨name, same⟩, ok⟩
    cases h : e.closed with
    | true =>
      have eq : e.finish [] = e := by cases e; simp_all [finish]
      exact ⟨[], by simp, eq.symm ▸ ok⟩
    | false =>
      let rest := qs.flatMap EnvironmentUse.alternatives
      refine ⟨name :: rest, by simp, fun q hq => ?_⟩
      have valid := ok q hq
      cases q with
      | interface | layout => exact valid
      | owner src test path =>
        have mem : test.allowed ⊆ rest :=
          fun _ hi => List.mem_flatMap.mpr ⟨_, hq, hi⟩
        have seen := test.extend (path ++ e.scope.owners) name rest (same _ hq) mem
          (by simpa only [EnvironmentUse.resolve, h] using valid)
        simp only [EnvironmentUse.resolve, finish, ← List.append_assoc, PathTest.check, seen]
        simp
  · rintro ⟨tail, legal, ok⟩
    have sat (src : String) (test : PathTest String) (path : List String) (hq : .owner src test path ∈ qs) :
        test.holds ((path ++ e.scope.owners) ++ tail) = true := by
      have seen := ok _ hq
      simp only [EnvironmentUse.resolve, finish, PathTest.check, ← List.append_assoc] at seen
      split at seen
      · assumption
      · simp at seen
    constructor
    · refine ⟨tail.headD default, fun q hq d hd => ?_⟩
      cases q with
      | interface | layout => contradiction
      | owner src test path => exact test.head_mem _ (sat _ _ _ hq) hd
    · intro q hq
      cases q with
      | interface | layout => exact ok _ hq
      | owner src test path =>
        intro bad
        have miss := (test.reject_iff _ _).mp bad tail legal
        rw [sat _ _ _ hq] at miss
        contradiction

private theorem all_bind (e : UseEnvironment) (s : UseScope) (qs : List EnvironmentUse)
    (p : Verdict → Prop) (unit : p .accept) :
    (∀ r ∈ qs.filterMap (EnvironmentUse.bind s), p (r.resolve e)) ↔
      ∀ q ∈ qs, p (q.resolve (e.enter s)) := by
  simp only [List.mem_filterMap, ← EnvironmentUse.resolve_bind]
  constructor
  · intro h q hq
    cases k : q.bind s with
    | none => exact unit
    | some r => exact h r ⟨q, hq, k⟩
  · rintro h r ⟨q, hq, eq⟩
    have hp := h q hq
    rw [eq] at hp
    exact hp

/-- Binding the whole family preserves even contradictions between different
    occurrences whose separate checks are both inconclusive. -/
theorem check_bind (e : UseEnvironment) (s : UseScope) (qs : List EnvironmentUse) :
    e.check (qs.filterMap (EnvironmentUse.bind s)) = (e.enter s).check qs := by
  have yes : e.check (qs.filterMap (EnvironmentUse.bind s)) = .accept ↔
      (e.enter s).check qs = .accept := by
    rw [check_accept_iff, check_accept_iff]
    exact all_bind e s qs (· = .accept) rfl
  have no : e.check (qs.filterMap (EnvironmentUse.bind s)) ≠ .reject ↔
      (e.enter s).check qs ≠ .reject := by
    rw [completion_iff, completion_iff]
    apply exists_congr
    intro tail
    have swap : (e.enter s).finish tail = (e.finish tail).enter s := by
      simp [finish, enter, UseScope.enter]
    rw [swap]
    exact and_congr_right fun _ => all_bind _ s qs (· ≠ .reject) (by decide)
  generalize e.check _ = a at yes no ⊢
  generalize (e.enter s).check _ = b at yes no ⊢
  cases a <;> cases b <;> simp_all

#print axioms check_bind
#print axioms completion_iff

end UseEnvironment
end Essence
