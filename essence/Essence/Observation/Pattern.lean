module

public import Essence.Observation.Contract

/-! First-order matching against one application. Collect candidates at
    variable positions and replay the whole substitution before using it. -/

@[expose] public section
namespace Essence.Observation.Pattern

open FirstOrder
variable {L : Language} {k n : Nat} {X : Type}

def captures : L.Term (Fin k) → L.Term X → List (Fin k × L.Term X)
  | .var i, t => [(i, t)]
  | .func .., .var _ => []
  | .func (l := m) _ ps, .func (l := r) _ ts =>
    if h : m = r then (List.finRange m).flatMap fun i => captures (ps i) (ts (i.cast h))
    else []

theorem captures_subst (p : L.Term (Fin k)) (σ : Fin k → L.Term X) (i : Fin k) (t : L.Term X) :
    (i, t) ∈ captures p (p.subst σ) ↔ i ∈ p.varFinset ∧ t = σ i := by
  induction p with
  | var j => simp [captures]; grind
  | func f ps ih =>
    simp only [Language.Term.subst, captures, ↓reduceDIte, Fin.cast_refl, id_eq,
      List.mem_flatMap, List.mem_finRange, true_and, ih, Language.Term.varFinset,
      Finset.mem_biUnion, Finset.mem_univ, exists_and_right]

def complete (ps : Fin n → L.Term (Fin k)) := ∀ i, ∃ j, i ∈ (ps j).varFinset

def collect (ps : Fin n → L.Term (Fin k)) (ts : Fin n → L.Term X) :=
  (List.finRange n).flatMap fun i => captures (ps i) (ts i)

variable [DecidableEq X] [∀ m, DecidableEq (L.Functions m)]

def match? (ps : Fin n → L.Term (Fin k)) (ts : Fin n → L.Term X) : Option (Fin k → L.Term X) :=
  let tab := collect ps ts
  if h : ∀ i, (tab.lookup i).isSome then
    let σ := fun i => (tab.lookup i).get (h i)
    if (fun j => (ps j).subst σ) = ts then some σ else none
  else none

theorem replay {ps : Fin n → L.Term (Fin k)} {ts : Fin n → L.Term X} {σ}
    (h : match? ps ts = some σ) : (fun i => (ps i).subst σ) = ts := by
  simp only [match?] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases h
  assumption

/-- All variables occur on the left. Matching then recognizes exactly the
    instances of this template, with a unique substitution. -/
theorem match_iff {ps : Fin n → L.Term (Fin k)} (all : complete ps)
    (ts : Fin n → L.Term X) (σ : Fin k → L.Term X) :
    match? ps ts = some σ ↔ (fun i => (ps i).subst σ) = ts := by
  refine ⟨replay, ?_⟩
  intro eq
  have mem (i : Fin k) (t : L.Term X) : (i,t) ∈ collect ps ts ↔ t = σ i := by
    simp only [collect, List.mem_flatMap, List.mem_finRange, true_and, ← eq, captures_subst,
      exists_and_right, all i]
  have found (i : Fin k) : ((collect ps ts).lookup i).isSome := by
    rw [List.lookup_isSome_iff]
    exact ⟨(i, σ i), (mem i _).mpr rfl, by simp⟩
  have retrieve : (fun i => ((collect ps ts).lookup i).get (found i)) = σ := by
    funext i
    apply (mem i _).mp
    obtain ⟨_, _, same, _⟩ := List.lookup_eq_some_iff.mp (Option.some_get (found i)).symm
    generalize ((collect ps ts).lookup i).get (found i) = value at same ⊢
    rw [same]
    simp
  simp only [match?, found, implies_true, ↓reduceDIte, retrieve, eq, ↓reduceIte]

#print axioms replay
#print axioms match_iff

end Essence.Observation.Pattern
