module

public import Essence.Observation.Pattern
public import Essence.Observation.Evidence

/-! A rule supplies a sufficient condition for an equation. If its premises
    are unavailable the underlying declaration may still be used. -/

@[expose] public section

namespace Essence.Observation

open FirstOrder

variable {L : Language} {X Y M : Type}

structure Alternative (L : Language) (X : Type) where
  rhs : L.Term X
  condition : Evidence (Premise L X)

namespace Alternative

def subst (rule : Alternative L X) (f : X → L.Term Y) : Alternative L Y :=
  ⟨rule.rhs.subst f, rule.condition.map (·.subst f)⟩

def Enabled [L.Structure M] (rule : Alternative L X) (x : X → M) : Prop :=
  rule.condition.Valid fun p => p.claim.Realize x

theorem enabled_subst [L.Structure M] (rule : Alternative L X) (f : X → L.Term Y) (y : Y → M) :
    (rule.subst f).Enabled y ↔ rule.Enabled (fun i => (f i).realize y) := by
  simp only [Enabled, subst, Evidence.valid_map, Function.comp_def, Premise.realize_subst]

end Alternative

/-- A tuple of patterns over shared variables, a right side and its premises.
    The head symbol is supplied by the index in the theory. -/
structure Clause (L : Language) (arity : Nat) where
  count : Nat
  arguments : Fin arity → L.Term (Fin count)
  conclusion : Alternative L (Fin count)

namespace Clause

variable {n : Nat}

def ordinary (a : Alternative L (Fin n)) : Clause L n :=
  ⟨n, fun i => .var i, a⟩

def Holds [L.Structure M] (f : L.Functions n) (rule : Clause L n) : Prop :=
  ∀ x : Fin rule.count → M, rule.conclusion.Enabled x →
    Language.Structure.funMap f (fun i => (rule.arguments i).realize x) =
      rule.conclusion.rhs.realize x

variable [∀ n, DecidableEq (L.Functions n)] [DecidableEq X]

def apply? (r : Clause L n) (args : Fin n → L.Term X) : Option (Alternative L X) :=
  (Pattern.match? r.arguments args).map r.conclusion.subst

theorem apply_sound [L.Structure M] {f : L.Functions n} {r : Clause L n}
    {args : Fin n → L.Term X} {out} (law : r.Holds (M := M) f)
    (applied : r.apply? args = some out) (x : X → M) (enabled : out.Enabled x) :
    Language.Structure.funMap f (fun i => (args i).realize x) = out.rhs.realize x := by
  obtain ⟨σ, hit, rfl⟩ := Option.map_eq_some_iff.mp applied
  have step := law (fun i => (σ i).realize x) ((r.conclusion.enabled_subst σ x).mp enabled)
  rw [← Pattern.replay hit]
  simp only [Alternative.subst, Language.Term.realize_subst]
  exact step

theorem ordinary_apply (a : Alternative L (Fin n)) (xs : Fin n → L.Term X) :
    (ordinary a).apply? xs = some (a.subst xs) := by
  have all : Pattern.complete (ordinary a).arguments := fun i => ⟨i, Finset.mem_singleton_self i⟩
  exact Option.map_eq_some_iff.mpr ⟨xs, (Pattern.match_iff all xs xs).mpr rfl, rfl⟩

#print axioms apply_sound
#print axioms ordinary_apply

end Clause

structure Laws (L : Language) where
  alternatives : ∀ {n}, L.Functions n → List (Clause L n)

namespace Laws

def Holds (laws : Laws L) (M : Type) [L.Structure M] : Prop :=
  ∀ {n} (f : L.Functions n) (r), r ∈ laws.alternatives f → r.Holds (M := M) f

def empty : Laws L := ⟨fun _ => []⟩

theorem holds_empty [L.Structure M] : (empty (L := L)).Holds M := by simp [Holds, empty]

/-- Extend only this theory. -/
def insert [∀ n, DecidableEq (L.Functions n)] (laws : Laws L) {n}
    (symbol : L.Functions n) (rule : Clause L n) : Laws L where
  alternatives {m} f :=
    if h : n = m then
      if (h ▸ symbol : L.Functions m) = f then
        (h ▸ rule) :: laws.alternatives f
      else laws.alternatives f
    else laws.alternatives f

theorem holds_insert [∀ n, DecidableEq (L.Functions n)] [L.Structure M]
    {laws : Laws L} {n} {f : L.Functions n} {rule : Clause L n} (base : laws.Holds M)
    (law : rule.Holds (M := M) f) : (laws.insert f rule).Holds M := by
  intro m g t mem
  by_cases h : n = m
  · subst m
    by_cases eq : f = g
    · subst g
      simp only [insert, ↓reduceDIte, ↓reduceIte, List.mem_cons] at mem
      rcases mem with rfl | mem
      · exact law
      · exact base _ _ mem
    · exact base _ _ (by simpa [insert, eq] using mem)
  · exact base _ _ (by simpa [insert, h] using mem)

#print axioms holds_insert

def extend [∀ n, DecidableEq (L.Functions n)] (laws : Laws L) {n}
    (symbol : L.Functions n) (rule : Alternative L (Fin n)) : Laws L :=
  laws.insert symbol (.ordinary rule)

theorem holds_extend [∀ n, DecidableEq (L.Functions n)] [L.Structure M]
    {laws : Laws L} {n} {f : L.Functions n} {rule : Alternative L (Fin n)} (base : laws.Holds M)
    (law : ∀ x : Fin n → M, rule.Enabled x →
      Language.Structure.funMap f x = rule.rhs.realize x) : (laws.extend f rule).Holds M :=
  holds_insert base (rule := .ordinary rule) law

def add [∀ n, DecidableEq (L.Functions n)] (laws : Laws L) {n}
    (symbol : L.Functions n) (rhs : L.Term (Fin n))
    (premises : List (Premise L (Fin n)) := []) : Laws L :=
  laws.extend symbol ⟨rhs, Evidence.all premises .need⟩

theorem holds_add_guarded [∀ n, DecidableEq (L.Functions n)] [L.Structure M]
    {laws : Laws L} {n} {f : L.Functions n} {rhs : L.Term (Fin n)}
    {ps : List (Premise L (Fin n))} (base : laws.Holds M)
    (law : ∀ x : Fin n → M, (∀ p ∈ ps, p.claim.Realize x) →
      Language.Structure.funMap f x = rhs.realize x) : (laws.add f rhs ps).Holds M := by
  apply holds_extend base
  simpa [Alternative.Enabled, Evidence.Valid] using law

theorem holds_add [∀ n, DecidableEq (L.Functions n)] [L.Structure M]
    {laws : Laws L} {n} {f : L.Functions n} {rhs : L.Term (Fin n)}
    (base : laws.Holds M) (law : ∀ x : Fin n → M, Language.Structure.funMap f x = rhs.realize x) :
    (laws.add f rhs).Holds M :=
  holds_add_guarded base fun x _ => law x

variable [∀ n, DecidableEq (L.Functions n)] [DecidableEq X]

def expand (laws : Laws L) : L.Term X → List (Alternative L X)
  | .var _ => []
  | .func f args => (laws.alternatives f).filterMap (·.apply? args)

theorem expand_sound {laws : Laws L} [L.Structure M] (h : laws.Holds M)
    {a : L.Term X} {b : Alternative L X} (step : b ∈ laws.expand a) (x : X → M)
    (enabled : b.Enabled x) : a.realize x = b.rhs.realize x := by
  cases a with
  | var => simp [expand] at step
  | func f args =>
    obtain ⟨t, mem, applied⟩ := List.mem_filterMap.mp step
    exact Clause.apply_sound (h f t mem) applied x enabled

end Laws
end Essence.Observation
