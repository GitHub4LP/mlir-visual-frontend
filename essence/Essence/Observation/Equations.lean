module

public import Essence.Observation.Contract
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

/-- A declaration can supply equations f(x₀,…,xₙ) = t(x₀,…,xₙ).
    Right sides may duplicate, discard or transform arguments. -/
structure Laws (L : Language) where
  alternatives : ∀ {n}, L.Functions n → List (Alternative L (Fin n))

namespace Laws

def Holds (laws : Laws L) (M : Type) [L.Structure M] : Prop :=
  ∀ {n} (f : L.Functions n) (r), r ∈ laws.alternatives f →
    ∀ x : Fin n → M, r.Enabled x → Language.Structure.funMap f x = r.rhs.realize x

def empty : Laws L := ⟨fun _ => []⟩

theorem holds_empty [L.Structure M] : (empty (L := L)).Holds M := by simp [Holds, empty]

/-- Extend only this theory. No registration changes the ambient Lean context. -/
def extend [∀ n, DecidableEq (L.Functions n)] (laws : Laws L) {n}
    (symbol : L.Functions n) (rule : Alternative L (Fin n)) : Laws L where
  alternatives {m} f :=
    if h : n = m then
      if (h ▸ symbol : L.Functions m) = f then
        (h ▸ rule) :: laws.alternatives f
      else laws.alternatives f
    else laws.alternatives f

theorem holds_extend [∀ n, DecidableEq (L.Functions n)] [L.Structure M]
    {laws : Laws L} {n} {f : L.Functions n} {rule : Alternative L (Fin n)} (base : laws.Holds M)
    (law : ∀ x : Fin n → M, rule.Enabled x →
      Language.Structure.funMap f x = rule.rhs.realize x) : (laws.extend f rule).Holds M := by
  intro m g t mem
  by_cases h : n = m
  · subst m
    by_cases eq : f = g
    · subst g
      simp only [extend, ↓reduceDIte, ↓reduceIte, List.mem_cons] at mem
      rcases mem with rfl | mem
      · exact law
      · exact base _ _ mem
    · exact base _ _ (by simpa [extend, eq] using mem)
  · exact base _ _ (by simpa [extend, h] using mem)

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

def expand (laws : Laws L) : L.Term X → List (Alternative L X)
  | .var _ => []
  | .func f args => (laws.alternatives f).map (·.subst args)

theorem expand_sound {laws : Laws L} [L.Structure M] (h : laws.Holds M)
    {a : L.Term X} {b : Alternative L X} (step : b ∈ laws.expand a) (x : X → M)
    (enabled : b.Enabled x) : a.realize x = b.rhs.realize x := by
  cases a with
  | var => simp [expand] at step
  | func f args =>
    obtain ⟨t, mem, rfl⟩ := List.mem_map.mp step
    simp only [Alternative.subst, Language.Term.realize_subst]
    exact h f t mem _ ((t.enabled_subst args x).mp enabled)

end Laws
end Essence.Observation
