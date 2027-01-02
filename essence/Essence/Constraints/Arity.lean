module

public import Essence.Constraints.Shared
public import Essence.Constraints.Widths
import Mathlib.Logic.Function.Basic
import Essence.Term.Locality

/-! Cardinality belongs to a group of bindings. Element predicates alone
    impose no lower bound on the number of actual values. -/

@[expose] public section

namespace Essence.Selection

def ranges : List Selection → List VarId
  | [] => []
  | .term .. :: xs => ranges xs
  | .range r _ :: xs => r :: ranges xs

def sizeExpr (name : VarId → VarId) : List Selection → IntExpr
  | [] => .const 0
  | .term .. :: xs => .add (.const 1) (sizeExpr name xs)
  | .range r _ :: xs => .add (.var (name r)) (sizeExpr name xs)

def minimum (name : VarId → VarId) (n : Nat) (xs : List Selection) : List Constraint :=
  .intRel .le (.const n) (sizeExpr name xs) ::
    (ranges xs).map fun r => .rangeLenEq r (.var (name r))

theorem sizeExpr_eval {name : VarId → VarId} {ρ : Env} {xs : List Selection}
    (h : ∀ r ∈ ranges xs, ρ.iVal (name r) = (ρ.rVal r).length) :
    (sizeExpr name xs).eval ρ.iVal = (xs.flatMap (values ρ)).length := by
  induction xs with
  | nil => simp [sizeExpr, IntExpr.eval]
  | cons s xs ih =>
    cases s <;> simp [ranges] at h
    · simp [sizeExpr, IntExpr.eval, values, ih h, Int.add_comm]
    · simp [sizeExpr, IntExpr.eval, values, ih h.2, h.1]

theorem minimum_iff (name : VarId → VarId) (n : Nat) (xs : List Selection) (ρ : Env) :
    satCore ρ (minimum name n xs) ↔
      n ≤ (xs.flatMap (values ρ)).length ∧
      ∀ r ∈ ranges xs, ρ.iVal (name r) = (ρ.rVal r).length := by
  simp only [satCore, minimum, List.forall_mem_cons, List.forall_mem_map, satConstraint,
    IntCmp.eval, IntExpr.eval, eq_comm (a := (↑(List.length _) : Int))]
  exact and_congr_left fun h => by rw [sizeExpr_eval h]; omega

/-- A length is already determined by its range. Naming every length
    simultaneously preserves all previously read integers. -/
theorem extendSizes (reserved : List VarId) (ρ : Env) :
    ∃ iv : VarId → Int, (∀ v ∈ reserved, ρ.iVal v = iv v) ∧
      ∀ r, iv (sizeName reserved r) = (ρ.rVal r).length := by
  let name := sizeName reserved
  let sizes := fun r => ((ρ.rVal r).length : Int)
  have inj : Function.Injective name := fun _ _ h => (VarId.occurrence.inj h).2
  refine ⟨Function.extend name sizes ρ.iVal, ?_, fun r => inj.extend_apply sizes ρ.iVal r⟩
  intro v hv
  apply (Function.extend_apply' sizes ρ.iVal v _).symm
  rintro ⟨r, rfl⟩
  apply VarId.fresh_spelling reserved ("." ++ r.spelling)
  simpa only [name, sizeName, VarId.spelling, String.append_assoc] using
    List.mem_map_of_mem (f := VarId.spelling) hv

def requireCount (reserved : List VarId) (n : Nat) (xs : List Selection) :=
  minimum (sizeName reserved) n xs

/-- The auxiliary integers can always be chosen without changing another read. -/
theorem requireCount_iff (reserved : List VarId) (n : Nat) (xs : List Selection) (ρ : Env) :
    (∃ iv, (∀ v ∈ reserved, ρ.iVal v = iv v) ∧
      satCore { ρ with iVal := iv } (requireCount reserved n xs)) ↔
    n ≤ (xs.flatMap (values ρ)).length := by
  have same (iv : VarId → Int) : values { ρ with iVal := iv } = values ρ := by
    funext s
    cases s <;> rfl
  simp only [requireCount, minimum_iff, same]
  constructor
  · rintro ⟨_, _, h, _⟩
    exact h
  · intro h
    obtain ⟨iv, agree, sizes⟩ := extendSizes reserved ρ
    exact ⟨iv, agree, h, fun r _ => sizes r⟩

#print axioms extendSizes

/-- A mandatory term already contributes a value, independent of its projection. -/
def atLeast (reserved : List VarId) (n : Nat) (xs : List Selection) : List Constraint :=
  if n + (ranges xs).length ≤ xs.length then [] else requireCount reserved n xs

theorem atLeast_iff (reserved : List VarId) (n : Nat) (xs : List Selection) (ρ : Env) :
    (∃ iv, (∀ v ∈ reserved, ρ.iVal v = iv v) ∧
      satCore { ρ with iVal := iv } (atLeast reserved n xs)) ↔
    n ≤ (xs.flatMap (values ρ)).length := by
  unfold atLeast
  split
  · rename_i h
    have lower : xs.length ≤ (xs.flatMap (values ρ)).length + (ranges xs).length := by
      clear h
      induction xs with
      | nil => simp
      | cons s xs ih => cases s <;>
          simp only [List.length_cons, List.flatMap_cons, List.length_append, values,
            List.length_nil, ranges] <;> omega
    exact iff_of_true ⟨ρ.iVal, fun _ _ => rfl, by simp [satCore]⟩ (by omega)
  · exact requireCount_iff reserved n xs ρ

#print axioms atLeast_iff
#print axioms sizeExpr_eval
#print axioms minimum_iff
#print axioms requireCount_iff

end Essence.Selection

namespace Essence.OpSchema
open PortLayout

theorem withWidths_iff (s : OpSchema) (ρ : Env) :
    (∃ iv : VarId → Int, (∀ v ∈ s.keptInts, ρ.iVal v = iv v) ∧ satCore {ρ with iVal := iv} s.withWidths.formula.core) ↔
      satCore ρ s.formula.core ∧ s.sized ρ := by
  have stable (iv : VarId → Int) (h : ∀ v ∈ s.keptInts, ρ.iVal v = iv v) :
      satCore ρ s.formula.core ↔ satCore {ρ with iVal := iv} s.formula.core := by
    refine forall_congr' fun c => forall_congr' fun hc =>
      satConstraint_congr c (fun _ _ => rfl) (fun v hv => h v ?_) (fun _ _ => rfl)
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨c, hc, hv⟩))
  constructor
  · rintro ⟨iv, same, h⟩
    obtain ⟨base, valid⟩ := s.withWidths_sound _ h
    exact ⟨(stable iv same).mpr base, valid⟩
  · rintro ⟨base, left, right⟩
    obtain ⟨iv, same, lens⟩ := Selection.extendSizes s.keptInts ρ
    have ok := (stable iv same).mp base
    have bound (r) : (s.width r).eval iv = (ρ.rVal r).length := by
      unfold width
      cases h : rangeLength? s.formula.core r with
      | none => simpa [IntExpr.eval] using lens r
      | some e => exact rangeLength_sound ok h
    refine ⟨iv, same, ?_⟩
    rw [withWidths, satCore_dedupAdd, satCore_append]
    exact ⟨ok, laws_of_sizes bound left, laws_of_sizes bound right⟩

#print axioms withWidths_iff

end Essence.OpSchema
