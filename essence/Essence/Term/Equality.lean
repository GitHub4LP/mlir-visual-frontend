module

public import Essence.Term.Constraint

/-! Executable structural equality for nested constraints and formulas. -/

@[expose] public section

namespace Essence

mutual
def TermConstraint.beq : TermConstraint → TermConstraint → Bool
  | .any, .any => true
  | .eqConst t₁, .eqConst t₂ => t₁ == t₂
  | .base d₁ n₁, .base d₂ n₂ => d₁ == d₂ && n₁ == n₂
  | .test xs, .test ys => xs == ys
  | .product k ps₁, .product l ps₂ => k == l && TermConstraint.beqList ps₁ ps₂
  | .listOf e₁ l₁, .listOf e₂ l₂ => e₁.beq e₂ && l₁ == l₂
  | .intVal e₁, .intVal e₂ => e₁ == e₂
  | .var v₁ c₁, .var v₂ c₂ => v₁ == v₂ && c₁.beq c₂
  | .allOf cs₁, .allOf cs₂ => TermConstraint.beqList cs₁ cs₂
  | .anyOf cs₁, .anyOf cs₂ => TermConstraint.beqList cs₁ cs₂
  | _, _ => false

def TermConstraint.beqList : List TermConstraint → List TermConstraint → Bool
  | [], [] => true
  | x :: xs, y :: ys => x.beq y && TermConstraint.beqList xs ys
  | _, _ => false
end

instance : BEq TermConstraint := ⟨TermConstraint.beq⟩

mutual
theorem TermConstraint.beq_eq_true : ∀ (a b : TermConstraint), a.beq b = true → a = b := by
    intro a b h
    cases a <;> cases b <;>
      simp only [TermConstraint.beq, Bool.and_eq_true, _root_.beq_iff_eq,
        Bool.false_eq_true] at h <;> try contradiction
    all_goals
      first
      | rfl
      | exact congrArg _ h
      | exact congrArg _ (TermConstraint.beqList_eq_true _ _ h)
      | rw [h.1, h.2]
      | rw [TermConstraint.beq_eq_true _ _ h.1, h.2]
      | rw [h.1, TermConstraint.beq_eq_true _ _ h.2]
      | rw [h.1, TermConstraint.beqList_eq_true _ _ h.2]

theorem TermConstraint.beqList_eq_true :
    ∀ (xs ys : List TermConstraint), TermConstraint.beqList xs ys = true → xs = ys
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
      simp only [TermConstraint.beqList, Bool.and_eq_true] at h
      rw [TermConstraint.beq_eq_true x y h.1, TermConstraint.beqList_eq_true xs ys h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [TermConstraint.beqList] at h
end

mutual
theorem TermConstraint.beq_refl : ∀ (a : TermConstraint), a.beq a = true
  | .any => rfl
  | .eqConst t => by simp [TermConstraint.beq]
  | .base d n | .test _ => by simp [TermConstraint.beq]
  | .product k ps => by simp [TermConstraint.beq, TermConstraint.beqList_refl ps]
  | .listOf e l => by simp [TermConstraint.beq, TermConstraint.beq_refl e]
  | .intVal e => by simp [TermConstraint.beq]
  | .var v c => by simp [TermConstraint.beq, TermConstraint.beq_refl c]
  | .allOf cs => TermConstraint.beqList_refl cs
  | .anyOf cs => TermConstraint.beqList_refl cs

theorem TermConstraint.beqList_refl : ∀ (xs : List TermConstraint), TermConstraint.beqList xs xs = true
  | [] => rfl
  | x :: xs => by simp [TermConstraint.beqList, TermConstraint.beq_refl x, TermConstraint.beqList_refl xs]
end

instance : LawfulBEq TermConstraint where
  eq_of_beq h := TermConstraint.beq_eq_true _ _ h
  rfl := TermConstraint.beq_refl _

mutual
def RangeConstraint.beq : RangeConstraint → RangeConstraint → Bool
  | .anyRange, .anyRange => true
  | .single c₁, .single c₂ => c₁ == c₂
  | .rangeOf c₁, .rangeOf c₂ => c₁ == c₂
  | .rangeLen i₁ l₁, .rangeLen i₂ l₂ => i₁.beq i₂ && l₁ == l₂
  | .rangeVar r₁ i₁, .rangeVar r₂ i₂ => r₁ == r₂ && i₁.beq i₂
  | .concat ps₁, .concat ps₂ => RangeConstraint.beqList ps₁ ps₂
  | _, _ => false

def RangeConstraint.beqList : List RangeConstraint → List RangeConstraint → Bool
  | [], [] => true
  | x :: xs, y :: ys => x.beq y && RangeConstraint.beqList xs ys
  | _, _ => false
end

instance : BEq RangeConstraint := ⟨RangeConstraint.beq⟩

mutual
theorem RangeConstraint.beq_eq_true : ∀ (a b : RangeConstraint), a.beq b = true → a = b
  | .anyRange, .anyRange, _ => rfl
  | .single c₁, .single c₂, h => by simp only [RangeConstraint.beq, _root_.beq_iff_eq] at h; rw [h]
  | .rangeOf c₁, .rangeOf c₂, h => by simp only [RangeConstraint.beq, _root_.beq_iff_eq] at h; rw [h]
  | .rangeLen i₁ l₁, .rangeLen i₂ l₂, h => by
      simp only [RangeConstraint.beq, Bool.and_eq_true, _root_.beq_iff_eq] at h
      rw [RangeConstraint.beq_eq_true i₁ i₂ h.1, h.2]
  | .rangeVar r₁ i₁, .rangeVar r₂ i₂, h => by
      simp only [RangeConstraint.beq, Bool.and_eq_true, _root_.beq_iff_eq] at h
      rw [h.1, RangeConstraint.beq_eq_true i₁ i₂ h.2]
  | .concat ps₁, .concat ps₂, h => by
      simp only [RangeConstraint.beq] at h
      rw [RangeConstraint.beqList_eq_true ps₁ ps₂ h]
  | .anyRange, .single _, h | .anyRange, .rangeOf _, h | .anyRange, .rangeLen _ _, h
  | .anyRange, .rangeVar _ _, h | .anyRange, .concat _, h
  | .single _, .anyRange, h | .single _, .rangeOf _, h | .single _, .rangeLen _ _, h
  | .single _, .rangeVar _ _, h | .single _, .concat _, h
  | .rangeOf _, .anyRange, h | .rangeOf _, .single _, h | .rangeOf _, .rangeLen _ _, h
  | .rangeOf _, .rangeVar _ _, h | .rangeOf _, .concat _, h
  | .rangeLen _ _, .anyRange, h | .rangeLen _ _, .single _, h | .rangeLen _ _, .rangeOf _, h
  | .rangeLen _ _, .rangeVar _ _, h | .rangeLen _ _, .concat _, h
  | .rangeVar _ _, .anyRange, h | .rangeVar _ _, .single _, h | .rangeVar _ _, .rangeOf _, h
  | .rangeVar _ _, .rangeLen _ _, h | .rangeVar _ _, .concat _, h
  | .concat _, .anyRange, h | .concat _, .single _, h | .concat _, .rangeOf _, h
  | .concat _, .rangeLen _ _, h | .concat _, .rangeVar _ _, h => by
      simp [RangeConstraint.beq] at h

theorem RangeConstraint.beqList_eq_true :
    ∀ (xs ys : List RangeConstraint), RangeConstraint.beqList xs ys = true → xs = ys
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
      simp only [RangeConstraint.beqList, Bool.and_eq_true] at h
      rw [RangeConstraint.beq_eq_true x y h.1, RangeConstraint.beqList_eq_true xs ys h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [RangeConstraint.beqList] at h
end

mutual
theorem RangeConstraint.beq_refl : ∀ (a : RangeConstraint), a.beq a = true
  | .anyRange => rfl
  | .single c => by simp [RangeConstraint.beq]
  | .rangeOf c => by simp [RangeConstraint.beq]
  | .rangeLen i l => by simp [RangeConstraint.beq, RangeConstraint.beq_refl i]
  | .rangeVar r i => by simp [RangeConstraint.beq, RangeConstraint.beq_refl i]
  | .concat ps => RangeConstraint.beqList_refl ps

theorem RangeConstraint.beqList_refl : ∀ (xs : List RangeConstraint), RangeConstraint.beqList xs xs = true
  | [] => rfl
  | x :: xs => by simp [RangeConstraint.beqList, RangeConstraint.beq_refl x, RangeConstraint.beqList_refl xs]
end

instance : LawfulBEq RangeConstraint where
  eq_of_beq h := RangeConstraint.beq_eq_true _ _ h
  rfl := RangeConstraint.beq_refl _

def Constraint.beq : Constraint → Constraint → Bool
  | .termSat v₁ c₁, .termSat v₂ c₂ => v₁ == v₂ && c₁ == c₂
  | .termEq a₁ b₁, .termEq a₂ b₂ => a₁ == a₂ && b₁ == b₂
  | .relate a₁ b₁, .relate a₂ b₂ => decide (a₁ = a₂ ∧ b₁ = b₂)
  | .rangeSat r₁ c₁, .rangeSat r₂ c₂ => r₁ == r₂ && c₁ == c₂
  | .rangeEq a₁ b₁, .rangeEq a₂ b₂ => a₁ == a₂ && b₁ == b₂
  | .rangeAt r₁ i₁ v₁, .rangeAt r₂ i₂ v₂ => r₁ == r₂ && i₁ == i₂ && v₁ == v₂
  | .rangeLenEq r₁ l₁, .rangeLenEq r₂ l₂ => r₁ == r₂ && l₁ == l₂
  | .intRel c₁ a₁ b₁, .intRel c₂ a₂ b₂ => c₁ == c₂ && a₁ == a₂ && b₁ == b₂
  | .sum r₁ a₁ o₁, .sum r₂ a₂ o₂ => r₁ == r₂ && a₁ == a₂ && o₁ == o₂
  | _, _ => false

instance : BEq Constraint := ⟨Constraint.beq⟩

instance : LawfulBEq Constraint where
  eq_of_beq {a b} h := by
    cases a <;> cases b <;> simp [BEq.beq, Constraint.beq] at h ⊢
    all_goals
      try (exact ⟨h.1, TermConstraint.beq_eq_true _ _ h.2⟩)
      try (exact ⟨h.1, RangeConstraint.beq_eq_true _ _ h.2⟩)
      try (exact ⟨h.1.1, h.1.2, h.2⟩)
      try (exact ⟨h.1, h.2⟩)
  rfl {a} := by
    cases a <;> simp [BEq.beq, Constraint.beq, TermConstraint.beq_refl, RangeConstraint.beq_refl]

instance : DecidableEq TermConstraint := fun a b =>
  decidable_of_iff (a == b) _root_.beq_iff_eq

instance : DecidableEq Constraint := fun a b =>
  decidable_of_iff (a == b) _root_.beq_iff_eq

deriving instance DecidableEq for Formula

end Essence
