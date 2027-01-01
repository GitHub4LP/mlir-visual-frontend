module

public import Essence.IR.Layout
public import Mathlib.Data.List.SplitLengths

/-! Recover a unique grouping from explicit lengths or the common width
    of variable-length slots. An absent partition is not a choice of cuts. -/

@[expose] public section
namespace Essence.PortLayout

def fixed (ks : List PortVariadicity) := ks.count .single

def varying (ks : List PortVariadicity) := ks.length - fixed ks

def widths (ks : List PortVariadicity) (w : Nat) :=
  ks.map fun k => if k == .single then 1 else w

theorem total (ks : List PortVariadicity) (w : Nat) :
    (widths ks w).sum = fixed ks + varying ks * w := by
  induction ks with
  | nil => simp [widths, fixed, varying]
  | cons k ks ih =>
    have le := List.count_le_length (a := PortVariadicity.single) (l := ks)
    cases k <;> simp [widths, fixed, varying] at *
    all_goals rw [ih]
    all_goals try rw [Nat.succ_sub le, Nat.succ_mul]
    all_goals omega

theorem variable_count {ks : List PortVariadicity} {ns}
    (h : fits ks ns) : (variableSizes ks ns).length = varying ks := by
  have len : ns.length = ks.length := by simp [fits] at h; exact h.1
  clear h
  induction ks generalizing ns with
  | nil => simp [variableSizes, varying]
  | cons k ks ih =>
    cases ns with
    | nil => simp at len
    | cons n ns =>
      have le := List.count_le_length (a := PortVariadicity.single) (l := ks)
      simp at len
      specialize ih len
      cases k <;> simp [variableSizes, fixed, varying] at * <;> omega

theorem uniform_widths {ks : List PortVariadicity} {ns}
    (h : fits ks ns) (same : uniform (variableSizes ks ns)) :
    ∃ w, ns = widths ks w := by
  obtain ⟨w, hw⟩ := (uniform_iff _).mp same
  refine ⟨w, ?_⟩
  clear same
  induction ks generalizing ns with
  | nil => simpa [fits, widths] using h
  | cons k ks ih =>
    cases ns with
    | nil => simp [fits] at h
    | cons n ns =>
      have ⟨ok, rest⟩ : k.validCount n ∧ fits ks ns := by
        simp [fits] at h ⊢
        exact ⟨h.2.1, h.1, h.2.2⟩
      change (n :: ns) = (if k == .single then 1 else w) :: widths ks w
      have tail : ∀ v ∈ variableSizes ks ns, v = w := by
        intro v hv
        apply hw
        cases k <;> simp [variableSizes] at hv ⊢ <;> simp [hv]
      rw [ih rest tail]
      cases k with
      | single => simpa [PortVariadicity.validCount] using ok
      | optional | variadic =>
        have eq : n = w := hw n (by simp [variableSizes])
        simp [eq]

def inferred (p : PortLayout) (n : Nat) :=
  widths p.kinds ((n - fixed p.kinds) / varying p.kinds)

theorem recover (p : PortLayout) {ns} (accepted : p.accepts ns)
    (known : p.equal ∨ varying p.kinds ≤ 1) : p.inferred ns.sum = ns := by
  have ok : fits p.kinds ns := by simp only [accepts, Bool.and_eq_true] at accepted; exact accepted.1
  have same : uniform (variableSizes p.kinds ns) := by
    rcases known with eq | small
    · simpa [accepts, eq, ok] using accepted
    · rw [← variable_count ok] at small
      generalize variableSizes p.kinds ns = xs at *
      cases xs with
      | nil => rfl
      | cons x xs => simp at small; simp [small, uniform]
  obtain ⟨w, rfl⟩ := uniform_widths ok same
  rw [inferred, total, Nat.add_sub_cancel_left]
  by_cases h : 0 < varying p.kinds
  · rw [Nat.mul_div_cancel_left _ h]
  · have le := List.count_le_length (a := PortVariadicity.single) (l := p.kinds)
    have all : p.kinds.count .single = p.kinds.length := by
      unfold varying fixed at h
      omega
    apply List.map_congr_left
    intro k mem
    have eq := List.count_eq_length.mp all k mem
    simp [eq]

/-- Explicit sizes are evidence, including an explicit empty list. -/
def sufficient (p : PortLayout) (sizes : Option (List Nat)) :=
  sizes.isSome || p.equal || decide (varying p.kinds ≤ 1)

def partition? (p : PortLayout) (n : Nat) (sizes : Option (List Nat)) : Option (List Nat) :=
  let ns := sizes.getD (p.inferred n)
  if p.sufficient sizes && ns.sum == n && p.accepts ns then some ns else none

theorem partition_iff (p : PortLayout) (n : Nat) (sizes : Option (List Nat)) (ns : List Nat) :
    p.partition? n sizes = some ns ↔ p.sufficient sizes ∧ ns.sum = n ∧ p.accepts ns ∧
      ∀ w, sizes = some w → w = ns := by
  rw [partition?]
  dsimp only
  constructor
  · split
    · rename_i ok
      simp only [Bool.and_eq_true, beq_iff_eq] at ok
      rintro ⟨⟩
      exact ⟨ok.1.1, ok.1.2, ok.2, fun w hw => by simp [hw]⟩
    · simp
  · rintro ⟨known, rfl, h, supplied⟩
    have eq : sizes.getD (p.inferred ns.sum) = ns := by
      cases sizes with
      | none => exact p.recover h (by simpa [sufficient] using known)
      | some w => exact supplied w rfl
    simp [known, h, eq]

def split? (p : PortLayout) (xs : List α) (sizes : Option (List Nat)) :=
  (p.partition? xs.length sizes).map (·.splitLengths xs)

private theorem rebuild (gs : List (List α)) :
    (gs.map List.length).splitLengths gs.flatten = gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp [List.splitLengths_cons, ih]

theorem split_iff (p : PortLayout) (xs : List α) (sizes : Option (List Nat)) (gs : List (List α)) :
    p.split? xs sizes = some gs ↔ p.sufficient sizes ∧ gs.flatten = xs ∧
      p.accepts (gs.map List.length) ∧ ∀ ns, sizes = some ns → ns = gs.map List.length := by
  rw [split?, Option.map_eq_some_iff]
  constructor
  · rintro ⟨ns, found, rfl⟩
    obtain ⟨known, size, valid, sizes'⟩ := (partition_iff ..).mp found
    rw [List.map_splitLengths_length _ _ size.le, List.flatten_splitLengths _ _ size.ge]
    exact ⟨known, rfl, valid, sizes'⟩
  · rintro ⟨known, rfl, valid, fixed⟩
    exact ⟨_, (partition_iff ..).mpr ⟨known, by simp, valid, fixed⟩, rebuild gs⟩

#print axioms recover
#print axioms partition_iff
#print axioms split_iff

end Essence.PortLayout
