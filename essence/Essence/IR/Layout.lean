module

public import Essence.IR.Schema

/-! A port declaration orders groups. The equal-size condition quantifies
    over all variable-length groups, including optional ones. -/

@[expose] public section
namespace Essence

structure PortLayout where
  kinds : List PortVariadicity
  equal : Bool := false
  deriving DecidableEq, Repr

namespace PortLayout

def fits (ks : List PortVariadicity) (ns : List Nat) :=
  ns.length == ks.length && (ks.zip ns).all fun (k, n) => k.validCount n

def variableSizes (ks : List PortVariadicity) (ns : List Nat) :=
  (ks.zip ns).filterMap fun (k, n) => if k == .single then none else some n

def uniform (xs : List Nat) := xs.all (· == xs.headD 0)

def accepts (p : PortLayout) (ns : List Nat) :=
  fits p.kinds ns && (!p.equal || uniform (variableSizes p.kinds ns))

theorem uniform_iff (xs : List Nat) :
    uniform xs ↔ ∃ w, ∀ n ∈ xs, n = w := by
  simp only [uniform, List.all_eq_true, beq_iff_eq]
  constructor
  · exact fun h => ⟨_, h⟩
  · rintro ⟨w, h⟩ n hn
    cases xs with
    | nil => contradiction
    | cons x xs => exact (h _ hn).trans (h x (by simp)).symm

theorem accepts_iff (p : PortLayout) (ns : List Nat) :
    p.accepts ns ↔ ns.length = p.kinds.length ∧
      (∀ x ∈ p.kinds.zip ns, x.1.validCount x.2) ∧
      (p.equal → ∃ w, ∀ n ∈ variableSizes p.kinds ns, n = w) := by
  simp only [accepts, fits, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    Bool.or_eq_true, uniform_iff, and_assoc]
  cases p.equal <;> simp

theorem fits_groups (ps : List PortSlot) (groups : List (List α)) :
    fits (ps.map PortSlot.variadicity) (groups.map List.length) =
      (groups.length == ps.length && (ps.zip groups).all fun (p, vs) =>
        p.variadicity.validCount vs.length) := by
  simp [fits, List.zip_map_left, List.zip_map_right, Function.comp_def]

#print axioms accepts_iff
#print axioms fits_groups

end PortLayout

def OpSchema.inputLayout (s : OpSchema) : PortLayout :=
  ⟨s.operands.map (·.variadicity), s.mechanisms.segment.sameVariadicOperandSize⟩

def OpSchema.outputLayout (s : OpSchema) : PortLayout :=
  ⟨s.results.map (·.variadicity), s.mechanisms.segment.sameVariadicResultSize⟩

end Essence
