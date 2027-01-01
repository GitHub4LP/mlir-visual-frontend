module

public import Essence.Term.Value

/-! Constructor arguments and list elements are both ordered products.
    The tag distinguishes the carrier even when the product is empty. -/

@[expose] public section
namespace Essence

inductive TermHead where
  | ctor (dialect : DialectName) (name : CtorName)
  | list
  deriving DecidableEq, Repr

namespace TermHead

def pack : TermHead → List Term → Term
  | .ctor d n => .ctor d n
  | .list => .list

def unpack : TermHead → Term → Option (List Term)
  | .ctor d n, .ctor d' n' xs => if d' == d && n' == n then some xs else none
  | .list, .list xs => some xs
  | _, _ => none

@[simp] theorem unpack_pack (h : TermHead) (xs : List Term) :
    h.unpack (h.pack xs) = some xs := by cases h <;> simp [pack, unpack]

theorem unpack_iff {h : TermHead} {t : Term} {xs : List Term} :
    h.unpack t = some xs ↔ t = h.pack xs := by
  cases h <;> cases t <;> simp [unpack, pack, and_assoc]

@[simp] theorem pack_inj {h k : TermHead} {xs ys : List Term} :
    h.pack xs = k.pack ys ↔ h = k ∧ xs = ys := by
  cases h <;> cases k <;> simp [pack, and_assoc]

theorem sizeOf_unpack {h : TermHead} {t : Term} {xs : List Term}
    (e : h.unpack t = some xs) : sizeOf xs < sizeOf t := by
  rw [unpack_iff.mp e]
  cases h <;> simp [pack] <;> omega

#print axioms unpack_iff
#print axioms pack_inj

end TermHead
end Essence
