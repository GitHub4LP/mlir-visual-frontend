module

public import Essence.IR.Model
public import Batteries.Data.List.Lemmas
import all Essence.Term
import all Essence.Term.Value

/-! Ordered subdivisions include empty rows. The outer slot already
    supplies the values. Its subdivision field supplies only cardinalities. -/

@[expose] public section
namespace Essence.Subdivision

def limit : Nat := 2^31
def allowed (ns : List Nat) := ns.all (· < limit)

def values (ns : List Nat) := ns.map fun (n : Nat) => Term.intAtom n

def encode (ns : List Nat) : Term :=
  .ctor "builtin" "denseI32Array" [.list (values ns)]

def measure := TermMeasure.bounded 0 limit

def width (t : Term) := (measure.read t).map Int.toNat

theorem width_iff (t : Term) (n : Nat) :
    width t = some n ↔ n < limit ∧ t = Term.intAtom n := by
  cases t <;> simp [width, measure, TermMeasure.read, Term.intAtom]
  rename_i a
  cases a <;> simp
  constructor
  · rintro ⟨a, h, e⟩
    omega
  · rintro ⟨small, rfl⟩
    exact ⟨n, by omega⟩

def decode : Term → Option (List Nat)
  | .ctor "builtin" "denseI32Array" [.list ts] => ts.mapM width
  | _ => none

theorem items (ts : List Term) (ns : List Nat) :
    ts.mapM width = some ns ↔ allowed ns ∧ ts = values ns := by
  induction ts generalizing ns with
  | nil => cases ns <;> simp [allowed, values]
  | cons t ts ih =>
    cases ns <;> simp [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, width_iff, ih,
      allowed, values] <;> grind

theorem decode_iff (t : Term) (ns : List Nat) :
    decode t = some ns ↔ allowed ns ∧ t = encode ns := by
  unfold decode
  split
  · simp [items, encode]
  · simp [encode]; grind

def nonnegative : TermConstraint := .test (.compare measure .le 0)

def requires (r field list : VarId) (n : IntExpr) : List Constraint :=
  [.termSat field (.param "builtin" "denseI32Array" [.var list (.listOf nonnegative none)]),
   .sum (.term list) (.measure .integer) n, .rangeLenEq r n]

theorem sum_values (ns : List Nat) :
    sumOf (some (values ns)) TermMeasure.integer.read = some (ns.sum : Int) := by
  have read : (values ns).mapM TermMeasure.integer.read = some (ns.map (fun (n : Nat) => (n : Int))) := by
    induction ns with
    | nil => rfl
    | cons n ns ih =>
      rw [show values (n :: ns) = Term.intAtom n :: values ns by rfl, List.mapM_cons, ih]
      rfl
  have sum : (ns.map (fun (n : Nat) => (n : Int))).sum = (ns.sum : Int) := by
    clear read
    induction ns <;> simp_all
  simp [sumOf, read, sum]

theorem requires_iff (ρ : Env) (r field list : VarId) (n : IntExpr) (ns : List Nat)
    (legal : allowed ns) (given : ρ.tVal field = encode ns) :
    satCore ρ (requires r field list n) ↔ ρ.tVal list = .list (values ns) ∧
      n.eval ρ.iVal = ns.sum ∧ (ρ.rVal r).length = ns.sum := by
  have nonneg (xs : List Nat) (ok : allowed xs) : satTermCListOf ρ (values xs) nonnegative := by
    induction xs with
    | nil => simp [values, satTermCListOf]
    | cons a xs ih =>
      rw [show values (a :: xs) = Term.intAtom a :: values xs by rfl, satTermCListOf]
      simp only [allowed, List.all_cons, Bool.and_eq_true] at ok
      have small : a < limit := of_decide_eq_true ok.1
      exact ⟨by simp [nonnegative, measure, satTermC, TermTest.compare_iff, TermMeasure.read,
        IntCmp.eval, Term.intAtom, small], ih ok.2⟩
  simp only [requires, satCore, List.forall_mem_cons, List.not_mem_nil, false_implies,
    satConstraint, given]
  have slot : satTermC ρ (encode ns)
      (.param "builtin" "denseI32Array" [.var list (.listOf nonnegative none)]) ↔
        ρ.tVal list = .list (values ns) := by
    simp [encode, satTermC_product, TermHead.pack, satTermCParams, satTermC, nonneg ns legal]
  rw [slot]
  apply and_congr_right
  intro h
  simp [BindingRef.family, h, IntProjection.read, sum_values]
  omega

def valid (d : Subdivision) (n : IRNode) : Bool :=
  match n.operandVals[d.slot]?, n.schema.properties.find? (·.name == d.field) with
  | some vs, some p => (p.payload n.propTerms).all fun t => (decode t).any (·.sum == vs.length)
  | _, _ => false

#print axioms decode_iff
#print axioms requires_iff

end Essence.Subdivision
