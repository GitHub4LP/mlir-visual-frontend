module

public import Essence.Term
import all Essence.Term

/-! A product fixes its tag and length. Its fields can still share witnesses. -/

@[expose] public section
namespace Essence

theorem satTermCParams_length {ρ : Env} {ts : List Term} {cs : List TermConstraint}
    (h : satTermCParams ρ ts cs) : ts.length = cs.length := by
  induction cs generalizing ts with
  | nil => cases ts <;> simp_all [satTermCParams]
  | cons c cs ih =>
    cases ts <;> simp only [satTermCParams, List.length_cons] at *
    rw [ih h.2]

def TermTest.product (g : TermTest) (k : TermHead) (arity : Nat) : Bool :=
  match k, g with
  | .ctor d n, _ => g.eval (.ctor d n [])
  | .list, .outside _ => true
  | .list, .compare .integer .. | .list, .compare (.bounded ..) .. => false
  | .list, .compare .length cmp bound => cmp.evalBool bound arity

theorem TermTest.product_eq (g : TermTest) {ρ : Env} {t : Term} {k : TermHead}
    {cs : List TermConstraint} (h : satTermC ρ t (.product k cs)) :
    g.eval t = g.product k cs.length := by
  obtain ⟨xs, rfl, sat⟩ := (satTermC_product ..).mp h
  rw [← satTermCParams_length sat]
  cases k with
  | ctor => exact g.eval_ctor ..
  | list => cases g with
    | outside => rfl
    | compare measure => cases measure <;> rfl

/-- Exact binding of an arbitrary ordered family, including repeated names. -/
def TermConstraint.reads (vs : List VarId) : List TermConstraint :=
  vs.map fun v => .var v .any

theorem satTermCParams_reads (ρ : Env) (ts : List Term) (vs : List VarId) :
    satTermCParams ρ ts (TermConstraint.reads vs) ↔ ts = vs.map ρ.tVal := by
  induction vs generalizing ts with
  | nil => cases ts <;> simp [TermConstraint.reads, satTermCParams]
  | cons v vs ih =>
    cases ts <;> simp [TermConstraint.reads, satTermCParams, satTermC] at *
    rw [ih, eq_comm (a := ρ.tVal v)]

theorem satTermC_product_reads (ρ : Env) (t : Term) (k : TermHead) (vs : List VarId) :
    satTermC ρ t (.product k (TermConstraint.reads vs)) ↔ t = k.pack (vs.map ρ.tVal) := by
  simp [satTermC_product, satTermCParams_reads]

#print axioms TermTest.product_eq
#print axioms satTermC_product_reads

end Essence
