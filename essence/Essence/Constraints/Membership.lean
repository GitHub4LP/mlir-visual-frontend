module

public import Essence.Constraints.Fixed
import all Essence.Term

/-! The same decision procedure checks ground queries and candidate models. -/

public section
namespace Essence
namespace Concrete

def listDec (ρ : Env) (c : TermConstraint) (sub : ∀ t, Decidable (satTermC ρ t c)) :
    (ts : List Term) → Decidable (satTermCListOf ρ ts c)
  | [] => by simp only [satTermCListOf]; infer_instance
  | t :: ts => by
    letI := sub t
    letI := listDec ρ c sub ts
    simp only [satTermCListOf]; infer_instance

mutual
def term (ρ : Env) (t : Term) : (c : TermConstraint) → Decidable (satTermC ρ t c)
  | .any => by simp only [satTermC]; infer_instance
  | .eqConst _ | .intVal _ | .test _ => by simp only [satTermC]; infer_instance
  | .base d n => by
    cases t <;> simp [satTermC] <;> infer_instance
  | .product k ps => by
    rw [satTermC]
    cases k.unpack t with
    | none => exact isFalse id
    | some ts => exact params ρ ts ps
  | .var _ inner => by
    letI := term ρ t inner
    simp only [satTermC]; infer_instance
  | .listOf e len => by
    cases t with
    | list ts =>
      letI := listDec ρ e (fun x => term ρ x e) ts
      cases len <;> simp only [satTermC] <;> infer_instance
    | _ => simp only [satTermC]; infer_instance
  | .allOf cs => by simp only [satTermC]; exact all ρ t cs
  | .anyOf cs => by simp only [satTermC]; exact any ρ t cs

def params (ρ : Env) : (ts : List Term) → (cs : List TermConstraint) →
    Decidable (satTermCParams ρ ts cs)
  | t :: ts, c :: cs => by
    letI := term ρ t c
    letI := params ρ ts cs
    simp only [satTermCParams]; infer_instance
  | [], [] | _ :: _, [] | [], _ :: _ => by simp only [satTermCParams]; infer_instance

def all (ρ : Env) (t : Term) : (cs : List TermConstraint) → Decidable (satTermCAll ρ t cs)
  | [] => by simp only [satTermCAll]; infer_instance
  | c :: cs => by
    letI := term ρ t c
    letI := all ρ t cs
    simp only [satTermCAll]; infer_instance

def any (ρ : Env) (t : Term) : (cs : List TermConstraint) → Decidable (satTermCAny ρ t cs)
  | [] => by simp only [satTermCAny]; infer_instance
  | c :: cs => by
    letI := term ρ t c
    letI := any ρ t cs
    simp only [satTermCAny]; infer_instance
end

end Concrete

namespace TermConstraint

def closed (c : TermConstraint) := c.tVars.isEmpty && c.iVars.isEmpty

/-- With no free reads, evaluation at any one environment is exact. -/
def includes (c : TermConstraint) (t : Term) :=
  c.closed && @decide _ (Concrete.term Env.default t c)

theorem includes_iff (ρ : Env) (c : TermConstraint) (t : Term) :
    c.includes t ↔ c.closed ∧ satTermC ρ t c := by
  haveI := Concrete.term Env.default t c
  simp only [includes, Bool.and_eq_true, decide_eq_true_eq]
  apply and_congr_right
  intro h
  simp [closed] at h
  exact satTermC_congr c t (by simp [h.1]) (by simp [h.2])

def byValue (a b : TermConstraint) := a.fixed?.any b.includes

theorem byValue_sound (a b : TermConstraint) (ok : a.byValue b) (ρ : Env) (t : Term)
    (h : satTermC ρ t a) : satTermC ρ t b := by
  unfold byValue at ok
  cases fixed : a.fixed? with
  | none => simp [fixed] at ok
  | some x =>
    rw [fixed_sound ρ a t x h fixed]
    exact ((includes_iff ρ b x).mp (by simpa [fixed] using ok)).2

/-- The source may still constrain its parameters. One model rules out
    vacuity and makes inclusion into a closed target decidable. -/
theorem byValue_iff {a b : TermConstraint} {x : Term} (fixed : a.fixed? = some x)
    (target : b.closed) (inhabited : ∃ ρ t, satTermC ρ t a) :
    a.byValue b ↔ ∀ ρ t, satTermC ρ t a → satTermC ρ t b := by
  refine ⟨byValue_sound a b, fun transfer => ?_⟩
  obtain ⟨ρ, t, h⟩ := inhabited
  have eq := fixed_sound ρ a t x h fixed
  simpa [byValue, fixed, includes_iff ρ, target, ← eq] using transfer ρ t h

#print axioms includes_iff
#print axioms byValue_iff

end TermConstraint
end Essence
