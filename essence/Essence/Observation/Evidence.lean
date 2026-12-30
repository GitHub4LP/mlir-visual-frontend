module

public import Mathlib.ModelTheory.Semantics

/-! A proof search can return sufficient conditions over the public variables.
    A failed route supplies no evidence for the negation. -/

@[expose] public section

namespace Essence.Observation

open FirstOrder

variable {L : Language} {X Y M : Type}

/-- Retain the origin and the actual arguments of a local premise. -/
structure Premise (L : Language) (X : Type) where
  source : String
  claim : L.Formula X

namespace Premise

def subst (p : Premise L X) (f : X → L.Term Y) : Premise L Y :=
  ⟨p.source, p.claim.subst f⟩

def dependencies [DecidableEq X] (p : Premise L X) := p.claim.freeVarFinset

theorem realize_subst [L.Structure M] (p : Premise L X) (f : X → L.Term Y) (y : Y → M) :
    (p.subst f).claim.Realize y ↔ p.claim.Realize (fun i => (f i).realize y) :=
  Language.BoundedFormula.realize_subst

end Premise

/-- Conjunction combines necessary steps of one derivation. Disjunction records
    independent alternatives, so an unavailable premise blocks only its own route. -/
inductive Evidence (α : Type*) where
  | missing
  | proved
  | need (premise : α)
  | both (a b : Evidence α)
  | either (a b : Evidence α)

namespace Evidence

variable {α : Type*}

def Valid (holds : α → Prop) : Evidence α → Prop
  | .missing => False
  | .proved => True
  | .need p => holds p
  | .both a b => Valid holds a ∧ Valid holds b
  | .either a b => Valid holds a ∨ Valid holds b

def andThen (a : Evidence α) (next : Unit → Evidence α) : Evidence α :=
  match a with
  | .missing => .missing
  | .proved => next ()
  | _ => match next () with
    | .missing => .missing
    | .proved => a
    | b => .both a b

def orElse (a : Evidence α) (next : Unit → Evidence α) : Evidence α :=
  match a with
  | .proved => .proved
  | .missing => next ()
  | _ => match next () with
    | .proved => .proved
    | .missing => a
    | b => .either a b

@[simp] theorem valid_andThen (h : α → Prop) (a : Evidence α) (b : Unit → Evidence α) :
    (a.andThen b).Valid h ↔ a.Valid h ∧ (b ()).Valid h := by
  cases a <;> cases e : b () <;> simp [andThen, e, Valid]

@[simp] theorem valid_orElse (h : α → Prop) (a : Evidence α) (b : Unit → Evidence α) :
    (a.orElse b).Valid h ↔ a.Valid h ∨ (b ()).Valid h := by
  cases a <;> cases e : b () <;> simp [orElse, e, Valid]

variable {β : Type*}

def map (f : α → β) : Evidence α → Evidence β
  | .proved => .proved
  | .missing => .missing
  | .need p => .need (f p)
  | .both a b => .both (a.map f) (b.map f)
  | .either a b => .either (a.map f) (b.map f)

@[simp] theorem valid_map (h : β → Prop) (f : α → β) (e : Evidence α) :
    (e.map f).Valid h ↔ e.Valid (h ∘ f) := by
  induction e <;> simp_all [map, Valid]

def all : List β → (β → Evidence α) → Evidence α
  | [], _ => .proved
  | i :: rest, test => (test i).andThen fun _ => all rest test

def any : List β → (β → Evidence α) → Evidence α
  | [], _ => .missing
  | i :: rest, test => (test i).orElse fun _ => any rest test

@[simp] theorem valid_all (h : α → Prop) (xs : List β) (test : β → Evidence α) :
    (all xs test).Valid h ↔ ∀ i ∈ xs, (test i).Valid h := by
  induction xs <;> simp_all [all, Valid]

@[simp] theorem valid_any (h : α → Prop) (xs : List β) (test : β → Evidence α) :
    (any xs test).Valid h ↔ ∃ i ∈ xs, (test i).Valid h := by
  induction xs <;> simp_all [any, Valid]

/-- Discharge proved premises while preserving unresolved alternatives. -/
def discharge (known : α → Bool) : Evidence α → Evidence α
  | .need p => if known p then .proved else .need p
  | .both a b => (a.discharge known).andThen fun _ => b.discharge known
  | .either a b => (a.discharge known).orElse fun _ => b.discharge known
  | .missing => .missing
  | .proved => .proved

theorem valid_discharge {h : α → Prop} {known : α → Bool} (sound : ∀ p, known p → h p)
    (e : Evidence α) : (e.discharge known).Valid h ↔ e.Valid h := by
  induction e with
  | need p =>
    by_cases hp : known p = true
    · simp [discharge, hp, Valid, sound p hp]
    · simp [discharge, hp, Valid]
  | _ => simp_all [discharge, Valid]

def closed : Evidence α → Bool
  | .proved => true
  | _ => false

theorem valid_of_closed {e : Evidence α} (ok : e.closed = true) (h : α → Prop) :
    e.Valid h := by
  cases e <;> simp_all [closed, Valid]

end Evidence
end Essence.Observation
