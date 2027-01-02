module

public import Essence.Constraints.Membership
public import Essence.Term.Equality

/-! An expression for a forced term. Its free variables are supplied by the
    caller. A failed read or constructor mismatch cannot manufacture a value. -/

@[expose] public section

namespace Essence

/-- A partial projection on one term. Tests use the term itself, never
    a private assignment of the defining graph. -/
inductive TermPath where
  | here
  | field (head : TermHead) (index : Nat) (rest : TermPath)
  | branch (test : TermConstraint) (yes no : TermPath)
  deriving DecidableEq, Repr

def TermPath.read : TermPath → Term → Option Term
  | .here, t => some t
  | .field k i p, t => do p.read (← (← k.unpack t)[i]?)
  | .branch test yes no, t => if test.includes t then yes.read t else no.read t

inductive TypeSource where
  | literal (value : Term)
  | input (name : VarId)
  | make (head : TermHead) (args : List TypeSource)
  | project (path : TermPath) (base : TypeSource)
  deriving Repr

namespace TypeSource

abbrev Inputs := VarId → Option Term
abbrev Table := List (VarId × TypeSource)

mutual
def eval (read : Inputs) : TypeSource → Option Term
  | .literal t => some t
  | .input v => read v
  | .make k xs => (evalArgs read xs).map k.pack
  | .project p x => (x.eval read).bind p.read

def evalArgs (read : Inputs) : List TypeSource → Option (List Term)
  | [] => some []
  | x :: xs => return (← x.eval read) :: (← evalArgs read xs)
end

def field (k : TermHead) (i : Nat) (base : TypeSource) :=
  project (.field k i .here) base

def through (base : TypeSource) : TermPath → TypeSource
  | .here => base
  | .field k i p => through (.field k i base) p
  | p => project p base

theorem through_eval (read : Inputs) (base : TypeSource) (p : TermPath) :
    (base.through p).eval read = (base.eval read).bind p.read := by
  induction p generalizing base with
  | here => simp [through, TermPath.read]
  | field k i p ih =>
    rw [through, ih]
    simp [field, eval, TermPath.read, Option.bind_assoc]
  | branch => rfl

def Valid (ρ : Env) (read : Inputs) (tab : Table) : Prop :=
  ∀ v src, (v, src) ∈ tab → src.eval read = some (ρ.tVal v)

variable {ρ : Env} {read : Inputs} {tab : Table}

theorem Valid.get (ok : Valid ρ read tab) {v src} (h : tab.lookup v = some src) :
    src.eval read = some (ρ.tVal v) := by
  obtain ⟨_, _, rfl, _⟩ := List.lookup_eq_some_iff.mp h
  exact ok _ _ (by simp)

theorem valid_append {xs ys : Table} :
    Valid ρ read (xs ++ ys) ↔ Valid ρ read xs ∧ Valid ρ read ys := by
  simp only [Valid, List.mem_append, or_imp, forall_and]

end TypeSource
end Essence
