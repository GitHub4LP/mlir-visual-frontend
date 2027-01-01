module

public import Essence.Term

/-! An expression for a forced term. Its free variables are supplied by the
    caller. A failed read or constructor mismatch cannot manufacture a value. -/

@[expose] public section

namespace Essence

inductive TypeSource where
  | literal (value : Term)
  | input (name : VarId)
  | make (head : TermHead) (args : List TypeSource)
  | field (head : TermHead) (index : Nat) (base : TypeSource)
  deriving Repr

namespace TypeSource

abbrev Inputs := VarId → Option Term
abbrev Table := List (VarId × TypeSource)

mutual
def eval (read : Inputs) : TypeSource → Option Term
  | .literal t => some t
  | .input v => read v
  | .make k xs => (evalArgs read xs).map k.pack
  | .field k i x => do
    let ts ← k.unpack (← x.eval read)
    ts[i]?

def evalArgs (read : Inputs) : List TypeSource → Option (List Term)
  | [] => some []
  | x :: xs => return (← x.eval read) :: (← evalArgs read xs)
end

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
