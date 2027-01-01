module

public import Essence.IR.Model
public import Essence.Constraints.Renaming

/-! Identities introduced when instantiating a declaration. -/

@[expose] public section
namespace Essence

def nsVar (owner : NodeId) (v : VarId) : VarId := .occurrence owner v

def valTVar (v : ValueId) : VarId := .value v

def slotRVar (owner : NodeId) (slot : VarId) : VarId := nsVar owner slot

def symSigVar (path : List String) (scope : List String := []) : VarId := .signature path scope

def Formula.prefixVars (p : NodeId) (f : Formula) := f.mapVars (nsVar p)

@[simp] theorem nsVar_inj {a b : NodeId} {x y : VarId} :
    nsVar a x = nsVar b y ↔ a = b ∧ x = y := by simp [nsVar]

theorem nsVar_injective (a : NodeId) : Function.Injective (nsVar a) :=
  fun _ _ h => (nsVar_inj.mp h).2

theorem nsVar_ne_val (p v x) : nsVar p v ≠ valTVar x := by simp [nsVar, valTVar]

#print axioms nsVar_inj
#print axioms nsVar_ne_val

end Essence
