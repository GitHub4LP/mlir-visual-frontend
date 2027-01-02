module

public import Essence.IR.Names

/-! Bind each group to its ordered values and its scalar view. -/

@[expose] public section

namespace Essence

def bindValues (r : VarId) (vs : List ValueId) : List Constraint :=
  .rangeLenEq r (.const vs.length) ::
    vs.zipIdx.map fun (v, i) => .rangeAt r (.const i) (valTVar v)

/-- One positional binding for both public ports and individual uses. -/
def PortSlot.bind (slot : PortSlot) (rename : VarId → VarId) (vals : List ValueId) : List Constraint :=
  let singleC :=
    match slot.elemVar?, vals with
    | some ev, [vid] => [Constraint.termEq (rename ev) (valTVar vid)]
    | _, _ => []
  bindValues (rename slot.rangeVar) vals ++ singleC

def bindPortSlot (pfx : String) (slot : PortSlot) := slot.bind (nsVar pfx)

end Essence
