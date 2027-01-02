module

public import Mathlib.Data.List.Forall2
public import Essence.IR.ControlFlow
public import Essence.IR.BoundaryTypes

/-! One exact signature for an ordered entry and an entire family of exits.
    Equality here is a contract selected by the owner. -/

public section
namespace Essence.FunctionSig

variable (typeOf : ValueId → Option Term)

def common? (rows : List (List ValueId)) (absent : Option (List Term)) :=
  match rows with
  | [] => absent
  | xs :: rest => (xs.mapM typeOf).filter fun ts =>
    rest.all fun vs => vs.mapM typeOf == some ts

theorem common_iff (rows absent ts) :
    common? typeOf rows absent = some ts ↔
      (rows = [] → absent = some ts) ∧
      ∀ vs ∈ rows, List.Forall₂ (fun v t => typeOf v = some t) vs ts := by
  cases rows <;> simp [common?, Option.filter_eq_some_iff, List.mapM_eq_some_iff_forall₂]

def Agrees (sig : FunctionSig) (args : List ValueId) (rows : List (List ValueId)) : Prop :=
  let reads := fun v t => typeOf v = some t
  List.Forall₂ reads args sig.inputs ∧ ∀ vs ∈ rows, List.Forall₂ reads vs sig.outputs

/-- The public result positions supply a row even when there is no return.
    Reading the first exit would turn absence of evidence into zero results. -/
def fromBoundary? (b : CompositeBoundary) (body : IRRegion) : Option FunctionSig :=
  if body.blocks.head?.map IRBlock.args == some b.entryValues then
    return ⟨← b.entryValues.mapM typeOf, ← common? typeOf (b.resultValues :: body.returnRows) none⟩
  else none

theorem fromBoundary_iff (b : CompositeBoundary) (body : IRRegion) (sig : FunctionSig) :
    fromBoundary? typeOf b body = some sig ↔
      (body.blocks.head?.map IRBlock.args) = some b.entryValues ∧
      Agrees typeOf sig b.entryValues (b.resultValues :: body.returnRows) := by
  cases sig
  simp [fromBoundary?, bind, pure, Option.bind_eq_some_iff, Agrees, common_iff,
    List.mapM_eq_some_iff_forall₂]

#print axioms common_iff
#print axioms fromBoundary_iff

end Essence.FunctionSig
