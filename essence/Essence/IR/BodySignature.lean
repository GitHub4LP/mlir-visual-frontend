module

public import Essence.IR.Rows
import all Essence.Term

/-! A concrete field specializes a relation on a shared variable. Absent
    rows leave that side open. A row of length zero constrains its arity. -/

@[expose] public section
namespace Essence

namespace BodySignature

abbrev Source := VarId ⊕ FunctionSig

def read (vs : List ValueId) := TermConstraint.reads (vs.map valTVar)

def symbolic (k : VarId) (rs : BodyRows) : List Constraint :=
  .termSat k (FunctionSig.select (rs.1.map read) none) ::
    rs.2.map fun vs => .termSat k (FunctionSig.select none (some (read vs)))

theorem symbolic_iff (ρ : Env) (k : VarId) (rs : BodyRows) :
    satCore ρ (symbolic k rs) ↔
      ∃ sig, decodeFunctionSig? (ρ.tVal k) = some sig ∧ satCore ρ (sig.attach rs) := by
  simp only [FunctionSig.attach_iff]
  simp only [symbolic, satCore, List.forall_mem_cons, List.forall_mem_map]
  cases rs with
  | mk args rows =>
    cases args <;>
      simp [satConstraint, FunctionSig.select_iff, read, satTermCParams_reads] <;> grind

def bind (src : Source) (rs : BodyRows) : List Constraint :=
  src.elim (symbolic · rs) (·.attach rs)

theorem specialize (ρ : Env) (k : VarId) (rs : BodyRows) (sig : FunctionSig)
    (given : decodeFunctionSig? (ρ.tVal k) = some sig) :
    satCore ρ (bind (.inl k) rs) ↔ satCore ρ (bind (.inr sig) rs) := by
  change satCore ρ (symbolic k rs) ↔ satCore ρ (sig.attach rs)
  simp [symbolic_iff, given]

theorem redirect (ρ : Env) (src : Source) (rs : BodyRows) (f : ValueId → ValueId)
    (typed : ∀ v, ρ.tVal (valTVar (f v)) = ρ.tVal (valTVar v)) :
    (bind src (rs.1, rs.2.map (List.map f))).map (satConstraint ρ) =
    (bind src rs).map (satConstraint ρ) := by
  cases src with
  | inl k =>
    change (symbolic k _).map (satConstraint ρ) = (symbolic k rs).map (satConstraint ρ)
    simp [symbolic, Function.comp_def, satConstraint, FunctionSig.select_iff, read,
      satTermCParams_reads, typed]
  | inr sig => exact sig.attach_redirect ρ rs f typed

end BodySignature

def IRNode.bodySignature? (n : IRNode) : Option (Nat × BodySignature.Source) := do
  let cal ← n.schema.mechanisms.symbol.callable?
  guard cal.exactBody
  let v ← cal.fnTypePropVar?
  let [field] := n.schema.properties.filter (·.termVar == v) | none
  let source := match (field.payload n.propTerms).bind decodeFunctionSig? with
    | none => Sum.inl (nsVar n.id v)
    | some sig => Sum.inr sig
  return (cal.regionIdx, source)

def IRNode.validBodyBinding (n : IRNode) : Bool :=
  n.schema.mechanisms.symbol.callable?.all fun cal => !cal.exactBody ||
    (n.bodySignature?.isSome && (n.regions[cal.regionIdx]?).any (·.kind == .ssaCFG))

def attachBody (binding : Option (Nat × BodySignature.Source)) (rs : List BodyRows) :=
  binding.toList.flatMap fun (i, src) => rs[i]?.toList.flatMap (BodySignature.bind src)

@[simp] theorem attachBody_empty (binding) : attachBody binding [] = [] := by
  cases binding <;> simp [attachBody]

theorem attachBody_redirect (ρ : Env) (b : Option (Nat × BodySignature.Source)) (rs : List BodyRows)
    (f : ValueId → ValueId) (typed : ∀ v, ρ.tVal (valTVar (f v)) = ρ.tVal (valTVar v)) :
    (attachBody b (rs.map fun r => (r.1, r.2.map (List.map f)))).map (satConstraint ρ) =
      (attachBody b rs).map (satConstraint ρ) := by
  cases b <;> simp [attachBody, List.getElem?_map, Option.toList_map, List.map_flatMap,
    List.flatMap_map, BodySignature.redirect ρ _ _ f typed]

#print axioms BodySignature.symbolic_iff
#print axioms BodySignature.specialize
#print axioms attachBody_redirect

end Essence
