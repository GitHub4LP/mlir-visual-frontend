module

public import Essence.IR.Invocation
import all Essence.Term

/-! An indexed field is optional. If present, it has one entry for each
    selected argument or result, independently of the SSA grouping. -/

@[expose] public section
namespace Essence

def IndexedField.slot (f : IndexedField) (s : OpSchema) : Option PropertySlot := do
  let [p] := s.properties.filter (·.termVar == f.field) | none
  return p

def IRNode.signatureSize? (n : IRNode) : Option (Nat × Nat) :=
  let m := n.schema.mechanisms.symbol
  match m.invocation? with
  | some (.direct _ f) | some (.indirect _ f) => some f.arity
  | _ => do
    let _ ← m.callable?
    let ds ← signatureDomains (n.fieldPayload n.signatureKey) n.signatureDomains?
    return (ds.1.length, ds.2.length)

def IndexedField.valid (f : IndexedField) (n : IRNode) :=
  (f.slot n.schema).any fun p =>
    (p.payload n.propTerms).all fun t =>
      match t with
      | .list xs => n.signatureSize?.all fun (i, o) => xs.length == if f.side == .input then i else o
      | _ => false

def IRNode.indexedOK (n : IRNode) :=
  n.schema.mechanisms.symbol.indexedFields.all (·.valid n)

theorem IRNode.indexed_count {n : IRNode} (ok : n.indexedOK) {f}
    (mem : f ∈ n.schema.mechanisms.symbol.indexedFields) {p xs ins outs}
    (slot : f.slot n.schema = some p) (value : p.payload n.propTerms = some (.list xs))
    (size : n.signatureSize? = some (ins, outs)) :
    xs.length = if f.side == .input then ins else outs := by
  simpa [IndexedField.valid, slot, value, size] using List.all_eq_true.mp ok f mem

#print axioms IRNode.indexed_count

end Essence
