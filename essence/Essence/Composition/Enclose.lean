module

public import Essence.IR.Partition
public import Essence.IR.SignatureRows
public import Essence.Morphism.Inline

/-! Realize a dataflow boundary in a chosen SSACFG owner. A return is
    an ordinary declaration and must realize every result occurrence. -/

@[expose] public section

namespace Essence.Enclose

abbrev Build := Except Inline.Failure

/-- The selected function convention binds symbols and signatures to fields
    and transfers all results unchanged to the parent at each return. -/
structure Convention where
  owner : OpSchema
  exit : OpSchema
  sizes : Option (List Nat) := none

def missing (n : IRNode) : Option PropertySlot :=
  n.schema.properties.find? fun p => p.required && (p.payload n.propTerms).isNone

def checkFields (n : IRNode) : Build Unit := do
  if let some p := missing n then
    throw (.unknown, s!"unbound property {n.id}.{p.name}")

def transfer (s : OpSchema) (sizes : Option (List Nat)) (id : NodeId) (vs : List ValueId) : Build IRNode := do
  unless s.mechanisms.placement.returnLike && s.results.isEmpty &&
      s.successors.isEmpty && s.regions.isEmpty do
    throw (.reject, s!"{s.fullName} is not a value-only return")
  let some groups := s.inputLayout.split? vs sizes
    | throw (if s.inputLayout.sufficient sizes then .reject else .unknown,
        s!"cannot bind the result tuple to {s.fullName}")
  let n : IRNode := { id, schema := s, operandVals := groups }
  checkFields n
  Inline.checkTransfer n
  return n

def Convention.transfer (p : Convention) := Enclose.transfer p.exit p.sizes

theorem Convention.transfer_sound {p : Convention} {id vs t}
    (ok : p.transfer id vs = .ok t) :
    t.schema = p.exit ∧ t.operandVals.flatten = vs ∧
    (t.schema.inputLayout.accepts (t.operandVals.map List.length)) ∧
    (IRBlock.mk "exit" [] [t]).returned? = some vs ∧
    effectiveEffectsNode t = .known [] ∧ effectiveSpecNode t = .always := by
  unfold Convention.transfer Enclose.transfer at ok
  simp only [bind, pure, Except.bind] at ok
  split at ok <;> try contradiction
  rename_i eligible
  split at ok <;> try contradiction
  rename_i groups splitOK
  obtain ⟨_, flat, sizes, _⟩ := (PortLayout.split_iff ..).mp splitOK
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i checked
  cases ok
  have good := Inline.checkTransfer_sound checked
  simp only [Bool.and_eq_true] at eligible
  have ret := eligible.1.1.1
  exact ⟨rfl, flat, sizes, by simp [IRBlock.returned?, blockTerminator?, ret, flat],
    good.1, good.2.1⟩

/-- Existing CFGs keep their exits. Only an unowned graph receives a
    sequential presentation. It is never a lowering of an owned graph. -/
def Convention.body (p : Convention) (c : CompositeDef) : Build IRRegion := do
  let b := c.boundary
  if b.regionKind != c.body.kind then throw (.reject, "inconsistent region kinds")
  if c.body.kind == .ssaCFG then
    if b.bindsOwner && b.enclosingOp? != some p.owner.fullName then
      throw (.unknown, "cannot change the retained region owner")
    return c.body
  if b.bindsOwner then throw (.unknown, "graph semantics belong to the retained owner")
  let [entry] := c.body.blocks | throw (.reject, "a dataflow graph requires one block")
  if entry.nodes.any (·.schema.mechanisms.placement.isTerminator) then
    throw (.unknown, "the graph already has a control transfer")
  let nodes ← Inline.sequence b.entryValues entry.nodes
  let term ← p.transfer (freshPrefix c "exit" ++ "_term") b.resultValues
  return { c.body with kind := .ssaCFG, blocks := [{ entry with nodes := nodes ++ [term] }] }

def Convention.place (p : Convention) (env : UseEnvironment) (c : CompositeDef) :
    Build CompositeDef := do
  let b := c.boundary
  unless b.properties.isEmpty && b.regions.isEmpty && b.successors.isEmpty do
    throw (.unknown, s!"{c.name} needs boundary arguments beyond SSA values")
  if b.isSymbolTable || b.symbolDef?.isSome then
    throw (.unknown, "a symbol boundary requires its own owner")
  unless (diagnoseDefinitionWF c).wellFormed do throw (.reject, s!"invalid definition {c.name}")
  let body ← p.body c
  unless body.blocks.head?.map IRBlock.args == some b.entryValues do
    throw (.reject, "the entry must bind the ordered input tuple")
  let boundary := { b with
    regionKind := .ssaCFG, bindsOwner := true,
    enclosingOp? := some p.owner.fullName, environment := env }
  return { c with body, boundary }

#print axioms Convention.transfer_sound

end Essence.Enclose
