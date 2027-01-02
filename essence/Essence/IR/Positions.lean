module

public import Essence.IR.Layout
public import Essence.IR.Model

/-! Project alias and forwarding relations between groups and individual positions. -/

@[expose] public section

namespace Essence

/-- Slot containing a flat position. Out-of-bounds positions map past the last slot. -/
def slotOf : List Nat → Nat → Nat
  | [], _ => 0
  | n :: ns, i => if i < n then 0 else slotOf ns (i - n) + 1

def AliasingEdge.project (sizes : List Nat × List Nat) (a : AliasingEdge) : AliasingEdge :=
  ⟨slotOf sizes.2 a.resultSlot, slotOf sizes.1 a.operandSlot⟩

def ElementBindings.partition (e : ElementBindings) := (e.operands, e.results)

/-- Specialization must agree with the slot declaration, including any
    exact bindings promised independently of the partition. -/
def ElementBindings.agrees (e : ElementBindings) (s : OpSchema) : Bool :=
  let m := s.mechanisms.effect
  let project := AliasingEdge.project e.partition
  let aliases := e.aliasing.map project
  s.inputLayout.accepts e.operands && s.outputLayout.accepts e.results &&
    aliases.all m.aliasing.contains && m.aliasing.all aliases.contains &&
    m.forwarding.all (e.forwarding.map project).contains

def OpSchema.validElements (s : OpSchema) : Bool :=
  s.mechanisms.effect.elements.all fun e =>
    e.agrees s &&
    (e.aliasing.all fun a => a.resultSlot < e.results.sum && a.operandSlot < e.operands.sum) &&
    decide (e.forwarding.map (·.resultSlot)).Nodup && e.forwarding.all e.aliasing.contains

def aliasSlotsValid (n : IRNode) : Bool :=
  let m := n.schema.mechanisms.effect
  n.schema.validElements &&
  (m.aliasing.all fun a => a.resultSlot < n.resultVals.length && a.operandSlot < n.operandVals.length) &&
    decide (m.forwarding.map (·.resultSlot)).Nodup && m.forwarding.all fun a =>
      m.aliasing.contains a && (n.schema.results[a.resultSlot]?).any (·.variadicity == .single) &&
        (n.schema.operands[a.operandSlot]?).any (·.variadicity == .single)

def IRNode.elements (n : IRNode) : Option ElementBindings :=
  n.schema.mechanisms.effect.elements.filter fun e =>
    e.operands == n.operandVals.map List.length && e.results == n.resultVals.map List.length

/-- When the partition is unavailable, retain the full product of each slot pair. -/
def instantiateRelation (rs os : List (List ValueId)) (edges : List AliasingEdge) :=
  edges.flatMap fun a =>
    ((rs[a.resultSlot]?).getD []).flatMap fun r => ((os[a.operandSlot]?).getD []).map (r, ·)

def singles (vs : List (List ValueId)) := vs.flatten.map (fun v => [v])

def instantiateAliases (n : IRNode) : List (ValueId × ValueId) :=
  match n.elements with
  | some e => instantiateRelation (singles n.resultVals) (singles n.operandVals) e.aliasing
  | none => instantiateRelation n.resultVals n.operandVals n.schema.mechanisms.effect.aliasing

def IRNode.instantiateForwarding (n : IRNode) : List (ValueId × ValueId) :=
  if !aliasSlotsValid n then [] else
  if let some e := n.elements then
    instantiateRelation (singles n.resultVals) (singles n.operandVals) e.forwarding
  else n.schema.mechanisms.effect.forwarding.filterMap fun a =>
    match n.resultVals[a.resultSlot]?, n.operandVals[a.operandSlot]? with
    | some [r], some [v] => some (r, v)
    | _, _ => none

end Essence
