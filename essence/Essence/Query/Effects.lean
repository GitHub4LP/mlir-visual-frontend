module

public import Essence.IR.Positions

/-! Compare visible effects, alias bounds, forwarding guarantees and speculation. -/

@[expose] public section

namespace Essence

/-- Effect subsumption: `actual` is permitted by `claimed`. -/
def effectSetSubsumes (actual claimed : EffectSet) : Bool :=
  match actual, claimed with
  | _, .unknown => true
  | .unknown, .known _ => false
  | .known a, .known c => a.all fun e => c.contains e

def EffectMech.partition (e : EffectMech) := e.elements.map ElementBindings.partition
def EffectMech.elementAliases (e : EffectMech) := (e.elements.map (·.aliasing)).getD []
def EffectMech.elementForwarding (e : EffectMech) := (e.elements.map (·.forwarding)).getD []

/-- Keep the slot fallback. Where the caller knows positions, compare them at
    the same partition. A slot-only caller covers projected pairs. The empty
    relation needs no partition evidence. -/
def aliasesWithin (actual claimed : EffectMech) : Bool :=
  actual.aliasing.all claimed.aliasing.contains &&
    ((actual.partition == claimed.partition && actual.elementAliases.all claimed.elementAliases.contains) ||
     (claimed.partition == none && actual.elementAliases.all fun a =>
       claimed.aliasing.contains (a.project (actual.partition.getD ([], [])))) ||
     (actual.aliasing.isEmpty && actual.elementAliases.isEmpty))

/-- Exact bindings must survive at their promised group lengths. -/
def preservesForwarding (actual claimed : EffectMech) : Bool :=
  claimed.forwarding.all actual.forwarding.contains && claimed.elementForwarding.all fun a =>
    actual.partition == claimed.partition && actual.elementForwarding.contains a

/-- Speculatability ordering: `claimed` is no more speculatable than `actual`. -/
def specLe (claimed actual : Speculatability) : Bool :=
  match claimed, actual with
  | .never, _ => true
  | .conditional, .conditional | .conditional, .always => true
  | .recursive, .recursive | .recursive, .always => true
  | .always, .always => true
  | _, _ => false

end Essence
