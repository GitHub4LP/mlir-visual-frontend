module

public import Essence.Term.Variable

/-! Identities, ordered slots and the layout of a successor's arguments. -/

@[expose] public section

namespace Essence

abbrev OpName    := String
abbrev ValueId   := String
abbrev NodeId    := String
abbrev BlockId   := String
abbrev RegionId  := String

inductive RegionKind where
  | ssaCFG
  | graphRegion
  deriving DecidableEq, Repr

inductive PortVariadicity where
  | single
  | optional
  | variadic
  deriving DecidableEq, Repr

def PortVariadicity.validCount : PortVariadicity → Nat → Bool
  | .single,   n => n == 1
  | .optional, n => n ≤ 1
  | .variadic, _ => true

structure PortSlot where
  name        : String
  variadicity : PortVariadicity := .single
  rangeVar    : VarId
  elemVar?    : Option VarId := none   -- convenience single-element TermVar when variadicity = single
  deriving DecidableEq, Repr

structure RegionSlot where
  name               : String
  variadicity        : PortVariadicity := .single
  kind               : RegionKind := .ssaCFG
  singleBlock        : Bool := false
  implicitTerminator : Option OpName := none
  entryArgRange      : VarId
  yieldedRange       : VarId
  deriving DecidableEq, Repr

structure SuccessorSlot where
  name        : String
  variadicity : PortVariadicity := .single
  /-- Types of explicitly forwarded operands, excluding any produced prefix. -/
  argRange    : VarId
  deriving DecidableEq, Repr

/-- Side of a composite boundary: inputs (operands) vs outputs (results). -/
inductive PortSide where
  | input
  | output
  deriving DecidableEq, Repr

/-- Boundary port reference identified by side and zero-based slot position. -/
structure PortRef where
  side  : PortSide
  index : Nat
  deriving DecidableEq, Repr

/-- A native branch may produce a prefix itself. Only explicit forwarding
    supplies SSA identities, and only the default type rule implies equality. -/
inductive SuccessorMode where
  | exact | compatible | unresolved
  deriving DecidableEq, Repr

structure SuccessorArgs where
  values : List ValueId := []
  produced : Nat := 0
  mode : SuccessorMode := .exact
  /-- Start in the flattened operand list, when supplied by the interface. -/
  operandStart? : Option Nat := none
  deriving DecidableEq, Repr

def SuccessorArgs.map (s : SuccessorArgs) (f : ValueId → ValueId) : SuccessorArgs :=
  { s with values := s.values.map f }

def SuccessorArgs.fits (s : SuccessorArgs) (arity : Nat) : Bool :=
  s.mode == .unresolved || s.produced + s.values.length == arity

end Essence
