module

public import Batteries.Data.List.Lemmas
public import Essence.Property
public import Essence.Environment
public import Essence.Flow.Routing
public import Essence.Flow.Invocation
public import Essence.Effects.Model
public import Essence.Term.Equality

/-! A declaration describes both primitives and reusable definitions. -/

@[expose] public section

namespace Essence

-- Nesting & Structural Placement
structure PlacementMech where
  hasParent         : Option (List OpName) := none
  hasAncestor       : Option (List OpName) := none
  isTerminator      : Bool := false
  returnLike        : Bool := false
  noTerminator      : Bool := false
  isolatedFromAbove : Bool := false
  deriving DecidableEq, Repr

-- Region & CFG Control/Data Flow
inductive RegionBranchPoint where
  | parent
  | regionTerm (regionIdx : Nat) (termOp? : Option OpName)
  deriving DecidableEq, Repr

inductive RegionBranchTarget where
  | regionEntry (regionIdx : Nat)
  | parentExit
  deriving DecidableEq, Repr

inductive CompatMode where
  | exact
  | compatShape
  deriving DecidableEq, Repr

structure RegionBranchEdge where
  src          : RegionBranchPoint
  dst          : RegionBranchTarget
  srcRangeVar  : VarId
  dstRangeVar  : VarId
  compatMode   : CompatMode := .exact
  deriving DecidableEq, Repr

structure InvocationBounds where
  lower : Nat := 0
  upper : Option Nat := none
  deriving DecidableEq, Repr

def InvocationBounds.isValid (b : InvocationBounds) : Bool :=
  match b.upper with
  | none   => true
  | some u => b.lower ≤ u

def InvocationBounds.add (a b : InvocationBounds) : InvocationBounds :=
  { lower := a.lower + b.lower
    upper := match a.upper, b.upper with
             | some x, some y => some (x + y)
             | _, _           => none }

def InvocationBounds.mul (a b : InvocationBounds) : InvocationBounds :=
  { lower := a.lower * b.lower
    upper := match a.upper, b.upper with
             | some x, some y => some (x * y)
             | _, _           => none }

structure FlowMech where
  routing                  : RegionRouting := .positional
  isRegionBranchTerminator : Bool := false
  regionBranches           : List RegionBranchEdge := []
  invocationBounds         : List InvocationBounds := []
  deriving DecidableEq, Repr

-- Symbol Scoping & Call Graph
inductive Visibility where
  | pub
  | priv
  | nested
  deriving DecidableEq, Repr

/-- A property read starts at a field of the current occurrence. Once
    hidden, it follows a bound term and cannot fall back to a caller key. -/
inductive FieldSource where
  | localKey
  | term (slot : VarId)
  | unavailable
  deriving DecidableEq, Repr

def FieldSource.map (f : VarId → VarId) : FieldSource → FieldSource
  | .term v => .term (f v)
  | other => other

def FieldSource.variables : FieldSource → List VarId
  | .term v => [v]
  | _ => []

structure SymbolUseSpec where
  /-- Property key used to resolve a reference on the actual node. -/
  propVar     : String
  source      : FieldSource := .localKey
  symName?    : Option (List String) := none
  sigVar?     : Option VarId := none
  expectedOp? : Option OpName := none
  expectedSig : Option TermConstraint := none
  /-- Retain the original call's arity independently of wrapper ports. -/
  expectedArity? : Option (Nat × Nat) := none
  /-- A pending lookup owned by an inner table cannot fall back to an outer one. -/
  scope?      : Option (List String) := none
  deriving DecidableEq, Repr

/-- One field carries an ordered family of annotations on a signature.
    The declaration specifies the value representing no annotation. -/
structure IndexedField where
  field   : VarId
  side    : PortSide
  neutral : Term
  deriving DecidableEq, Repr

structure CallableSpec where
  regionIdx      : Nat := 0
  fnTypePropVar? : Option VarId := none
  /-- Additional convention, independent of callability or registration. -/
  exactBody : Bool := false
  deriving DecidableEq, Repr

structure SymbolMech where
  isSymbolTable : Bool := false
  symbolDef?    : Option Visibility := none
  symbolNameVar : Option VarId := none
  symbolUses    : List SymbolUseSpec := []
  invocation?   : Option Invocation := none
  /-- Additional declaration. CallOpInterface alone does not require equal types. -/
  sameCallTypes : Bool := false
  /-- An SSA callee may carry a function type or some other representation. -/
  calleeTypeIsSignature : Bool := false
  callable?     : Option CallableSpec := none
  indexedFields : List IndexedField := []
  deriving DecidableEq, Repr

-- Variadic & Segment Layout
structure Subdivision where
  slot : Nat
  field : String
  deriving DecidableEq, Repr

structure SegmentMech where
  nestedOperandSegments      : Bool := false
  subdivisions : List Subdivision := []
  attrSizedOperandSegments   : Bool := false
  attrSizedResultSegments    : Bool := false
  attrSizedRegionSegments    : Bool := false
  attrSizedSuccessorSegments : Bool := false
  sameVariadicOperandSize    : Bool := false
  sameVariadicResultSize     : Bool := false
  /-- Grouping used by observed position selectors. -/
  observed?                  : Option (List Nat × List Nat) := none
  alignments                 : List (List (List Nat)) := []
  deriving DecidableEq, Repr

/-- A local equation on a finite tuple of variables. Each application
    reads earlier positions and appends all its results in order. -/
structure EquationSpec where
  inputs : List Nat
  outputs : List Nat
  count : Nat
  calls : List (List Nat)
  lhs : Nat
  rhs : Nat
  conditions : List (String × List Nat) := []
  deriving DecidableEq, Repr

-- Algebraic & Inference Properties
structure AlgebraicMech where
  /-- Native relation identities, independent of the exact type equality below. -/
  declaredRelations : List String := []
  equations : List EquationSpec := []
  sameOperandsAndResultType : Bool := false
  inferableResultSlots      : List Nat := []
  commutative               : Bool := false
  idempotent                : Bool := false
  constantLike              : Bool := false
  deriving DecidableEq, Repr

/-- Facts derived from a graph, independent of any interface registration. -/
structure CompositeFacts where
  trailingTypesEqual : Bool
  noExternalEffects : Bool
  allResultsInferable : Bool
  deriving DecidableEq, Repr

/-- Core Mid/High-Level MLIR OpInterface Metadata
    (`DestinationStyle`, `Bufferizable`, `ViewLike`, `OffsetSizeAndStride`,
     `LoopLike`, `Branch`, `InferShapedType`, `ValueBounds`, `DataLayout`). -/
structure InterfaceMech where
  /-- Qualified ODS interface and method names, independent of synthesis flags. -/
  models               : List InterfaceDecl := []
  isDestinationStyle   : Bool := false
  isBufferizable       : Bool := false
  isViewLike           : Bool := false
  isOffsetSizeStride   : Bool := false
  isLoopLike           : Bool := false
  isBranchOp           : Bool := false
  isInferShapedType    : Bool := false
  isValueBounds        : Bool := false
  isDataLayout         : Bool := false
  /-- For derived schemas the three synthesis flags are compatibility views. -/
  derivedFacts?        : Option CompositeFacts := none
  deriving DecidableEq, Repr

def InterfaceMech.withFacts (m : InterfaceMech) (facts : CompositeFacts) : InterfaceMech :=
  { m with derivedFacts? := some facts
           isDestinationStyle := facts.trailingTypesEqual
           isBufferizable := facts.noExternalEffects
           isInferShapedType := facts.allResultsInferable }

/-- Positive declaration evidence only. An external model can still supply
    an implementation when declaration evidence is missing. -/
def InterfaceMech.declarations (m : InterfaceMech) : List (String × Verdict) :=
  let evidence := fun (id : String) (legacy : Bool) =>
    let declared := if m.models.isEmpty then legacy else m.models.any (·.id == id)
    if m.derivedFacts?.isNone && declared then Verdict.accept else .unknown
  [("DestinationStyleOpInterface", evidence "mlir::DestinationStyleOpInterface" m.isDestinationStyle),
   ("BufferizableOpInterface", evidence "mlir::bufferization::BufferizableOpInterface" m.isBufferizable),
   ("InferShapedTypeOpInterface", evidence "mlir::InferShapedTypeOpInterface" m.isInferShapedType)]

/-- Declared views and derived facts available at an operation boundary. -/
structure Mechanisms where
  placement  : PlacementMech := {}
  flow       : FlowMech      := {}
  symbol     : SymbolMech    := {}
  effect     : EffectMech    := {}
  segment    : SegmentMech   := {}
  algebraic  : AlgebraicMech := {}
  interfaces : InterfaceMech := {}
  deriving DecidableEq, Repr

def Mechanisms.isPure (m : Mechanisms) : Bool := m.effect.isPure

/-- A class of values whose identity comes from its defining occurrence.
    A declaration grants permissions. It never registers a native trait. -/
structure ValueAccess where
  head : DialectName × CtorName
  produces : Bool
  consumes : Bool
  deriving DecidableEq, Repr

/-- Structural transfer and folding restrictions apply even without
    evidence about permission to produce or consume the value. -/
def ValueAccess.structural : ValueAccess := ⟨("builtin", "token"), true, true⟩

def ValueAccess.excluded (a : ValueAccess) := TermConstraint.outside [a.head]

structure OpSchema where
  dialect    : DialectName
  name       : OpName
  operands   : List PortSlot      := []
  results    : List PortSlot      := []
  properties : List PropertySlot  := []
  regions    : List RegionSlot    := []
  successors : List SuccessorSlot := []
  formula    : Formula            := Formula.empty
  mechanisms : Mechanisms         := {}
  dependencies : List EnvironmentUse := []
  valueAccess : List ValueAccess := []
  /-- Identity obligations inherited through a transparent definition.
      These do not grant production or consumption permission. -/
  protectedTypes : List (DialectName × CtorName) := []
  deriving DecidableEq, Repr

def OpSchema.originTypes (s : OpSchema) :=
  s.protectedTypes ++ s.valueAccess.filterMap fun a =>
    if a.produces || a.consumes then some a.head else none

def OpSchema.fullName (s : OpSchema) : String :=
  if s.dialect.isEmpty then s.name else s.dialect ++ "." ++ s.name

def PlacementMech.tests (p : PlacementMech) : List (PathTest String) :=
  (p.hasParent.toList.map (PathTest.mk true)) ++ (p.hasAncestor.toList.map (PathTest.mk false))

/-- The same context requirements feed formation, connection and replacement.
    A composite inherits them through its dependencies, with local scopes bound. -/
def OpSchema.requirements (s : OpSchema) : List EnvironmentUse :=
  s.dependencies ++ s.mechanisms.placement.tests.map fun q => .owner s.fullName q []

/-- Register only explicitly selected declarations, never synthesized flags. -/
def UseEnvironment.registerSchema (env : UseEnvironment) (s : OpSchema) : UseEnvironment :=
  let reg := s.mechanisms.interfaces.models.foldl
    (fun r m => r.registerExtension s.dialect s.name (.declared, m)) env.interfaces
  { env with interfaces := reg }

abbrev SignatureDomains := List TermConstraint × List TermConstraint

/-- A type observation uses a flat position, as in the correspondence
    between the element boundaries of two signatures. -/
abbrev TypePin := PortRef × TermConstraint

end Essence
