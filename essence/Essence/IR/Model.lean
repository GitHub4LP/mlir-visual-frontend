module

public import Batteries.Data.List.Lemmas
public import Essence.Property
public import Essence.Verdict
public import Essence.Environment
public import Essence.Flow.Routing
public import Essence.Flow.Invocation
public import Essence.Effects.Exposure
public import Essence.Term.Equality

/-! Declarations, ordered bindings and the nested graph types.
    The same schema describes primitives and derived definitions. -/

@[expose] public section

namespace Essence

abbrev OpName    := String
abbrev ValueId   := String
abbrev NodeId    := String
abbrev BlockId   := String
abbrev RegionId  := String
abbrev Resource  := String

-- ============================================================================
-- 1. Op Signature Slots (Operands, Results, Properties, Regions, Successors)
-- ============================================================================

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

-- ============================================================================
-- 2. Orthogonal Mechanism Families (Unified Traits + Interfaces)
-- ============================================================================

-- Family 1: Nesting & Structural Placement
structure PlacementMech where
  hasParent         : Option (List OpName) := none
  hasAncestor       : Option (List OpName) := none
  isTerminator      : Bool := false
  returnLike        : Bool := false
  noTerminator      : Bool := false
  isolatedFromAbove : Bool := false
  deriving DecidableEq, Repr

-- Family 2: Region & CFG Control/Data Flow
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

-- Family 3: Symbol Scoping & Call Graph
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

/-- Side of a composite boundary: inputs (operands) vs outputs (results). -/
inductive PortSide where
  | input
  | output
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

-- Family 4: Resource-Scoped Effects, Aliasing & Speculatability
inductive EffectKind where
  | read | write | alloc | free
  deriving DecidableEq, Repr

inductive EffectTarget where
  | operandSlot (idx : Nat)
  | resultSlot  (idx : Nat)
  | val         (v : ValueId)
  | symRef      (path : List String)
  | global
  | supported (e : Exposure)
  | through (possible certain : List ValueId)
  deriving DecidableEq, Repr

def EffectTarget.isThrough : EffectTarget → Bool
  | .through .. => true
  | _ => false

structure EffectInstance where
  kind     : EffectKind
  resource : Resource := "DefaultResource"
  target   : EffectTarget := .global
  deriving DecidableEq, Repr

inductive EffectSet where
  | known   (effects : List EffectInstance)
  | unknown
  deriving DecidableEq, Repr

namespace EffectSet

def empty : EffectSet := .known []

def union : EffectSet → EffectSet → EffectSet
  | .unknown, _ => .unknown
  | _, .unknown => .unknown
  | .known a, .known b => .known (a ++ b.filter (fun x => !a.contains x))

def isEmpty : EffectSet → Bool
  | .known [] => true
  | _         => false

theorem union_unknown_left (e : EffectSet) : union .unknown e = .unknown := rfl

theorem union_unknown_right (e : EffectSet) : union e .unknown = .unknown := by
  cases e <;> rfl

theorem union_known_subset_left {a b : List EffectInstance} {x : EffectInstance}
    (hx : x ∈ a) :
    ∀ es, union (.known a) (.known b) = .known es → x ∈ es := by
  intro es h
  simp only [union, EffectSet.known.injEq] at h
  subst h
  exact List.mem_append_left _ hx

theorem union_known_subset_right {a b : List EffectInstance} {x : EffectInstance}
    (hx : x ∈ b) :
    ∀ es, union (.known a) (.known b) = .known es → x ∈ es := by
  intro es h
  simp only [union, EffectSet.known.injEq] at h
  subst h
  by_cases ha : x ∈ a
  · exact List.mem_append_left _ ha
  · apply List.mem_append_right
    simp only [List.mem_filter, Bool.not_eq_true']
    refine ⟨hx, ?_⟩
    cases hc : a.contains x
    · rfl
    · exfalso; exact ha (List.contains_iff_mem.mp hc)

end EffectSet

inductive Speculatability where
  | always
  | conditional
  | recursive
  | never
  deriving DecidableEq, Repr

namespace Speculatability

/-- Conservative meet over resolved speculatability (`always > conditional > never`). -/
def meet : Speculatability → Speculatability → Speculatability
  | .always, s          => s
  | s, .always          => s
  | .never, _           => .never
  | _, .never           => .never
  | .conditional, _     => .conditional
  | _, .conditional     => .conditional
  | .recursive, .recursive => .recursive

theorem meet_comm (a b : Speculatability) : meet a b = meet b a := by
  cases a <;> cases b <;> rfl

theorem meet_always_left (s : Speculatability) : meet .always s = s := by
  cases s <;> rfl

theorem meet_never_left (s : Speculatability) : meet .never s = .never := by
  cases s <;> rfl

theorem meet_eq_always_iff (a b : Speculatability) :
    meet a b = .always ↔ a = .always ∧ b = .always := by
  cases a <;> cases b <;> simp [meet]

end Speculatability

structure AliasingEdge where
  resultSlot  : Nat
  operandSlot : Nat
  deriving DecidableEq, Repr

/-- For a fixed partition, the ordinary slot relations can be specialized to
    individual values in operand and result order. -/
structure ElementBindings where
  operands : List Nat
  results : List Nat
  aliasing : List AliasingEdge
  forwarding : List AliasingEdge
  deriving DecidableEq, Repr

structure EffectMech where
  effects                : EffectSet := .unknown
  recursiveMemoryEffects : Bool := false
  aliasing               : List AliasingEdge := []
  /-- Single results bound directly to an input SSA value, a subset of aliasing. -/
  forwarding             : List AliasingEdge := []
  elements               : Option ElementBindings := none
  speculatability        : Speculatability := .never
  deriving DecidableEq, Repr

def EffectMech.isPure (e : EffectMech) : Bool :=
  e.effects.isEmpty && e.speculatability == .always

-- Family 5: Variadic & Segment Layout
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

-- Family 6: Algebraic & Inference Properties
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

/-- Family 7: Core Mid/High-Level MLIR OpInterface Metadata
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

/-- Unified 7-family mechanism bundle (replaces C++ Traits + Interfaces). -/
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

-- ============================================================================
-- 3. Unified OpSchema & Nested IR (`Op = ⟨Schema, Impl?⟩`)
-- ============================================================================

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

mutual
structure IRNode where
  id               : NodeId
  schema           : OpSchema
  operandVals      : List (List ValueId)               := []
  resultVals       : List (List ValueId)               := []
  propTerms        : List (String × Option Term)       := []
  /-- Storage types for properties whose term carries just the payload. -/
  propTypes        : List (String × Term)              := []
  /-- Converted callable slots awaiting concrete type evidence. -/
  signatureDomains? : Option SignatureDomains := none
  regions          : List IRRegion                     := []
  successors       : List (BlockId × SuccessorArgs)     := []
  discardableAttrs : List (String × Term)              := []
  /-- Stable layout binding supplied by the host, independent of hygienic SSA names. -/
  layoutScope?     : Option String := none
  deriving Repr

structure IRBlock where
  id    : BlockId
  args  : List ValueId := []
  nodes : List IRNode  := []
  deriving Repr

structure IRRegion where
  id     : RegionId
  kind   : RegionKind := .ssaCFG
  blocks : List IRBlock := []
  deriving Repr
end

@[simp] theorem IRRegion.sizeOf_blocks_lt (r : IRRegion) : sizeOf r.blocks < sizeOf r := by
  cases r; simp; omega

@[simp] theorem IRBlock.sizeOf_nodes_lt (b : IRBlock) : sizeOf b.nodes < sizeOf b := by
  cases b; simp; omega

@[simp] theorem IRNode.sizeOf_regions_lt (n : IRNode) : sizeOf n.regions < sizeOf n := by
  cases n; simp; omega

/-- Boundary port reference identified by side and zero-based slot position. -/
structure PortRef where
  side  : PortSide
  index : Nat
  deriving DecidableEq, Repr

/-- A type observation uses a flat position, as in the correspondence
    between the element boundaries of two signatures. -/
abbrev TypePin := PortRef × TermConstraint

/-- Explicit boundary interface of a composite Op. -/
structure CompositeBoundary where
  environment   : UseEnvironment := {}
  /-- Optional type evidence for concrete invocations. Generic signatures leave it empty. -/
  typePins      : List TypePin := []
  operands      : List (PortSlot × List ValueId)   := []
  results       : List (PortSlot × List ValueId)   := []
  properties    : List (PropertySlot × Option (NodeId × String)) := []
  regions       : List (RegionSlot × Option RegionId) := []
  successors    : List SuccessorSlot               := []
  /-- Exported index ↦ (owner node, declared successor slot name). -/
  successorBindings : List (Nat × NodeId × String) := []
  isSymbolTable : Bool                             := false
  symbolDef?    : Option (Visibility × String)     := none
  regionKind    : RegionKind                       := .ssaCFG
  enclosingOp?  : Option OpName                    := none
  /-- A retained owner binds the body. A placement supplied by a client stays free. -/
  bindsOwner    : Bool                             := false
  /-- The operation with its body removed. Its fields survive reattachment. -/
  owner?        : Option IRNode                    := none
  deriving Repr

structure CompositeDef where
  dialect  : DialectName
  name     : OpName
  boundary : CompositeBoundary
  body     : IRRegion
  deriving Repr

/-- Exact isomorphism: native Ops (`impl? = none`) and composite Ops (`impl? = some c`)
    share the exact same `OpSchema`. -/
structure OpDef where
  schema : OpSchema
  impl?  : Option CompositeDef := none
  deriving Repr

end Essence
