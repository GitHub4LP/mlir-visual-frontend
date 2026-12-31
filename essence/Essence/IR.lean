module

public import Batteries.Data.List.Lemmas
public import Essence.Term
public import Essence.Property
public import Essence.Verdict
public import Essence.Environment
public import Essence.Flow.Routing
public import Essence.Effects.Exposure

public section

/-!
# MLIR Essence Metamodel — Complete IR Ontology, Mechanism Families & Interaction Laws (`Essence.IR`)

Formalization of `spec/mlir-essence-v1.md` §3.
Zero external dependencies beyond `Essence.Term`, 0 `sorry`, 0 warnings.

Covers:
- All 6 Op slots (`operands`, `results`, `properties`, `discardableAttrs`, `regions`, `successors`);
- Orthogonal Mechanism families (unified Traits + Interfaces: Placement, Flow, Symbol, Effect, Segment, Algebraic, Interfaces);
- Full nested IR (`IRNode`, `IRBlock`, `IRRegion` with `ssaCFG | graphRegion`);
- Exact isomorphism `OpDef = ⟨OpSchema, Option CompositeDef⟩`;
- Executable + formalized rules for all 8 cross-mechanism interaction laws (L1–L8):
  - L1: `SSACFG` dominance, entry-block 0-predecessor, `IsolatedFromAbove` & free captures;
  - L2: `Properties` vs `Discardable Attrs` dependent constraint binding;
  - L3: Variadic/optional ports & `AttrSized*Segments` / `SameVariadic*Size`;
  - L4: CFG `Successors`, terminators, `RegionBranch` flow & `RegionBranchTerminator` invariants;
  - L5: `SymbolTable` uniqueness, visibility (`pub | priv | nested`), non-dominance resolution;
  - L6: Resource-scoped `MemoryEffect`, `RecursiveMemoryEffect`, aliasing escape closure,
        local `Alloc` elimination, `Speculatability` lattice, and `Pure = NoMemoryEffect ∧ AlwaysSpeculatable`;
  - L7: Symbolic dims & `AffineMap`/`IntegerSet` terms;
  - L8: Recursive graph constraint instantiation (`graphFormula`) for multi-level composite nesting.
-/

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

structure SymbolUseSpec where
  propVar     : VarId
  symName?    : Option (List String) := none
  sigVar?     : Option VarId := none
  expectedOp? : Option OpName := none
  expectedSig : Option TermConstraint := none
  /-- A pending lookup owned by an inner table cannot fall back to an outer one. -/
  scope?      : Option (List String) := none
  deriving DecidableEq, Repr

structure CallableSpec where
  regionIdx      : Nat := 0
  fnTypePropVar? : Option VarId := none
  deriving DecidableEq, Repr

structure SymbolMech where
  isSymbolTable : Bool := false
  symbolDef?    : Option Visibility := none
  symbolNameVar : Option VarId := none
  symbolUses    : List SymbolUseSpec := []
  callable?     : Option CallableSpec := none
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

@[expose] def union : EffectSet → EffectSet → EffectSet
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
structure SegmentMech where
  nestedOperandSegments      : Bool := false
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

-- Family 6: Algebraic & Inference Properties
structure AlgebraicMech where
  /-- Native relation identities, independent of the exact type equality below. -/
  declaredRelations : List String := []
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
  deriving DecidableEq, Repr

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
  deriving Repr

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

/-- Explicit boundary interface of a composite Op. -/
structure CompositeBoundary where
  environment   : UseEnvironment := {}
  /-- Optional type evidence for concrete invocations. Generic signatures leave it empty. -/
  inputTypes    : List (ValueId × Term) := []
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

-- ============================================================================
-- 4. L1–L6 Executable Well-Formedness Checkers & Structural Laws
-- ============================================================================

-- ---- L1: Dominance, Entry-Block 0 Predecessors, Isolation & Free Captures ----

def blockTerminator? (b : IRBlock) : Option IRNode := b.nodes.getLast?

def blockSuccIds (b : IRBlock) : List BlockId :=
  match blockTerminator? b with
  | none   => []
  | some t => t.successors.map Prod.fst

def blockPreds (r : IRRegion) (bid : BlockId) : List BlockId :=
  (r.blocks.filter fun b => (blockSuccIds b).contains bid).map (·.id)

/-- L1(a): Entry block of an `ssaCFG` region must have 0 CFG predecessors. -/
def entryBlockHasNoPreds (r : IRRegion) : Bool :=
  match r.blocks with
  | []       => true
  | entry :: _ => (blockPreds r entry.id).isEmpty

def lookupDom (doms : List (BlockId × List BlockId)) (b : BlockId) : List BlockId :=
  match doms.find? (fun p => p.1 == b) with
  | some (_, ds) => ds
  | none => []

def domStep (r : IRRegion) (entryId : BlockId)
    (doms : List (BlockId × List BlockId)) : List (BlockId × List BlockId) :=
  r.blocks.map fun b =>
    if b.id == entryId then
      (b.id, [entryId])
    else
      let ps := blockPreds r b.id
      match ps with
      -- The empty predecessor intersection is top. A dead predecessor must
      -- not remove dominators from a reachable join.
      | [] => (b.id, r.blocks.map (·.id))
      | p0 :: prest =>
          let common := prest.foldl (fun acc p => acc ∩ lookupDom doms p) (lookupDom doms p0)
          (b.id, [b.id] ∪ common)

/-- Iterative dataflow dominator fixed-point loop (`k` steps of `domStep`). -/
def domIter (r : IRRegion) (entryId : BlockId) :
    Nat → List (BlockId × List BlockId) → List (BlockId × List BlockId)
  | 0, d     => d
  | n + 1, d => domIter r entryId n (domStep r entryId d)

/-- Iterative dataflow dominator map (bounded by `|blocks| + 1` iterations). -/
def computeDominators (r : IRRegion) : List (BlockId × List BlockId) :=
  match r.blocks with
  | [] => []
  | entry :: _ =>
      let allIds := r.blocks.map (·.id)
      let init := r.blocks.map fun b =>
        (b.id, if b.id == entry.id then [entry.id] else allIds)
      domIter r entry.id (r.blocks.length + 1) init

def blockDominates (doms : List (BlockId × List BlockId)) (a b : BlockId) : Bool :=
  (lookupDom doms b).contains a

def nodeAllOperands (n : IRNode) : List ValueId :=
  n.operandVals.flatten ++ (n.successors.map (·.2.values)).flatten

def nodeAllResults (n : IRNode) : List ValueId :=
  n.resultVals.flatten

mutual
def regionAllDefined (r : IRRegion) : List ValueId :=
  blocksAllDefined r.blocks
termination_by sizeOf r

def blocksAllDefined : List IRBlock → List ValueId
  | [] => []
  | ⟨_, args, nodes⟩ :: bs => args ++ nodesAllDefined nodes ++ blocksAllDefined bs
termination_by bs => sizeOf bs

def nodesAllDefined : List IRNode → List ValueId
  | [] => []
  | n :: ns =>
      have := n.sizeOf_regions_lt
      nodeAllResults n ++ regionsAllDefined n.regions ++ nodesAllDefined ns
termination_by ns => sizeOf ns

def regionsAllDefined : List IRRegion → List ValueId
  | [] => []
  | r :: rs => regionAllDefined r ++ regionsAllDefined rs
termination_by rs => sizeOf rs
end

def regionTopLevelDefined (r : IRRegion) : List ValueId :=
  r.blocks.foldl (fun acc b =>
    acc ++ b.args ++ b.nodes.foldl (fun a2 n => a2 ++ nodeAllResults n) []) []

mutual
/-- Collect all SSA values referenced inside `r` that are NOT defined in `r` or in `inScope`. -/
def collectFreeCapturesRegion (inScope : List ValueId) (r : IRRegion) : List ValueId :=
  let locallyDef := inScope ++ regionTopLevelDefined r
  collectFreeCapturesBlocks locallyDef r.blocks
termination_by sizeOf r

def collectFreeCapturesBlocks (inScope : List ValueId) : List IRBlock → List ValueId
  | [] => []
  | ⟨_, _, nodes⟩ :: bs =>
      collectFreeCapturesNodes inScope nodes ++ collectFreeCapturesBlocks inScope bs
termination_by bs => sizeOf bs

def collectFreeCapturesNodes (inScope : List ValueId) : List IRNode → List ValueId
  | [] => []
  | n :: ns =>
      have := n.sizeOf_regions_lt
      let directFree := (nodeAllOperands n).filter (fun v => !inScope.contains v)
      let childScope := if n.schema.mechanisms.placement.isolatedFromAbove then [] else inScope
      let childFree := collectFreeCapturesRegions childScope n.regions
      (directFree ∪ childFree) ∪ collectFreeCapturesNodes inScope ns
termination_by ns => sizeOf ns

def collectFreeCapturesRegions (inScope : List ValueId) : List IRRegion → List ValueId
  | [] => []
  | r :: rs =>
      collectFreeCapturesRegion inScope r ∪ collectFreeCapturesRegions inScope rs
termination_by rs => sizeOf rs
end

/-- Helper for `findDefInRegion`: locate value `v` among block `bid`'s nodes starting at `idx`. -/
def findDefInBlockNodes (bid : BlockId) (v : ValueId) : Nat → List IRNode → Option (BlockId × Option Nat)
  | _, [] => none
  | idx, n :: ns =>
      if (nodeAllResults n).contains v then some (bid, some idx)
      else findDefInBlockNodes bid v (idx + 1) ns

/-- Value-definition position inside a single region: `(blockId, opIndex?)` where `none` = block arg. -/
def findDefInRegion (r : IRRegion) (v : ValueId) : Option (BlockId × Option Nat) :=
  r.blocks.findSome? fun b =>
    if b.args.contains v then some (b.id, none)
    else findDefInBlockNodes b.id v 0 b.nodes

-- L1(b)-(c): Check intra-region dominance & `IsolatedFromAbove` capture legality.
mutual
def checkRegionWF_L1 (outerInScope : List ValueId) (r : IRRegion) : Bool :=
  match r.kind with
  | .graphRegion =>
      let localScope := outerInScope ++ regionTopLevelDefined r
      checkBlocksChildrenL1 localScope r.blocks
  | .ssaCFG =>
      entryBlockHasNoPreds r &&
      let doms := computeDominators r
      checkBlocksDominanceL1 outerInScope r doms r.blocks
termination_by sizeOf r

def checkBlocksChildrenL1 (inScope : List ValueId) : List IRBlock → Bool
  | [] => true
  | ⟨_, _, nodes⟩ :: bs =>
      checkNodesChildrenL1 inScope nodes && checkBlocksChildrenL1 inScope bs
termination_by bs => sizeOf bs

def checkNodesChildrenL1 (inScope : List ValueId) : List IRNode → Bool
  | [] => true
  | n :: ns =>
      have := n.sizeOf_regions_lt
      let childScope := if n.schema.mechanisms.placement.isolatedFromAbove then [] else inScope
      let directOk := (nodeAllOperands n).all (fun v => inScope.contains v)
      directOk && checkRegionsWF_L1 childScope n.regions && checkNodesChildrenL1 inScope ns
termination_by ns => sizeOf ns

def checkBlocksDominanceL1 (outerInScope : List ValueId) (r : IRRegion)
    (doms : List (BlockId × List BlockId)) : List IRBlock → Bool
  | [] => true
  | ⟨bid, args, nodes⟩ :: bs =>
      checkNodesDominanceL1 outerInScope r doms bid 0 (outerInScope ++ args) nodes &&
      checkBlocksDominanceL1 outerInScope r doms bs
termination_by bs => sizeOf bs

def checkNodesDominanceL1 (outerInScope : List ValueId) (r : IRRegion)
    (doms : List (BlockId × List BlockId)) (bid : BlockId) (idx : Nat)
    (blockSoFar : List ValueId) : List IRNode → Bool
  | [] => true
  | n :: ns =>
      have := n.sizeOf_regions_lt
      let domOk (v : ValueId) : Bool :=
        if blockSoFar.contains v then true
        else
          match findDefInRegion r v with
          | none => false
          | some (defBid, _) => defBid != bid && blockDominates doms defBid bid
      let opsOk := (nodeAllOperands n).all domOk
      let childScope :=
        if n.schema.mechanisms.placement.isolatedFromAbove then []
        else
          let domBlockDefs :=
            r.blocks.foldl (fun acc b2 =>
              if b2.id != bid && blockDominates doms b2.id bid then
                acc ++ b2.args ++ b2.nodes.foldl (fun a2 m => a2 ++ nodeAllResults m) []
              else acc) []
          blockSoFar ++ domBlockDefs
      opsOk &&
      checkRegionsWF_L1 childScope n.regions &&
      checkNodesDominanceL1 outerInScope r doms bid (idx + 1) (blockSoFar ++ nodeAllResults n) ns
termination_by ns => sizeOf ns

def checkRegionsWF_L1 (inScope : List ValueId) : List IRRegion → Bool
  | [] => true
  | r :: rs => checkRegionWF_L1 inScope r && checkRegionsWF_L1 inScope rs
termination_by rs => sizeOf rs
end

-- ---- L3: Variadic Port, Region & Segment Layout Consistency ----

def checkNodeRegionSlots_L3 (n : IRNode) : Bool :=
  let hasVariadicReg := n.schema.regions.any fun rs => rs.variadicity == .variadic
  let fixedCount := (n.schema.regions.filter fun rs => rs.variadicity == .single).length
  let regCountOk :=
    if n.schema.regions.isEmpty then n.regions.isEmpty
    else if hasVariadicReg then n.regions.length ≥ fixedCount
    else n.regions.length == n.schema.regions.length
  let singleBlkOk :=
    (n.schema.regions.zip n.regions).all fun (rslot, reg) =>
      !rslot.singleBlock || reg.blocks.length ≤ 1
  regCountOk && singleBlkOk

def checkNodeSegments_L3 (n : IRNode) : Bool :=
  let opOk := n.operandVals.length == n.schema.operands.length &&
    (n.schema.operands.zip n.operandVals).all (fun (slot, vals) => slot.variadicity.validCount vals.length)
  let resOk := n.resultVals.length == n.schema.results.length &&
    (n.schema.results.zip n.resultVals).all (fun (slot, vals) => slot.variadicity.validCount vals.length)
  let sameVarOp :=
    if n.schema.mechanisms.segment.sameVariadicOperandSize then
      let varLens := (n.schema.operands.zip n.operandVals).filterMap fun (s, vs) =>
        if s.variadicity == .variadic then some vs.length else none
      match varLens with
      | [] => true
      | l0 :: ls => ls.all (· == l0)
    else true
  let sameVarRes :=
    if n.schema.mechanisms.segment.sameVariadicResultSize then
      let varLens := (n.schema.results.zip n.resultVals).filterMap fun (s, vs) =>
        if s.variadicity == .variadic then some vs.length else none
      match varLens with
      | [] => true
      | l0 :: ls => ls.all (· == l0)
    else true
  opOk && resOk && sameVarOp && sameVarRes

mutual
/-- Deep recursive L3 check across a region and all nested child regions. -/
def checkRegionSegments_L3_deep (r : IRRegion) : Bool :=
  checkBlocksSegments_L3_deep r.blocks
termination_by sizeOf r

def checkBlocksSegments_L3_deep : List IRBlock → Bool
  | [] => true
  | ⟨_, _, nodes⟩ :: bs => checkNodesSegments_L3_deep nodes && checkBlocksSegments_L3_deep bs
termination_by bs => sizeOf bs

def checkNodesSegments_L3_deep : List IRNode → Bool
  | [] => true
  | n :: ns =>
      have := n.sizeOf_regions_lt
      checkNodeSegments_L3 n && checkNodeRegionSlots_L3 n &&
      checkRegionsSegments_L3_deep n.regions && checkNodesSegments_L3_deep ns
termination_by ns => sizeOf ns

def checkRegionsSegments_L3_deep : List IRRegion → Bool
  | [] => true
  | r :: rs => checkRegionSegments_L3_deep r && checkRegionsSegments_L3_deep rs
termination_by rs => sizeOf rs
end

-- ---- Placement: Recursive `hasParent` & `hasAncestor` Structural Nesting ----

/-- The structural pass knows a prefix. Only a complete use site can refute
    a missing outer match. The full judgment is in the context requirements. -/
def checkNodePlacement (parent? : Option OpName) (ancestors : List OpName) (n : IRNode) : Bool :=
  n.schema.mechanisms.placement.tests.all fun q =>
    q.check (if q.first then parent?.toList else ancestors) false != .reject

mutual
/-- Deep recursive Placement (`HasParent` / `HasAncestor`) check across all nested regions. -/
def checkRegionPlacement_deep (parent? : Option OpName) (ancestors : List OpName) (r : IRRegion) : Bool :=
  checkBlocksPlacement_deep parent? ancestors r.blocks
termination_by sizeOf r

def checkBlocksPlacement_deep (parent? : Option OpName) (ancestors : List OpName) : List IRBlock → Bool
  | [] => true
  | ⟨_, _, nodes⟩ :: bs =>
      checkNodesPlacement_deep parent? ancestors nodes &&
      checkBlocksPlacement_deep parent? ancestors bs
termination_by bs => sizeOf bs

def checkNodesPlacement_deep (parent? : Option OpName) (ancestors : List OpName) : List IRNode → Bool
  | [] => true
  | n :: ns =>
      have := n.sizeOf_regions_lt
      let fn := n.schema.fullName
      checkNodePlacement parent? ancestors n &&
      checkRegionsPlacement_deep (some fn) (fn :: ancestors) n.regions &&
      checkNodesPlacement_deep parent? ancestors ns
termination_by ns => sizeOf ns

def checkRegionsPlacement_deep (parent? : Option OpName) (ancestors : List OpName) : List IRRegion → Bool
  | [] => true
  | r :: rs =>
      checkRegionPlacement_deep parent? ancestors r &&
      checkRegionsPlacement_deep parent? ancestors rs
termination_by rs => sizeOf rs
end

-- ---- L4: Terminator, Mid-Block Terminator, Successor Arity & RegionBranchTerminator ----

def checkRegionBranchTerminator_L4 (n : IRNode) : Bool :=
  if n.schema.mechanisms.flow.isRegionBranchTerminator then
    n.schema.mechanisms.placement.isTerminator &&
    n.resultVals.flatten.isEmpty &&
    n.successors.isEmpty
  else true

def checkBlockSuccessors_L4 (r : IRRegion) (last : IRNode) : Bool :=
  last.successors.all fun (targetBid, passArgs) =>
    match r.blocks.find? (fun b => b.id == targetBid) with
    | none => false
    | some targetBlk => passArgs.fits targetBlk.args.length

def checkNoMidBlockTerminators_L4 : List IRNode → Bool
  | [] => true
  | [_] => true
  | n :: ns => !n.schema.mechanisms.placement.isTerminator && checkNoMidBlockTerminators_L4 ns

def checkRegionTerminators_L4 (noTermAllowed : Bool) (r : IRRegion) : Bool :=
  match r.kind with
  | .graphRegion => true
  | .ssaCFG =>
      r.blocks.all fun b =>
        checkNoMidBlockTerminators_L4 b.nodes &&
        match b.nodes.getLast? with
        | none => noTermAllowed
        | some last =>
            (noTermAllowed || last.schema.mechanisms.placement.isTerminator) &&
            checkRegionBranchTerminator_L4 last &&
            checkBlockSuccessors_L4 r last

mutual
/-- Deep recursive L4 check across a region and all nested child regions. -/
def checkRegionTerminators_L4_deep (noTermAllowed : Bool) (r : IRRegion) : Bool :=
  checkRegionTerminators_L4 noTermAllowed r && checkBlocksTermChildren_L4 r.blocks
termination_by sizeOf r

def checkBlocksTermChildren_L4 : List IRBlock → Bool
  | [] => true
  | ⟨_, _, nodes⟩ :: bs => checkNodesTermChildren_L4 nodes && checkBlocksTermChildren_L4 bs
termination_by bs => sizeOf bs

def checkNodesTermChildren_L4 : List IRNode → Bool
  | [] => true
  | n :: ns =>
      have := n.sizeOf_regions_lt
      let childNoTerm := n.schema.mechanisms.placement.noTerminator
      checkRegionsTermChildren_L4 childNoTerm n.regions && checkNodesTermChildren_L4 ns
termination_by ns => sizeOf ns

def checkRegionsTermChildren_L4 (noTerm : Bool) : List IRRegion → Bool
  | [] => true
  | r :: rs =>
      checkRegionTerminators_L4_deep (noTerm || r.kind == .graphRegion) r &&
      checkRegionsTermChildren_L4 noTerm rs
termination_by rs => sizeOf rs
end

-- ---- L5: SymbolTable Uniqueness & Visibility-Aware Resolution ----

structure SymbolEntry where
  name   : String
  vis    : Visibility
  opName : OpName
  fnSig? : Option Term := none
  signatureDomains? : Option SignatureDomains := none
  deriving Repr

def extractNodeSymbolDef? (n : IRNode) : Option SymbolEntry :=
  match n.schema.mechanisms.symbol.symbolDef? with
  | none => none
  | some vis =>
      let symName :=
        match n.propTerms.find? (fun p => p.1 == "sym_name") with
        | some (_, some (.atom (.str s))) => s
        | _ => n.id
      let fnSig? :=
        match n.propTerms.find? (fun p => p.1 == "function_type") with
        | some (_, t?) => t?
        | none => none
      some { name := symName, vis := vis, opName := n.schema.fullName, fnSig?,
             signatureDomains? := n.signatureDomains? }

def collectSymbolTableEntries (r : IRRegion) : List SymbolEntry :=
  r.blocks.foldl (fun acc b =>
    acc ++ b.nodes.filterMap extractNodeSymbolDef?) []

def hasNoDupStrings : List String → Bool
  | [] => true
  | x :: xs => !xs.contains x && hasNoDupStrings xs

def checkSymbolTableUnique_L5 (r : IRRegion) : Bool :=
  hasNoDupStrings ((collectSymbolTableEntries r).map (·.name))

/-- Visibility check when looking up `name` in table `entries`:
    `isLocalTable = true` allows all visibilities;
    `isLocalTable = false` (external lookup) hides `priv` symbols! -/
def lookupSymbolInTable (entries : List SymbolEntry) (name : String) (isLocalTable : Bool) :
    Option SymbolEntry :=
  match entries.find? (fun e => e.name == name) with
  | none => none
  | some e =>
      match e.vis with
      | .pub    => some e
      | .nested => some e
      | .priv   => if isLocalTable then some e else none

theorem lookupSymbol_private_hidden_outside (entries : List SymbolEntry) (name : String)
    (e : SymbolEntry) (hfind : entries.find? (fun x => x.name == name) = some e)
    (hpriv : e.vis = .priv) :
    lookupSymbolInTable entries name false = none := by
  simp [lookupSymbolInTable, hfind, hpriv]

theorem lookupSymbol_public_visible_anywhere (entries : List SymbolEntry) (name : String)
    (e : SymbolEntry) (hfind : entries.find? (fun x => x.name == name) = some e)
    (hpub : e.vis = .pub) (loc : Bool) :
    lookupSymbolInTable entries name loc = some e := by
  simp [lookupSymbolInTable, hfind, hpub]

def IRNode.definesTable (name : String) (isLocal : Bool) (n : IRNode) : Bool :=
  if n.schema.mechanisms.symbol.isSymbolTable then
    match extractNodeSymbolDef? n with
    | some e =>
        e.name == name &&
        (match e.vis with
         | .priv => isLocal
         | .pub | .nested => true)
    | none => false
  else false

/-- Find a nested `SymbolTable` child node defining symbol `name` inside region `r`,
    respecting MLIR visibility (`priv` hidden when `isLocal = false`). -/
def findNestedSymbolTableNode? (r : IRRegion) (name : String) (isLocal : Bool) : Option IRNode :=
  r.blocks.findSome? fun b =>
    b.nodes.find? (IRNode.definesTable name isLocal)

/-- L5: Multi-level nested symbol-path resolution (`@mod::@sub::@fn`).
    Top-level lookup uses `isLocal = true`; crossing into a nested `SymbolTable`
    switches to `isLocal = false` so nested `priv` symbols stay strictly hidden! -/
def lookupSymbolPath (r : IRRegion) : List String → Bool → Option SymbolEntry
  | [], _ => none
  | [name], isLocal => lookupSymbolInTable (collectSymbolTableEntries r) name isLocal
  | head :: tail, isLocal =>
      match findNestedSymbolTableNode? r head isLocal with
      | none => none
      | some subNode =>
          match subNode.regions.head? with
          | none => none
          | some subReg => lookupSymbolPath subReg tail false
termination_by path _ => path.length

theorem lookupSymbolPath_nested_private_hidden (r : IRRegion) (head name : String)
    (subNode : IRNode) (subReg : IRRegion) (e : SymbolEntry)
    (hsub : findNestedSymbolTableNode? r head true = some subNode)
    (hreg : subNode.regions.head? = some subReg)
    (hfind : (collectSymbolTableEntries subReg).find? (fun x => x.name == name) = some e)
    (hpriv : e.vis = .priv) :
    lookupSymbolPath r [head, name] true = none := by
  simp [lookupSymbolPath, hsub, hreg, lookupSymbolInTable, hfind, hpriv]

mutual
/-- Deep recursive L5 check across a region and all nested `SymbolTable` child ops. -/
def checkRegionSymbols_L5_deep (isSymTab : Bool) (r : IRRegion) : Bool :=
  (if isSymTab then checkSymbolTableUnique_L5 r else true) &&
  checkBlocksSymbols_L5_deep r.blocks
termination_by sizeOf r

def checkBlocksSymbols_L5_deep : List IRBlock → Bool
  | [] => true
  | ⟨_, _, nodes⟩ :: bs => checkNodesSymbols_L5_deep nodes && checkBlocksSymbols_L5_deep bs
termination_by bs => sizeOf bs

def checkNodesSymbols_L5_deep : List IRNode → Bool
  | [] => true
  | n :: ns =>
      have := n.sizeOf_regions_lt
      checkRegionsSymbols_L5_deep n.schema.mechanisms.symbol.isSymbolTable n.regions &&
      checkNodesSymbols_L5_deep ns
termination_by ns => sizeOf ns

def checkRegionsSymbols_L5_deep (isSymTab : Bool) : List IRRegion → Bool
  | [] => true
  | r :: rs =>
      checkRegionSymbols_L5_deep isSymTab r && checkRegionsSymbols_L5_deep isSymTab rs
termination_by rs => sizeOf rs
end

-- ---- L6: Fine-Grained Recursive Effects, Aliasing Escape Closure & Local Alloc Elimination ----

/-- A slot annotation covers its whole group. An absent optional group
    contributes no effects. An invalid index has no usable target evidence. -/
def instantiateEffectTargets (n : IRNode) (t : EffectTarget) : List EffectTarget :=
  let group (vs : Option (List ValueId)) := (vs.map (·.map EffectTarget.val)).getD [.global]
  match t with
  | .operandSlot idx => group n.operandVals[idx]?
  | .resultSlot idx => group n.resultVals[idx]?
  | .supported ex =>
    if ex.valid && ex.widths == n.resultVals.map List.length then
      [.through (Exposure.read ex.positions n.resultVals.flatten) (Exposure.read ex.owners n.resultVals.flatten)]
    else [.global]
  | other => [other]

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
  let fits := fun (ns : List Nat) (ps : List PortSlot) =>
    ns.length == ps.length && (ns.zip ps).all fun (n, p) => p.variadicity.validCount n
  let m := s.mechanisms.effect
  let project := AliasingEdge.project e.partition
  let aliases := e.aliasing.map project
  fits e.operands s.operands && fits e.results s.results &&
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

def instantiateNodeOwnEffects (n : IRNode) : EffectSet :=
  if !aliasSlotsValid n then .unknown else
  match n.schema.mechanisms.effect.effects with
  | .unknown => .unknown
  | .known es => .known (es.flatMap fun e =>
      (instantiateEffectTargets n e.target).map fun t => { e with target := t })

/-- Derived schemas cannot carry private SSA names into another instance.
    Keep the kind and resource even when no boundary slot names the target. -/
def exportEffect (b : CompositeBoundary) (e : EffectInstance) : EffectInstance :=
  match e.target with
  | .val v =>
    -- A single allocation cannot safely be owned by one of several
    -- independently reusable results or by an entire mixed group.
    let unique := e.kind != .alloc || (b.results.flatMap Prod.snd).count v ≤ 1
    let binds (p : PortSlot × List ValueId) :=
      p.2.contains v && (e.kind != .alloc || (unique && p.2 == [v]))
    let target :=
      match b.operands.findIdx? binds with
      | some i => EffectTarget.operandSlot i
      | none =>
        match b.results.findIdx? binds with
        | some i => EffectTarget.resultSlot i
        | none => EffectTarget.global
    { e with target }
  | _ => e

mutual
/-- L6: Effective memory effects of a node, recursively aggregating child regions when
    `recursiveMemoryEffects = true`. -/
def effectiveEffectsNode (n : IRNode) : EffectSet :=
  let own := instantiateNodeOwnEffects n
  if n.schema.mechanisms.effect.recursiveMemoryEffects then
    EffectSet.union own (effectiveEffectsRegions n.regions)
  else own
termination_by sizeOf n

def effectiveEffectsRegions : List IRRegion → EffectSet
  | [] => .empty
  | r :: rs => EffectSet.union (effectiveEffectsRegion r) (effectiveEffectsRegions rs)
termination_by rs => sizeOf rs

def effectiveEffectsRegion (r : IRRegion) : EffectSet :=
  effectiveEffectsBlocks r.blocks
termination_by sizeOf r

def effectiveEffectsBlocks : List IRBlock → EffectSet
  | [] => .empty
  | ⟨_, _, nodes⟩ :: bs => EffectSet.union (effectiveEffectsNodes nodes) (effectiveEffectsBlocks bs)
termination_by bs => sizeOf bs

def effectiveEffectsNodes : List IRNode → EffectSet
  | [] => .empty
  | n :: ns =>
      EffectSet.union (effectiveEffectsNode n) (effectiveEffectsNodes ns)
termination_by ns => sizeOf ns
end

mutual
/-- L6: Effective speculatability resolving `.recursive` via conservative lattice meet. -/
def effectiveSpecNode (n : IRNode) : Speculatability :=
  match n.schema.mechanisms.effect.speculatability with
  | .recursive => effectiveSpecRegions n.regions
  | other      => other
termination_by sizeOf n

def effectiveSpecRegions : List IRRegion → Speculatability
  | [] => .always
  | r :: rs => Speculatability.meet (effectiveSpecRegion r) (effectiveSpecRegions rs)
termination_by rs => sizeOf rs

def effectiveSpecRegion (r : IRRegion) : Speculatability :=
  effectiveSpecBlocks r.blocks
termination_by sizeOf r

def effectiveSpecBlocks : List IRBlock → Speculatability
  | [] => .always
  | ⟨_, _, nodes⟩ :: bs => Speculatability.meet (effectiveSpecNodes nodes) (effectiveSpecBlocks bs)
termination_by bs => sizeOf bs

def effectiveSpecNodes : List IRNode → Speculatability
  | [] => .always
  | n :: ns => Speculatability.meet (effectiveSpecNode n) (effectiveSpecNodes ns)
termination_by ns => sizeOf ns
end

/-- Collect all SSA values locally allocated by `.alloc` effects inside `r`. -/
def collectLocalAllocs (effs : EffectSet) (boundInputs : List ValueId) : List ValueId :=
  match effs with
  | .unknown => []
  | .known es =>
      es.filterMap fun e =>
        if e.kind == .alloc then
          match e.target with
          | .val v => if boundInputs.contains v then none else some v
          | _ => none
        else none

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

/-- Internally produced values have no explicit provider. Absent a stronger
    alias contract, conservatively retain all inputs for those positions. -/
structure SuccessorFlow extends SuccessorArgs where
  inputs : List ValueId := []
  hook : String := ""

def SuccessorFlow.map (s : SuccessorFlow) (f : ValueId → ValueId) : SuccessorFlow :=
  ⟨s.toSuccessorArgs.map f, s.inputs.map f, s.hook⟩

def IRBlock.forwarded (b : IRBlock) : List (BlockId × SuccessorFlow) :=
  match blockTerminator? b with
  | none => []
  | some t => t.successors.zipIdx.map fun ((bid, s), i) =>
    let hook := match s.mode with
      | .exact => ""
      | .compatible => s!"ir.BranchOpInterface.areTypesCompatible:{t.schema.fullName}"
      | .unresolved => s!"ir.BranchOpInterface.getSuccessorOperands:{t.schema.fullName}#{i}"
    (bid, ⟨s, if s.mode == .unresolved || s.produced != 0 then t.operandVals.flatten else [], hook⟩)

theorem blockSuccIds_forwarded (b : IRBlock) : blockSuccIds b = b.forwarded.map Prod.fst := by
  unfold blockSuccIds IRBlock.forwarded
  cases blockTerminator? b with
  | none => rfl
  | some t =>
    have eq (xs : List (BlockId × SuccessorArgs)) (i : Nat) :
        (xs.zipIdx i).map (·.1.1) = xs.map Prod.fst := by induction xs generalizing i <;> simp [*]
    simp [Function.comp_def, eq]

inductive EdgeUse where
  | escape | equality
  deriving DecidableEq

def SuccessorFlow.pairs (s : SuccessorFlow) (use : EdgeUse) (args : List ValueId) :
    List (ValueId × ValueId) :=
  let explicit := (args.drop s.produced).zip s.values
  match use with
  | .equality => if s.mode == .exact then explicit else []
  | .escape => if s.mode == .unresolved then args.product s.inputs else
      (args.take s.produced).product s.inputs ++ explicit

theorem SuccessorFlow.pairs_map (s : SuccessorFlow) (use : EdgeUse) (args : List ValueId)
    (f g : ValueId → ValueId) :
    (s.map g).pairs use (args.map f) = (s.pairs use args).map (Prod.map f g) := by
  cases h : s.mode <;> cases use <;>
    simp [pairs, map, SuccessorArgs.map, h, ← List.map_drop, ← List.map_take, List.zip_map,
      List.product, List.map_flatMap, List.flatMap_map, Function.comp_def]

theorem SuccessorFlow.destination {s : SuccessorFlow} {use : EdgeUse} {args : List ValueId}
    {x y : ValueId} (h : (x, y) ∈ s.pairs use args) : x ∈ args := by
  have left {as bs : List ValueId} (mem : (x, y) ∈ as.product bs) : x ∈ as := by
    simp only [List.product, List.mem_flatMap, List.mem_map, Prod.mk.injEq] at mem
    grind
  cases use <;> simp only [pairs] at h <;> split at h
  · exact left h
  · rcases List.mem_append.mp h with a | b
    · exact List.mem_of_mem_take (left a)
    · exact List.mem_of_mem_drop (List.of_mem_zip b).1
  · exact List.mem_of_mem_drop (List.of_mem_zip h).1
  · contradiction

/-- Resolve every branch against the current destination, including after a splice. -/
def successorFacts (r : IRRegion) (project : SuccessorFlow → List ValueId → List α) : List α :=
  r.blocks.flatMap fun b => b.forwarded.flatMap fun (bid, s) =>
    project s (((r.blocks.find? (·.id == bid)).map (·.args)).getD [])

def successorEdges (r : IRRegion) (use : EdgeUse) := successorFacts r (·.pairs use)

abbrev successorEscapeEdges (r : IRRegion) := successorEdges r .escape

def IRBlock.returned? (b : IRBlock) : Option (List ValueId) := do
  let t ← blockTerminator? b
  guard (t.schema.mechanisms.placement.returnLike && t.successors.isEmpty)
  return t.operandVals.flatten

/-- Each top-level ReturnLike contributes a tuple, including empty returns.
    Ordinary graph outputs and nested region interfaces have their own bindings. -/
def IRRegion.returnRows (r : IRRegion) : List (List ValueId) :=
  if r.kind == .ssaCFG then r.blocks.filterMap IRBlock.returned? else []

/-- Each region exit contributes one group, including a zero-operand yield. -/
def IRRegion.yields (r : IRRegion) : List (List ValueId) :=
  r.blocks.filterMap fun b => do
    let t ← blockTerminator? b
    guard t.schema.mechanisms.flow.isRegionBranchTerminator
    return t.operandVals.flatten

def IRRegion.flowBindings (r : IRRegion) := (r.blocks.head?.map (·.args), r.yields)

def IRNode.transferTable (n : IRNode) : TransferTable ValueId ValueId :=
  .ofBindings n.operandVals.flatten n.resultVals.flatten (n.regions.map IRRegion.flowBindings)

def IRNode.regionOrigins (n : IRNode) :=
  n.schema.mechanisms.flow.routing.origins n.transferTable

mutual
/-- Backward edges for declared aliases, CFG forwarding and region yields. -/
def collectEscapeEdgesRegion (r : IRRegion) : List (ValueId × ValueId) :=
  successorEscapeEdges r ++ collectEscapeEdgesBlocks r.blocks
termination_by sizeOf r

def collectEscapeEdgesBlocks : List IRBlock → List (ValueId × ValueId)
  | [] => []
  | ⟨_, _, nodes⟩ :: bs => collectEscapeEdgesNodes nodes ++ collectEscapeEdgesBlocks bs
termination_by bs => sizeOf bs

def collectEscapeEdgesNodes : List IRNode → List (ValueId × ValueId)
  | [] => []
  | n :: ns =>
      have := n.sizeOf_regions_lt
      instantiateAliases n ++ n.regionOrigins ++ collectEscapeEdgesRegions n.regions ++ collectEscapeEdgesNodes ns
termination_by ns => sizeOf ns

def collectEscapeEdgesRegions : List IRRegion → List (ValueId × ValueId)
  | [] => []
  | r :: rs => collectEscapeEdgesRegion r ++ collectEscapeEdgesRegions rs
termination_by rs => sizeOf rs
end

/-- Least backward closure. An edge points from a visible destination to a
    possible source. Zero steps cover a boundary input returned unchanged. -/
inductive Escapes (edges : List (ValueId × ValueId)) (seeds : List ValueId) : ValueId → Prop
  | seed {v} : v ∈ seeds → Escapes edges seeds v
  | step {d s} : (d, s) ∈ edges → Escapes edges seeds d → Escapes edges seeds s

/-- Each step discharges an edge and adds one previously unseen source. -/
def computeEscapingValues (edges : List (ValueId × ValueId)) (seeds : List ValueId) : List ValueId :=
  match _h : edges.find? (fun e => seeds.contains e.1 && !seeds.contains e.2) with
  | none => seeds
  | some e => computeEscapingValues (edges.erase e) (e.2 :: seeds)
termination_by edges.length
decreasing_by
  have he := List.mem_of_find?_eq_some _h
  rw [List.length_erase_of_mem he]
  have := List.length_pos_of_mem he
  omega

theorem mem_computeEscapingValues_iff (edges : List (ValueId × ValueId)) (seeds : List ValueId)
    (v : ValueId) : v ∈ computeEscapingValues edges seeds ↔ Escapes edges seeds v := by
  fun_induction computeEscapingValues edges seeds with
  | case1 edges seeds h =>
    refine ⟨.seed, fun hv => ?_⟩
    induction hv with
    | seed hx => exact hx
    | @step d s he _ ih =>
      have hclosed := List.find?_eq_none.mp h _ he
      simpa [ih] using hclosed
  | case2 edges seeds e h ih =>
    rw [ih]
    clear ih
    have he := List.mem_of_find?_eq_some h
    have hd : e.1 ∈ seeds := by
      have := List.find?_some h
      simp at this
      exact this.1
    constructor
    · intro hv
      induction hv with
      | seed hx =>
        rcases List.mem_cons.mp hx with rfl | hx
        · exact .step he (.seed hd)
        · exact .seed hx
      | step hs _ ihs => exact .step (List.mem_of_mem_erase hs) ihs
    · intro hv
      induction hv with
      | seed hx => exact .seed (List.mem_cons_of_mem _ hx)
      | @step d s hs _ ihs =>
        by_cases hds : (d, s) = e
        · subst e
          exact .seed (by simp)
        · exact .step ((List.mem_erase_of_ne hds).mpr hs) ihs

/-- Partition a flat return by the declared group lengths. Equal SSA names
    in two positions do not identify the sets of possible providers there. -/
def CompositeBoundary.resultSlice (b : CompositeBoundary) (i : Nat) (row : List ValueId) :=
  let sizes := b.results.map (·.2.length)
  (row.drop (sizes.take i).sum).take (sizes[i]?.getD 0)

/-- A slot edge is a may-alias relation. Without element-level evidence it
    must cover every pair of values in the two groups. -/
def boundaryAliases (b : CompositeBoundary) (edges : List (ValueId × ValueId))
    (rows : List (List ValueId)) : List AliasingEdge :=
  b.results.zipIdx.flatMap fun (result, i) =>
    let reachable := computeEscapingValues edges (result.2 ++ rows.flatMap (b.resultSlice i))
    b.operands.zipIdx.filterMap fun (operand, j) =>
      if operand.2.any reachable.contains then some ⟨i, j⟩ else none

theorem mem_boundaryAliases_iff (b : CompositeBoundary) (edges : List (ValueId × ValueId))
    (rows : List (List ValueId)) (i j : Nat) :
    ⟨i, j⟩ ∈ boundaryAliases b edges rows ↔
      ∃ r o, b.results[i]? = some r ∧ b.operands[j]? = some o ∧
        ∃ v ∈ o.2, Escapes edges (r.2 ++ rows.flatMap (b.resultSlice i)) v := by
  simp [boundaryAliases, List.mem_flatMap, List.mem_filterMap, List.mem_zipIdx_iff_getElem?,
    List.any_eq_true, mem_computeEscapingValues_iff]
  constructor
  · rintro ⟨a, r, _, hr, o, vs, _, ho, hv, rfl, rfl⟩
    exact ⟨a, r, hr, o, vs, ho, hv⟩
  · rintro ⟨a, r, hr, o, vs, ho, hv⟩
    exact ⟨a, r, i, hr, o, vs, j, ho, hv, rfl, rfl⟩

def IRNode.instantiateForwarding (n : IRNode) : List (ValueId × ValueId) :=
  if !aliasSlotsValid n then [] else
  if let some e := n.elements then
    instantiateRelation (singles n.resultVals) (singles n.operandVals) e.forwarding
  else n.schema.mechanisms.effect.forwarding.filterMap fun a =>
    match n.resultVals[a.resultSlot]?, n.operandVals[a.operandSlot]? with
    | some [r], some [v] => some (r, v)
    | _, _ => none

/-- Entry arguments may bind external inputs. Other definitions with the
    same spelling prevent using a name as evidence of direct forwarding. -/
def CompositeDef.unambiguousInputs (c : CompositeDef) : Bool :=
  match c.body.blocks with
  | [] => true
  | b :: bs =>
    let defs := nodesAllDefined b.nodes ++ blocksAllDefined bs
    (c.boundary.operands.flatMap Prod.snd).all fun v => b.args.count v ≤ 1 && !defs.contains v

/-- Follow only exact forwarding. A cycle supplies no provider. -/
def forwardingOrigin (edges : List (ValueId × ValueId)) (v : ValueId) : ValueId :=
  ((computeEscapingValues edges [v]).find? fun w => (edges.lookup w).isNone).getD v

theorem forwardingOrigin_path (edges : List (ValueId × ValueId)) (v : ValueId) :
    Escapes edges [v] (forwardingOrigin edges v) := by
  unfold forwardingOrigin
  cases h : (computeEscapingValues edges [v]).find? _ with
  | none => exact .seed (by simp)
  | some w => exact (mem_computeEscapingValues_iff _ _ _).mp (List.mem_of_find?_eq_some h)

def fixedSuccessors (n : IRNode) : Bool :=
  n.schema.successors.length == n.successors.length &&
    n.schema.successors.all (·.variadicity == .single)

/-- An unresolved successor mapping blocks the entire destination, even
    when another predecessor supplies an explicit binding. -/
def IRRegion.explicitForwarding (r : IRRegion) : List (ValueId × ValueId) :=
  if r.kind != .ssaCFG || !entryBlockHasNoPreds r || !(r.blocks.map (·.id)).Nodup ||
      !(regionAllDefined r).Nodup then [] else
  let pending := r.blocks.flatMap fun b =>
    match blockTerminator? b with
    | none => []
    | some t =>
      if fixedSuccessors t && checkBlockSuccessors_L4 r t &&
          t.successors.all (fun e => e.2.mode == .exact && e.2.produced == 0) &&
          t.schema.formula.opaques.isEmpty &&
          t.schema.dependencies.isEmpty then [] else t.successors.map Prod.fst
  let blocked := (r.blocks.filter fun b => pending.contains b.id).flatMap (·.args)
  (successorEscapeEdges r).filter fun e => !blocked.contains e.1

/-- A block argument forwards an exact provider only when all incoming
    values already agree. Each productive round settles a new argument. -/
def closeForwarding (cfg known : List (ValueId × ValueId)) : Nat → List (ValueId × ValueId)
  | 0 => known
  | n + 1 =>
    let next := cfg.filter fun (p, v) => (known.lookup p).isNone &&
      cfg.all fun (q, w) => p != q || forwardingOrigin known v == forwardingOrigin known w
    if next.isEmpty then known else closeForwarding cfg (next ++ known) n

def CompositeDef.forwardingEdges (c : CompositeDef) : List (ValueId × ValueId) :=
  if !c.unambiguousInputs then [] else
  let edges := c.body.blocks.flatMap fun b => b.nodes.flatMap IRNode.instantiateForwarding
  let defs := regionAllDefined c.body
  let inputs := c.boundary.operands.flatMap Prod.snd
  let direct := edges.filter fun (r, v) => defs.count r == 1 && !inputs.contains r && defs.count v ≤ 1
  let cfg := c.body.explicitForwarding
  closeForwarding cfg direct cfg.length

/-- Only a definite provider may transfer ownership to an effect in the
    caller. A possible origin suffices to keep the event visible. -/
def EffectInstance.ownerFor (v : ValueId) (e : EffectInstance) : Option EffectTarget :=
  match e.kind, e.target with
  | .alloc, .through possible certain =>
    if certain.contains v then some (.through possible certain) else none
  | _, _ => none

def effectOrigin (edges : List (ValueId × ValueId)) (events : List EffectInstance)
    (e : EffectInstance) : EffectTarget :=
  match e.target with
  | .val v =>
    if e.kind == .alloc then .val v else
    let w := forwardingOrigin edges v
    match (events.filterMap (EffectInstance.ownerFor w)).eraseDups with
    | [] => .val w
    | [target] => target
    | _ => .global
  | t => t

/-- One projection for hiding local effects and exporting visible ones. -/
structure EffectProjection where
  boundary : CompositeBoundary
  edges : List (ValueId × ValueId)
  unambiguousInputs : Bool
  rows : List (List ValueId)
  events : List EffectInstance
  owned : List ValueId
  reachable : List (List ValueId)

/-- Each result position selects the same index on every exit.
    Reachability is computed on original definitions, before forwarding. -/
def CompositeDef.resultOrigins (c : CompositeDef) :=
  let paths := collectEscapeEdgesRegion c.body
  let exits := c.body.returnRows
  (c.boundary.results.flatMap Prod.snd).zipIdx.map fun (v, i) =>
    computeEscapingValues paths (v :: exits.filterMap (·[i]?))

def CompositeDef.effectProjection (c : CompositeDef) : EffectProjection :=
  let es := c.forwardingEdges
  let results := c.boundary.results.map fun (s, vs) => (s, vs.map (forwardingOrigin es))
  let raw := effectiveEffectsRegion c.body
  let owned := collectLocalAllocs raw (c.boundary.operands.flatMap Prod.snd)
  let events := match raw with | .known es => es | .unknown => []
  let needed := !owned.isEmpty || events.any (·.target.isThrough)
  ⟨{ c.boundary with results }, es, c.unambiguousInputs, c.body.returnRows.map (List.map (forwardingOrigin es)),
    events, owned, if needed then c.resultOrigins else []⟩

/-- Possible origins control visibility. Definite providers identify a
    target only if they agree at that position on every exit. -/
def EffectProjection.expose (p : EffectProjection) (sources certain : List ValueId) : EffectTarget :=
  let widths := p.boundary.results.map (·.2.length)
  let positions := Exposure.support p.reachable sources
  let owners := positions.filter fun i =>
    ((p.boundary.results.flatMap Prod.snd) :: p.rows).all fun row =>
      row[i]?.any certain.contains
  let exposure : Exposure := ⟨widths, positions, owners⟩
  if !exposure.valid then .global else
  match positions, owners with
  | [i], [_] =>
    let j := slotOf widths i
    -- Only a fixed singleton generalizes to the whole slot at every use.
    if p.boundary.results[j]?.any (fun (s, vs) => s.variadicity == .single && vs.length == 1)
    then .resultSlot j else .supported exposure
  | _, _ => .supported exposure

/-- Publishing a private effect on a result requires that target on every
    path. Allocations additionally need unique ownership on each path. -/
def EffectProjection.publish (p : EffectProjection) (e : EffectInstance) : EffectInstance :=
  let target := effectOrigin p.edges p.events e
  let out := exportEffect p.boundary { e with target }
  match target, out.target with
  | .through possible certain, _ => { e with target := p.expose possible certain }
  | .val v, _ =>
    if p.owned.contains v then { e with target := p.expose [v] [v] } else
    match out.target with
    | .resultSlot i =>
      if p.rows.all fun row => (p.boundary.resultSlice i row).contains v &&
          (e.kind != .alloc || row.count v == 1) then out else { out with target := .global }
    | _ => out
  | _, _ => out

def exportEffects (p : EffectProjection) : EffectSet → EffectSet
  | .unknown => .unknown
  | .known es => .known (es.map p.publish)

/-- A reusable forwarding fact has one unambiguous input provider and
    is also covered by the ordinary may-alias summary. -/
def EffectProjection.forwarding (p : EffectProjection) (aliases : List AliasingEdge) : List AliasingEdge :=
  aliases.filter fun a =>
    match p.boundary.results[a.resultSlot]?, p.boundary.operands[a.operandSlot]? with
    | some (r, [v]), some (o, [w]) =>
      p.unambiguousInputs && r.variadicity == .single && o.variadicity == .single && v == w &&
        (p.boundary.operands.flatMap Prod.snd).count w == 1 &&
        p.rows.all fun row => p.boundary.resultSlice a.resultSlot row == [w]
    | _, _ => false

def CompositeBoundary.elements (b : CompositeBoundary) : CompositeBoundary :=
  let split := fun (xs : List (PortSlot × List ValueId)) => xs.flatMap fun (s, vs) =>
    vs.map fun v => ({ s with variadicity := .single }, [v])
  { b with operands := split b.operands, results := split b.results }

theorem CompositeBoundary.elements_mapResults (b : CompositeBoundary) (f : ValueId → ValueId) :
    ({ b with results := b.results.map (Prod.map id (List.map f)) } : CompositeBoundary).elements =
      { b.elements with results := b.elements.results.map (Prod.map id (List.map f)) } := by
  simp [elements, List.flatMap_map, List.map_flatMap, Prod.map, Function.comp_def]

def CompositeBoundary.grouped (b : CompositeBoundary) :=
  (b.operands ++ b.results).any (fun p => p.1.variadicity != .single)

def CompositeDef.elementBindings (c : CompositeDef) (edges : List (ValueId × ValueId)) : Option ElementBindings :=
  let b := c.boundary
  if !b.grouped then none else
  let aliases := boundaryAliases b.elements edges c.body.returnRows
  let p := c.effectProjection
  some ⟨b.operands.map (·.2.length), b.results.map (·.2.length), aliases,
    EffectProjection.forwarding { p with boundary := p.boundary.elements } aliases⟩

/-- L6: Eliminate effects targeting strictly local, non-escaping allocations (`Alloc/Read/Write/Free`). -/
def eliminateLocalEffects (raw : EffectSet) (localAllocs escaping : List ValueId)
    (edges : List (ValueId × ValueId) := []) : EffectSet :=
  match raw with
  | .unknown => .unknown
  | .known es =>
      .known (es.filter fun e =>
        match effectOrigin edges es e with
        | .val v => !(localAllocs.contains v && !escaping.contains v)
        | .through vs _ => vs.any escaping.contains
        | _      => true)

theorem eliminateLocalEffects_preserves_escaping (es : List EffectInstance)
    (localAllocs escaping : List ValueId) (e : EffectInstance) (he : e ∈ es)
    {edges : List (ValueId × ValueId)} (hkeep : match effectOrigin edges es e with
             | .val v => !localAllocs.contains v ∨ escaping.contains v
             | .through vs _ => vs.any escaping.contains = true
             | _      => True) :
    ∀ out, eliminateLocalEffects (.known es) localAllocs escaping edges = .known out → e ∈ out := by
  intro out hout
  simp only [eliminateLocalEffects, EffectSet.known.injEq] at hout
  subst hout
  simp only [List.mem_filter]
  refine ⟨he, ?_⟩
  cases ht : effectOrigin edges es e with
  | val v =>
      rw [ht] at hkeep
      rcases hkeep with hnl | hesc
      · cases hc : localAllocs.contains v <;> simp_all
      · simp only [hesc, Bool.not_true, Bool.and_false, Bool.not_false]
  | through vs _ => rw [ht] at hkeep; exact hkeep
  | operandSlot _ | resultSlot _ | symRef _ | global | supported _ => rfl

theorem eliminateLocalEffects_all_local_pure (es : List EffectInstance)
    (localAllocs escaping : List ValueId)
    {edges : List (ValueId × ValueId)}
    (hall : ∀ e ∈ es, ∃ v, effectOrigin edges es e = .val v ∧ localAllocs.contains v = true ∧ escaping.contains v = false) :
    eliminateLocalEffects (.known es) localAllocs escaping edges = .known [] := by
  simp only [eliminateLocalEffects, EffectSet.known.injEq]
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro e h
  obtain ⟨he, kept⟩ := List.mem_filter.mp h
  obtain ⟨v, eq, localValue, hidden⟩ := hall e he
  simp only [eq, localValue, hidden, Bool.not_false, Bool.and_self, Bool.not_true, Bool.false_eq_true] at kept

-- ============================================================================
-- 5. Recursive Graph Constraint Instantiation (`graphFormula`: Inlined Semantics)
-- ============================================================================

def nsVar (pfx : String) (v : VarId) : VarId := pfx ++ "." ++ v

@[expose] def valTVar (v : ValueId) : VarId := "$val." ++ v

def slotRVar (pfx : String) (slot : String) : VarId := pfx ++ "." ++ slot

/-- Preserve plain external names. Frame components when a delimiter would be ambiguous. -/
def symSigVar (path : List String) (scope : List String := []) : VarId :=
  if scope.isEmpty && !path.isEmpty && path.all (fun p => !p.isEmpty && !p.contains ':') then
    "$sym." ++ String.intercalate "::" path
  else
    let encode (xs : List String) := String.join (xs.map fun x => toString x.length ++ ":" ++ x)
    "$sym@" ++ encode scope ++ "|" ++ encode path

def childScope (scope : List String) (table : Option NodeId) (r : IRRegion) :=
  match table with
  | none => scope
  | some id => id :: r.id :: scope

/-- A use from a nested table belongs to that table even after abstraction. -/
def resolveNodeSymUsePath? (n : IRNode) (u : SymbolUseSpec) : Option (List String) :=
  if u.scope?.isSome then none else
  match u.symName? with
  | some p => some p
  | none =>
      match n.propTerms.find? (fun kv => kv.1 == u.propVar) with
      | some (_, some (.atom (.symRef p))) => some p
      | some (_, some (.atom (.str s)))    => some [s]
      | _ => none

def SymbolUseSpec.atTable? (u : SymbolUseSpec) (r : IRRegion) (scope : List String) : Option SymbolUseSpec :=
  if u.scope?.isSome then some u else
  let entry := u.symName?.bind fun p => lookupSymbolPath r p true
  if entry.any (fun e => e.fnSig?.isSome || (u.sigVar?.isNone && u.expectedSig.isNone)) then none
  else some { u with scope? := some scope }

-- Bind `SymbolTable` definitions (including nested `SymbolTable` qualified paths
-- for non-private symbols) to their canonical `symSigVar path` variables (L5).
mutual
def collectQualifiedSymDefsRegion (pfx : List String) (isLocal : Bool) (r : IRRegion) :
    List (List String × Term) :=
  let own := (collectSymbolTableEntries r).filterMap fun entry =>
    let visible := match entry.vis with | .priv => isLocal | .pub | .nested => true
    if visible then
      entry.fnSig?.map fun sigTerm => (pfx ++ [entry.name], sigTerm)
    else none
  own ++ collectQualifiedSymDefsBlocks pfx isLocal r.blocks
termination_by sizeOf r

def collectQualifiedSymDefsBlocks (pfx : List String) (isLocal : Bool) :
    List IRBlock → List (List String × Term)
  | [] => []
  | ⟨_, _, nodes⟩ :: bs =>
      collectQualifiedSymDefsNodes pfx isLocal nodes ++
      collectQualifiedSymDefsBlocks pfx isLocal bs
termination_by bs => sizeOf bs

def collectQualifiedSymDefsNodes (pfx : List String) (isLocal : Bool) :
    List IRNode → List (List String × Term)
  | [] => []
  | n :: ns =>
      have := n.sizeOf_regions_lt
      let nested :=
        if n.schema.mechanisms.symbol.isSymbolTable then
          match extractNodeSymbolDef? n with
          | some e =>
              let visible := match e.vis with | .priv => isLocal | .pub | .nested => true
              if visible then
                collectQualifiedSymDefsRegions (pfx ++ [e.name]) false n.regions
              else []
          | none => []
        else []
      nested ++ collectQualifiedSymDefsNodes pfx isLocal ns
termination_by ns => sizeOf ns

def collectQualifiedSymDefsRegions (pfx : List String) (isLocal : Bool) :
    List IRRegion → List (List String × Term)
  | [] => []
  | r :: rs =>
      collectQualifiedSymDefsRegion pfx isLocal r ++
      collectQualifiedSymDefsRegions pfx isLocal rs
termination_by rs => sizeOf rs
end

def bindSymbolTableDefs (isSymTab : Bool) (r : IRRegion) (scope : List String := []) : List Constraint :=
  if isSymTab then
    (collectQualifiedSymDefsRegion [] true r).map fun (path, sigTerm) =>
      Constraint.termSat (symSigVar path scope) (.eqConst sigTerm)
  else []

def IntExpr.prefixVars (pfx : String) : IntExpr → IntExpr
  | .const k      => .const k
  | .var v        => .var (nsVar pfx v)
  | .add a b      => .add (a.prefixVars pfx) (b.prefixVars pfx)
  | .sub a b      => .sub (a.prefixVars pfx) (b.prefixVars pfx)
  | .mul a b      => .mul (a.prefixVars pfx) (b.prefixVars pfx)
  | .floorDiv a d => .floorDiv (a.prefixVars pfx) d
  | .ceilDiv a d  => .ceilDiv (a.prefixVars pfx) d
  | .mod a d      => .mod (a.prefixVars pfx) d

mutual
def TermConstraint.prefixVars (pfx : String) : TermConstraint → TermConstraint
  | .any => .any
  | .eqConst t => .eqConst t
  | .base d n => .base d n
  | .test g => .test g
  | .param d n pcs => .param d n (TermConstraint.prefixVarsList pfx pcs)
  | .listOf e len? => .listOf (e.prefixVars pfx) (len?.map (IntExpr.prefixVars pfx))
  | .intVal e => .intVal (e.prefixVars pfx)
  | .var v inner => .var (nsVar pfx v) (inner.prefixVars pfx)
  | .allOf cs => .allOf (TermConstraint.prefixVarsList pfx cs)
  | .anyOf cs => .anyOf (TermConstraint.prefixVarsList pfx cs)

def TermConstraint.prefixVarsList (pfx : String) : List TermConstraint → List TermConstraint
  | [] => []
  | c :: cs => c.prefixVars pfx :: TermConstraint.prefixVarsList pfx cs
end

mutual
def RangeConstraint.prefixVars (pfx : String) : RangeConstraint → RangeConstraint
  | .anyRange => .anyRange
  | .single c => .single (c.prefixVars pfx)
  | .rangeOf c => .rangeOf (c.prefixVars pfx)
  | .rangeLen inner le => .rangeLen (inner.prefixVars pfx) (le.prefixVars pfx)
  | .rangeVar r inner => .rangeVar (nsVar pfx r) (inner.prefixVars pfx)
  | .concat ps => .concat (RangeConstraint.prefixVarsList pfx ps)

def RangeConstraint.prefixVarsList (pfx : String) : List RangeConstraint → List RangeConstraint
  | [] => []
  | p :: ps => p.prefixVars pfx :: RangeConstraint.prefixVarsList pfx ps
end

def Constraint.prefixVars (pfx : String) : Constraint → Constraint
  | .termSat v c     => .termSat (nsVar pfx v) (c.prefixVars pfx)
  | .termEq v₁ v₂    => .termEq (nsVar pfx v₁) (nsVar pfx v₂)
  | .relate p xs => .relate p (xs.map (BindingRef.rename (nsVar pfx) (nsVar pfx)))
  | .rangeSat r c    => .rangeSat (nsVar pfx r) (c.prefixVars pfx)
  | .rangeEq r₁ r₂   => .rangeEq (nsVar pfx r₁) (nsVar pfx r₂)
  | .rangeAt r idx v => .rangeAt (nsVar pfx r) (idx.prefixVars pfx) (nsVar pfx v)
  | .rangeLenEq r le => .rangeLenEq (nsVar pfx r) (le.prefixVars pfx)
  | .intRel cmp a b  => .intRel cmp (a.prefixVars pfx) (b.prefixVars pfx)
  | .dimSum r ax out => .dimSum (nsVar pfx r) (ax.prefixVars pfx) (out.prefixVars pfx)

def OpaquePred.prefixVars (pfx : String) (o : OpaquePred) : OpaquePred :=
  { id        := o.id
    termDeps  := o.termDeps.map (nsVar pfx)
    intDeps   := o.intDeps.map (IntExpr.prefixVars pfx)
    rangeDeps := o.rangeDeps.map (nsVar pfx) }

def Formula.prefixVars (pfx : String) (f : Formula) : Formula :=
  { core    := f.core.map (Constraint.prefixVars pfx)
    opaques := f.opaques.map (OpaquePred.prefixVars pfx) }

private def instantiateSymbolUse (n : IRNode) (scope : List String) (u : SymbolUseSpec) : SymbolUseSpec :=
  let localUse := { u with sigVar? := u.sigVar?.map (nsVar n.id)
                           expectedSig := u.expectedSig.map (·.prefixVars n.id) }
  if let some inner := u.scope? then
    { localUse with scope? := some (n.id :: inner ++ scope) }
  else
    match resolveNodeSymUsePath? n u with
    | none => localUse
    | some p =>
      -- An expected signature can mention internal variables even when the
      -- declaration has no explicit signature slot. Preserve that link on reuse.
      let sig := if u.sigVar?.isSome || u.expectedSig.isSome then some (symSigVar p scope) else none
      { localUse with symName? := some p, sigVar? := sig }

-- Carry the same lexical scope through symbol lookup and constraint generation.
mutual
def collectUnresolvedSymUsesRegion (isSymTab : Bool) (r : IRRegion) (scope : List String := []) : List SymbolUseSpec :=
  let raw := collectUnresolvedSymUsesBlocks scope r.blocks
  if isSymTab then raw.filterMap (·.atTable? r scope) else raw
termination_by sizeOf r

def collectUnresolvedSymUsesBlocks (scope : List String) : List IRBlock → List SymbolUseSpec
  | [] => []
  | ⟨_, _, nodes⟩ :: bs => collectUnresolvedSymUsesNodes scope nodes ++ collectUnresolvedSymUsesBlocks scope bs
termination_by bs => sizeOf bs

def collectUnresolvedSymUsesNodes (scope : List String) : List IRNode → List SymbolUseSpec
  | [] => []
  | n :: ns =>
      have := n.sizeOf_regions_lt
      let own := n.schema.mechanisms.symbol.symbolUses.map (instantiateSymbolUse n scope)
      let table := if n.schema.mechanisms.symbol.isSymbolTable then some n.id else none
      own ++ collectUnresolvedSymUsesRegions scope table n.regions ++ collectUnresolvedSymUsesNodes scope ns
termination_by ns => sizeOf ns

def collectUnresolvedSymUsesRegions (scope : List String) (table : Option NodeId) : List IRRegion → List SymbolUseSpec
  | [] => []
  | r :: rs => collectUnresolvedSymUsesRegion table.isSome r (childScope scope table r) ++
      collectUnresolvedSymUsesRegions scope table rs
termination_by rs => sizeOf rs
end

def bindNodeSymUses (n : IRNode) (scope : List String) : List Constraint :=
  n.schema.mechanisms.symbol.symbolUses.flatMap fun u =>
    match resolveNodeSymUsePath? n u with
    | none => []
    | some path =>
      let v := symSigVar path scope
      (u.sigVar?.toList.map fun sv => Constraint.termEq (nsVar n.id sv) v) ++
        (u.expectedSig.toList.map fun c => Constraint.termSat v (c.prefixVars n.id))

def bindValues (r : VarId) (vs : List ValueId) : List Constraint :=
  .rangeLenEq r (.const vs.length) ::
    vs.zipIdx.map fun (v, i) => .rangeAt r (.const i) (valTVar v)

/-- Bind an operand or result group and its optional single-element variable. -/
def bindPortSlot (pfx : String) (slot : PortSlot) (vals : List ValueId) : List Constraint :=
  let singleC :=
    match slot.elemVar?, vals with
    | some ev, [vid] => [Constraint.termEq (nsVar pfx ev) (valTVar vid)]
    | _, _           => []
  bindValues (nsVar pfx slot.rangeVar) vals ++ singleC

def bindNodeProps (n : IRNode) : List Constraint :=
  PropertySlot.pins n.schema.properties n.propTerms n.propTypes (nsVar n.id)

def fixedRegions (n : IRNode) : Bool :=
  n.schema.regions.length == n.regions.length && n.schema.regions.all (·.variadicity == .single)

def bindNodeSuccessors (n : IRNode) : List Constraint :=
  if !fixedSuccessors n then [] else
  (n.schema.successors.zip n.successors).flatMap fun (s, _, vs) =>
    if vs.mode == .unresolved then [] else bindValues (nsVar n.id s.argRange) vs.values

/-- A transfer and a type compatibility policy are independent inputs. -/
def IRNode.regionEqualities (n : IRNode) : List Constraint :=
  if n.regions.isEmpty then [] else
    match n.schema.mechanisms.flow.routing with
    | .observed p | .declared p => if p.exact then
        n.regionOrigins.map (fun e => .termEq (valTVar e.1) (valTVar e.2)) else []
    | _ => []

/-- Exact branch links constrain the full range. A compatibility check
    needs its own evidence and cannot be strengthened to type equality. -/
def bindNodeRegionBranches (n : IRNode) : List Constraint :=
  let edges := n.schema.mechanisms.flow.regionBranches.filterMap fun e =>
    if e.compatMode == .exact then
      some (Constraint.rangeEq (nsVar n.id e.srcRangeVar) (nsVar n.id e.dstRangeVar))
    else none
  if !fixedRegions n then edges else
  let regions := (n.schema.regions.zip (n.regions.map IRRegion.flowBindings)).flatMap fun (slot, args, exits) =>
    let entry := args.toList.flatMap (bindValues (nsVar n.id slot.entryArgRange))
    let rows := if n.schema.mechanisms.flow.routing == .positional then exits else [exits.flatten]
    entry ++ rows.flatMap (bindValues (nsVar n.id slot.yieldedRange))
  regions ++ edges

def pendingBindings (n : IRNode) : List OpaquePred :=
  let compat := n.schema.mechanisms.flow.regionBranches.filterMap fun e =>
    if e.compatMode == .exact then none else
      some (OpaquePred.mk "flow.compatShape" [] [] [e.srcRangeVar, e.dstRangeVar])
  let regions := if fixedRegions n then [] else
    [OpaquePred.mk "flow.regionGroups" [] []
      (n.schema.regions.flatMap fun r => [r.entryArgRange, r.yieldedRange])]
  let successors := if fixedSuccessors n then [] else
    [OpaquePred.mk "flow.successorGroups" [] [] (n.schema.successors.map fun s => s.argRange)]
  let properties := PropertySlot.pending n.schema.properties n.propTerms n.propTypes
  let routing := n.schema.mechanisms.flow.routing
  let routes := if n.schema.regions.isEmpty || !routing.needsEvidence then [] else
    [OpaquePred.mk s!"flow.routes:{n.schema.fullName}"
      (n.schema.properties.flatMap PropertySlot.variables) (routing.indices.map fun i => .const (Int.ofNat i))
      ((n.schema.operands ++ n.schema.results).map PortSlot.rangeVar ++
        n.schema.regions.flatMap fun r => [r.entryArgRange, r.yieldedRange])]
  (compat ++ regions ++ successors ++ properties ++ routes).map (OpaquePred.prefixVars n.id)

/-- Constraints contributed by the actual bindings, separate from the reusable schema. -/
def IRNode.bindingFormula (n : IRNode) (scope : List String) : Formula :=
  let opCs := (n.schema.operands.zip n.operandVals).foldl
    (fun acc (s, vs) => acc ++ bindPortSlot n.id s vs) []
  let resCs := (n.schema.results.zip n.resultVals).foldl
    (fun acc (s, vs) => acc ++ bindPortSlot n.id s vs) []
  let propCs := bindNodeProps n
  let rbCs := bindNodeRegionBranches n ++ bindNodeSuccessors n ++ n.regionEqualities
  let symUseCs := bindNodeSymUses n scope
  ⟨opCs ++ resCs ++ propCs ++ rbCs ++ symUseCs, pendingBindings n⟩

/-- Outside the child formulas, region substitution can affect the parent's
    constraints only through grouping, entry arguments and exit values. -/
theorem IRNode.bindingFormula_regions (n : IRNode) (s : List String) {xs ys : List IRRegion}
    (h : xs.map IRRegion.flowBindings = ys.map IRRegion.flowBindings) :
    ({ n with regions := xs } : IRNode).bindingFormula s = ({ n with regions := ys } : IRNode).bindingFormula s := by
  have len : xs.length = ys.length := by simpa using congrArg List.length h
  simp only [bindingFormula, bindNodeRegionBranches, pendingBindings, fixedRegions, regionEqualities,
    regionOrigins, transferTable, List.isEmpty_iff_length_eq_zero, len, h]
  rfl

def forwardingEq (edge : ValueId × ValueId) : Constraint :=
  .termEq (valTVar edge.2) (valTVar edge.1)

/-- Keep the two sides separate until the actual SSA bindings are known. -/
structure SuccessorCheck where
  id : String
  sources : List ValueId
  targets : List ValueId

def SuccessorCheck.map (c : SuccessorCheck) (f g : ValueId → ValueId) : SuccessorCheck :=
  ⟨c.id, c.sources.map g, c.targets.map f⟩

def SuccessorCheck.pred (c : SuccessorCheck) : OpaquePred :=
  ⟨c.id, (c.sources ++ c.targets).map valTVar, [], []⟩

def SuccessorFlow.checks (s : SuccessorFlow) (args : List ValueId) : List SuccessorCheck :=
  match s.mode with
  | .exact => []
  | .unresolved => [⟨s!"{s.hook}/{s.inputs.length}", s.inputs, args⟩]
  | .compatible => (s.values.zip (args.drop s.produced)).map fun (v, a) => ⟨s.hook, [v], [a]⟩

theorem SuccessorFlow.checks_map (s : SuccessorFlow) (args : List ValueId) (f g : ValueId → ValueId) :
    (s.map g).checks (args.map f) = (s.checks args).map (·.map f g) := by
  cases h : s.mode <;> simp [checks, h, map, SuccessorArgs.map, SuccessorCheck.map,
    ← List.map_drop, List.zip_map, Function.comp_def]

def IRRegion.forwardingFormula (r : IRRegion) : Formula :=
  ⟨(successorEdges r .equality).map forwardingEq, (successorFacts r SuccessorFlow.checks).map SuccessorCheck.pred⟩

mutual
/-- Flatten an entire nested IRRegion into its exact inlined `Formula`. -/
def regionFormula (r : IRRegion) (scope : List String := []) : Formula :=
  (blocksFormula r.blocks scope).append r.forwardingFormula
termination_by sizeOf r

def blocksFormula (bs : List IRBlock) (scope : List String := []) : Formula :=
  match bs with
  | [] => Formula.empty
  | ⟨_, _, nodes⟩ :: bs => Formula.append (nodesFormula nodes scope) (blocksFormula bs scope)
termination_by sizeOf bs

def nodesFormula (ns : List IRNode) (scope : List String := []) : Formula :=
  match ns with
  | [] => Formula.empty
  | n :: ns =>
      have := n.sizeOf_regions_lt
      let nodeBase := n.schema.formula.prefixVars n.id
      let table := if n.schema.mechanisms.symbol.isSymbolTable then some n.id else none
      let childF := regionsFormula scope table n.regions
      let thisF := Formula.append (Formula.append nodeBase (n.bindingFormula scope)) childF
      Formula.append thisF (nodesFormula ns scope)
termination_by sizeOf ns

def regionsFormula (scope : List String) (table : Option NodeId) : List IRRegion → Formula
  | [] => Formula.empty
  | r :: rs =>
      let localScope := childScope scope table r
      let defs := bindSymbolTableDefs table.isSome r localScope
      (Formula.append ⟨defs, []⟩ (regionFormula r localScope)).append (regionsFormula scope table rs)
termination_by rs => sizeOf rs
end

/-- External links and the control flow that they expose. A missing binding
    is an open obligation. An explicit but dangling binding is a WF error. -/
structure BoundaryDelegation where
  formula : Formula := .empty
  errors : List String := []
  properties : List (PropertySlot × NodeId × PropertySlot) := []
  branches : List RegionBranchEdge := []
  bounds : List InvocationBounds := []

namespace BoundaryDelegation

private def link (d : BoundaryDelegation) (cs : List Constraint) : BoundaryDelegation :=
  { d with formula := d.formula.append ⟨cs, []⟩ }

private def pending (d : BoundaryDelegation) (id : String) (ts rs : List VarId) : BoundaryDelegation :=
  { d with formula := d.formula.append ⟨[], [⟨"boundary." ++ id, ts, [], rs⟩]⟩ }

private def invalid (d : BoundaryDelegation) (reason : String) : BoundaryDelegation :=
  { d with errors := reason :: d.errors }

/-- Keep the owner of each slot. Multiply bounds only along a known single
    execution path. A graph region or a CFG with multiple blocks has no such guarantee. -/
private def owners (r : IRRegion) (visits : InvocationBounds) : List (IRNode × InvocationBounds) :=
  let count := if r.kind == .ssaCFG && r.blocks.length == 1 then visits else {}
  r.blocks.flatMap fun b => b.nodes.flatMap fun n =>
    (n, count) :: n.regions.attach.zipIdx.flatMap fun (⟨child, _⟩, i) =>
      let bound := (n.schema.mechanisms.flow.invocationBounds[i]?).getD {}
      owners child (count.mul bound)
termination_by sizeOf r
decreasing_by
  have := r.sizeOf_blocks_lt
  have := b.sizeOf_nodes_lt
  have := n.sizeOf_regions_lt
  grind [→ List.sizeOf_lt_of_mem]

private def portRange? (slots : List PortSlot) (groups : List (List ValueId))
    (outer : List (PortSlot × List ValueId)) (v : VarId) : Option VarId := do
  let [(_, vs)] := (slots.zip groups).filter (·.1.rangeVar == v) | none
  guard (!vs.isEmpty)
  let [(slot, _)] := outer.filter (·.2 == vs) | none
  return slot.rangeVar

private def exportEdge? (b : CompositeBoundary) (n : IRNode) (e : RegionBranchEdge) :
    Option RegionBranchEdge := do
  let slot := fun i => do
    let reg ← n.regions[i]?
    let inner ← n.schema.regions[i]?
    let [((outer, _), j)] := b.regions.zipIdx.filter (·.1.2 == some reg.id) | none
    return (inner, outer, j)
  let (src, sv) ← match e.src with
    | .parent => do
      let v ← portRange? n.schema.operands n.operandVals b.operands e.srcRangeVar
      pure (RegionBranchPoint.parent, v)
    | .regionTerm i t => do
      let (inner, outer, j) ← slot i
      guard (inner.yieldedRange == e.srcRangeVar)
      pure (RegionBranchPoint.regionTerm j t, outer.yieldedRange)
  let (dst, dv) ← match e.dst with
    | .parentExit => do
      let v ← portRange? n.schema.results n.resultVals b.results e.dstRangeVar
      pure (RegionBranchTarget.parentExit, v)
    | .regionEntry i => do
      let (inner, outer, j) ← slot i
      guard (inner.entryArgRange == e.dstRangeVar)
      pure (RegionBranchTarget.regionEntry j, outer.entryArgRange)
  return { e with src, dst, srcRangeVar := sv, dstRangeVar := dv }

private def resolve (b : CompositeBoundary) (body : IRRegion) : BoundaryDelegation := Id.run do
  if b.properties.isEmpty && b.regions.isEmpty && b.successors.isEmpty then return {}
  let nodes := owners body ⟨1, some 1⟩
  let mut d : BoundaryDelegation := {}
  for (slot, target) in b.properties do
    let some (nid, field) := target
      | d := d.pending s!"property:{slot.name}" slot.variables []; continue
    let [(n, _)] := nodes.filter (·.1.id == nid)
      | d := d.invalid s!"missing or ambiguous property owner '{nid}'"; continue
    let [p] := n.schema.properties.filter (·.matchesField field)
      | d := d.invalid s!"missing or ambiguous property '{nid}.{field}'"; continue
    d := { d with properties := (slot, nid, p) :: d.properties }
    d := d.link (slot.links p (nsVar nid))
    if slot.typeVar?.isSome != p.typeVar?.isSome then
      d := d.pending s!"property-type:{slot.name}" (slot.variables ++ p.variables.map (nsVar nid)) []
  for (slot, i) in b.successors.zipIdx do
    let some (nid, name) := b.successorBindings.lookup i
      | d := d.pending s!"successor:{slot.name}" [] [slot.argRange]; continue
    let [(n, _)] := nodes.filter (·.1.id == nid)
      | d := d.invalid s!"missing or ambiguous successor owner '{nid}'"; continue
    let [s] := n.schema.successors.filter (·.name == name)
      | d := d.invalid s!"missing or ambiguous successor '{nid}.{name}'"; continue
    if n.schema.successors.all (·.variadicity == .single) && !fixedSuccessors n then
      d := d.invalid s!"missing successor edge for '{nid}.{name}'"; continue
    if !fixedSuccessors n || slot.variadicity != .single then
      d := d.pending s!"successor:{nid}.{name}" [] [slot.argRange]
    else
      d := d.link [.rangeEq slot.argRange (nsVar nid s.argRange)]
  for (slot, rid) in b.regions do
    let deps := [slot.entryArgRange, slot.yieldedRange]
    let some id := rid
      | d := d.pending s!"region:{slot.name}" [] deps; d := { d with bounds := d.bounds ++ [{}] }; continue
    let [(n, count, reg, i)] := nodes.flatMap (fun (n, count) =>
        n.regions.zipIdx.filterMap fun (reg, i) => if reg.id == id then some (n, count, reg, i) else none)
      | d := d.invalid s!"missing or ambiguous region '{id}'"; continue
    if reg.kind != slot.kind || (slot.singleBlock && reg.blocks.length > 1) then
      d := d.invalid s!"region '{id}' violates its exported slot"; continue
    let flow := n.schema.mechanisms.flow
    let bound := (flow.invocationBounds[i]?).getD {}
    d := { d with bounds := d.bounds ++ [count.mul bound] }
    if !fixedRegions n || slot.variadicity != .single then
      d := d.pending s!"region:{id}" [] deps; continue
    let some inner := n.schema.regions[i]?
      | d := d.invalid s!"missing region slot for '{id}'"; continue
    d := d.link [.rangeEq slot.entryArgRange (nsVar n.id inner.entryArgRange),
                 .rangeEq slot.yieldedRange (nsVar n.id inner.yieldedRange)]
    for e in flow.regionBranches do
      let touches := (match e.src with | .regionTerm k _ => k == i | _ => false) ||
                     (match e.dst with | .regionEntry k => k == i | _ => false)
      if !touches then continue
      match exportEdge? b n e with
      | some edge => d := { d with branches := d.branches.insert edge }
      | none => d := d.pending s!"flow:{n.id}:{id}" [] (deps ++ [nsVar n.id e.srcRangeVar, nsVar n.id e.dstRangeVar])
  return d

end BoundaryDelegation

def CompositeDef.delegation (c : CompositeDef) : BoundaryDelegation :=
  BoundaryDelegation.resolve c.boundary c.body

theorem CompositeDef.delegation_empty (c : CompositeDef) (hp : c.boundary.properties = [])
    (hr : c.boundary.regions = []) (hs : c.boundary.successors = []) : c.delegation = {} := by
  simp [delegation, BoundaryDelegation.resolve, hp, hr, hs]

/-- Bind value ports and concrete input types. -/
def boundaryBindings (b : CompositeBoundary) : List Constraint :=
  let bindSide (pairs : List (PortSlot × List ValueId)) : List Constraint :=
    pairs.foldl (fun acc (slot, vals) =>
      let singleC :=
        match slot.elemVar?, vals with
        | some ev, [vid] => [Constraint.termEq ev (valTVar vid)]
        | _, _           => []
      acc ++ (bindValues slot.rangeVar vals ++ singleC)) []
  let inputs := b.operands.flatMap Prod.snd
  let typed := b.inputTypes.filterMap fun (v, t) =>
    if inputs.contains v then some (Constraint.termSat (valTVar v) (.eqConst t)) else none
  bindSide b.operands ++ bindSide b.results ++ typed

/-- The same positional equations as a branch to a common continuation.
    A zip alone would silently truncate an ill-sized return. -/
def returnBindings (results : List ValueId) (rows : List (List ValueId)) : List Constraint :=
  rows.flatMap fun row =>
    if results.length = row.length then (results.zip row).map forwardingEq
    else [.intRel .eq (.const results.length) (.const row.length)]

def CompositeDef.bindingFormula (c : CompositeDef) : Formula :=
  let symDefCs := bindSymbolTableDefs c.boundary.isSymbolTable c.body
  let links := c.delegation.formula
  let exits := returnBindings (c.boundary.results.flatMap Prod.snd) c.body.returnRows
  ⟨boundaryBindings c.boundary ++ symDefCs ++ (exits ++ links.core), links.opaques⟩

/-- Exact inlined formula of a composite definition `c`. -/
def compositeInlinedFormula (c : CompositeDef) : Formula :=
  (regionFormula c.body).append c.bindingFormula

/-- External (boundary) variable sets of a composite definition. -/
structure ExtVars where
  tVars : List VarId
  iVars : List VarId
  rVars : List VarId
  deriving Repr

def CompositeBoundary.extVars (b : CompositeBoundary) : ExtVars :=
  let opT := b.operands.filterMap (fun p => p.1.elemVar?)
  let resT := b.results.filterMap (fun p => p.1.elemVar?)
  let propT := b.properties.flatMap (fun p => p.1.variables)
  let opR := b.operands.map (fun p => p.1.rangeVar)
  let resR := b.results.map (fun p => p.1.rangeVar)
  let regR := b.regions.foldl (fun acc p => acc ++ [p.1.entryArgRange, p.1.yieldedRange]) []
  let succR := b.successors.map (·.argRange)
  { tVars := opT ++ resT ++ propT
    iVars := []
    rVars := opR ++ resR ++ regR ++ succR }

/-- Full external variables of a composite, including unresolved external symbol signature vars. -/
def CompositeDef.extVars (c : CompositeDef) : ExtVars :=
  let base := c.boundary.extVars
  let symT := (collectUnresolvedSymUsesRegion c.boundary.isSymbolTable c.body).filterMap (·.sigVar?)
  { base with tVars := base.tVars ++ symT }

-- ============================================================================
-- 6. Structured Well-Formedness Diagnostics & Deep Intrinsic Checker
-- ============================================================================

structure WFDiagnostic where
  law     : String
  nodeId  : Option NodeId := none
  blockId : Option BlockId := none
  message : String
  deriving DecidableEq, Repr

structure WFReport where
  wellFormed  : Bool
  verdict     : Verdict
  diagnostics : List WFDiagnostic
  environmentChecks : List (EnvironmentUse × Verdict) := []
  deriving DecidableEq, Repr

def wfGuard (cond : Bool) (law : String) (nid : Option NodeId) (bid : Option BlockId)
    (msg : String) : List WFDiagnostic :=
  if cond then [] else [{ law := law, nodeId := nid, blockId := bid, message := msg }]

mutual
def diagRegionL1 (outerInScope : List ValueId) (r : IRRegion) : List WFDiagnostic :=
  match r.kind with
  | .graphRegion =>
      let localScope := outerInScope ++ regionTopLevelDefined r
      diagBlocksChildrenL1 localScope r.blocks
  | .ssaCFG =>
      let entryDiag := wfGuard (entryBlockHasNoPreds r) "L1" none (r.blocks.head?.map (·.id))
        s!"entry block of region '{r.id}' has incoming CFG predecessor(s)"
      let doms := computeDominators r
      entryDiag ++ diagBlocksDominanceL1 outerInScope r doms r.blocks
termination_by sizeOf r

private def diagBlocksChildrenL1 (inScope : List ValueId) : List IRBlock → List WFDiagnostic
  | [] => []
  | ⟨bid, _, nodes⟩ :: bs =>
      diagNodesChildrenL1 inScope bid nodes ++ diagBlocksChildrenL1 inScope bs
termination_by bs => sizeOf bs

private def diagNodesChildrenL1 (inScope : List ValueId) (bid : BlockId) :
    List IRNode → List WFDiagnostic
  | [] => []
  | n :: ns =>
      have := n.sizeOf_regions_lt
      let childScope := if n.schema.mechanisms.placement.isolatedFromAbove then [] else inScope
      let badOps := (nodeAllOperands n).filter (fun v => !inScope.contains v)
      let opDiags := badOps.map fun v =>
        { law := "L1", nodeId := some n.id, blockId := some bid,
          message := s!"operand '{v}' of '{n.schema.fullName}' is not in scope (GraphRegion / IsolatedFromAbove)" }
      opDiags ++ diagRegionsL1 childScope n.regions ++ diagNodesChildrenL1 inScope bid ns
termination_by ns => sizeOf ns

private def diagBlocksDominanceL1 (outerInScope : List ValueId) (r : IRRegion)
    (doms : List (BlockId × List BlockId)) : List IRBlock → List WFDiagnostic
  | [] => []
  | ⟨bid, args, nodes⟩ :: bs =>
      diagNodesDominanceL1 outerInScope r doms bid (outerInScope ++ args) nodes ++
      diagBlocksDominanceL1 outerInScope r doms bs
termination_by bs => sizeOf bs

private def diagNodesDominanceL1 (outerInScope : List ValueId) (r : IRRegion)
    (doms : List (BlockId × List BlockId)) (bid : BlockId)
    (blockSoFar : List ValueId) : List IRNode → List WFDiagnostic
  | [] => []
  | n :: ns =>
      have := n.sizeOf_regions_lt
      let domOk (v : ValueId) : Bool :=
        if blockSoFar.contains v then true
        else
          match findDefInRegion r v with
          | none => false
          | some (defBid, _) => defBid != bid && blockDominates doms defBid bid
      let badOps := (nodeAllOperands n).filter (fun v => !domOk v)
      let opDiags := badOps.map fun v =>
        { law := "L1", nodeId := some n.id, blockId := some bid,
          message := s!"operand '{v}' of '{n.schema.fullName}' does not dominate this use" }
      let childScope :=
        if n.schema.mechanisms.placement.isolatedFromAbove then []
        else
          let domBlockDefs :=
            r.blocks.foldl (fun acc b2 =>
              if b2.id != bid && blockDominates doms b2.id bid then
                acc ++ b2.args ++ b2.nodes.foldl (fun a2 m => a2 ++ nodeAllResults m) []
              else acc) []
          blockSoFar ++ domBlockDefs
      opDiags ++ diagRegionsL1 childScope n.regions ++
      diagNodesDominanceL1 outerInScope r doms bid (blockSoFar ++ nodeAllResults n) ns
termination_by ns => sizeOf ns

private def diagRegionsL1 (inScope : List ValueId) : List IRRegion → List WFDiagnostic
  | [] => []
  | r :: rs => diagRegionL1 inScope r ++ diagRegionsL1 inScope rs
termination_by rs => sizeOf rs
end

private theorem operands_ok {α β : Type} (xs : List α) (p : α → Bool) (msg : α → β)
    (h : xs.all p = true) : ((xs.filter (fun x => !p x)).map msg) = [] := by
  simpa [List.filter_eq_nil_iff, List.all_eq_true] using h

mutual
private theorem diagRegionL1_empty_aux (s : List ValueId) (r : IRRegion) (h : checkRegionWF_L1 s r = true) :
    diagRegionL1 s r = [] := by
  rw [diagRegionL1]
  rw [checkRegionWF_L1] at h
  cases hk : r.kind <;> simp only [hk, Bool.and_eq_true] at h
  · simpa only [wfGuard, h.1, ↓reduceIte, List.nil_append] using
      diagDominance_empty s r (computeDominators r) r.blocks h.2
  · exact diagChildren_empty _ r.blocks h
termination_by sizeOf r

private theorem diagChildren_empty (s : List ValueId) (bs : List IRBlock)
    (h : checkBlocksChildrenL1 s bs = true) : diagBlocksChildrenL1 s bs = [] := by
  cases bs with
  | nil => rw [diagBlocksChildrenL1]
  | cons b bs =>
    cases b with | mk bid args ns =>
      rw [checkBlocksChildrenL1, Bool.and_eq_true] at h
      rw [diagBlocksChildrenL1, diagChildNodes_empty s bid ns h.1, diagChildren_empty s bs h.2]; rfl
termination_by sizeOf bs

private theorem diagChildNodes_empty (s : List ValueId) (bid : BlockId) (ns : List IRNode)
    (h : checkNodesChildrenL1 s ns = true) : diagNodesChildrenL1 s bid ns = [] := by
  cases ns with
  | nil => rw [diagNodesChildrenL1]
  | cons n ns =>
    have := n.sizeOf_regions_lt
    rw [checkNodesChildrenL1, Bool.and_eq_true, Bool.and_eq_true] at h
    rw [diagNodesChildrenL1]
    simp only [operands_ok _ _ _ h.1.1, diagRegionsL1_empty _ n.regions h.1.2,
      diagChildNodes_empty s bid ns h.2, List.append_nil]
termination_by sizeOf ns
decreasing_by all_goals subst_vars <;> simp_wf <;> omega

private theorem diagDominance_empty (s : List ValueId) (r : IRRegion) (d : List (BlockId × List BlockId))
    (bs : List IRBlock) (h : checkBlocksDominanceL1 s r d bs = true) : diagBlocksDominanceL1 s r d bs = [] := by
  cases bs with
  | nil => rw [diagBlocksDominanceL1]
  | cons b bs =>
    cases b with | mk bid args ns =>
      rw [checkBlocksDominanceL1, Bool.and_eq_true] at h
      rw [diagBlocksDominanceL1, diagNodesDominance_empty s r d bid 0 _ ns h.1,
        diagDominance_empty s r d bs h.2]; rfl
termination_by sizeOf bs

private theorem diagNodesDominance_empty (s : List ValueId) (r : IRRegion) (d : List (BlockId × List BlockId))
    (bid : BlockId) (i : Nat) (scope : List ValueId) (ns : List IRNode)
    (h : checkNodesDominanceL1 s r d bid i scope ns = true) : diagNodesDominanceL1 s r d bid scope ns = [] := by
  cases ns with
  | nil => rw [diagNodesDominanceL1]
  | cons n ns =>
    have := n.sizeOf_regions_lt
    rw [checkNodesDominanceL1, Bool.and_eq_true, Bool.and_eq_true] at h
    rw [diagNodesDominanceL1]
    simp only [operands_ok _ _ _ h.1.1, diagRegionsL1_empty _ n.regions h.1.2,
      diagNodesDominance_empty s r d bid (i+1) _ ns h.2, List.append_nil]
termination_by sizeOf ns
decreasing_by all_goals subst_vars <;> simp_wf <;> omega

private theorem diagRegionsL1_empty (s : List ValueId) (rs : List IRRegion) (h : checkRegionsWF_L1 s rs = true) :
    diagRegionsL1 s rs = [] := by
  cases rs with
  | nil => rw [diagRegionsL1]
  | cons r rs =>
    rw [checkRegionsWF_L1, Bool.and_eq_true] at h
    rw [diagRegionsL1, diagRegionL1_empty_aux s r h.1, diagRegionsL1_empty s rs h.2]; rfl
termination_by sizeOf rs
end

/-- The diagnostic path uses the same hierarchical dominance test as structural WF. -/
theorem diagRegionL1_empty (s : List ValueId) (r : IRRegion) (h : checkRegionWF_L1 s r = true) :
    diagRegionL1 s r = [] :=
  diagRegionL1_empty_aux s r h

def checkIndexingMapsDimConsistent (n : IRNode) : Bool :=
  match n.propTerms.find? (fun kv => kv.1 == "indexing_maps") with
  | some (_, some (.list ms)) =>
      let affineMaps := ms.filterMap fun t => match t with | .affine m => some m | _ => none
      match affineMaps with
      | [] => true
      | m0 :: rest => rest.all (fun m => m.numDims == m0.numDims)
  | _ => true

/-- A positional claim is specific to the grouping in which it was read. -/
def checkNodeInterfacesWF (bid : BlockId) (n : IRNode) : List WFDiagnostic :=
  let ifaces := n.schema.mechanisms.interfaces
  let fn := n.schema.fullName
  let totalOps := n.operandVals.foldl (fun a g => a + g.length) 0
  let partition := (n.operandVals.map List.length, n.resultVals.map List.length)
  let shape := n.schema.mechanisms.segment
  let valid := shape.observed?.all (· == partition) && shape.alignments.all fun columns =>
    (Rows.make columns ((partition.1 ++ partition.2).map List.range)).isSome
  let positions := wfGuard (valid && n.schema.mechanisms.flow.routing.valid n.transferTable)
    "Interface" (some n.id) (some bid) s!"Position evidence for '{fn}' uses a different grouping"
  let loopDiags :=
    if !ifaces.isLoopLike then []
    else
      let ok := !n.regions.isEmpty && n.regions.any (fun r => !r.blocks.isEmpty)
      wfGuard ok "Interface" (some n.id) (some bid)
        s!"LoopLikeOp '{fn}' must have a non-empty body region with at least one block"
  let branchDiags :=
    if !ifaces.isBranchOp then []
    else
      let ok := n.schema.mechanisms.placement.isTerminator && !n.successors.isEmpty
      wfGuard ok "Interface" (some n.id) (some bid)
        s!"BranchOp '{fn}' must be a terminator with at least one successor block"
  let ossDiags :=
    if !ifaces.isOffsetSizeStride then []
    else
      let getListLen (k : String) : Option Nat :=
        match n.propTerms.find? (fun kv => kv.1 == k) with
        | some (_, some (.list xs)) => some xs.length
        | _ => none
      let listsOk :=
        match getListLen "static_offsets", getListLen "static_sizes", getListLen "static_strides" with
        | some a, some b, some c => a == b && b == c
        | _, _, _ => true
      let ok := totalOps >= 1 && listsOk
      wfGuard ok "Interface" (some n.id) (some bid)
        s!"OffsetSizeAndStrideOp '{fn}' has mismatched static_offsets/sizes/strides or missing source operand"
  positions ++ loopDiags ++ branchDiags ++ ossDiags

def checkCallSiteInSymTable (symTab? : Option IRRegion) (n : IRNode) : Bool :=
  match symTab? with
  | none => true
  | some symReg =>
      n.schema.mechanisms.symbol.symbolUses.all fun u =>
        match resolveNodeSymUsePath? n u with
        | none => true
        | some path =>
            match lookupSymbolPath symReg path true with
            | none => true
            | some entry =>
                if u.expectedOp?.any (· != entry.opName) then false else
                match entry.fnSig? with
                | some (.ctor "builtin" "fn" [.list ins, .list outs])
                | some (.ctor "builtin" "function" [.ctor "builtin" "tuple" ins, .ctor "builtin" "tuple" outs]) =>
                    let actualIns := n.operandVals.foldl (fun a g => a + g.length) 0
                    let actualOuts := n.resultVals.foldl (fun a g => a + g.length) 0
                    actualIns == ins.length && actualOuts == outs.length
                | _ =>
                    match entry.signatureDomains? with
                    | none => true
                    | some (ins, outs) =>
                      n.operandVals.flatten.length == ins.length && n.resultVals.flatten.length == outs.length

mutual
def diagRegionStruct (parent? : Option OpName) (ancestors : List OpName)
    (noTermAllowed : Bool) (isSymTab : Bool) (symTab? : Option IRRegion) (r : IRRegion) :
    List WFDiagnostic :=
  let activeSymTab := if isSymTab then some r else symTab?
  let l5 :=
    if isSymTab then
      wfGuard (checkSymbolTableUnique_L5 r) "L5" none none
        s!"duplicate symbol definition in SymbolTable region '{r.id}'"
    else []
  let l4 :=
    match r.kind with
    | .graphRegion => []
    | .ssaCFG =>
        r.blocks.foldl (fun acc b =>
          let midDiags :=
            if checkNoMidBlockTerminators_L4 b.nodes then []
            else [{ law := "L4", nodeId := none, blockId := some b.id,
                    message := s!"terminator op appears before end of block '{b.id}'" }]
          let endDiags :=
            match b.nodes.getLast? with
            | none =>
                wfGuard noTermAllowed "L4" none (some b.id)
                  s!"empty block '{b.id}' missing required terminator"
            | some last =>
                wfGuard (noTermAllowed || last.schema.mechanisms.placement.isTerminator)
                  "L4" (some last.id) (some b.id)
                  s!"last op '{last.schema.fullName}' in block '{b.id}' is not a terminator" ++
                wfGuard (checkRegionBranchTerminator_L4 last)
                  "L4" (some last.id) (some b.id)
                  s!"RegionBranchTerminator '{last.schema.fullName}' violates L4 (must be terminator with 0 results & 0 successors)" ++
                wfGuard (checkBlockSuccessors_L4 r last)
                  "L4" (some last.id) (some b.id)
                  s!"terminator '{last.schema.fullName}' has invalid successor target or mismatched block-arg count"
          acc ++ midDiags ++ endDiags) []
  l5 ++ l4 ++ diagBlocksStruct parent? ancestors activeSymTab r.blocks
termination_by sizeOf r

def diagBlocksStruct (parent? : Option OpName) (ancestors : List OpName)
    (symTab? : Option IRRegion) : List IRBlock → List WFDiagnostic
  | [] => []
  | ⟨bid, _, nodes⟩ :: bs =>
      diagNodesStruct parent? ancestors symTab? bid nodes ++
      diagBlocksStruct parent? ancestors symTab? bs
termination_by bs => sizeOf bs

def diagNodesStruct (parent? : Option OpName) (ancestors : List OpName)
    (symTab? : Option IRRegion) (bid : BlockId) : List IRNode → List WFDiagnostic
  | [] => []
  | n :: ns =>
      have := n.sizeOf_regions_lt
      let fn := n.schema.fullName
      let pDiags :=
        wfGuard (checkNodePlacement parent? ancestors n) "Placement" (some n.id) (some bid)
          s!"op '{fn}' violates HasParent/HasAncestor placement constraint (parent={repr parent?})"
      let segDiags :=
        wfGuard (checkNodeSegments_L3 n) "L3" (some n.id) (some bid)
          s!"op '{fn}' violates operand/result slot arity or SameVariadicSize" ++
        wfGuard (checkNodeRegionSlots_L3 n) "L3" (some n.id) (some bid)
          s!"op '{fn}' violates region count or SingleBlock constraint"
      let flowOk :=
        n.schema.mechanisms.flow.regionBranches.all (fun e =>
          (match e.src with | .parent => true | .regionTerm idx _ => idx < n.regions.length) &&
          (match e.dst with | .parentExit => true | .regionEntry idx => idx < n.regions.length)) &&
        n.schema.mechanisms.flow.invocationBounds.all InvocationBounds.isValid
      let flowDiags :=
        wfGuard flowOk "L4" (some n.id) (some bid)
          s!"op '{fn}' has out-of-bounds RegionBranch edge or invalid InvocationBounds"
      let callDiags :=
        wfGuard (checkCallSiteInSymTable symTab? n) "L5" (some n.id) (some bid)
          s!"symbol use in '{fn}' has an unexpected target or mismatched callee arity"
      let successorDiags :=
        wfGuard (n.schema.successors.isEmpty || !n.schema.successors.all (·.variadicity == .single) ||
          fixedSuccessors n) "L4" (some n.id) (some bid)
          s!"op '{fn}' has a different number of successors than declared"
      let aliasDiags :=
        wfGuard (aliasSlotsValid n) "L6" (some n.id) (some bid)
          s!"op '{fn}' has invalid alias or forwarding slots"
      let affineDiags :=
        wfGuard (checkIndexingMapsDimConsistent n) "L7" (some n.id) (some bid)
          s!"op '{fn}' has indexing_maps with inconsistent iteration-space numDims"
      let ifaceDiags := checkNodeInterfacesWF bid n
      let childNoTerm := n.schema.mechanisms.placement.noTerminator
      let childSymTab := n.schema.mechanisms.symbol.isSymbolTable
      pDiags ++ segDiags ++ flowDiags ++ callDiags ++ successorDiags ++ aliasDiags ++ affineDiags ++ ifaceDiags ++
      diagRegionsStruct (some fn) (fn :: ancestors) childNoTerm childSymTab symTab? n.regions ++
      diagNodesStruct parent? ancestors symTab? bid ns
termination_by ns => sizeOf ns

def diagRegionsStruct (parent? : Option OpName) (ancestors : List OpName)
    (noTerm : Bool) (isSymTab : Bool) (symTab? : Option IRRegion) : List IRRegion → List WFDiagnostic
  | [] => []
  | r :: rs =>
      diagRegionStruct parent? ancestors (noTerm || r.kind == .graphRegion) isSymTab symTab? r ++
      diagRegionsStruct parent? ancestors noTerm isSymTab symTab? rs
termination_by rs => sizeOf rs
end

private theorem foldDiagnostics {α : Type} (xs : List α) (f g : α → List WFDiagnostic)
    (acc : List WFDiagnostic) :
    xs.foldl (fun ds x => ds ++ f x ++ g x) acc = [] ↔
    acc = [] ∧ ∀ x ∈ xs, f x = [] ∧ g x = [] := by
  induction xs generalizing acc <;> simp [*, and_assoc]

theorem wfGuard_empty (c law nid bid msg) : wfGuard c law nid bid msg = [] ↔ c = true := by
  cases c <;> simp [wfGuard]

/-- Separate region invariants from node diagnostics in the active symbol scope. -/
theorem diagRegionStruct_iff (p anc nt sym tab r) :
    diagRegionStruct p anc nt sym tab r = [] ↔
    (if sym then checkSymbolTableUnique_L5 r else true) = true ∧ checkRegionTerminators_L4 nt r = true ∧
      diagBlocksStruct p anc (if sym then some r else tab) r.blocks = [] := by
  rw [diagRegionStruct]
  simp only [List.append_eq_nil_iff, and_assoc]
  apply and_congr
  · cases sym <;> simp [wfGuard_empty]
  apply and_congr_left'
  rw [checkRegionTerminators_L4]
  cases r.kind with
  | graphRegion => simp
  | ssaCFG =>
    rw [foldDiagnostics, and_iff_right rfl, List.all_eq_true]
    apply forall_congr'; intro b; apply forall_congr'; intro _
    cases h : b.nodes.getLast? <;> cases hm : checkNoMidBlockTerminators_L4 b.nodes <;>
      simp only [wfGuard_empty, List.append_eq_nil_iff, Bool.and_eq_true, ↓reduceIte, Bool.false_eq_true,
        true_and, false_and, List.cons_ne_nil]

/-- Value IDs denote IR identities throughout a graph, including nested
    regions. Boundary uses do not introduce new definitions. -/
def CompositeDef.uniqueSSA (c : CompositeDef) : Bool :=
  c.unambiguousInputs && decide (regionAllDefined c.body).Nodup

/-- Full deep recursive intrinsic structural well-formedness check across
    L1 (unique definitions, dominance and isolation), Placement (`HasParent`/`HasAncestor`),
    L3 (segments/`SingleBlock`), L4 (terminators/successors/`RegionBranchTerminator`),
    and L5 (recursive `SymbolTable` uniqueness). -/
def checkCompositeWF (c : CompositeDef) : Bool :=
  let boundInputs := c.boundary.operands.foldl (fun acc (_, vs) => acc ++ vs) []
  let initAnc := match c.boundary.enclosingOp? with | some p => [p] | none => []
  let l1 := checkRegionWF_L1 boundInputs c.body
  let l3 := checkRegionSegments_L3_deep c.body
  let pl := checkRegionPlacement_deep c.boundary.enclosingOp? initAnc c.body
  let l4 := checkRegionTerminators_L4_deep (c.boundary.regionKind == .graphRegion) c.body
  let l5 := checkRegionSymbols_L5_deep c.boundary.isSymbolTable c.body
  c.uniqueSSA && l1 && l3 && pl && l4 && l5

/-- A block in `r` is an exit block iff it has no outgoing CFG successor edges. -/
def isExitBlock (b : IRBlock) : Bool :=
  (blockSuccIds b).isEmpty

/-- All exit blocks of `r`. -/
def exitBlocks (r : IRRegion) : List IRBlock :=
  r.blocks.filter isExitBlock

/-- Executable three-valued check for boundary output visibility across all exits:
    - `.unknown` when `r` has NO exit block (nothing yields the boundary output);
    - `.accept` when `r` has at least one exit block, `defBlk` exists in `r`, and
      `defBlk` dominates every exit (trivially in `graphRegion`, via `computeDominators`
      in `ssaCFG`);
    - `.reject` otherwise. -/
def checkBoundaryOutputVisibility (r : IRRegion) (defBlk : BlockId) : Verdict :=
  let exits := exitBlocks r
  match exits with
  | [] => .unknown
  | _ :: _ =>
      let hasDef := r.blocks.any (fun b => b.id == defBlk)
      let doms := computeDominators r
      let domOk := match r.kind with
        | .ssaCFG      => exits.all (fun eb => blockDominates doms defBlk eb.id)
        | .graphRegion => true
      if hasDef && domOk then .accept else .reject

/-- True iff block `b` terminates with an explicit boundary-yielding terminator
    (`ReturnLike` or `RegionBranchTerminator`) whose operand count matches `expectedArity`.
    In a multi-exit CFG where every exit yields its own branch values (e.g. `func.return`
    or `scf.yield`), each exit's operands are already dominance-checked at that exit by L1
    rather than requiring a single cross-exit dominating SSA definition. -/
def blockYieldsBoundary (b : IRBlock) (expectedArity : Nat) : Bool :=
  match blockTerminator? b with
  | some t =>
      (t.schema.mechanisms.placement.returnLike ||
       t.schema.mechanisms.flow.isRegionBranchTerminator) &&
      (nodeAllOperands t).length == expectedArity
  | none => false

def IRNode.hasPendingChecks (n : IRNode) : Bool :=
  n.signatureDomains?.isSome || !n.schema.formula.opaques.isEmpty || !(pendingBindings n).isEmpty ||
    !(n.successors.map (·.2.mode)).all (· == .exact)

theorem IRNode.hasPendingChecks_congr {a b : IRNode} (id : a.id = b.id) (schema : a.schema = b.schema)
    (terms : a.propTerms = b.propTerms) (types : a.propTypes = b.propTypes)
    (sig : a.signatureDomains? = b.signatureDomains?) (regs : a.regions.length = b.regions.length)
    (succ : a.successors.map (·.2.mode) = b.successors.map (·.2.mode)) :
    a.hasPendingChecks = b.hasPendingChecks := by
  have len : a.successors.length = b.successors.length := by simpa using congrArg List.length succ
  simp only [hasPendingChecks, pendingBindings, fixedRegions, fixedSuccessors, id, schema, terms, types, sig, regs, succ, len]
  rfl

/-- Find opaque predicates or unresolved callable signatures, including in nested regions. -/
def regionHasOpaques (r : IRRegion) : Bool :=
  r.blocks.any fun b => b.nodes.any fun n =>
    n.hasPendingChecks ||
      n.regions.any fun child => regionHasOpaques child
termination_by sizeOf r
decreasing_by
  have := r.sizeOf_blocks_lt
  have := b.sizeOf_nodes_lt
  have := n.sizeOf_regions_lt
  grind [→ List.sizeOf_lt_of_mem]

def IRNode.childScope (n : IRNode) : UseScope :=
  { owners := [n.schema.fullName]
    layouts := if n.schema.mechanisms.interfaces.isDataLayout || n.layoutScope?.isSome then
      [n.layoutScope?] else [] }

/-- The owner's requirements stay outside its scope. Only requirements in
    attached regions cross that boundary. -/
def IRNode.environmentUses (n : IRNode) : List EnvironmentUse :=
  let children := n.regions.flatMap fun r => r.blocks.flatMap fun b =>
    b.nodes.flatMap fun child => child.environmentUses
  n.schema.requirements ++ children.filterMap (EnvironmentUse.bind n.childScope)
termination_by sizeOf n
decreasing_by
  have := n.sizeOf_regions_lt
  have := r.sizeOf_blocks_lt
  have := b.sizeOf_nodes_lt
  grind [→ List.sizeOf_lt_of_mem]

def IRRegion.environmentUses (r : IRRegion) :=
  r.blocks.flatMap fun b => b.nodes.flatMap IRNode.environmentUses

def CompositeBoundary.requirements (b : CompositeBoundary) (uses : List EnvironmentUse) :=
  if b.bindsOwner then uses.filterMap (EnvironmentUse.bind { owners := b.enclosingOp?.toList })
  else uses

def CompositeDef.environmentUses (c : CompositeDef) :=
  c.boundary.requirements c.body.environmentUses

def CompositeBoundary.site (b : CompositeBoundary) : UseEnvironment :=
  if b.bindsOwner then b.environment
  else b.environment.enter { owners := b.enclosingOp?.toList }

def CompositeDef.environmentVerdict (c : CompositeDef) :=
  c.boundary.site.check c.environmentUses

structure BoundaryOutputReport where
  diagnostics : List WFDiagnostic := []
  unresolved  : Bool := false

/-- Every output must name a boundary input or a top-level definition.
    Per-exit yields need only local dominance, already checked by L1. -/
def checkBoundaryOutputs (c : CompositeDef) : BoundaryOutputReport :=
  let outputs := c.boundary.results.flatMap Prod.snd
  if outputs.isEmpty then {} else
  let inputs := c.boundary.operands.flatMap Prod.snd
  let exits := exitBlocks c.body
  let yielded := !exits.isEmpty && exits.all (fun b => blockYieldsBoundary b outputs.length)
  outputs.foldr (fun v acc =>
    if inputs.contains v then acc else
    match findDefInRegion c.body v with
    | none =>
      let diag : WFDiagnostic :=
        { law := "L1", message := s!"undefined boundary output '{v}'" }
      { acc with diagnostics := diag :: acc.diagnostics }
    | some (defBlk, _) =>
      if yielded then acc else
      match checkBoundaryOutputVisibility c.body defBlk with
      | .accept => acc
      | .unknown => { acc with unresolved := true }
      | .reject =>
        let diag : WFDiagnostic :=
          { law := "L1", blockId := some defBlk,
            message := s!"boundary output '{v}' defined in '{defBlk}' does not dominate all exit blocks" }
        { acc with diagnostics := diag :: acc.diagnostics }) {}

def diagBoundaryOutputExits (c : CompositeDef) : List WFDiagnostic :=
  (checkBoundaryOutputs c).diagnostics

def CompositeDef.hasPendingSymbols (c : CompositeDef) : Bool :=
  (collectUnresolvedSymUsesRegion c.boundary.isSymbolTable c.body).any (·.scope?.isSome)

private def diagSSA (c : CompositeDef) : List WFDiagnostic :=
  if !c.unambiguousInputs then
    [{ law := "L1", message := "a boundary input is redefined inside the body" }]
  else
    let defs := regionAllDefined c.body
    match defs.find? (fun v => defs.count v > 1) with
    | none => []
    | some v => [{ law := "L1", message := s!"duplicate SSA definition '{v}'" }]

/-- Check a definition before substitution. Its caller supplies the scoped
    checks only after the graph has been placed in the host. -/
def diagnoseDefinitionWF (c : CompositeDef) (atSite := false) : WFReport :=
  let boundInputs := c.boundary.operands.flatMap Prod.snd
  let initAnc := match c.boundary.enclosingOp? with | some p => [p] | none => []
  let boundary := checkBoundaryOutputs c
  let links := c.delegation
  let checks := if atSite then c.environmentUses.map fun q => (q, q.resolve c.boundary.site) else []
  let evidence := if atSite then c.environmentVerdict else Verdict.accept
  let structural := checkCompositeWF c
  let diags :=
    wfGuard (evidence != .reject) "Environment" none none
      (if c.boundary.site.consistent c.environmentUses then "incompatible use-site environment"
       else "the required roles have no common immediate owner") ++
    (if structural then [] else diagSSA c) ++
    diagRegionL1 boundInputs c.body ++ boundary.diagnostics ++
    (links.errors.map fun msg => { law := "Boundary", message := msg }) ++
    diagRegionStruct c.boundary.enclosingOp? initAnc
      (c.boundary.regionKind == .graphRegion) c.boundary.isSymbolTable none c.body
  let wf := structural && diags.isEmpty
  let verdict := if !wf then Verdict.reject
                 else if boundary.unresolved || regionHasOpaques c.body || c.hasPendingSymbols ||
                   evidence != .accept ||
                   !links.formula.opaques.isEmpty then .unknown
                 else .accept
  { wellFormed := wf, verdict, diagnostics := diags, environmentChecks := checks }

def diagnoseCompositeWF (c : CompositeDef) : WFReport :=
  diagnoseDefinitionWF c true

def checkCompositeWFVerdict (c : CompositeDef) : Verdict :=
  (diagnoseCompositeWF c).verdict

end Essence
