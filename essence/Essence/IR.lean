import Batteries.Data.List.Lemmas
import Essence.Term
import Essence.Verdict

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

structure PropertySlot where
  name       : String
  required   : Bool := true
  defaultVal : Option Term := none
  termVar    : VarId
  deriving Repr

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
  deriving Repr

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
  deriving Repr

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
  deriving DecidableEq, Repr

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

structure EffectMech where
  effects                : EffectSet := .unknown
  recursiveMemoryEffects : Bool := false
  aliasing               : List AliasingEdge := []
  speculatability        : Speculatability := .never
  deriving DecidableEq, Repr

def EffectMech.isPure (e : EffectMech) : Bool :=
  e.effects.isEmpty && e.speculatability == .always

-- Family 5: Variadic & Segment Layout
structure SegmentMech where
  attrSizedOperandSegments   : Bool := false
  attrSizedResultSegments    : Bool := false
  attrSizedRegionSegments    : Bool := false
  attrSizedSuccessorSegments : Bool := false
  sameVariadicOperandSize    : Bool := false
  sameVariadicResultSize     : Bool := false
  deriving DecidableEq, Repr

-- Family 6: Algebraic & Inference Properties
structure AlgebraicMech where
  sameOperandsAndResultType : Bool := false
  inferableResultSlots      : List Nat := []
  commutative               : Bool := false
  idempotent                : Bool := false
  constantLike              : Bool := false
  deriving DecidableEq, Repr

/-- Family 7: Core Mid/High-Level MLIR OpInterface Metadata
    (`DestinationStyle`, `Bufferizable`, `ViewLike`, `OffsetSizeAndStride`,
     `LoopLike`, `Branch`, `InferShapedType`, `ValueBounds`, `DataLayout`). -/
structure InterfaceMech where
  isDestinationStyle   : Bool := false
  isBufferizable       : Bool := false
  isViewLike           : Bool := false
  isOffsetSizeStride   : Bool := false
  isLoopLike           : Bool := false
  isBranchOp           : Bool := false
  isInferShapedType    : Bool := false
  isValueBounds        : Bool := false
  isDataLayout         : Bool := false
  deriving DecidableEq, Repr

/-- Unified 7-family mechanism bundle (replaces C++ Traits + Interfaces). -/
structure Mechanisms where
  placement  : PlacementMech := {}
  flow       : FlowMech      := {}
  symbol     : SymbolMech    := {}
  effect     : EffectMech    := {}
  segment    : SegmentMech   := {}
  algebraic  : AlgebraicMech := {}
  interfaces : InterfaceMech := {}
  deriving Repr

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
  deriving Repr

def OpSchema.fullName (s : OpSchema) : String :=
  if s.dialect.isEmpty then s.name else s.dialect ++ "." ++ s.name

mutual
structure IRNode where
  id               : NodeId
  schema           : OpSchema
  operandVals      : List (List ValueId)               := []
  resultVals       : List (List ValueId)               := []
  propTerms        : List (String × Option Term)       := []
  regions          : List IRRegion                     := []
  successors       : List (BlockId × List ValueId)     := []
  discardableAttrs : List (String × Term)              := []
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
  /-- Optional type evidence for concrete invocations. Generic signatures leave it empty. -/
  inputTypes    : List (ValueId × Term) := []
  operands      : List (PortSlot × List ValueId)   := []
  results       : List (PortSlot × List ValueId)   := []
  properties    : List (PropertySlot × Option (NodeId × String)) := []
  regions       : List (RegionSlot × Option RegionId) := []
  successors    : List SuccessorSlot               := []
  isSymbolTable : Bool                             := false
  symbolDef?    : Option (Visibility × String)     := none
  regionKind    : RegionKind                       := .ssaCFG
  enclosingOp?  : Option OpName                    := none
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
      | [] => (b.id, [b.id])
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
  n.operandVals.flatten ++ (n.successors.map Prod.snd).flatten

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

def checkNodePlacement (parent? : Option OpName) (ancestors : List OpName) (n : IRNode) : Bool :=
  let parentOk :=
    match n.schema.mechanisms.placement.hasParent, parent? with
    | some allowed, some p => allowed.contains p
    | _, _ => true
  let ancOk :=
    match n.schema.mechanisms.placement.hasAncestor, ancestors with
    | some allowed, _ :: _ => ancestors.any fun a => allowed.contains a
    | _, _ => true
  parentOk && ancOk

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
    | some targetBlk => passArgs.length == targetBlk.args.length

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
      some { name := symName, vis := vis, opName := n.schema.fullName, fnSig? := fnSig? }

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

/-- Find a nested `SymbolTable` child node defining symbol `name` inside region `r`,
    respecting MLIR visibility (`priv` hidden when `isLocal = false`). -/
def findNestedSymbolTableNode? (r : IRRegion) (name : String) (isLocal : Bool) : Option IRNode :=
  r.blocks.findSome? fun b =>
    b.nodes.find? fun n =>
      if n.schema.mechanisms.symbol.isSymbolTable then
        match extractNodeSymbolDef? n with
        | some e =>
            e.name == name &&
            (match e.vis with
             | .priv => isLocal
             | .pub | .nested => true)
        | none => false
      else false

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

def instantiateEffectTarget (n : IRNode) : EffectTarget → EffectTarget
  | .operandSlot idx =>
      match (n.operandVals[idx]?).bind List.head? with
      | some v => .val v
      | none   => .global
  | .resultSlot idx =>
      match (n.resultVals[idx]?).bind List.head? with
      | some v => .val v
      | none   => .global
  | other => other

def instantiateNodeOwnEffects (n : IRNode) : EffectSet :=
  match n.schema.mechanisms.effect.effects with
  | .unknown => .unknown
  | .known es =>
      .known (es.map fun e => { e with target := instantiateEffectTarget n e.target })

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

mutual
/-- Collect backward value-flow / aliasing edges `(dst, src)`: if `dst` escapes, `src` escapes!
    Includes:
    1. Declared `aliasing` edges (`resultSlot ← operandSlot`, e.g. `memref.subview`, `DestinationStyle`);
    2. RegionBranch terminator yields flowing to parent results;
    3. Values written into an escaping target buffer (`write` effect where another operand is stored). -/
def collectEscapeEdgesRegion (r : IRRegion) : List (ValueId × ValueId) :=
  collectEscapeEdgesBlocks r.blocks
termination_by sizeOf r

def collectEscapeEdgesBlocks : List IRBlock → List (ValueId × ValueId)
  | [] => []
  | ⟨_, _, nodes⟩ :: bs => collectEscapeEdgesNodes nodes ++ collectEscapeEdgesBlocks bs
termination_by bs => sizeOf bs

def collectEscapeEdgesNodes : List IRNode → List (ValueId × ValueId)
  | [] => []
  | n :: ns =>
      have := n.sizeOf_regions_lt
      let aliasEdges := n.schema.mechanisms.effect.aliasing.foldl (fun acc ae =>
        let rs := (n.resultVals[ae.resultSlot]?).getD []
        let os := (n.operandVals[ae.operandSlot]?).getD []
        acc ++ (rs.zip os)) []
      let yieldEdges := n.regions.foldl (fun acc reg =>
        let termOps := reg.blocks.filterMap fun blk =>
          match blk.nodes.getLast? with
          | some t => if t.schema.mechanisms.flow.isRegionBranchTerminator then some t else none
          | none => none
        let termVals := termOps.foldl (fun a2 t => a2 ++ t.operandVals.flatten) []
        let parRes := n.resultVals.flatten
        acc ++ (parRes.zip termVals)) []
      aliasEdges ++ yieldEdges ++ collectEscapeEdgesRegions n.regions ++ collectEscapeEdgesNodes ns
termination_by ns => sizeOf ns

def collectEscapeEdgesRegions : List IRRegion → List (ValueId × ValueId)
  | [] => []
  | r :: rs => collectEscapeEdgesRegion r ++ collectEscapeEdgesRegions rs
termination_by rs => sizeOf rs
end

/-- Fixed-point backward escape closure from `boundaryOutputs` along `edges`. -/
def computeEscapingValues (edges : List (ValueId × ValueId)) (seeds : List ValueId) : List ValueId :=
  let step (esc : List ValueId) : List ValueId :=
    edges.foldl (fun acc (dst, src) =>
      if acc.contains dst && !acc.contains src then src :: acc else acc) esc
  let rec loop : Nat → List ValueId → List ValueId
    | 0, acc => acc
    | k + 1, acc => loop k (step acc)
  loop (edges.length + 1) seeds

/-- L6: Eliminate effects targeting strictly local, non-escaping allocations (`Alloc/Read/Write/Free`). -/
def eliminateLocalEffects (raw : EffectSet) (localAllocs escaping : List ValueId) : EffectSet :=
  match raw with
  | .unknown => .unknown
  | .known es =>
      .known (es.filter fun e =>
        match e.target with
        | .val v => !(localAllocs.contains v && !escaping.contains v)
        | _      => true)

theorem eliminateLocalEffects_preserves_escaping (es : List EffectInstance)
    (localAllocs escaping : List ValueId) (e : EffectInstance) (he : e ∈ es)
    (hkeep : match e.target with
             | .val v => !localAllocs.contains v ∨ escaping.contains v
             | _      => True) :
    ∀ out, eliminateLocalEffects (.known es) localAllocs escaping = .known out → e ∈ out := by
  intro out hout
  simp only [eliminateLocalEffects, EffectSet.known.injEq] at hout
  subst hout
  simp only [List.mem_filter]
  refine ⟨he, ?_⟩
  cases ht : e.target with
  | val v =>
      rw [ht] at hkeep
      rcases hkeep with hnl | hesc
      · cases hc : localAllocs.contains v <;> simp_all
      · simp only [hesc, Bool.not_true, Bool.and_false, Bool.not_false]
  | operandSlot _ | resultSlot _ | symRef _ | global => rfl

theorem eliminateLocalEffects_all_local_pure (es : List EffectInstance)
    (localAllocs escaping : List ValueId)
    (hall : ∀ e ∈ es, ∃ v, e.target = .val v ∧ localAllocs.contains v = true ∧ escaping.contains v = false) :
    eliminateLocalEffects (.known es) localAllocs escaping = .known [] := by
  simp only [eliminateLocalEffects, EffectSet.known.injEq]
  induction es with
  | nil => rfl
  | cons hd tl ih =>
      obtain ⟨v, htv, hloc, hnesc⟩ := hall hd (by simp)
      simp only [List.filter_cons, htv, hloc, hnesc, Bool.not_false, Bool.and_self, Bool.not_true]
      exact ih (fun e he => hall e (by simp [he]))

-- ============================================================================
-- 5. Recursive Graph Constraint Instantiation (`graphFormula`: Inlined Semantics)
-- ============================================================================

def nsVar (pfx : String) (v : VarId) : VarId := pfx ++ "." ++ v

def valTVar (v : ValueId) : VarId := "$val." ++ v

def slotRVar (pfx : String) (slot : String) : VarId := pfx ++ "." ++ slot

def symSigVar (path : List String) : VarId := "$sym." ++ String.intercalate "::" path

/-- Extract the concrete symbol path targeted by a `SymbolUseSpec` on node `n`. -/
def resolveNodeSymUsePath? (n : IRNode) (u : SymbolUseSpec) : Option (List String) :=
  match u.symName? with
  | some p => some p
  | none =>
      match n.propTerms.find? (fun kv => kv.1 == u.propVar) with
      | some (_, some (.atom (.symRef p))) => some p
      | some (_, some (.atom (.str s)))    => some [s]
      | _ => none

-- L5: Collect all unresolved SymbolUseSpecs bubbling out of a region (respecting nested SymbolTables).
mutual
def collectUnresolvedSymUsesRegion (isSymTab : Bool) (r : IRRegion) : List SymbolUseSpec :=
  let raw := collectUnresolvedSymUsesBlocks r.blocks
  if isSymTab then
    raw.filter fun u =>
      match u.symName? with
      | some path => (lookupSymbolPath r path true).isNone
      | none => true
  else raw
termination_by sizeOf r

def collectUnresolvedSymUsesBlocks : List IRBlock → List SymbolUseSpec
  | [] => []
  | ⟨_, _, nodes⟩ :: bs => collectUnresolvedSymUsesNodes nodes ++ collectUnresolvedSymUsesBlocks bs
termination_by bs => sizeOf bs

def collectUnresolvedSymUsesNodes : List IRNode → List SymbolUseSpec
  | [] => []
  | n :: ns =>
      have := n.sizeOf_regions_lt
      let own := n.schema.mechanisms.symbol.symbolUses.map fun u =>
        let p? := resolveNodeSymUsePath? n u
        { u with
          symName? := p?
          sigVar?  := match p?, u.sigVar? with
                      | some p, some _ => some (symSigVar p)
                      | _, sv => sv }
      let child := collectUnresolvedSymUsesRegions n.schema.mechanisms.symbol.isSymbolTable n.regions
      own ++ child ++ collectUnresolvedSymUsesNodes ns
termination_by ns => sizeOf ns

def collectUnresolvedSymUsesRegions (isSymTab : Bool) : List IRRegion → List SymbolUseSpec
  | [] => []
  | r :: rs => collectUnresolvedSymUsesRegion isSymTab r ++ collectUnresolvedSymUsesRegions isSymTab rs
termination_by rs => sizeOf rs
end

/-- Bind symbol-use signature variables on node `n` to canonical `symSigVar path` variables. -/
private def bindNodeSymUses (n : IRNode) : List Constraint :=
  n.schema.mechanisms.symbol.symbolUses.filterMap fun u =>
    match resolveNodeSymUsePath? n u, u.sigVar? with
    | some path, some sv => some (.termEq (nsVar n.id sv) (symSigVar path))
    | _, _ => none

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

def bindSymbolTableDefs (isSymTab : Bool) (r : IRRegion) : List Constraint :=
  if isSymTab then
    (collectQualifiedSymDefsRegion [] true r).map fun (path, sigTerm) =>
      Constraint.termSat (symSigVar path) (.eqConst sigTerm)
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
  | .compatShp v₁ v₂ => .compatShp (nsVar pfx v₁) (nsVar pfx v₂)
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

/-- Bind a slot's `rangeVar` (and optional single `elemVar?`) to concrete SSA value ids. -/
private def bindPortSlot (pfx : String) (slot : PortSlot) (vals : List ValueId) : List Constraint :=
  let rVar := nsVar pfx slot.rangeVar
  let lenC := Constraint.rangeLenEq rVar (.const (vals.length : Int))
  let elemCs := (vals.zipIdx).map fun (vid, i) =>
    Constraint.rangeAt rVar (.const (i : Int)) (valTVar vid)
  let singleC :=
    match slot.elemVar?, vals with
    | some ev, [vid] => [Constraint.termEq (nsVar pfx ev) (valTVar vid)]
    | _, _           => []
  lenC :: elemCs ++ singleC

/-- Bind concrete `PropertySlot` terms into node constraints (L2). -/
private def bindNodeProps (n : IRNode) : List Constraint :=
  n.schema.properties.filterMap fun pslot =>
    match n.propTerms.find? (fun kv => kv.1 == pslot.name) with
    | some (_, some t) => some (.termSat (nsVar n.id pslot.termVar) (.eqConst t))
    | _ =>
        match pslot.defaultVal with
        | some dt => some (.termSat (nsVar n.id pslot.termVar) (.eqConst dt))
        | none    => none

/-- Bind `RegionBranch` edges (L4) for a region-bearing node `n`. -/
private def bindNodeRegionBranches (n : IRNode) : List Constraint :=
  -- Bind each owned region's entry block args and terminator yielded values to RegionSlot rangeVars
  let regBindings := (n.schema.regions.zip n.regions).foldl (fun acc (rslot, reg) =>
    let entryCs :=
      match reg.blocks.head? with
      | none => []
      | some eb =>
          let er := nsVar n.id rslot.entryArgRange
          Constraint.rangeLenEq er (.const (eb.args.length : Int)) ::
          (eb.args.zipIdx).map fun (vid, i) => Constraint.rangeAt er (.const (i : Int)) (valTVar vid)
    let yieldCs :=
      reg.blocks.foldl (fun a2 blk =>
        match blk.nodes.getLast? with
        | some termOp =>
            if termOp.schema.mechanisms.flow.isRegionBranchTerminator then
              let yvals := termOp.operandVals.flatten
              let yr := nsVar n.id rslot.yieldedRange
              a2 ++ (Constraint.rangeLenEq yr (.const (yvals.length : Int)) ::
                (yvals.zipIdx).map fun (vid, i) => Constraint.rangeAt yr (.const (i : Int)) (valTVar vid))
            else a2
        | none => a2) []
    acc ++ entryCs ++ yieldCs) []
  -- Enforce each declared RegionBranchEdge
  let edgeCs := n.schema.mechanisms.flow.regionBranches.map fun edge =>
    Constraint.rangeEq (nsVar n.id edge.srcRangeVar) (nsVar n.id edge.dstRangeVar)
  regBindings ++ edgeCs

mutual
/-- Flatten an entire nested IRRegion into its exact inlined `Formula`. -/
def regionFormula (r : IRRegion) : Formula :=
  let blockCs := blocksFormula r.blocks
  let succCs := r.blocks.foldl (fun acc b =>
    match blockTerminator? b with
    | none => acc
    | some termOp =>
        termOp.successors.foldl (fun a2 (dstId, argVals) =>
          match r.blocks.find? (fun b2 => b2.id == dstId) with
          | none => a2
          | some dstBlk =>
              a2 ++ (argVals.zip dstBlk.args).map fun (vArg, vParam) =>
                Constraint.termEq (valTVar vArg) (valTVar vParam)) acc) []
  Formula.append blockCs ⟨succCs, []⟩
termination_by sizeOf r

def blocksFormula : List IRBlock → Formula
  | [] => Formula.empty
  | ⟨_, _, nodes⟩ :: bs => Formula.append (nodesFormula nodes) (blocksFormula bs)
termination_by bs => sizeOf bs

def nodesFormula : List IRNode → Formula
  | [] => Formula.empty
  | n :: ns =>
      have := n.sizeOf_regions_lt
      let nodeBase := n.schema.formula.prefixVars n.id
      let opCs := (n.schema.operands.zip n.operandVals).foldl
        (fun acc (s, vs) => acc ++ bindPortSlot n.id s vs) []
      let resCs := (n.schema.results.zip n.resultVals).foldl
        (fun acc (s, vs) => acc ++ bindPortSlot n.id s vs) []
      let propCs := bindNodeProps n
      let rbCs := bindNodeRegionBranches n
      let symUseCs := bindNodeSymUses n
      let symDefCs :=
        if n.schema.mechanisms.symbol.isSymbolTable then
          n.regions.foldl (fun acc reg => acc ++ bindSymbolTableDefs true reg) []
        else []
      let childF := regionsFormula n.regions
      let thisF := Formula.append (Formula.append nodeBase ⟨opCs ++ resCs ++ propCs ++ rbCs ++ symUseCs ++ symDefCs, []⟩) childF
      Formula.append thisF (nodesFormula ns)
termination_by ns => sizeOf ns

def regionsFormula : List IRRegion → Formula
  | [] => Formula.empty
  | r :: rs => Formula.append (regionFormula r) (regionsFormula rs)
termination_by rs => sizeOf rs
end

/-- Bind external composite boundary slots to internal SSA values & delegated properties. -/
def boundaryBindings (b : CompositeBoundary) : List Constraint :=
  let bindSide (pairs : List (PortSlot × List ValueId)) : List Constraint :=
    pairs.foldl (fun acc (slot, vals) =>
      let lenC := Constraint.rangeLenEq slot.rangeVar (.const (vals.length : Int))
      let elemCs := (vals.zipIdx).map fun (vid, i) =>
        Constraint.rangeAt slot.rangeVar (.const (i : Int)) (valTVar vid)
      let singleC :=
        match slot.elemVar?, vals with
        | some ev, [vid] => [Constraint.termEq ev (valTVar vid)]
        | _, _           => []
      acc ++ (lenC :: elemCs ++ singleC)) []
  let propCs := b.properties.filterMap fun (pslot, target?) =>
    match target? with
    | some (nid, innerVar) => some (.termEq pslot.termVar (nsVar nid innerVar))
    | none => none
  let inputs := b.operands.flatMap Prod.snd
  let typed := b.inputTypes.filterMap fun (v, t) =>
    if inputs.contains v then some (Constraint.termSat (valTVar v) (.eqConst t)) else none
  bindSide b.operands ++ bindSide b.results ++ propCs ++ typed

/-- Exact inlined formula of a composite definition `c`. -/
def compositeInlinedFormula (c : CompositeDef) : Formula :=
  let symDefCs := bindSymbolTableDefs c.boundary.isSymbolTable c.body
  Formula.append (regionFormula c.body) ⟨boundaryBindings c.boundary ++ symDefCs, []⟩

/-- External (boundary) variable sets of a composite definition. -/
structure ExtVars where
  tVars : List VarId
  iVars : List VarId
  rVars : List VarId
  deriving Repr

def CompositeBoundary.extVars (b : CompositeBoundary) : ExtVars :=
  let opT := b.operands.filterMap (fun p => p.1.elemVar?)
  let resT := b.results.filterMap (fun p => p.1.elemVar?)
  let propT := b.properties.map (fun p => p.1.termVar)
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
  deriving DecidableEq, Repr

private def wfGuard (cond : Bool) (law : String) (nid : Option NodeId) (bid : Option BlockId)
    (msg : String) : List WFDiagnostic :=
  if cond then [] else [{ law := law, nodeId := nid, blockId := bid, message := msg }]

mutual
private def diagRegionL1 (outerInScope : List ValueId) (r : IRRegion) : List WFDiagnostic :=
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

private def checkIndexingMapsDimConsistent (n : IRNode) : Bool :=
  match n.propTerms.find? (fun kv => kv.1 == "indexing_maps") with
  | some (_, some (.list ms)) =>
      let affineMaps := ms.filterMap fun t => match t with | .affine m => some m | _ => none
      match affineMaps with
      | [] => true
      | m0 :: rest => rest.all (fun m => m.numDims == m0.numDims)
  | _ => true

/-- Executable structural verification of the 4 core mid/high-level MLIR OpInterface
    contracts (`DestinationStyle`, `LoopLike`, `Branch`, `OffsetSizeAndStride`). -/
private def checkNodeInterfacesWF (bid : BlockId) (n : IRNode) : List WFDiagnostic :=
  let ifaces := n.schema.mechanisms.interfaces
  let fn := n.schema.fullName
  let totalOps := n.operandVals.foldl (fun a g => a + g.length) 0
  let totalRes := n.resultVals.foldl (fun a g => a + g.length) 0
  let dpsDiags :=
    if !ifaces.isDestinationStyle then []
    else
      let outsIdx? :=
        (n.schema.operands.zipIdx).find? (fun (s, _) =>
          s.name == "outputs" || s.name == "outs" || s.name == "inits" || s.name == "init")
      let ok :=
        match outsIdx? with
        | some (_, idx) =>
            let outsCount := (n.operandVals[idx]?.getD []).length
            totalRes == 0 || totalRes == outsCount
        | none => totalOps >= totalRes
      wfGuard ok "Interface" (some n.id) (some bid)
        s!"DestinationStyleOp '{fn}' violates DPS contract (results={totalRes}, operands={totalOps})"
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
  dpsDiags ++ loopDiags ++ branchDiags ++ ossDiags

private def checkCallSiteInSymTable (symTab? : Option IRRegion) (n : IRNode) : Bool :=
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
                match entry.fnSig? with
                | some (.ctor "builtin" "fn" [.list ins, .list outs])
                | some (.ctor "builtin" "function" [.ctor "builtin" "tuple" ins, .ctor "builtin" "tuple" outs]) =>
                    let actualIns := n.operandVals.foldl (fun a g => a + g.length) 0
                    let actualOuts := n.resultVals.foldl (fun a g => a + g.length) 0
                    actualIns == ins.length && actualOuts == outs.length
                | _ => true

mutual
private def diagRegionStruct (parent? : Option OpName) (ancestors : List OpName)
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

private def diagBlocksStruct (parent? : Option OpName) (ancestors : List OpName)
    (symTab? : Option IRRegion) : List IRBlock → List WFDiagnostic
  | [] => []
  | ⟨bid, _, nodes⟩ :: bs =>
      diagNodesStruct parent? ancestors symTab? bid nodes ++
      diagBlocksStruct parent? ancestors symTab? bs
termination_by bs => sizeOf bs

private def diagNodesStruct (parent? : Option OpName) (ancestors : List OpName)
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
          s!"call site '{fn}' operand/result arity mismatches callee function signature in SymbolTable"
      let affineDiags :=
        wfGuard (checkIndexingMapsDimConsistent n) "L7" (some n.id) (some bid)
          s!"op '{fn}' has indexing_maps with inconsistent iteration-space numDims"
      let ifaceDiags := checkNodeInterfacesWF bid n
      let childNoTerm := n.schema.mechanisms.placement.noTerminator
      let childSymTab := n.schema.mechanisms.symbol.isSymbolTable
      pDiags ++ segDiags ++ flowDiags ++ callDiags ++ affineDiags ++ ifaceDiags ++
      diagRegionsStruct (some fn) (fn :: ancestors) childNoTerm childSymTab symTab? n.regions ++
      diagNodesStruct parent? ancestors symTab? bid ns
termination_by ns => sizeOf ns

private def diagRegionsStruct (parent? : Option OpName) (ancestors : List OpName)
    (noTerm : Bool) (isSymTab : Bool) (symTab? : Option IRRegion) : List IRRegion → List WFDiagnostic
  | [] => []
  | r :: rs =>
      diagRegionStruct parent? ancestors (noTerm || r.kind == .graphRegion) isSymTab symTab? r ++
      diagRegionsStruct parent? ancestors noTerm isSymTab symTab? rs
termination_by rs => sizeOf rs
end

/-- Full deep recursive intrinsic structural well-formedness check across
    L1 (dominance/isolation), Placement (`HasParent`/`HasAncestor`),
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
  l1 && l3 && pl && l4 && l5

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

/-- Short-circuit on the first opaque predicate, including in nested regions. -/
def regionHasOpaques (r : IRRegion) : Bool :=
  r.blocks.any fun b => b.nodes.any fun n =>
    !n.schema.formula.opaques.isEmpty || n.regions.any fun child => regionHasOpaques child
termination_by sizeOf r
decreasing_by
  have := r.sizeOf_blocks_lt
  have := b.sizeOf_nodes_lt
  have := n.sizeOf_regions_lt
  grind [→ List.sizeOf_lt_of_mem]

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

/-- Structural failure takes precedence over unresolved visibility or predicates.
    The Boolean remains the result of the modeled checks alone. -/
def diagnoseCompositeWF (c : CompositeDef) : WFReport :=
  let boundInputs := c.boundary.operands.flatMap Prod.snd
  let initAnc := match c.boundary.enclosingOp? with | some p => [p] | none => []
  let boundary := checkBoundaryOutputs c
  let diags :=
    diagRegionL1 boundInputs c.body ++ boundary.diagnostics ++
    diagRegionStruct c.boundary.enclosingOp? initAnc
      (c.boundary.regionKind == .graphRegion) c.boundary.isSymbolTable none c.body
  let wf := checkCompositeWF c && diags.isEmpty
  let verdict := if !wf then Verdict.reject
                 else if boundary.unresolved || regionHasOpaques c.body then .unknown
                 else .accept
  { wellFormed := wf, verdict, diagnostics := diags }

def checkCompositeWFVerdict (c : CompositeDef) : Verdict :=
  (diagnoseCompositeWF c).verdict

end Essence
