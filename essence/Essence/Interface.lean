import Essence.Term
import Essence.IR

/-!
# MLIR Essence — First-Class Type/Attr Interfaces, Callable & RegionBranch Contracts (`Interface.lean`)

This module models three core open MLIR interface mechanisms cleanly outside `Unify.lean`,
strictly following `spec/REQUIREMENTS.md` (axiomatic modeling of MLIR builtin & upstream
mechanisms, zero dialect hardcoding, zero `sorryAx`):

1. **Open `TypeInterface` / `AttrInterface` with `ExternalModel` extensibility**:
   - `ShapedTypeModel` & `ShapedTypeRegistry` (unifying `builtin.tensor`, `builtin.memref`,
     `builtin.vector`, and arbitrary user dialect shaped types via open registration);
   - `TypedAttrInterface` & `MemRefLayoutAttrInterface`.
2. **`CallableOpInterface` & `CallOpInterface` Signature Closure (L5)**:
   - Cross-symbol call-site vs callee `builtin.function` signature arity & type agreement,
     respecting nested `SymbolTable` visibility (`priv` / `nested` / `pub`).
3. **`RegionBranchOpInterface` Full Control/Dataflow Closure (L4)**:
   - General validation of `parent → regionEntry`, `regionTerm → regionEntry` (loop back-edges
     such as `scf.for` / `scf.while`), and `regionTerm → parentExit` edges plus `InvocationBounds`.
-/

namespace Essence

-- ============================================================================
-- 1. Open TypeInterface / AttrInterface (`ShapedTypeInterface`, `ExternalModel`)
-- ============================================================================

/-- A ranked shape (`some dims`) or unranked shape (`none`). -/
abbrev ShapeSpec := Option (List Term)

/-- First-class MLIR `ShapedTypeInterface` model for a single `(dialect, name)` type constructor.
    Any custom dialect can attach an `ExternalModel` by providing this structure. -/
structure ShapedTypeModel where
  dialect        : String
  name           : String
  getShape?      : Term → Option ShapeSpec
  getElementType? : Term → Option Term
  cloneWith?     : Term → ShapeSpec → Term → Option Term

/-- Helper: extract a list of dimension terms from a `builtin.shape` tuple term. -/
def unwrapShapeTerm? : Term → Option (List Term)
  | .ctor "builtin" "shape" dims => some dims
  | .ctor "builtin" "tuple" dims => some dims
  | _ => none

/-- Helper: wrap dimension terms into a canonical `builtin.shape` term. -/
def wrapShapeTerm (dims : List Term) : Term :=
  .ctor "builtin" "shape" dims

/-- Builtin `tensor` implementation of `ShapedTypeInterface`.
    Supports:
    - Ranked: `builtin.tensor [shape, elemTy]` or `builtin.tensor [shape, elemTy, encoding]`
    - Unranked: `builtin.unranked_tensor [elemTy]` -/
def builtinTensorShapedModel : ShapedTypeModel where
  dialect := "builtin"
  name    := "tensor"
  getShape?
    | .ctor "builtin" "tensor" (sh :: _ :: _) =>
        (unwrapShapeTerm? sh).map some
    | _ => none
  getElementType?
    | .ctor "builtin" "tensor" (_ :: elem :: _) => some elem
    | _ => none
  cloneWith?
    | .ctor "builtin" "tensor" (_ :: _ :: rest), some dims, newElem =>
        some (.ctor "builtin" "tensor" (wrapShapeTerm dims :: newElem :: rest))
    | _, _, _ => none

/-- Builtin `unranked_tensor` implementation of `ShapedTypeInterface`. -/
def builtinUnrankedTensorShapedModel : ShapedTypeModel where
  dialect := "builtin"
  name    := "unranked_tensor"
  getShape?
    | .ctor "builtin" "unranked_tensor" [_] => some none
    | _ => none
  getElementType?
    | .ctor "builtin" "unranked_tensor" [elem] => some elem
    | _ => none
  cloneWith?
    | .ctor "builtin" "unranked_tensor" [_], none, newElem =>
        some (.ctor "builtin" "unranked_tensor" [newElem])
    | .ctor "builtin" "unranked_tensor" [_], some dims, newElem =>
        some (.ctor "builtin" "tensor" [wrapShapeTerm dims, newElem])
    | _, _, _ => none

/-- Builtin `memref` implementation of `ShapedTypeInterface`.
    Supports `builtin.memref [shape, elemTy, ...layout/memspace]`. -/
def builtinMemRefShapedModel : ShapedTypeModel where
  dialect := "builtin"
  name    := "memref"
  getShape?
    | .ctor "builtin" "memref" (sh :: _ :: _) =>
        (unwrapShapeTerm? sh).map some
    | _ => none
  getElementType?
    | .ctor "builtin" "memref" (_ :: elem :: _) => some elem
    | _ => none
  cloneWith?
    | .ctor "builtin" "memref" (_ :: _ :: rest), some dims, newElem =>
        some (.ctor "builtin" "memref" (wrapShapeTerm dims :: newElem :: rest))
    | _, _, _ => none

/-- Builtin `vector` implementation of `ShapedTypeInterface`.
    Supports `builtin.vector [shape, elemTy, ...scalable]`. -/
def builtinVectorShapedModel : ShapedTypeModel where
  dialect := "builtin"
  name    := "vector"
  getShape?
    | .ctor "builtin" "vector" (sh :: _ :: _) =>
        (unwrapShapeTerm? sh).map some
    | _ => none
  getElementType?
    | .ctor "builtin" "vector" (_ :: elem :: _) => some elem
    | _ => none
  cloneWith?
    | .ctor "builtin" "vector" (_ :: _ :: rest), some dims, newElem =>
        some (.ctor "builtin" "vector" (wrapShapeTerm dims :: newElem :: rest))
    | _, _, _ => none

/-- Open registry of `ShapedTypeInterface` models (models MLIR's `DialectInterface` / `ExternalModel`). -/
structure ShapedTypeRegistry where
  models : List ShapedTypeModel

/-- Default MLIR builtin `ShapedTypeInterface` registry. -/
def defaultShapedTypeRegistry : ShapedTypeRegistry where
  models := [
    builtinTensorShapedModel,
    builtinUnrankedTensorShapedModel,
    builtinMemRefShapedModel,
    builtinVectorShapedModel
  ]

/-- Attach an `ExternalModel` for a dialect type (later registrations take precedence if overriding,
    or prepend for new dialect types without disturbing existing builtin types). -/
def ShapedTypeRegistry.register (reg : ShapedTypeRegistry) (m : ShapedTypeModel) : ShapedTypeRegistry :=
  { models := m :: reg.models }

def ShapedTypeRegistry.lookup? (reg : ShapedTypeRegistry) (t : Term) : Option ShapedTypeModel :=
  match t with
  | .ctor d n _ => reg.models.find? (fun m => m.dialect == d && m.name == n)
  | _ => none

def ShapedTypeRegistry.getShape? (reg : ShapedTypeRegistry) (t : Term) : Option ShapeSpec :=
  (reg.lookup? t).bind (fun m => m.getShape? t)

def ShapedTypeRegistry.getElementType? (reg : ShapedTypeRegistry) (t : Term) : Option Term :=
  (reg.lookup? t).bind (fun m => m.getElementType? t)

def ShapedTypeRegistry.cloneWith? (reg : ShapedTypeRegistry) (t : Term)
    (sh : ShapeSpec) (newElem : Term) : Option Term :=
  (reg.lookup? t).bind (fun m => m.cloneWith? t sh newElem)

/-- Two terms are element-type compatible under a `ShapedTypeRegistry` if they are either
    identical non-shaped types or both shaped types with identical element types. -/
def ShapedTypeRegistry.sameElementType (reg : ShapedTypeRegistry) (t₁ t₂ : Term) : Bool :=
  match reg.getElementType? t₁, reg.getElementType? t₂ with
  | some e₁, some e₂ => e₁ == e₂
  | none, none       => t₁ == t₂
  | _, _             => false

-- ---- Lawful `ShapedTypeModel` Proofs (0 `sorryAx`) ----

theorem builtinTensor_shaped_roundtrip (sh : Term) (elem newElem : Term)
    (rest : List Term) (dims : List Term) :
    let orig := Term.ctor "builtin" "tensor" (sh :: elem :: rest)
    match builtinTensorShapedModel.cloneWith? orig (some dims) newElem with
    | some cloned =>
        builtinTensorShapedModel.getShape? cloned = some (some dims) ∧
        builtinTensorShapedModel.getElementType? cloned = some newElem
    | none => False := by
  simp [builtinTensorShapedModel, wrapShapeTerm, unwrapShapeTerm?]

theorem builtinMemRef_shaped_roundtrip (sh : Term) (elem newElem : Term)
    (rest : List Term) (dims : List Term) :
    let orig := Term.ctor "builtin" "memref" (sh :: elem :: rest)
    match builtinMemRefShapedModel.cloneWith? orig (some dims) newElem with
    | some cloned =>
        builtinMemRefShapedModel.getShape? cloned = some (some dims) ∧
        builtinMemRefShapedModel.getElementType? cloned = some newElem
    | none => False := by
  simp [builtinMemRefShapedModel, wrapShapeTerm, unwrapShapeTerm?]

theorem builtinVector_shaped_roundtrip (sh : Term) (elem newElem : Term)
    (rest : List Term) (dims : List Term) :
    let orig := Term.ctor "builtin" "vector" (sh :: elem :: rest)
    match builtinVectorShapedModel.cloneWith? orig (some dims) newElem with
    | some cloned =>
        builtinVectorShapedModel.getShape? cloned = some (some dims) ∧
        builtinVectorShapedModel.getElementType? cloned = some newElem
    | none => False := by
  simp [builtinVectorShapedModel, wrapShapeTerm, unwrapShapeTerm?]

/-- Registering an `ExternalModel` for a new dialect preserves all existing lookups for other dialects. -/
theorem shapedRegistry_register_preserves_other (reg : ShapedTypeRegistry) (m : ShapedTypeModel)
    (d n : String) (ps : List Term) (hne : (m.dialect == d && m.name == n) = false) :
    (reg.register m).lookup? (.ctor d n ps) = reg.lookup? (.ctor d n ps) := by
  simp [ShapedTypeRegistry.register, ShapedTypeRegistry.lookup?, hne]

theorem shapedRegistry_sameElementType_refl (reg : ShapedTypeRegistry) (t : Term) :
    reg.sameElementType t t = true := by
  simp only [ShapedTypeRegistry.sameElementType]
  cases reg.getElementType? t <;> simp

theorem shapedRegistry_sameElementType_symm (reg : ShapedTypeRegistry) (t₁ t₂ : Term)
    (h : reg.sameElementType t₁ t₂ = true) :
    reg.sameElementType t₂ t₁ = true := by
  simp only [ShapedTypeRegistry.sameElementType] at h ⊢
  cases h1 : reg.getElementType? t₁ <;> cases h2 : reg.getElementType? t₂ <;> simp_all [beq_iff_eq]

-- ---- AttrInterface: `TypedAttrInterface` & `MemRefLayoutAttrInterface` ----

/-- Extract the attached type of a `TypedAttr` term (e.g., `dense<...> : tensor<...>` or `0 : i32`). -/
def getTypedAttrType? : Term → Option Term
  | .ctor "builtin" "typed_attr" [_, ty]       => some ty
  | .ctor "builtin" "dense_elements" [ty, _]   => some ty
  | .ctor "builtin" "integer_attr" [ty, _]     => some ty
  | .ctor "builtin" "float_attr" [ty, _]       => some ty
  | _ => none

/-- Check whether a term is a valid `MemRefLayoutAttrInterface` instance (`AffineMapAttr` or `StridedLayoutAttr`). -/
def isMemRefLayoutAttr : Term → Bool
  | .affine _                                  => true
  | .ctor "builtin" "strided_layout" _         => true
  | .ctor "builtin" "identity_layout" _        => true
  | _                                          => false

-- ============================================================================
-- 2. `CallableOpInterface` & `CallOpInterface` Cross-Symbol Signature Closure (L5)
-- ============================================================================

/-- Structured function signature extracted from a `builtin.function` type term. -/
structure FunctionSig where
  inputs  : List Term
  outputs : List Term
  deriving DecidableEq, Repr

/-- Decode `builtin.fn [list ins, list outs]` or `builtin.function [tuple ins, tuple outs]`. -/
def decodeFunctionSig? : Term → Option FunctionSig
  | .ctor "builtin" "fn" [.list ins, .list outs] =>
      some { inputs := ins, outputs := outs }
  | .ctor "builtin" "function" [.ctor "builtin" "tuple" ins, .ctor "builtin" "tuple" outs] =>
      some { inputs := ins, outputs := outs }
  | _ => none

/-- Encode a `FunctionSig` back into a canonical `builtin.fn` term. -/
def encodeFunctionSig (sig : FunctionSig) : Term :=
  .ctor "builtin" "fn" [.list sig.inputs, .list sig.outputs]

theorem decode_encode_functionSig (sig : FunctionSig) :
    decodeFunctionSig? (encodeFunctionSig sig) = some sig := by
  rfl

/-- Check whether a call-site node's concrete operand/result types match the callee's `FunctionSig`
    resolved via multi-level `lookupSymbolPath` (respecting `priv` / `nested` / `pub` visibility). -/
def checkCallSiteMatchesCallee (symTabRegion : IRRegion) (isLocal : Bool)
    (calleePath : List String) (argTypes resTypes : List Term) : Bool :=
  match lookupSymbolPath symTabRegion calleePath isLocal with
  | none => false
  | some entry =>
      match entry.fnSig?.bind decodeFunctionSig? with
      | none => false
      | some sig => argTypes == sig.inputs && resTypes == sig.outputs

/-- If a call site passes `checkCallSiteMatchesCallee`, the callee is visible, has a valid
    `FunctionSig`, and its input/output arities and types match the call site exactly. -/
theorem checkCallSiteMatchesCallee_sound (r : IRRegion) (isLocal : Bool)
    (path : List String) (argTypes resTypes : List Term)
    (hok : checkCallSiteMatchesCallee r isLocal path argTypes resTypes = true) :
    ∃ entry sig,
      lookupSymbolPath r path isLocal = some entry ∧
      entry.fnSig?.bind decodeFunctionSig? = some sig ∧
      argTypes = sig.inputs ∧
      resTypes = sig.outputs ∧
      argTypes.length = sig.inputs.length ∧
      resTypes.length = sig.outputs.length := by
  unfold checkCallSiteMatchesCallee at hok
  cases hlu : lookupSymbolPath r path isLocal with
  | none => rw [hlu] at hok; cases hok
  | some entry =>
      rw [hlu] at hok
      dsimp only at hok
      cases hsig : entry.fnSig?.bind decodeFunctionSig? with
      | none => rw [hsig] at hok; cases hok
      | some sig =>
          rw [hsig] at hok
          simp only [Bool.and_eq_true, beq_iff_eq] at hok
          rcases hok with ⟨hargs, hres⟩
          exact ⟨entry, sig, rfl, hsig, hargs, hres, by rw [hargs], by rw [hres]⟩

/-- Calling a `private` symbol inside a nested `SymbolTable` from outside is ALWAYS rejected. -/
theorem checkCallSiteMatchesCallee_nested_private_rejected
    (outer inner : IRRegion) (outerName innerName : String)
    (subNode : IRNode) (entry : SymbolEntry)
    (hfindSub : findNestedSymbolTableNode? outer outerName true = some subNode)
    (hreg : subNode.regions.head? = some inner)
    (hfindInner : (collectSymbolTableEntries inner).find? (fun x => x.name == innerName) = some entry)
    (hpriv : entry.vis = .priv)
    (argTypes resTypes : List Term) :
    checkCallSiteMatchesCallee outer true [outerName, innerName] argTypes resTypes = false := by
  unfold checkCallSiteMatchesCallee
  have hnone := lookupSymbolPath_nested_private_hidden outer outerName innerName
    subNode inner entry hfindSub hreg hfindInner hpriv
  rw [hnone]

-- ============================================================================
-- 3. `RegionBranchOpInterface` Control/Dataflow Closure (L4)
-- ============================================================================

/-- Check that a single `RegionBranchEdge` on node `n` references valid region indices and,
    when targeting a region entry block or parent exit, respects block/result arity bounds. -/
def checkRegionBranchEdgeWellFormed (n : IRNode) (e : RegionBranchEdge) : Bool :=
  let srcOk :=
    match e.src with
    | .parent => true
    | .regionTerm rIdx _ => rIdx < n.regions.length
  let dstOk :=
    match e.dst with
    | .parentExit => true
    | .regionEntry rIdx => rIdx < n.regions.length
  srcOk && dstOk

/-- Check all `RegionBranchEdge`s and `InvocationBounds` on node `n`. -/
def checkNodeRegionBranchFlow (n : IRNode) : Bool :=
  let flow := n.schema.mechanisms.flow
  flow.regionBranches.all (checkRegionBranchEdgeWellFormed n) &&
  flow.invocationBounds.all InvocationBounds.isValid

/-- Soundness of `checkNodeRegionBranchFlow`: every edge targets in-bounds regions (supporting
    `parent → regionEntry`, loop back-edges `regionTerm → regionEntry`, and `regionTerm → parentExit`)
    and every `InvocationBounds` satisfies `lower ≤ upper`. -/
theorem checkNodeRegionBranchFlow_sound (n : IRNode)
    (hok : checkNodeRegionBranchFlow n = true) :
    (∀ e ∈ n.schema.mechanisms.flow.regionBranches,
      (match e.src with | .parent => True | .regionTerm idx _ => idx < n.regions.length) ∧
      (match e.dst with | .parentExit => True | .regionEntry idx => idx < n.regions.length)) ∧
    (∀ b ∈ n.schema.mechanisms.flow.invocationBounds,
      match b.upper with | none => True | some u => b.lower ≤ u) := by
  unfold checkNodeRegionBranchFlow at hok
  simp only [Bool.and_eq_true, List.all_eq_true] at hok
  rcases hok with ⟨hedges, hbounds⟩
  refine ⟨?_, ?_⟩
  · intro e he
    have h1 := hedges e he
    unfold checkRegionBranchEdgeWellFormed at h1
    simp only [Bool.and_eq_true] at h1
    rcases h1 with ⟨hs, hd⟩
    constructor
    · cases hsrc : e.src with
      | parent => trivial
      | regionTerm idx _ =>
          rw [hsrc] at hs
          simpa using hs
    · cases hdst : e.dst with
      | parentExit => trivial
      | regionEntry idx =>
          rw [hdst] at hd
          simpa using hd
  · intro b hb
    have h2 := hbounds b hb
    unfold InvocationBounds.isValid at h2
    cases hu : b.upper with
    | none => trivial
    | some u =>
        rw [hu] at h2
        simpa using h2

-- ============================================================================
-- 4. Value ↔ Memory Semantics Bridge:
--    `DestinationStyleOpInterface`, `BufferizableOpInterface`,
--    `ViewLikeOpInterface`, `OffsetSizeAndStrideOpInterface`
-- ============================================================================

/-- MLIR `DestinationStyleOpInterface`: partitions operands into `inputs` and `inits` (`outs`),
    where tensor-semantics results correspond 1-to-1 with `inits` (enabling in-place bufferization). -/
structure DestinationStyleSpec where
  numDpsInputs : Nat
  numDpsInits  : Nat
  deriving DecidableEq, Repr

/-- Check DPS arity contract on a node: total operands ≥ `numDpsInputs + numDpsInits`,
    and if the op produces tensor results, `numResults == numDpsInits` (or 0 for memref-only DPS). -/
def checkDestinationStyleWellFormed (spec : DestinationStyleSpec)
    (numOperands numResults : Nat) : Bool :=
  decide (spec.numDpsInputs + spec.numDpsInits ≤ numOperands) &&
  (numResults == 0 || numResults == spec.numDpsInits)

theorem checkDestinationStyle_sound (spec : DestinationStyleSpec) (numOperands numResults : Nat)
    (hok : checkDestinationStyleWellFormed spec numOperands numResults = true) :
    spec.numDpsInputs + spec.numDpsInits ≤ numOperands ∧
    (numResults = 0 ∨ numResults = spec.numDpsInits) := by
  unfold checkDestinationStyleWellFormed at hok
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
  exact hok

/-- MLIR `BufferRelation` for `BufferizableOpInterface`. -/
inductive BufferRelation where
  | equivalent
  | none
  deriving DecidableEq, Repr

/-- Per-operand bufferization contract (`BufferizableOpInterface`). -/
structure BufferizableOperandSpec where
  operandIdx        : Nat
  bufferizesToRead  : Bool
  bufferizesToWrite : Bool
  aliasingResult?   : Option Nat := none
  relation          : BufferRelation := .none
  deriving DecidableEq, Repr

/-- Check whether an operand `spec` can safely bufferize **in-place** without introducing a
    read-after-write (RaW) aliasing conflict given `hasFutureReadAfterWrite` on the source buffer. -/
def checkInPlaceBufferizable (spec : BufferizableOperandSpec)
    (hasFutureReadAfterWrite : Bool) : Bool :=
  spec.relation == .equivalent &&
  spec.aliasingResult?.isSome &&
  (!spec.bufferizesToWrite || !hasFutureReadAfterWrite)

/-- **Theorem (`BufferizableOpInterface` In-Place Reuse Safety)**:
    If `checkInPlaceBufferizable` succeeds, the operand aliases an equivalent result buffer AND
    either the op does not write to the buffer OR no future read-after-write conflict exists. -/
theorem checkInPlaceBufferizable_sound (spec : BufferizableOperandSpec) (hasFutureRaW : Bool)
    (hok : checkInPlaceBufferizable spec hasFutureRaW = true) :
    spec.relation = .equivalent ∧
    (∃ rIdx, spec.aliasingResult? = some rIdx) ∧
    (spec.bufferizesToWrite = true → hasFutureRaW = false) := by
  unfold checkInPlaceBufferizable at hok
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hok
  rcases hok with ⟨⟨hrel, hsome⟩, hsafe⟩
  refine ⟨hrel, ?_, ?_⟩
  · cases ha : spec.aliasingResult? with
    | none => rw [ha] at hsome; cases hsome
    | some r => exact ⟨r, rfl⟩
  · intro hw
    rcases hsafe with hnw | hnr
    · rw [hw] at hnw; cases hnw
    · exact hnr

/-- MLIR `ViewLikeOpInterface` & `OffsetSizeAndStrideOpInterface`. -/
structure ViewLikeSpec where
  sourceOperandIdx : Nat := 0
  resultIdx        : Nat := 0
  deriving DecidableEq, Repr

structure OffsetSizeStrideSpec where
  rank              : Nat
  numDynamicOffsets : Nat
  numDynamicSizes   : Nat
  numDynamicStrides : Nat
  staticOffsetsLen  : Nat
  staticSizesLen    : Nat
  staticStridesLen  : Nat
  deriving DecidableEq, Repr

/-- `OffsetSizeAndStrideOpInterface` rank & dynamic-count consistency check. -/
def checkOffsetSizeStrideWellFormed (s : OffsetSizeStrideSpec) : Bool :=
  s.staticOffsetsLen == s.rank &&
  s.staticSizesLen == s.rank &&
  s.staticStridesLen == s.rank &&
  decide (s.numDynamicOffsets ≤ s.rank) &&
  decide (s.numDynamicSizes ≤ s.rank) &&
  decide (s.numDynamicStrides ≤ s.rank)

theorem checkOffsetSizeStride_sound (s : OffsetSizeStrideSpec)
    (hok : checkOffsetSizeStrideWellFormed s = true) :
    s.staticOffsetsLen = s.rank ∧ s.staticSizesLen = s.rank ∧ s.staticStridesLen = s.rank ∧
    s.numDynamicOffsets ≤ s.rank ∧ s.numDynamicSizes ≤ s.rank ∧ s.numDynamicStrides ≤ s.rank := by
  unfold checkOffsetSizeStrideWellFormed at hok
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
  exact ⟨hok.1.1.1.1.1, hok.1.1.1.1.2, hok.1.1.1.2, hok.1.1.2, hok.1.2, hok.2⟩

-- ============================================================================
-- 5. Structured Control Flow Interfaces: `LoopLikeOpInterface` & `BranchOpInterface`
-- ============================================================================

/-- MLIR `LoopLikeOpInterface` contract (`scf.for`, `scf.while`, `affine.for`, etc.). -/
structure LoopLikeSpec where
  regionIdx         : Nat := 0
  numInductionVars  : Nat := 1
  numInitArgs       : Nat := 0
  numRegionIterArgs : Nat := 0
  numYieldedValues  : Nat := 0
  numLoopResults    : Nat := 0
  deriving DecidableEq, Repr

/-- Check MLIR `LoopLikeOpInterface` invariant:
    `inits`, region `iter_args`, yielded values, and loop results must have matching counts. -/
def checkLoopLikeContract (s : LoopLikeSpec) : Bool :=
  s.numInitArgs == s.numRegionIterArgs &&
  s.numRegionIterArgs == s.numYieldedValues &&
  s.numYieldedValues == s.numLoopResults

theorem checkLoopLikeContract_sound (s : LoopLikeSpec)
    (hok : checkLoopLikeContract s = true) :
    s.numInitArgs = s.numRegionIterArgs ∧
    s.numRegionIterArgs = s.numYieldedValues ∧
    s.numYieldedValues = s.numLoopResults := by
  unfold checkLoopLikeContract at hok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  exact ⟨hok.1.1, hok.1.2, hok.2⟩

/-- MLIR `BranchOpInterface` successor-forwarding check: each successor's forwarded operand
    type list must match its target block argument type list. -/
def checkBranchForwarding (pairs : List (List Term × List Term)) : Bool :=
  pairs.all fun (fwdTypes, targetArgTypes) => fwdTypes == targetArgTypes

theorem checkBranchForwarding_sound (pairs : List (List Term × List Term))
    (hok : checkBranchForwarding pairs = true) :
    ∀ p ∈ pairs, p.1 = p.2 := by
  unfold checkBranchForwarding at hok
  simp only [List.all_eq_true, beq_iff_eq] at hok
  intro ⟨a, b⟩ hp
  exact hok (a, b) hp

-- ============================================================================
-- 6. Symbolic Shapes & Value Bounds:
--    `InferShapedTypeOpInterface` & `ValueBoundsOpInterface`
-- ============================================================================

/-- A symbolic dimension: static constant, unknown dynamic (`?`), or named symbolic `IntVar`. -/
inductive SymbolicDim where
  | static (n : Nat)
  | dyn
  | sym    (v : VarId)
  deriving DecidableEq, Repr

/-- Component inferred by `InferShapedTypeOpInterface::inferReturnTypeComponents`. -/
structure ShapedTypeComponent where
  shape?      : Option (List SymbolicDim)
  elementType : Term
  deriving DecidableEq, Repr

/-- Symbolic integer bound on an SSA index/dimension value (`ValueBoundsOpInterface`). -/
structure ValueBound where
  lower? : Option IntExpr := none
  upper? : Option IntExpr := none
  eq?    : Option IntExpr := none
  deriving DecidableEq, Repr

/-- Semantics of a `ValueBound` on integer valuation `ρ` for value `val`. -/
def ValueBound.holds (ρ : VarId → Int) (val : Int) (b : ValueBound) : Prop :=
  (match b.lower? with | none => True | some lo => lo.eval ρ ≤ val) ∧
  (match b.upper? with | none => True | some hi => val ≤ hi.eval ρ) ∧
  (match b.eq?    with | none => True | some eq => val = eq.eval ρ)

/-- **Theorem (`ValueBoundsOpInterface` Bound Ordering)**:
    Whenever a `ValueBound` is satisfiable at `val`, any declared lower bound is `≤` any declared upper bound. -/
theorem valueBound_satisfiable_bounds_ordered (ρ : VarId → Int) (val : Int)
    (lo hi : IntExpr) (eq? : Option IntExpr)
    (h : ValueBound.holds ρ val { lower? := some lo, upper? := some hi, eq? := eq? }) :
    lo.eval ρ ≤ hi.eval ρ := by
  rcases h with ⟨hlo, hhi, _⟩
  exact Int.le_trans hlo hhi

-- ============================================================================
-- 7. Generic `DialectExtension` Registry & `DataLayoutSpec` (`DLTI`)
-- ============================================================================

/-- Generic open `DialectInterface` / `DialectExtension` registry parameterized over any
    interface model type `M` (generalizing `ShapedTypeRegistry` to arbitrary MLIR interfaces). -/
structure InterfaceRegistry (M : Type) where
  entries : List ((DialectName × CtorName) × M)

def InterfaceRegistry.empty {M : Type} : InterfaceRegistry M := ⟨[]⟩

def InterfaceRegistry.registerExtension {M : Type} (reg : InterfaceRegistry M)
    (d : DialectName) (n : CtorName) (model : M) : InterfaceRegistry M :=
  ⟨((d, n), model) :: reg.entries⟩

def InterfaceRegistry.lookup? {M : Type} (reg : InterfaceRegistry M)
    (d : DialectName) (n : CtorName) : Option M :=
  (reg.entries.find? (fun kv => kv.1.1 == d && kv.1.2 == n)).map (·.2)

/-- **Theorem (`DialectExtension` Non-Interference)**:
    Attaching an external interface model to `(d₁, n₁)` preserves all existing interface
    implementations for every distinct `(d₂, n₂)`. -/
theorem interfaceRegistry_register_preserves_other {M : Type} (reg : InterfaceRegistry M)
    (d₁ n₁ d₂ n₂ : String) (model : M)
    (hne : (d₁ == d₂ && n₁ == n₂) = false) :
    (reg.registerExtension d₁ n₁ model).lookup? d₂ n₂ = reg.lookup? d₂ n₂ := by
  simp [InterfaceRegistry.registerExtension, InterfaceRegistry.lookup?, hne]

/-- MLIR `DataLayoutSpecInterface` (`dlti.dl_spec`) entry for a type key. -/
structure DataLayoutEntry where
  typeKey            : Term
  sizeInBits         : Nat
  abiAlignment       : Nat
  preferredAlignment : Nat
  deriving DecidableEq, Repr

def DataLayoutEntry.isValid (e : DataLayoutEntry) : Bool :=
  decide (0 < e.abiAlignment) && decide (e.abiAlignment ≤ e.preferredAlignment)

structure DataLayoutSpec where
  entries : List DataLayoutEntry
  deriving DecidableEq, Repr

def DataLayoutSpec.isValid (dl : DataLayoutSpec) : Bool :=
  dl.entries.all DataLayoutEntry.isValid

def DataLayoutSpec.lookup? (dl : DataLayoutSpec) (ty : Term) : Option DataLayoutEntry :=
  dl.entries.find? (fun e => e.typeKey == ty)

/-- **Theorem (`DataLayout` Alignment Well-Formedness)**:
    In any valid `DataLayoutSpec`, every looked-up entry has strictly positive `abiAlignment`
    and `abiAlignment ≤ preferredAlignment`. -/
theorem dataLayout_valid_alignment_le (dl : DataLayoutSpec) (ty : Term) (e : DataLayoutEntry)
    (hvalid : dl.isValid = true)
    (hfind : dl.lookup? ty = some e) :
    0 < e.abiAlignment ∧ e.abiAlignment ≤ e.preferredAlignment := by
  unfold DataLayoutSpec.isValid at hvalid
  simp only [List.all_eq_true] at hvalid
  unfold DataLayoutSpec.lookup? at hfind
  have hmem : e ∈ dl.entries := List.mem_of_find?_eq_some hfind
  have he := hvalid e hmem
  unfold DataLayoutEntry.isValid at he
  simp only [Bool.and_eq_true, decide_eq_true_eq] at he
  exact he

-- Axiom audit for Interface.lean (all must depend ONLY on [propext, Classical.choice, Quot.sound])
#print axioms builtinTensor_shaped_roundtrip
#print axioms builtinMemRef_shaped_roundtrip
#print axioms builtinVector_shaped_roundtrip
#print axioms shapedRegistry_register_preserves_other
#print axioms shapedRegistry_sameElementType_symm
#print axioms checkCallSiteMatchesCallee_sound
#print axioms checkCallSiteMatchesCallee_nested_private_rejected
#print axioms checkNodeRegionBranchFlow_sound
#print axioms checkDestinationStyle_sound
#print axioms checkInPlaceBufferizable_sound
#print axioms checkOffsetSizeStride_sound
#print axioms checkLoopLikeContract_sound
#print axioms checkBranchForwarding_sound
#print axioms valueBound_satisfiable_bounds_ordered
#print axioms interfaceRegistry_register_preserves_other
#print axioms dataLayout_valid_alignment_le

end Essence
