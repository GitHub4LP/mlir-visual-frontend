/-!
# Formal 6-Dimensional MLIR Metamodel Kernel (`MetaModel`)

Machine-checked Lean 4 formalization of `spec/unified-metamodel.md` and `model/meta`,
stopping strictly at MLIR builtin/upstream dialects and above (no LLVM lowering,
no compiler-pass execution semantics).

Zero external dependencies, 0 `sorry`, 0 warnings.

Covers all 6 dimensions and their cross-dimensional laws:
  1. **Ports & Types**: Concrete MLIR type/shape universe (`MlirTy`, `Shape`, `Dim`),
     declarative constraint algebra (`Constraint`), simplification soundness
     (`eq_subst_sound`, `kindIn_inter_sound`, `widthOrder_lt_trans/irrefl`,
     `shapeEq_implies_shapeCompat`, `permuteDims_length`, `reshapeGroup_numel_eq`).
  2. **Attrs**: Attribute domain intersection & narrowing (`attr_domain_inter_sound`).
  3. **Regions & Structure**: `RegionFlow` equality soundness & `IsolatedFromAbove`
     witness (`no_captures_isolated`).
  4. **Symbols**: Nested `SymbolTable` visibility & private symbol isolation
     (`private_symbol_isolated`, `public_always_visible`).
  5. **Effects**: Port-targeted memory effects, sound non-escaping local allocation
     elimination (`local_effect_elim_sound`, `all_local_is_pure`), and `Speculatable`
     derivation (`pure_no_ub_speculatable`).
  6. **Traits, Interfaces & Schema Refinement**:
     - Isomorphic `Op = ⟨Schema, Impl⟩` nesting = inlining (`nested_equiv_inlined`);
     - 6-dim `SchemaRefines` preorder ($\Phi_{\text{user}} \models \Phi_{\text{comp}}$:
       `schemaRefines_refl`, `schemaRefines_trans`);
     - Typeclass-style `Prop` witnesses for derived traits (`SameOperandsAndResultType`,
       `Pure`, `Speculatable`, `IsolatedFromAbove`, `InferType`);
     - 3-valued verdict soundness (`ThreeValuedSound`: 0 false accepts, 0 false rejects).
-/

namespace MetaModel

-- ============================================================================
-- 1. Concrete MLIR Type & Shape Universe (Dim 1: Ports & Types)
-- ============================================================================

abbrev Var := String

inductive Sign where
  | signless | signed | unsigned
  deriving DecidableEq, Repr

inductive Dim where
  | static (n : Nat)
  | dyn
  deriving DecidableEq, Repr

inductive Shape where
  | unranked
  | ranked (dims : List Dim)
  deriving DecidableEq, Repr

inductive ContainerKind where
  | tensor | memref | vector
  deriving DecidableEq, Repr

inductive ScalarTy where
  | int (width : Nat) (sign : Sign)
  | float (width : Nat)
  | index
  | complex (elemWidth : Nat)
  | noneTy
  deriving DecidableEq, Repr

inductive MlirTy where
  | scalar (s : ScalarTy)
  | shaped (container : ContainerKind) (shape : Shape) (elem : ScalarTy)
  | fn (inputs outputs : List MlirTy)
  | ext (name : String)
  deriving Repr

inductive TyKind where
  | int | float | index | complex | noneTy | tensor | memref | vector | fn | ext
  deriving DecidableEq, Repr

def scalarKind : ScalarTy → TyKind
  | .int _ _   => .int
  | .float _   => .float
  | .index     => .index
  | .complex _ => .complex
  | .noneTy    => .noneTy

def containerToKind : ContainerKind → TyKind
  | .tensor => .tensor
  | .memref => .memref
  | .vector => .vector

def tyKind : MlirTy → TyKind
  | .scalar s       => scalarKind s
  | .shaped c _ _   => containerToKind c
  | .fn _ _         => .fn
  | .ext _          => .ext

def tyElem : MlirTy → Option ScalarTy
  | .scalar s     => some s
  | .shaped _ _ e => some e
  | _             => none

def elemKind (t : MlirTy) : Option TyKind :=
  (tyElem t).map scalarKind

def scalarBitwidth : ScalarTy → Option Nat
  | .int w _   => some w
  | .float w   => some w
  | .complex w => some (2 * w)
  | _          => none

def tyBitwidth (t : MlirTy) : Option Nat :=
  (tyElem t).bind scalarBitwidth

def scalarSignless : ScalarTy → Bool
  | .int _ .signless => true
  | _                => false

def isSignless (t : MlirTy) : Bool :=
  match tyElem t with
  | some s => scalarSignless s
  | none   => false

def tyContainer : MlirTy → Option ContainerKind
  | .shaped c _ _ => some c
  | _             => none

def tyShape : MlirTy → Option Shape
  | .shaped _ sh _ => some sh
  | _              => none

def shapeRank : Shape → Option Nat
  | .unranked  => none
  | .ranked ds => some ds.length

def tyRank (t : MlirTy) : Option Nat :=
  match t with
  | .shaped _ sh _ => shapeRank sh
  | _              => none

def dimIsStatic : Dim → Bool
  | .static _ => true
  | .dyn      => false

def shapeIsStatic : Shape → Bool
  | .unranked  => false
  | .ranked ds => ds.all dimIsStatic

def isStaticShape (t : MlirTy) : Bool :=
  match t with
  | .shaped _ sh _ => shapeIsStatic sh
  | _              => false

-- Shape compatibility (`?` matches any dim; unranked matches any shape)
def dimCompat : Dim → Dim → Bool
  | .dyn, _          => true
  | _, .dyn          => true
  | .static a, .static b => a == b

def dimsCompat : List Dim → List Dim → Bool
  | [], []         => true
  | a :: xs, b :: ys => dimCompat a b && dimsCompat xs ys
  | _, _           => false

def shapeCompat : Shape → Shape → Bool
  | .unranked, _           => true
  | _, .unranked           => true
  | .ranked xs, .ranked ys => dimsCompat xs ys

-- Shape product (for static ranked shapes)
def dimsNumel : List Dim → Option Nat
  | []             => some 1
  | .dyn :: _      => none
  | .static n :: r => (dimsNumel r).map (fun m => n * m)

def shapeNumel : Shape → Option Nat
  | .unranked  => none
  | .ranked ds => dimsNumel ds

-- Permutation of ranked dimensions
def permuteDims (ds : List Dim) (perm : List Nat) : Option (List Dim) :=
  if perm.length != ds.length then none
  else perm.mapM (fun i => ds[i]?)

-- Broadcast tail (right-aligned NumPy/MLIR dim broadcasting)
def broadcastDim : Dim → Dim → Option Dim
  | .dyn, d          => some d
  | d, .dyn          => some d
  | .static 1, d     => some d
  | d, .static 1     => some d
  | .static a, .static b => if a == b then some (.static a) else none

def broadcastRev : List Dim → List Dim → Option (List Dim)
  | [], ys           => some ys
  | xs, []           => some xs
  | x :: xs, y :: ys => do
      let d ← broadcastDim x y
      let rest ← broadcastRev xs ys
      pure (d :: rest)

def broadcastDims (xs ys : List Dim) : Option (List Dim) :=
  (broadcastRev xs.reverse ys.reverse).map List.reverse

-- Rank reduction (`dst` obtained from `src` by dropping unit dims `static 1`)
def isRankReduce : List Dim → List Dim → Bool
  | [], [] => true
  | [], _  => false
  | .static 1 :: xs, [] => isRankReduce xs []
  | _ :: _, [] => false
  | x :: xs, y :: ys =>
      (x == y && isRankReduce xs ys) || (x == .static 1 && isRankReduce xs (y :: ys))

-- Contiguous reshape grouping (`reassoc : List (List Nat)` partitions `0..src.length-1`)
def groupProduct (src : List Dim) (grp : List Nat) : Option Dim :=
  match grp.mapM (fun i => src[i]?) with
  | none => none
  | some ds =>
      match dimsNumel ds with
      | some p => some (.static p)
      | none   => some .dyn

def reshapeGroupDims (src : List Dim) (reassoc : List (List Nat)) : Option (List Dim) :=
  reassoc.mapM (groupProduct src)

-- SliceShape (`OffsetSizeAndStrideOpInterface`: `kDynamic` represented as `none`)
def sliceStepOk (sd : Dim) (off st : Option Int) (szv : Int) : Bool :=
  let offOk := match off with
    | some ov => ov ≥ 0
    | none    => true
  let boundsOk := match sd, off, st with
    | .static sdv, some ov, some stv =>
        if ov ≥ 0 && stv > 0 && szv > 0 then
          ov + (szv - 1) * stv < (sdv : Int)
        else true
    | _, _, _ => true
  offOk && boundsOk

def sliceCheckLoop : List Dim → List (Option Int) → List (Option Int) → List (Option Int) → Option (List Dim)
  | [], [], [], [] => some []
  | sd :: sds, off :: offs, sz :: szs, st :: sts =>
      match sz with
      | none =>
          (sliceCheckLoop sds offs szs sts).map (fun rest => .dyn :: rest)
      | some szv =>
          if szv < 0 then none
          else if sliceStepOk sd off st szv then
            (sliceCheckLoop sds offs szs sts).map (fun rest => .static szv.toNat :: rest)
          else none
  | _, _, _, _ => none

def sliceShapeOk (src dst : List Dim) (offs szs sts : List (Option Int)) : Bool :=
  match sliceCheckLoop src offs szs sts with
  | some mid => isRankReduce mid dst
  | none     => false

-- IndexingMap consistency over dim-index projection maps (`List (Option Nat)`)
def lookupLoopDim : List (Nat × Nat) → Nat → Option Nat
  | [], _ => none
  | (k, v) :: tl, x => if k == x then some v else lookupLoopDim tl x

def checkMapDims (acc : List (Nat × Nat)) : List (Option Nat) → List Dim → Option (List (Nat × Nat))
  | [], [] => some acc
  | some idx :: ms, .static v :: ds =>
      match lookupLoopDim acc idx with
      | some prev => if prev == v then checkMapDims acc ms ds else none
      | none      => checkMapDims ((idx, v) :: acc) ms ds
  | _ :: ms, _ :: ds => checkMapDims acc ms ds
  | _, _ => none

def indexingMapsOkAux (acc : List (Nat × Nat)) : List (List (Option Nat)) → List (List Dim) → Bool
  | [], [] => true
  | m :: ms, d :: ds =>
      match checkMapDims acc m d with
      | some acc' => indexingMapsOkAux acc' ms ds
      | none      => false
  | _, _ => false

def indexingMapsOk (maps : List (List (Option Nat))) (shapes : List (List Dim)) : Bool :=
  indexingMapsOkAux [] maps shapes

-- MemRef Strided Layout Compatibility (`LayoutCompat`)
def optIntCompat : Option Int → Option Int → Bool
  | some a, some b => a == b
  | _, _           => true

def optIntsCompat : List (Option Int) → List (Option Int) → Bool
  | [], [] => true
  | a :: xs, b :: ys => optIntCompat a b && optIntsCompat xs ys
  | _, _ => false

structure StridedLayout where
  strides : List (Option Int)
  offset  : Option Int
  deriving DecidableEq, Repr

def stridedLayoutCompat (a b : StridedLayout) : Bool :=
  optIntCompat a.offset b.offset && optIntsCompat a.strides b.strides

-- ============================================================================
-- 2. Declarative Constraint Algebra (`model/meta/constraints.py`)
-- ============================================================================

inductive TypeTerm where
  | concrete : MlirTy → TypeTerm
  | var      : Var → TypeTerm
  deriving Repr

abbrev TyEnv := Var → MlirTy

def evalTerm (env : TyEnv) : TypeTerm → MlirTy
  | .concrete t => t
  | .var x      => env x

def substTerm (x : Var) (r : TypeTerm) : TypeTerm → TypeTerm
  | .concrete t => .concrete t
  | .var y      => if y = x then r else .var y

inductive CmpOp where
  | eq | ne | lt | le | gt | ge
  deriving DecidableEq, Repr

def evalCmp (op : CmpOp) (a b : Nat) : Prop :=
  match op with
  | .eq => a = b
  | .ne => a ≠ b
  | .lt => a < b
  | .le => a ≤ b
  | .gt => a > b
  | .ge => a ≥ b

inductive Constraint where
  | eq            : TypeTerm → TypeTerm → Constraint
  | kindIn        : TypeTerm → List TyKind → Constraint
  | elemKindIn    : TypeTerm → List TyKind → Constraint
  | elemEq        : TypeTerm → TypeTerm → Constraint
  | bitwidthCmp   : TypeTerm → CmpOp → Nat → Constraint
  | widthOrder    : TypeTerm → CmpOp → TypeTerm → Constraint
  | signless      : TypeTerm → Constraint
  | containerEq   : TypeTerm → TypeTerm → Constraint
  | rankEq        : TypeTerm → TypeTerm → Constraint
  | rankCmp       : TypeTerm → CmpOp → Nat → Constraint
  | shapeEq       : TypeTerm → TypeTerm → Constraint
  | shapeCompat   : TypeTerm → TypeTerm → Constraint
  | isStatic      : TypeTerm → Constraint
  | permute       : TypeTerm → TypeTerm → List Nat → Constraint
  | broadcastTail : TypeTerm → TypeTerm → TypeTerm → Constraint
  | rankReduce    : TypeTerm → TypeTerm → Constraint
  | reshapeGroup  : TypeTerm → TypeTerm → List (List Nat) → Constraint
  | numelEq       : TypeTerm → TypeTerm → Constraint
  | sliceShape    : TypeTerm → TypeTerm → List (Option Int) → List (Option Int) → List (Option Int) → Constraint
  | indexingMap   : List (List (Option Nat)) → List TypeTerm → Constraint
  | layoutCompat  : TypeTerm → TypeTerm → Constraint
  | andC          : Constraint → Constraint → Constraint
  | orC           : Constraint → Constraint → Constraint
  deriving Repr

def substConstraint (x : Var) (r : TypeTerm) : Constraint → Constraint
  | .eq a b            => .eq (substTerm x r a) (substTerm x r b)
  | .kindIn a ks       => .kindIn (substTerm x r a) ks
  | .elemKindIn a ks   => .elemKindIn (substTerm x r a) ks
  | .elemEq a b        => .elemEq (substTerm x r a) (substTerm x r b)
  | .bitwidthCmp a o n => .bitwidthCmp (substTerm x r a) o n
  | .widthOrder a o b  => .widthOrder (substTerm x r a) o (substTerm x r b)
  | .signless a        => .signless (substTerm x r a)
  | .containerEq a b   => .containerEq (substTerm x r a) (substTerm x r b)
  | .rankEq a b        => .rankEq (substTerm x r a) (substTerm x r b)
  | .rankCmp a o n     => .rankCmp (substTerm x r a) o n
  | .shapeEq a b       => .shapeEq (substTerm x r a) (substTerm x r b)
  | .shapeCompat a b   => .shapeCompat (substTerm x r a) (substTerm x r b)
  | .isStatic a        => .isStatic (substTerm x r a)
  | .permute a b p     => .permute (substTerm x r a) (substTerm x r b) p
  | .broadcastTail a b c => .broadcastTail (substTerm x r a) (substTerm x r b) (substTerm x r c)
  | .rankReduce a b    => .rankReduce (substTerm x r a) (substTerm x r b)
  | .reshapeGroup a b g => .reshapeGroup (substTerm x r a) (substTerm x r b) g
  | .numelEq a b       => .numelEq (substTerm x r a) (substTerm x r b)
  | .sliceShape a b offs szs sts => .sliceShape (substTerm x r a) (substTerm x r b) offs szs sts
  | .indexingMap ms ps => .indexingMap ms (ps.map (substTerm x r))
  | .layoutCompat a b  => .layoutCompat (substTerm x r a) (substTerm x r b)
  | .andC c1 c2        => .andC (substConstraint x r c1) (substConstraint x r c2)
  | .orC c1 c2         => .orC (substConstraint x r c1) (substConstraint x r c2)

def rankedShapeOf (t : MlirTy) : Option (List Dim) :=
  match tyShape t with
  | some (.ranked ds) => some ds
  | _                 => none

def satConstraint (env : TyEnv) : Constraint → Prop
  | .eq a b =>
      evalTerm env a = evalTerm env b
  | .kindIn a ks =>
      tyKind (evalTerm env a) ∈ ks
  | .elemKindIn a ks =>
      ∃ k, elemKind (evalTerm env a) = some k ∧ k ∈ ks
  | .elemEq a b =>
      ∃ ea eb, tyElem (evalTerm env a) = some ea ∧ tyElem (evalTerm env b) = some eb ∧ ea = eb
  | .bitwidthCmp a op n =>
      ∃ w, tyBitwidth (evalTerm env a) = some w ∧ evalCmp op w n
  | .widthOrder a op b =>
      ∃ wa wb, tyBitwidth (evalTerm env a) = some wa ∧ tyBitwidth (evalTerm env b) = some wb ∧ evalCmp op wa wb
  | .signless a =>
      isSignless (evalTerm env a) = true
  | .containerEq a b =>
      tyContainer (evalTerm env a) = tyContainer (evalTerm env b)
  | .rankEq a b =>
      ∃ ra rb, tyRank (evalTerm env a) = some ra ∧ tyRank (evalTerm env b) = some rb ∧ ra = rb
  | .rankCmp a op n =>
      ∃ r, tyRank (evalTerm env a) = some r ∧ evalCmp op r n
  | .shapeEq a b =>
      tyShape (evalTerm env a) = tyShape (evalTerm env b)
  | .shapeCompat a b =>
      match tyShape (evalTerm env a), tyShape (evalTerm env b) with
      | some sa, some sb => shapeCompat sa sb = true
      | none, none       => True
      | _, _             => False
  | .isStatic a =>
      isStaticShape (evalTerm env a) = true
  | .permute a b p =>
      ∃ da db, tyShape (evalTerm env a) = some (.ranked da) ∧
               tyShape (evalTerm env b) = some (.ranked db) ∧
               permuteDims da p = some db
  | .broadcastTail a b c =>
      ∃ da db dc, tyShape (evalTerm env a) = some (.ranked da) ∧
                  tyShape (evalTerm env b) = some (.ranked db) ∧
                  tyShape (evalTerm env c) = some (.ranked dc) ∧
                  broadcastDims da db = some dc
  | .rankReduce a b =>
      ∃ da db, tyShape (evalTerm env a) = some (.ranked da) ∧
               tyShape (evalTerm env b) = some (.ranked db) ∧
               isRankReduce da db = true
  | .reshapeGroup a b g =>
      ∃ da db, tyShape (evalTerm env a) = some (.ranked da) ∧
               tyShape (evalTerm env b) = some (.ranked db) ∧
               reshapeGroupDims da g = some db
  | .numelEq a b =>
      ∃ sa sb n, tyShape (evalTerm env a) = some sa ∧
                 tyShape (evalTerm env b) = some sb ∧
                 shapeNumel sa = some n ∧ shapeNumel sb = some n
  | .sliceShape a b offs szs sts =>
      ∃ da db, tyShape (evalTerm env a) = some (.ranked da) ∧
               tyShape (evalTerm env b) = some (.ranked db) ∧
               sliceShapeOk da db offs szs sts = true
  | .indexingMap ms ps =>
      ∃ shs, ps.mapM (fun t => rankedShapeOf (evalTerm env t)) = some shs ∧
             indexingMapsOk ms shs = true
  | .layoutCompat a b =>
      match tyShape (evalTerm env a), tyShape (evalTerm env b) with
      | some .unranked, some _ => True
      | some _, some .unranked => True
      | some (.ranked da), some (.ranked db) => da.length = db.length
      | _, _ => False
  | .andC c1 c2 =>
      satConstraint env c1 ∧ satConstraint env c2
  | .orC c1 c2 =>
      satConstraint env c1 ∨ satConstraint env c2

def satAll (env : TyEnv) (cs : List Constraint) : Prop :=
  ∀ c ∈ cs, satConstraint env c

-- ============================================================================
-- 3. Soundness of Algebraic Simplification & Shape Laws (`simplify.py`)
-- ============================================================================

theorem evalTerm_subst (env : TyEnv) (x : Var) (r t : TypeTerm)
    (hx : env x = evalTerm env r) :
    evalTerm env (substTerm x r t) = evalTerm env t := by
  cases t with
  | concrete _ => rfl
  | var y =>
    simp only [substTerm]
    split
    · next h => subst h; exact hx.symm
    · rfl

theorem satConstraint_subst (env : TyEnv) (x : Var) (r : TypeTerm)
    (c : Constraint) (hx : env x = evalTerm env r) :
    satConstraint env (substConstraint x r c) ↔ satConstraint env c := by
  induction c with
  | eq a b => simp only [substConstraint, satConstraint, evalTerm_subst env x r _ hx]
  | kindIn a ks => simp only [substConstraint, satConstraint, evalTerm_subst env x r _ hx]
  | elemKindIn a ks => simp only [substConstraint, satConstraint, evalTerm_subst env x r _ hx]
  | elemEq a b => simp only [substConstraint, satConstraint, evalTerm_subst env x r _ hx]
  | bitwidthCmp a op n => simp only [substConstraint, satConstraint, evalTerm_subst env x r _ hx]
  | widthOrder a op b => simp only [substConstraint, satConstraint, evalTerm_subst env x r _ hx]
  | signless a => simp only [substConstraint, satConstraint, evalTerm_subst env x r _ hx]
  | containerEq a b => simp only [substConstraint, satConstraint, evalTerm_subst env x r _ hx]
  | rankEq a b => simp only [substConstraint, satConstraint, evalTerm_subst env x r _ hx]
  | rankCmp a op n => simp only [substConstraint, satConstraint, evalTerm_subst env x r _ hx]
  | shapeEq a b => simp only [substConstraint, satConstraint, evalTerm_subst env x r _ hx]
  | shapeCompat a b => simp only [substConstraint, satConstraint, evalTerm_subst env x r _ hx]
  | isStatic a => simp only [substConstraint, satConstraint, evalTerm_subst env x r _ hx]
  | permute a b p => simp only [substConstraint, satConstraint, evalTerm_subst env x r _ hx]
  | broadcastTail a b c => simp only [substConstraint, satConstraint, evalTerm_subst env x r _ hx]
  | rankReduce a b => simp only [substConstraint, satConstraint, evalTerm_subst env x r _ hx]
  | reshapeGroup a b g => simp only [substConstraint, satConstraint, evalTerm_subst env x r _ hx]
  | numelEq a b => simp only [substConstraint, satConstraint, evalTerm_subst env x r _ hx]
  | sliceShape a b offs szs sts => simp only [substConstraint, satConstraint, evalTerm_subst env x r _ hx]
  | indexingMap ms ps =>
      have hmap :
          (ps.map (substTerm x r)).mapM (fun t => rankedShapeOf (evalTerm env t)) =
            ps.mapM (fun t => rankedShapeOf (evalTerm env t)) := by
        induction ps with
        | nil => rfl
        | cons hd tl ih =>
          simp only [List.map_cons, List.mapM_cons, evalTerm_subst env x r hd hx, ih]
      simp only [substConstraint, satConstraint, hmap]
  | layoutCompat a b => simp only [substConstraint, satConstraint, evalTerm_subst env x r _ hx]
  | andC c1 c2 ih1 ih2 => simp only [substConstraint, satConstraint, ih1, ih2]
  | orC c1 c2 ih1 ih2 => simp only [substConstraint, satConstraint, ih1, ih2]

/-- Theorem 1 (Equality Substitution Soundness — `simplify.py`):
    Eliminating `Eq(var x, r)` by substituting `x ↦ r` across remaining constraints
    preserves exact constraint satisfaction. -/
theorem eq_subst_sound (env : TyEnv) (x : Var) (r : TypeTerm) (cs : List Constraint) :
    satAll env (.eq (.var x) r :: cs) ↔
      (env x = evalTerm env r ∧ satAll env (cs.map (substConstraint x r))) := by
  constructor
  · intro h
    have hx : env x = evalTerm env r := h (.eq (.var x) r) (List.Mem.head _)
    refine ⟨hx, ?_⟩
    intro c hc
    rcases List.mem_map.mp hc with ⟨c0, hc0, rfl⟩
    exact (satConstraint_subst env x r c0 hx).mpr (h c0 (List.Mem.tail _ hc0))
  · rintro ⟨hx, hcs⟩ c hc
    cases hc with
    | head => exact hx
    | tail _ hmem =>
      have := hcs (substConstraint x r c) (List.mem_map_of_mem hmem)
      exact (satConstraint_subst env x r c hx).mp this

/-- Theorem 2 (Kind Domain Intersection Soundness):
    Intersecting two `KindIn` constraints on the same term preserves exact satisfaction. -/
theorem kindIn_inter_sound (env : TyEnv) (t : TypeTerm) (ks1 ks2 : List TyKind) :
    (satConstraint env (.kindIn t ks1) ∧ satConstraint env (.kindIn t ks2)) ↔
      satConstraint env (.kindIn t (ks1.filter (fun k => ks2.contains k))) := by
  simp only [satConstraint, List.mem_filter, List.contains_iff_mem]

/-- Theorem 3 (ElemKind Domain Intersection Soundness): -/
theorem elemKindIn_inter_sound (env : TyEnv) (t : TypeTerm) (ks1 ks2 : List TyKind) :
    (satConstraint env (.elemKindIn t ks1) ∧ satConstraint env (.elemKindIn t ks2)) ↔
      satConstraint env (.elemKindIn t (ks1.filter (fun k => ks2.contains k))) := by
  simp only [satConstraint, List.mem_filter, List.contains_iff_mem]
  constructor
  · rintro ⟨⟨k1, hk1, hm1⟩, ⟨k2, hk2, hm2⟩⟩
    rw [hk1] at hk2; injection hk2 with heq; subst heq
    exact ⟨k1, hk1, hm1, hm2⟩
  · rintro ⟨k, hk, hm1, hm2⟩
    exact ⟨⟨k, hk, hm1⟩, ⟨k, hk, hm2⟩⟩

/-- Theorem 4 (`WidthOrder` Transitivity & Contradiction Detection — e.g. `extsi`/`trunci` chains): -/
theorem widthOrder_lt_trans (env : TyEnv) (a b c : TypeTerm)
    (h1 : satConstraint env (.widthOrder a .lt b))
    (h2 : satConstraint env (.widthOrder b .lt c)) :
    satConstraint env (.widthOrder a .lt c) := by
  rcases h1 with ⟨wa, wb, hwa, hwb, hlt1⟩
  rcases h2 with ⟨wb', wc, hwb', hwc, hlt2⟩
  rw [hwb] at hwb'; injection hwb' with heq; subst heq
  exact ⟨wa, wc, hwa, hwc, Nat.lt_trans hlt1 hlt2⟩

theorem widthOrder_lt_irrefl (env : TyEnv) (a : TypeTerm) :
    ¬ satConstraint env (.widthOrder a .lt a) := by
  rintro ⟨w1, w2, hw1, hw2, hlt⟩
  rw [hw1] at hw2; injection hw2 with heq; subst heq
  exact Nat.lt_irrefl w1 hlt

/-- Theorem 5 (Shape Compatibility Reflexivity & `ShapeEq → ShapeCompat`): -/
theorem dimsCompat_refl : ∀ (ds : List Dim), dimsCompat ds ds = true
  | [] => rfl
  | d :: rest => by
      cases d with
      | dyn => simp [dimsCompat, dimCompat, dimsCompat_refl rest]
      | static n => simp [dimsCompat, dimCompat, dimsCompat_refl rest]

theorem shapeCompat_refl (s : Shape) : shapeCompat s s = true := by
  cases s with
  | unranked => rfl
  | ranked ds => exact dimsCompat_refl ds

theorem shapeEq_implies_shapeCompat (env : TyEnv) (a b : TypeTerm)
    (h : satConstraint env (.shapeEq a b)) :
    satConstraint env (.shapeCompat a b) := by
  simp only [satConstraint] at h ⊢
  rw [h]
  cases tyShape (evalTerm env b) with
  | none => trivial
  | some sb => exact shapeCompat_refl sb

/-- Theorem 6 (Permutation Preserves Rank): -/
theorem mapM_some_length {α β : Type} (f : α → Option β) :
    ∀ (xs : List α) (ys : List β), xs.mapM f = some ys → ys.length = xs.length
  | [], ys, h => by simp [List.mapM_nil, pure] at h; subst h; rfl
  | x :: xs, ys, h => by
      simp only [List.mapM_cons] at h
      cases hfx : f x with
      | none => simp [hfx] at h
      | some y =>
          simp only [hfx, bind, Option.bind_some] at h
          cases hrest : xs.mapM f with
          | none => simp [hrest] at h
          | some yr =>
              simp only [hrest, Option.bind_some, pure, Option.some.injEq] at h
              subst h
              simp [mapM_some_length f xs yr hrest]

theorem permuteDims_length (ds dst : List Dim) (perm : List Nat)
    (h : permuteDims ds perm = some dst) :
    dst.length = ds.length := by
  unfold permuteDims at h
  cases hlen : (perm.length != ds.length)
  · simp only [hlen, Bool.false_eq_true, ↓reduceIte] at h
    have hp : perm.length = ds.length := by simpa using hlen
    rw [mapM_some_length _ perm dst h, hp]
  · simp [hlen] at h

theorem tyRank_of_tyShape_ranked {t : MlirTy} {ds : List Dim}
    (h : tyShape t = some (.ranked ds)) : tyRank t = some ds.length := by
  cases t <;> simp [tyShape, tyRank, shapeRank] at h ⊢
  subst h; rfl

theorem permute_implies_rankEq (env : TyEnv) (a b : TypeTerm) (perm : List Nat)
    (h : satConstraint env (.permute a b perm)) :
    satConstraint env (.rankEq a b) := by
  rcases h with ⟨sa, sb, hsa, hsb, hp⟩
  exact ⟨sa.length, sb.length, tyRank_of_tyShape_ranked hsa, tyRank_of_tyShape_ranked hsb,
    (permuteDims_length sa sb perm hp).symm⟩

/-- Theorem 7 (`ReshapeGroup` Preserves Element Count on Contiguous Partition — `ReshapeGroup → NumelEq`): -/
theorem dimsNumel_append :
    ∀ (xs ys : List Dim) (nx ny : Nat),
      dimsNumel xs = some nx → dimsNumel ys = some ny →
      dimsNumel (xs ++ ys) = some (nx * ny)
  | [], ys, nx, ny, hx, hy => by
      simp [dimsNumel] at hx; subst hx
      simpa [Nat.one_mul] using hy
  | .dyn :: _, _, _, _, hx, _ => by simp [dimsNumel] at hx
  | .static n :: xs, ys, nx, ny, hx, hy => by
      simp only [dimsNumel, Option.map_eq_some_iff] at hx
      rcases hx with ⟨mx, hmx, rfl⟩
      simp only [List.cons_append, dimsNumel, dimsNumel_append xs ys mx ny hmx hy,
                 Option.map_some, Option.some.injEq]
      exact (Nat.mul_assoc n mx ny).symm

/-- When a static ranked shape `src` is split into contiguous non-overlapping chunks
    `chunks` whose concatenation is `src`, multiplying each chunk's dims yields a `dst`
    with identical `dimsNumel`! -/
def collapseChunks (chunks : List (List Dim)) : Option (List Dim) :=
  chunks.mapM (fun c => (dimsNumel c).map Dim.static)

theorem collapseChunks_numel :
    ∀ (chunks : List (List Dim)) (dst : List Dim) (n : Nat),
      collapseChunks chunks = some dst →
      dimsNumel chunks.flatten = some n →
      dimsNumel dst = some n
  | [], dst, n, hc, hf => by
      simp [collapseChunks, List.mapM_nil, pure] at hc; subst hc
      simpa [List.flatten] using hf
  | c :: cs, dst, n, hc, hf => by
      simp only [collapseChunks, List.mapM_cons] at hc
      cases hnc : dimsNumel c with
      | none => simp [hnc] at hc
      | some nc =>
          simp only [hnc, Option.map_some, bind, Option.bind_some] at hc
          cases hrest : cs.mapM (fun c => (dimsNumel c).map Dim.static) with
          | none => simp [hrest] at hc
          | some dr =>
              simp only [hrest, Option.bind_some, pure, Option.some.injEq] at hc
              subst hc
              simp only [List.flatten_cons] at hf
              -- Extract `dimsNumel cs.flatten` from `dimsNumel (c ++ cs.flatten) = some n`
              have hsplit : ∀ (xs ys : List Dim) (nx m : Nat),
                  dimsNumel xs = some nx → dimsNumel (xs ++ ys) = some m →
                  ∃ ny, dimsNumel ys = some ny ∧ m = nx * ny := by
                intro xs ys
                induction xs with
                | nil =>
                    intro nx m hx hxy
                    simp [dimsNumel] at hx; subst hx
                    exact ⟨m, by simpa using hxy, by simp⟩
                | cons d xs ih =>
                    intro nx m hx hxy
                    cases d with
                    | dyn => simp [dimsNumel] at hx
                    | static k =>
                        simp only [dimsNumel, Option.map_eq_some_iff] at hx
                        rcases hx with ⟨mx, hmx, rfl⟩
                        simp only [List.cons_append, dimsNumel, Option.map_eq_some_iff] at hxy
                        rcases hxy with ⟨m', hm', rfl⟩
                        rcases ih mx m' hmx hm' with ⟨ny, hny, rfl⟩
                        exact ⟨ny, hny, (Nat.mul_assoc k mx ny).symm⟩
              rcases hsplit c cs.flatten nc n hnc hf with ⟨nr, hnr, rfl⟩
              have hdr := collapseChunks_numel cs dr nr hrest hnr
              simp [dimsNumel, hdr]

/-- Theorem 8 (`RankReduce` Never Increases Rank): -/
theorem isRankReduce_length_le :
    ∀ (src dst : List Dim), isRankReduce src dst = true → dst.length ≤ src.length
  | [], [], _ => Nat.le_refl 0
  | [], _ :: _, h => by simp [isRankReduce] at h
  | .static 1 :: xs, [], _ => Nat.zero_le _
  | .static 0 :: _, [], h => by simp [isRankReduce] at h
  | .static (n + 2) :: _, [], h => by simp [isRankReduce] at h
  | .dyn :: _, [], h => by simp [isRankReduce] at h
  | x :: xs, y :: ys, h => by
      simp only [isRankReduce, Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with ⟨_, hrec⟩ | ⟨_, hrec⟩
      · have ih := isRankReduce_length_le xs ys hrec
        simp only [List.length_cons]
        omega
      · have ih := isRankReduce_length_le xs (y :: ys) hrec
        simp only [List.length_cons] at ih ⊢
        omega

theorem rankReduce_rankCmp_le (env : TyEnv) (a b : TypeTerm) (n : Nat)
    (hrr : satConstraint env (.rankReduce a b))
    (hcmp : satConstraint env (.rankCmp a .le n)) :
    satConstraint env (.rankCmp b .le n) := by
  rcases hrr with ⟨sa, sb, hsa, hsb, hred⟩
  rcases hcmp with ⟨ra, hra, hle⟩
  have hra' : some ra = some sa.length := hra.symm.trans (tyRank_of_tyShape_ranked hsa)
  injection hra' with hreq
  refine ⟨sb.length, tyRank_of_tyShape_ranked hsb, ?_⟩
  have hlen := isRankReduce_length_le sa sb hred
  simp [evalCmp] at hle ⊢
  omega

theorem broadcastDim_comm (a b : Dim) : broadcastDim a b = broadcastDim b a := by
  cases a with
  | dyn => cases b <;> rfl
  | static m =>
    cases b with
    | dyn => rfl
    | static n =>
      unfold broadcastDim
      by_cases h1 : m = 1
      · by_cases h2 : n = 1 <;> simp [h1, h2]
      · by_cases h2 : n = 1
        · simp [h1, h2]
        · by_cases heq : m = n
          · subst heq; simp
          · have hne : n ≠ m := fun h => heq h.symm
            simp [heq, hne]

theorem broadcastRev_comm :
    ∀ (xs ys : List Dim), broadcastRev xs ys = broadcastRev ys xs
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
      simp only [broadcastRev, broadcastDim_comm x y, broadcastRev_comm xs ys]

/-- Theorem 8b (NumPy/MLIR Tail Broadcasting is Commutative): -/
theorem broadcastDims_comm (a b : List Dim) :
    broadcastDims a b = broadcastDims b a := by
  simp only [broadcastDims, broadcastRev_comm]

theorem broadcastTail_comm (env : TyEnv) (a b out : TypeTerm)
    (h : satConstraint env (.broadcastTail a b out)) :
    satConstraint env (.broadcastTail b a out) := by
  rcases h with ⟨sa, sb, so, hsa, hsb, hso, hbc⟩
  exact ⟨sb, sa, so, hsb, hsa, hso, by rw [broadcastDims_comm]; exact hbc⟩

theorem shapeCompat_symm_dims :
    ∀ (xs ys : List Dim), dimsCompat xs ys = dimsCompat ys xs
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
      have hxy : dimCompat x y = dimCompat y x := by
        cases x with
        | dyn => cases y <;> rfl
        | static m =>
          cases y with
          | dyn => rfl
          | static n =>
            simp only [dimCompat]
            by_cases h : m = n
            · subst h; rfl
            · have h1 : (m == n) = false := beq_false_of_ne h
              have h2 : (n == m) = false := beq_false_of_ne (fun h' => h h'.symm)
              rw [h1, h2]
      simp only [dimsCompat, hxy, shapeCompat_symm_dims xs ys]

/-- Theorem 8c (`ShapeCompat` is Symmetric — used by `tensor.cast` / `tensor.bitcast` bidirectional checks): -/
theorem shapeCompat_symm (s1 s2 : Shape) :
    shapeCompat s1 s2 = shapeCompat s2 s1 := by
  cases s1 <;> cases s2 <;> simp [shapeCompat, shapeCompat_symm_dims]

theorem shapeCompat_constraint_symm (env : TyEnv) (a b : TypeTerm)
    (h : satConstraint env (.shapeCompat a b)) :
    satConstraint env (.shapeCompat b a) := by
  simp only [satConstraint] at h ⊢
  cases h1 : tyShape (evalTerm env a) <;> cases h2 : tyShape (evalTerm env b) <;>
    simp_all [shapeCompat_symm]

-- ============================================================================
-- 4. Isomorphic Composite Op Nesting = Inlining & Attrs (Dim 2 & 3)
-- ============================================================================

/-- Theorem 9 (Composite Nesting Equivalence — `derive.py` ≡ `inline_graph`):
    Embedding a composite Op as a node in an outer graph (quantifying over its
    derived Schema) is logically equivalent to inlining its implementation graph. -/
theorem nested_equiv_inlined
    {Ext Mid Inner : Type}
    (Outer : Ext → Mid → Prop)
    (Sub   : Mid → Inner → Prop)
    (ext   : Ext) :
    (∃ mid, Outer ext mid ∧ (∃ inner, Sub mid inner)) ↔
    (∃ mid inner, Outer ext mid ∧ Sub mid inner) := by
  constructor
  · rintro ⟨mid, hO, inner, hS⟩
    exact ⟨mid, inner, hO, hS⟩
  · rintro ⟨mid, inner, hO, hS⟩
    exact ⟨mid, hO, inner, hS⟩

/-- Theorem 10 (Attribute Lifting Domain Intersection Soundness — Dim 2): -/
theorem attr_domain_inter_sound {A : Type} (D1 D2 : A → Prop) (v : A) :
    (D1 v ∧ D2 v) ↔ (fun x => D1 x ∧ D2 x) v :=
  Iff.rfl

theorem attr_domain_narrow_left {A : Type} (D1 D2 : A → Prop) (v : A)
    (h : D1 v ∧ D2 v) : D1 v :=
  h.1

theorem attr_domain_narrow_right {A : Type} (D1 D2 : A → Prop) (v : A)
    (h : D1 v ∧ D2 v) : D2 v :=
  h.2

/-- Theorem 11 (RegionFlow Type Propagation Soundness — Dim 3):
    Connecting region entry/exit endpoints by equality flows enforces exact
    type equality across parent Op ports and region block args/yields. -/
theorem regionFlow_eq_trans (env : TyEnv) (pIn bArg yVal pOut : Var)
    (h1 : satConstraint env (.eq (.var pIn) (.var bArg)))
    (h2 : satConstraint env (.eq (.var bArg) (.var yVal)))
    (h3 : satConstraint env (.eq (.var yVal) (.var pOut))) :
    satConstraint env (.eq (.var pIn) (.var pOut)) := by
  simp only [satConstraint, evalTerm] at h1 h2 h3 ⊢
  exact h1.trans (h2.trans h3)

-- ============================================================================
-- 5. Memory Effects, Escape Analysis & Trait Witnesses (Dim 5 & 6)
-- ============================================================================

inductive EffectKind where
  | Read | Write | Alloc | Free
  deriving DecidableEq, Repr

structure Effect where
  kind   : EffectKind
  target : Option Var  -- `none` = global / unknown target
  deriving DecidableEq, Repr

structure EffectsSpec where
  effects         : List Effect := []
  mayUB           : Bool := false
  mayNotTerminate : Bool := false
  unknownEffects  : Bool := false
  deriving DecidableEq, Repr

def EffectsSpec.isPure (e : EffectsSpec) : Bool :=
  e.effects.isEmpty && !e.unknownEffects

def EffectsSpec.isSpeculatable (e : EffectsSpec) : Bool :=
  e.isPure && !e.mayUB && !e.mayNotTerminate

def isObservable (ext : Var → Prop) (e : Effect) : Prop :=
  match e.target with
  | none   => True
  | some v => ext v

def elimLocalEffects (isLocal : Var → Bool) (effs : List Effect) : List Effect :=
  effs.filter fun e =>
    match e.target with
    | none   => true
    | some v => !isLocal v

/-- Theorem 12a (Sound Local Effect Elimination — Dim 5):
    Dropping effects targeting non-escaping local allocations preserves the exact
    set of externally observable memory effects. -/
theorem local_effect_elim_sound
    (ext : Var → Prop)
    (isLocal : Var → Bool)
    (hNonEscape : ∀ v, isLocal v = true → ¬ ext v)
    (effs : List Effect)
    (e : Effect)
    (hObs : isObservable ext e) :
    e ∈ elimLocalEffects isLocal effs ↔ e ∈ effs := by
  simp only [elimLocalEffects, List.mem_filter]
  constructor
  · intro h; exact h.1
  · intro hmem
    refine ⟨hmem, ?_⟩
    cases h : e.target with
    | none => rfl
    | some v =>
      simp only [isObservable, h] at hObs
      cases hl : isLocal v with
      | false => simp [hl]
      | true  => exact absurd hObs (hNonEscape v hl)

/-- Theorem 12b (Sound `Pure` Witness via Non-Escaping Local Allocations): -/
theorem all_local_is_pure
    (isLocal : Var → Bool)
    (effs : List Effect)
    (hAll : ∀ e ∈ effs, ∃ v, e.target = some v ∧ isLocal v = true) :
    elimLocalEffects isLocal effs = [] := by
  induction effs with
  | nil => rfl
  | cons e rest ih =>
    rcases hAll e (List.Mem.head _) with ⟨v, hv, hl⟩
    simp only [elimLocalEffects, List.filter_cons, hv, hl, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte]
    exact ih (fun e' he' => hAll e' (List.Mem.tail _ he'))

-- Typeclass-style Trait Witness Propositions (Dim 6)

def WitnessPure (e : EffectsSpec) : Prop :=
  e.effects = [] ∧ e.unknownEffects = false

def WitnessSpeculatable (e : EffectsSpec) : Prop :=
  WitnessPure e ∧ e.mayUB = false ∧ e.mayNotTerminate = false

def WitnessIsolatedFromAbove (captures : List Var) : Prop :=
  captures = []

def WitnessSameOperandsAndResultType (ports : List Var) (cs : List Constraint) : Prop :=
  ∀ env, satAll env cs → ∀ p ∈ ports, ∀ q ∈ ports, env p = env q

def WitnessInferType (inputs outputs : List Var) (cs : List Constraint) : Prop :=
  ∀ env1 env2, satAll env1 cs → satAll env2 cs →
    (∀ p ∈ inputs, env1 p = env2 p) →
    (∀ q ∈ outputs, env1 q = env2 q)

theorem pure_no_ub_speculatable (e : EffectsSpec)
    (hp : WitnessPure e) (hub : e.mayUB = false) (hterm : e.mayNotTerminate = false) :
    WitnessSpeculatable e ∧ e.isSpeculatable = true := by
  rcases hp with ⟨he, hu⟩
  refine ⟨⟨⟨he, hu⟩, hub, hterm⟩, ?_⟩
  simp [EffectsSpec.isSpeculatable, EffectsSpec.isPure, he, hu, hub, hterm]

theorem no_captures_isolated (captures : List Var) (h : captures = []) :
    WitnessIsolatedFromAbove captures := h

/-- If every port is constrained equal to a pivot port `p0`, then
    `SameOperandsAndResultType` holds with a machine-checked witness! -/
theorem same_operands_result_witness (p0 : Var) (ports : List Var) (cs : List Constraint)
    (hall : ∀ p ∈ ports, ∀ env, satAll env cs → env p = env p0) :
    WitnessSameOperandsAndResultType ports cs := by
  intro env hsat p hp q hq
  rw [hall p hp env hsat, hall q hq env hsat]

/-- If `SameOperandsAndResultType` holds and there is at least one input port in `ports`,
    then `InferType` is automatically witnessed (outputs are uniquely determined by inputs)! -/
theorem same_operands_implies_inferType (p0 : Var) (inputs outputs : List Var) (cs : List Constraint)
    (hin : p0 ∈ inputs)
    (hsame : WitnessSameOperandsAndResultType (inputs ++ outputs) cs) :
    WitnessInferType inputs outputs cs := by
  intro env1 env2 h1 h2 hagree q hq
  have hp0 : p0 ∈ inputs ++ outputs := List.mem_append_left outputs hin
  have hq_all : q ∈ inputs ++ outputs := List.mem_append_right inputs hq
  rw [hsame env1 h1 q hq_all p0 hp0, hsame env2 h2 q hq_all p0 hp0]
  exact hagree p0 hin

-- ============================================================================
-- 6. Nested SymbolTable Visibility & Private Isolation (Dim 4)
-- ============================================================================

inductive Visibility where
  | pub | nested | priv
  deriving DecidableEq, Repr

structure SymEntry where
  name : String
  vis  : Visibility
  deriving DecidableEq, Repr

def canResolveCrossTable (e : SymEntry) : Bool :=
  match e.vis with
  | .priv   => false
  | .pub    => true
  | .nested => true

/-- Theorem 13 (Private Symbol Isolation — `symbols.py`): -/
theorem private_symbol_isolated (e : SymEntry) (h : e.vis = .priv) :
    canResolveCrossTable e = false := by
  simp [canResolveCrossTable, h]

theorem public_always_visible (e : SymEntry) (h : e.vis = .pub) :
    canResolveCrossTable e = true := by
  simp [canResolveCrossTable, h]

-- ============================================================================
-- 7. 6-Dim Schema Refinement Preorder & 3-Valued Verdict Soundness
-- ============================================================================

/-- Formal 6-dimensional Schema summary (abstracting `model/meta/schema.py`). -/
structure SchemaSpec where
  inputs      : List Var
  outputs     : List Var
  constraints : List Constraint
  captures    : List Var := []
  freeSyms    : List String := []
  effects     : EffectsSpec := {}
  opaques     : List String := []
  deriving Repr

/-- Effect sub-effecting (`sub ⊑ sup`): every observable effect of `sub` is allowed by `sup`. -/
def EffectsRefine (sup sub : EffectsSpec) : Prop :=
  (sup.unknownEffects = false → sub.unknownEffects = false) ∧
  (sup.unknownEffects = false → ∀ e ∈ sub.effects, e ∈ sup.effects) ∧
  (sup.mayUB = false → sub.mayUB = false) ∧
  (sup.mayNotTerminate = false → sub.mayNotTerminate = false)

/-- 6-Dimensional Schema Refinement (`user` refines `comp`, i.e., $\Phi_{\text{user}} \models \Phi_{\text{comp}}$):
    Every instantiation accepted by the user-declared interface `user` satisfies all
    constraints, isolation, symbol, effect, and opaque obligations of `comp`! -/
structure SchemaRefines (user comp : SchemaSpec) : Prop where
  ports_match    : user.inputs = comp.inputs ∧ user.outputs = comp.outputs
  types_entail   : ∀ env : TyEnv, satAll env user.constraints → satAll env comp.constraints
  captures_sub   : ∀ v ∈ comp.captures, v ∈ user.captures
  syms_sub       : ∀ s ∈ comp.freeSyms, s ∈ user.freeSyms
  effects_refine : EffectsRefine user.effects comp.effects
  opaques_sub    : ∀ o ∈ comp.opaques, o ∈ user.opaques

/-- Theorem 14a (Schema Refinement is Reflexive): -/
theorem schemaRefines_refl (s : SchemaSpec) : SchemaRefines s s where
  ports_match    := ⟨rfl, rfl⟩
  types_entail   := fun _ h => h
  captures_sub   := fun _ h => h
  syms_sub       := fun _ h => h
  effects_refine := ⟨id, fun _ _ h => h, id, id⟩
  opaques_sub    := fun _ h => h

/-- Theorem 14b (Schema Refinement is Transitive — Modular Hierarchical Composition):
    If `s1` refines `s2` and `s2` refines `s3`, then `s1` refines `s3` across all 6 dimensions! -/
theorem schemaRefines_trans {s1 s2 s3 : SchemaSpec}
    (h12 : SchemaRefines s1 s2) (h23 : SchemaRefines s2 s3) :
    SchemaRefines s1 s3 where
  ports_match  := ⟨h12.ports_match.1.trans h23.ports_match.1,
                   h12.ports_match.2.trans h23.ports_match.2⟩
  types_entail := fun env h1 => h23.types_entail env (h12.types_entail env h1)
  captures_sub := fun v hv => h12.captures_sub v (h23.captures_sub v hv)
  syms_sub     := fun s hs => h12.syms_sub s (h23.syms_sub s hs)
  effects_refine := by
    rcases h12.effects_refine with ⟨hu12, he12, hub12, ht12⟩
    rcases h23.effects_refine with ⟨hu23, he23, hub23, ht23⟩
    exact ⟨fun h => hu23 (hu12 h),
           fun h e he => he12 h e (he23 (hu12 h) e he),
           fun h => hub23 (hub12 h),
           fun h => ht23 (ht12 h)⟩
  opaques_sub  := fun o ho => h12.opaques_sub o (h23.opaques_sub o ho)

/-- Theorem 14c (Pure Interface Refinement):
    If `user` refines `comp` and `user` is `Pure`, then `comp` is necessarily `Pure`. -/
theorem schemaRefines_pure {user comp : SchemaSpec}
    (hr : SchemaRefines user comp) (hp : WitnessPure user.effects) :
    WitnessPure comp.effects := by
  rcases hp with ⟨he, hu⟩
  rcases hr.effects_refine with ⟨hunk, heff, _, _⟩
  refine ⟨?_, hunk hu⟩
  cases hc : comp.effects.effects with
  | nil => rfl
  | cons e rest =>
      have hin : e ∈ user.effects.effects := heff hu e (by rw [hc]; exact List.Mem.head _)
      rw [he] at hin
      nomatch hin

/-- 3-Valued Verdict (`check.py`: `accept` / `reject` / `unknown`) Soundness Contract:
    - `accept` guarantees validity (0 false accepts);
    - `reject` guarantees invalidity (0 false rejects);
    - `unknown` is always sound (honest explicit boundary). -/
inductive Verdict3 where
  | accept | reject | unknown
  deriving DecidableEq, Repr

def VerdictSound (P : Prop) : Verdict3 → Prop
  | .accept  => P
  | .reject  => ¬ P
  | .unknown => True

/-- Theorem 15 (3-Valued Refinement Compatibility):
    If `user` refines `comp`, any `accept` verdict on `user` is automatically valid for `comp`,
    and any `reject` verdict on `comp` is automatically a valid rejection for `user`! -/
theorem verdict_refines_accept {user comp : SchemaSpec} (env : TyEnv)
    (hr : SchemaRefines user comp)
    (hv : VerdictSound (satAll env user.constraints) .accept) :
    VerdictSound (satAll env comp.constraints) .accept :=
  hr.types_entail env hv

theorem verdict_refines_reject {user comp : SchemaSpec} (env : TyEnv)
    (hr : SchemaRefines user comp)
    (hv : VerdictSound (satAll env comp.constraints) .reject) :
    VerdictSound (satAll env user.constraints) .reject :=
  fun hu => hv (hr.types_entail env hu)

-- ============================================================================
-- 8. SSA Dominance & Multi-Block CFG Soundness (Dim 3 — `dominance.py`)
-- ============================================================================

structure CFG where
  entry : Nat
  succs : Nat → List Nat

inductive CFGPath (cfg : CFG) : Nat → Nat → Type where
  | nil (u : Nat) : CFGPath cfg u u
  | cons {u w v : Nat} (h : w ∈ cfg.succs u) (p : CFGPath cfg w v) : CFGPath cfg u v

def CFGPath.nodes {cfg : CFG} : {u v : Nat} → CFGPath cfg u v → List Nat
  | u, _, .nil _     => [u]
  | u, _, .cons _ p  => u :: p.nodes

theorem CFGPath.start_mem_nodes {cfg : CFG} {u v : Nat} (p : CFGPath cfg u v) :
    u ∈ p.nodes := by
  cases p with
  | nil _ => exact List.Mem.head _
  | cons _ _ => exact List.Mem.head _

theorem CFGPath.end_mem_nodes {cfg : CFG} {u v : Nat} (p : CFGPath cfg u v) :
    v ∈ p.nodes := by
  induction p with
  | nil _ => exact List.Mem.head _
  | cons _ _ ih => exact List.Mem.tail _ ih

theorem CFGPath.split_prefix {cfg : CFG} {u v : Nat} (p : CFGPath cfg u v) (x : Nat)
    (hx : x ∈ p.nodes) :
    ∃ p1 : CFGPath cfg u x, ∀ y ∈ p1.nodes, y ∈ p.nodes := by
  induction p with
  | nil _ =>
    simp only [CFGPath.nodes, List.mem_singleton] at hx
    subst hx
    exact ⟨.nil _, fun _ hy => hy⟩
  | cons h rest ih =>
    simp only [CFGPath.nodes, List.mem_cons] at hx
    rcases hx with rfl | hrest
    · refine ⟨.nil _, ?_⟩
      intro y hy
      simp only [CFGPath.nodes, List.mem_singleton] at hy
      subst hy
      exact List.Mem.head _
    · rcases ih hrest with ⟨p1, hsub⟩
      refine ⟨.cons h p1, ?_⟩
      intro y hy
      simp only [CFGPath.nodes, List.mem_cons] at hy ⊢
      rcases hy with rfl | hy'
      · exact Or.inl rfl
      · exact Or.inr (hsub y hy')

/-- Block `a` dominates block `b` in `cfg` iff `a` lies on every path from `cfg.entry` to `b`. -/
def Dominates (cfg : CFG) (a b : Nat) : Prop :=
  ∀ p : CFGPath cfg cfg.entry b, a ∈ p.nodes

/-- Theorem 16a (Dominance Reflexivity): every block dominates itself. -/
theorem dominates_refl (cfg : CFG) (b : Nat) : Dominates cfg b b :=
  fun p => CFGPath.end_mem_nodes p

/-- Theorem 16b (Entry Dominance): the entry block dominates every block in the region. -/
theorem entry_dominates (cfg : CFG) (b : Nat) : Dominates cfg cfg.entry b :=
  fun p => CFGPath.start_mem_nodes p

/-- Theorem 16c (Dominance Transitivity — soundness of Cooper-Harvey-Kennedy idom tree walk): -/
theorem dominates_trans (cfg : CFG) {a b c : Nat}
    (hab : Dominates cfg a b) (hbc : Dominates cfg b c) :
    Dominates cfg a c := by
  intro p
  have hb : b ∈ p.nodes := hbc p
  rcases CFGPath.split_prefix p b hb with ⟨p1, hsub⟩
  exact hsub a (hab p1)

/-- Theorem 16d (Soundness of walking a verified immediate-dominator map `idom`): -/
def idomWalk (idom : Nat → Nat) : Nat → Nat → Nat
  | 0, b     => b
  | k + 1, b => idomWalk idom k (idom b)

theorem idomWalk_dominates (cfg : CFG) (idom : Nat → Nat)
    (hidom : ∀ b, Dominates cfg (idom b) b) :
    ∀ k b, Dominates cfg (idomWalk idom k b) b := by
  intro k
  induction k with
  | zero => intro b; exact dominates_refl cfg b
  | succ k ih =>
    intro b
    exact dominates_trans cfg (ih (idom b)) (hidom b)

/-- Theorem 16e (`IsolatedFromAbove` Scope Containment):
    Inside an `IsolatedFromAbove` region, outer scope values are completely excluded from
    the initial visible scope, preventing cross-boundary SSA capture. -/
def visibleOuterScope (isolated : Bool) (outer : List Var) : List Var :=
  if isolated then [] else outer

theorem isolated_blocks_outer_capture (outer : List Var) (v : Var) :
    v ∉ visibleOuterScope true outer := by
  simp [visibleOuterScope]

/-- Theorem 16f (Inductive Dominator-Set Certificate Soundness):
    If a finite dominator-set assignment `D : Nat → List Nat` satisfies:
      1. `D cfg.entry ⊆ {cfg.entry}`
      2. For every CFG edge `u → w`, `D w ⊆ {w} ∪ D u`
    then EVERY `a ∈ D b` is mathematically guaranteed to dominate `b` on ALL paths
    (including arbitrary cyclic paths)! Used by `lean_model.py:certify_region_dominance`. -/
theorem domCert_path (cfg : CFG) (D : Nat → List Nat)
    (hedge : ∀ u w, w ∈ cfg.succs u → ∀ a ∈ D w, a = w ∨ a ∈ D u) :
    ∀ {u v : Nat} (p : CFGPath cfg u v) (a : Nat),
      a ∈ D v → a ∈ D u ∨ a ∈ p.nodes := by
  intro u v p
  induction p with
  | nil u =>
    intro a ha
    exact Or.inl ha
  | @cons u w v h rest ih =>
    intro a ha
    rcases ih a ha with hw | hrest
    · rcases hedge u w h a hw with rfl | hu
      · exact Or.inr (List.Mem.tail _ (CFGPath.start_mem_nodes rest))
      · exact Or.inl hu
    · exact Or.inr (List.Mem.tail _ hrest)

theorem domCert_sound (cfg : CFG) (D : Nat → List Nat)
    (hentry : ∀ a ∈ D cfg.entry, a = cfg.entry)
    (hedge : ∀ u w, w ∈ cfg.succs u → ∀ a ∈ D w, a = w ∨ a ∈ D u) :
    ∀ b a, a ∈ D b → Dominates cfg a b := by
  intro b a ha p
  rcases domCert_path cfg D hedge p a ha with hent | hnodes
  · have hEq : a = cfg.entry := hentry a hent
    subst hEq
    exact CFGPath.start_mem_nodes p
  · exact hnodes

/-- Executable checker for finite CFG dominator-set certificates over block indices `[0, numBlocks)`. -/
def checkDomCert (cfg : CFG) (numBlocks : Nat) (D : Nat → List Nat) : Bool :=
  let entryOk := (D cfg.entry).all (fun a => a == cfg.entry)
  let edgesOk := (List.range numBlocks).all (fun u =>
    (cfg.succs u).all (fun w =>
      (D w).all (fun a => (a == w) || (D u).contains a)))
  entryOk && edgesOk

/-- Theorem 16g (Reflective Soundness of `checkDomCert`):
    When `checkDomCert cfg numBlocks D = true` and `cfg.succs u = []` for `u ≥ numBlocks`,
    every certified relation `a ∈ D b` holds for all CFG paths! -/
theorem checkDomCert_sound (cfg : CFG) (numBlocks : Nat) (D : Nat → List Nat)
    (hclosed : ∀ u, numBlocks ≤ u → cfg.succs u = [])
    (hchk : checkDomCert cfg numBlocks D = true) :
    ∀ b a, a ∈ D b → Dominates cfg a b := by
  simp only [checkDomCert, Bool.and_eq_true, List.all_eq_true, beq_iff_eq,
             Bool.or_eq_true, List.contains_iff_mem, List.mem_range] at hchk
  rcases hchk with ⟨hentry, hedges⟩
  apply domCert_sound cfg D hentry
  intro u w hw a ha
  by_cases hu : u < numBlocks
  · exact hedges u hu w hw a ha
  · have hnil := hclosed u (Nat.le_of_not_lt hu)
    rw [hnil] at hw
    nomatch hw

-- ============================================================================
-- 9. AffineExpr, AffineMap & IntegerSet Algebra (`affine_model.py`)
-- ============================================================================

inductive AffineExpr where
  | dim      (pos : Nat)
  | sym      (pos : Nat)
  | const    (v : Int)
  | add      (lhs rhs : AffineExpr)
  | mul      (lhs rhs : AffineExpr)
  | floorDiv (lhs rhs : AffineExpr)
  | ceilDiv  (lhs rhs : AffineExpr)
  | mod      (lhs rhs : AffineExpr)
  deriving DecidableEq, Repr

def listGetDInt (xs : List Int) (i : Nat) : Int :=
  match xs, i with
  | [], _         => 0
  | x :: _, 0     => x
  | _ :: tl, n + 1 => listGetDInt tl n

def listGetDExpr (xs : List AffineExpr) (i : Nat) : AffineExpr :=
  match xs, i with
  | [], _         => .const 0
  | x :: _, 0     => x
  | _ :: tl, n + 1 => listGetDExpr tl n

def evalAffineExpr (dims syms : List Int) : AffineExpr → Int
  | .dim pos      => listGetDInt dims pos
  | .sym pos      => listGetDInt syms pos
  | .const v      => v
  | .add a b      => evalAffineExpr dims syms a + evalAffineExpr dims syms b
  | .mul a b      => evalAffineExpr dims syms a * evalAffineExpr dims syms b
  | .floorDiv a b => Int.fdiv (evalAffineExpr dims syms a) (evalAffineExpr dims syms b)
  | .ceilDiv a b  => -(Int.fdiv (-(evalAffineExpr dims syms a)) (evalAffineExpr dims syms b))
  | .mod a b      => Int.fmod (evalAffineExpr dims syms a) (evalAffineExpr dims syms b)

def substAffineExpr (dimMap symMap : List AffineExpr) : AffineExpr → AffineExpr
  | .dim pos      => listGetDExpr dimMap pos
  | .sym pos      => listGetDExpr symMap pos
  | .const v      => .const v
  | .add a b      => .add (substAffineExpr dimMap symMap a) (substAffineExpr dimMap symMap b)
  | .mul a b      => .mul (substAffineExpr dimMap symMap a) (substAffineExpr dimMap symMap b)
  | .floorDiv a b => .floorDiv (substAffineExpr dimMap symMap a) (substAffineExpr dimMap symMap b)
  | .ceilDiv a b  => .ceilDiv (substAffineExpr dimMap symMap a) (substAffineExpr dimMap symMap b)
  | .mod a b      => .mod (substAffineExpr dimMap symMap a) (substAffineExpr dimMap symMap b)

theorem eval_listGetDExpr_map (dims syms : List Int) (es : List AffineExpr) (i : Nat) :
    evalAffineExpr dims syms (listGetDExpr es i) =
      listGetDInt (es.map (evalAffineExpr dims syms)) i := by
  induction es generalizing i with
  | nil => cases i <;> rfl
  | cons hd tl ih =>
    cases i with
    | zero => rfl
    | succ n => exact ih n

/-- Theorem 17a (AffineExpr Substitution Soundness):
    Evaluating a substituted `AffineExpr` equals evaluating the original expression under
    the evaluated dimension and symbol maps. -/
theorem evalAffineExpr_subst (dims syms : List Int) (dimMap symMap : List AffineExpr)
    (e : AffineExpr) :
    evalAffineExpr dims syms (substAffineExpr dimMap symMap e) =
      evalAffineExpr (dimMap.map (evalAffineExpr dims syms))
                     (symMap.map (evalAffineExpr dims syms)) e := by
  induction e with
  | dim pos => exact eval_listGetDExpr_map dims syms dimMap pos
  | sym pos => exact eval_listGetDExpr_map dims syms symMap pos
  | const v => rfl
  | add a b iha ihb => simp only [substAffineExpr, evalAffineExpr, iha, ihb]
  | mul a b iha ihb => simp only [substAffineExpr, evalAffineExpr, iha, ihb]
  | floorDiv a b iha ihb => simp only [substAffineExpr, evalAffineExpr, iha, ihb]
  | ceilDiv a b iha ihb => simp only [substAffineExpr, evalAffineExpr, iha, ihb]
  | mod a b iha ihb => simp only [substAffineExpr, evalAffineExpr, iha, ihb]

structure AffineMapSpec where
  numDims : Nat
  numSyms : Nat
  results : List AffineExpr
  deriving DecidableEq, Repr

def evalAffineMap (m : AffineMapSpec) (dims syms : List Int) : List Int :=
  m.results.map (evalAffineExpr dims syms)

def symShiftMap (offset : Nat) : Nat → List AffineExpr
  | 0     => []
  | k + 1 => .sym offset :: symShiftMap (offset + 1) k

def composeAffineMap (f g : AffineMapSpec) : AffineMapSpec where
  numDims := g.numDims
  numSyms := g.numSyms + f.numSyms
  results := f.results.map (substAffineExpr g.results (symShiftMap g.numSyms f.numSyms))

def AffineMapSpec.identity (n : Nat) : AffineMapSpec where
  numDims := n
  numSyms := 0
  results := (List.range n).map AffineExpr.dim

theorem listGetDInt_append_right (xs ys : List Int) (i : Nat) :
    listGetDInt (xs ++ ys) (xs.length + i) = listGetDInt ys i := by
  induction xs with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.length_cons, List.cons_append]
    rw [show tl.length + 1 + i = (tl.length + i) + 1 by omega]
    exact ih

theorem map_eval_symShiftMap (dims xs ys : List Int) :
    (symShiftMap xs.length ys.length).map (evalAffineExpr dims (xs ++ ys)) = ys := by
  suffices ∀ (k : Nat) (pre suf : List Int),
      pre.length = k →
      (symShiftMap k suf.length).map (evalAffineExpr dims (pre ++ suf)) = suf by
    exact this xs.length xs ys rfl
  intro k pre suf hlen
  induction suf generalizing k pre with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.length_cons, symShiftMap, List.map_cons, evalAffineExpr]
    have h1 : listGetDInt (pre ++ hd :: tl) k = hd := by
      rw [← hlen]
      have := listGetDInt_append_right pre (hd :: tl) 0
      simpa [listGetDInt] using this
    rw [h1]
    congr 1
    have hpre : (pre ++ [hd]).length = k + 1 := by simp [hlen]
    have hrew : pre ++ hd :: tl = (pre ++ [hd]) ++ tl := by simp
    rw [hrew]
    exact ih (k + 1) (pre ++ [hd]) hpre

/-- Theorem 17b (AffineMap Composition Semantic Soundness — `affine_model.py:AffineMap.compose`):
    Evaluating `(f.compose g)` on `(dims, syms_g ++ syms_f)` produces the exact same output
    as evaluating `f` on `(g.eval dims (syms_g ++ syms_f), syms_f)`! -/
theorem affineMap_compose_eval (f g : AffineMapSpec) (dims symsG symsF : List Int)
    (hsg : symsG.length = g.numSyms) (hsf : symsF.length = f.numSyms) :
    evalAffineMap (composeAffineMap f g) dims (symsG ++ symsF) =
      evalAffineMap f (evalAffineMap g dims (symsG ++ symsF)) symsF := by
  simp only [evalAffineMap, composeAffineMap, List.map_map]
  apply List.map_congr_left
  intro e _
  simp only [Function.comp_apply]
  rw [evalAffineExpr_subst]
  rw [← hsg, ← hsf, map_eval_symShiftMap]

/-- `IntegerSet`: conjunction of `expr == 0` (`isEq = true`) and `expr >= 0` (`isEq = false`). -/
structure IntegerSetSpec where
  numDims     : Nat
  numSyms     : Nat
  constraints : List (AffineExpr × Bool)
  deriving DecidableEq, Repr

def satIntegerConstraint (dims syms : List Int) (c : AffineExpr × Bool) : Prop :=
  let v := evalAffineExpr dims syms c.1
  if c.2 then v = 0 else v ≥ 0

def satIntegerSet (s : IntegerSetSpec) (dims syms : List Int) : Prop :=
  ∀ c ∈ s.constraints, satIntegerConstraint dims syms c

/-- Theorem 17c (IntegerSet Intersection Soundness):
    A point satisfies the combined constraint set iff it satisfies both `s1` and `s2`. -/
theorem integerSet_inter_sound (s1 s2 : IntegerSetSpec) (dims syms : List Int) :
    satIntegerSet ⟨s1.numDims, s1.numSyms, s1.constraints ++ s2.constraints⟩ dims syms ↔
      (satIntegerSet s1 dims syms ∧ satIntegerSet s2 dims syms) := by
  simp only [satIntegerSet, List.mem_append]
  constructor
  · intro h
    exact ⟨fun c hc => h c (Or.inl hc), fun c hc => h c (Or.inr hc)⟩
  · rintro ⟨h1, h2⟩ c (hc | hc)
    · exact h1 c hc
    · exact h2 c hc

/-- Theorem 18 (Strided Layout Compatibility Reflexivity & Symmetry — `LayoutCompat`): -/
theorem optIntCompat_refl (x : Option Int) : optIntCompat x x = true := by
  cases x <;> simp [optIntCompat]

theorem optIntsCompat_refl (xs : List (Option Int)) : optIntsCompat xs xs = true := by
  induction xs with
  | nil => rfl
  | cons hd tl ih => simp [optIntsCompat, optIntCompat_refl, ih]

theorem stridedLayoutCompat_refl (l : StridedLayout) : stridedLayoutCompat l l = true := by
  simp [stridedLayoutCompat, optIntCompat_refl, optIntsCompat_refl]

theorem optIntCompat_symm (x y : Option Int) : optIntCompat x y = optIntCompat y x := by
  cases x with
  | none => cases y <;> rfl
  | some a =>
    cases y with
    | none => rfl
    | some b =>
      simp only [optIntCompat]
      by_cases h : a = b
      · subst h; simp
      · have h1 : (a == b) = false := beq_eq_false_iff_ne.mpr h
        have h2 : (b == a) = false := beq_eq_false_iff_ne.mpr (fun hba => h hba.symm)
        rw [h1, h2]

theorem optIntsCompat_symm (xs ys : List (Option Int)) : optIntsCompat xs ys = optIntsCompat ys xs := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons hx tx ih =>
    cases ys with
    | nil => rfl
    | cons hy ty => simp [optIntsCompat, optIntCompat_symm, ih]

theorem stridedLayoutCompat_symm (a b : StridedLayout) :
    stridedLayoutCompat a b = stridedLayoutCompat b a := by
  simp [stridedLayoutCompat, optIntCompat_symm, optIntsCompat_symm]

/-- Theorem 19 (ShapeCompat Implies LayoutCompat Rank/Unranked Compatibility): -/
theorem dimsCompat_length (xs ys : List Dim) (h : dimsCompat xs ys = true) :
    xs.length = ys.length := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => simp [dimsCompat] at h
  | cons hx tx ih =>
    cases ys with
    | nil => simp [dimsCompat] at h
    | cons hy ty =>
      simp only [dimsCompat, Bool.and_eq_true] at h
      simp [ih ty h.2]

theorem shapeCompat_implies_layoutCompat (env : TyEnv) (a b : TypeTerm)
    (ha : tyShape (evalTerm env a) ≠ none) (hb : tyShape (evalTerm env b) ≠ none)
    (h : satConstraint env (.shapeCompat a b)) :
    satConstraint env (.layoutCompat a b) := by
  simp only [satConstraint] at h ⊢
  cases hsa : tyShape (evalTerm env a) with
  | none => exact (ha hsa).elim
  | some sa =>
    cases hsb : tyShape (evalTerm env b) with
    | none => exact (hb hsb).elim
    | some sb =>
      rw [hsa, hsb] at h
      cases sa with
      | unranked => trivial
      | ranked da =>
        cases sb with
        | unranked => trivial
        | ranked db =>
          exact dimsCompat_length da db h

def isShapedKind (k : TyKind) : Bool :=
  k == .tensor || k == .memref || k == .vector

theorem tyShape_ne_none_of_kindIn (t : MlirTy) (ks : List TyKind)
    (hk : tyKind t ∈ ks) (hall : ks.all isShapedKind = true) :
    tyShape t ≠ none := by
  have hs : isShapedKind (tyKind t) = true := List.all_eq_true.mp hall (tyKind t) hk
  cases t with
  | scalar s => cases s <;> simp [tyKind, scalarKind, isShapedKind] at hs
  | shaped c sh e => simp [tyShape]
  | fn _ _ => simp [tyKind, isShapedKind] at hs
  | ext _ => simp [tyKind, isShapedKind] at hs

theorem shapeCompat_implies_layoutCompat_of_kindIn (env : TyEnv) (a b : TypeTerm)
    (ka kb : List TyKind)
    (hka : satConstraint env (.kindIn a ka))
    (hkb : satConstraint env (.kindIn b kb))
    (ha : ka.all isShapedKind = true)
    (hb : kb.all isShapedKind = true)
    (h : satConstraint env (.shapeCompat a b)) :
    satConstraint env (.layoutCompat a b) :=
  shapeCompat_implies_layoutCompat env a b
    (tyShape_ne_none_of_kindIn (evalTerm env a) ka hka ha)
    (tyShape_ne_none_of_kindIn (evalTerm env b) kb hkb hb)
    h

/-- Theorem 20 (SliceShape Rank Bound):
    If `sliceShapeOk src dst offs szs sts = true`, then `dst.length ≤ src.length`. -/
theorem sliceCheckLoop_length (src : List Dim) (offs szs sts : List (Option Int)) (mid : List Dim)
    (h : sliceCheckLoop src offs szs sts = some mid) :
    mid.length = src.length := by
  induction src generalizing offs szs sts mid with
  | nil =>
    cases offs <;> cases szs <;> cases sts <;> simp [sliceCheckLoop] at h
    subst h; rfl
  | cons sd sds ih =>
    cases offs with
    | nil => simp [sliceCheckLoop] at h
    | cons off offs' =>
      cases szs with
      | nil => simp [sliceCheckLoop] at h
      | cons sz szs' =>
        cases sts with
        | nil => simp [sliceCheckLoop] at h
        | cons st sts' =>
          cases sz with
          | none =>
            simp only [sliceCheckLoop, Option.map_eq_some_iff] at h
            rcases h with ⟨rest, hrest, rfl⟩
            simp [ih offs' szs' sts' rest hrest]
          | some szv =>
            simp only [sliceCheckLoop] at h
            by_cases hneg : szv < 0
            · simp [hneg] at h
            · simp only [hneg, ↓reduceIte] at h
              cases hstep : sliceStepOk sd off st szv
              · simp [hstep] at h
              · simp only [hstep, ↓reduceIte, Option.map_eq_some_iff] at h
                rcases h with ⟨rest, hrest, rfl⟩
                simp [ih offs' szs' sts' rest hrest]

theorem sliceShapeOk_rank_le (src dst : List Dim) (offs szs sts : List (Option Int))
    (h : sliceShapeOk src dst offs szs sts = true) :
    dst.length ≤ src.length := by
  simp only [sliceShapeOk] at h
  cases hloop : sliceCheckLoop src offs szs sts with
  | none => rw [hloop] at h; cases h
  | some mid =>
    rw [hloop] at h
    have hle := isRankReduce_length_le mid dst h
    have heq := sliceCheckLoop_length src offs szs sts mid hloop
    omega

end MetaModel
