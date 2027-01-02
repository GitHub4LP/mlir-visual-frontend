module

public import Essence.IR.Schema
import Essence.Term.Value

/-! Declarations for the executable composition examples. -/

public section

namespace Essence.Examples

def signlessIntC (wVar : VarId) : TermConstraint :=
  .param "builtin" "int" [.intVal (.var wVar), .eqConst (.atom (.str "signless"))]

/-- Signless integer or shaped container (tensor / vector) carrying element width `wVar`
    and shape variable `sVar` — exact MLIR `SignlessIntegerLike` polymorphism! -/
def signlessIntLikeC (sVar wVar : VarId) : TermConstraint :=
  .anyOf [
    signlessIntC wVar,
    .param "builtin" "tensor" [.var sVar .any, signlessIntC wVar, .any],
    .param "builtin" "vector" [.var sVar .any, .any, signlessIntC wVar]
  ]

def i1Term : Term := Term.intTy 1 "signless"
def i32Term : Term := Term.intTy 32 "signless"
def f32Term : Term := Term.floatTy "f" 32

/-- Positional function-signature `Term` and matching `TermConstraint` built purely
    from open `Term.ctor` (zero special cases in the kernel). -/
def fnSigTerm (ins outs : List Term) : Term :=
  .ctor "builtin" "fn" [.ctor "builtin" "args" ins, .ctor "builtin" "rets" outs]

def fnSigC (ins outs : List TermConstraint) : TermConstraint :=
  .param "builtin" "fn" [.param "builtin" "args" ins, .param "builtin" "rets" outs]

def pureMechs (iso : Bool := true) (sameTy : Bool := false) (constLike : Bool := false) : Mechanisms :=
  { placement := { isolatedFromAbove := iso }
    effect    := { effects := .known [], speculatability := .always }
    algebraic := { sameOperandsAndResultType := sameTy, constantLike := constLike } }

-- ============================================================================
-- Upstream MLIR Atomic OpSchemas (arith, tensor, memref, scf, func)
-- ============================================================================

def arithExtsiSchema : OpSchema :=
  { dialect  := "arith"
    name     := "extsi"
    operands := [{ name := "in", rangeVar := "in_r", elemVar? := some "in_t" }]
    results  := [{ name := "out", rangeVar := "out_r", elemVar? := some "out_t" }]
    formula  :=
      { core := [
          .termSat "in_t" (signlessIntLikeC "s" "w1"),
          .termSat "out_t" (signlessIntLikeC "s" "w2"),
          .intRel .lt (.var "w1") (.var "w2"),
          .intRel .lt (.const 0) (.var "w1")
        ]
        opaques := [] }
    mechanisms := pureMechs (iso := true) (sameTy := false) }

def arithAddiSchema : OpSchema :=
  { dialect  := "arith"
    name     := "addi"
    operands := [
      { name := "lhs", rangeVar := "lhs_r", elemVar? := some "lhs_t" },
      { name := "rhs", rangeVar := "rhs_r", elemVar? := some "rhs_t" }
    ]
    results  := [{ name := "result", rangeVar := "res_r", elemVar? := some "res_t" }]
    formula  :=
      { core := [
          .termSat "lhs_t" (signlessIntLikeC "s" "w"),
          .termEq "lhs_t" "rhs_t",
          .termEq "lhs_t" "res_t"
        ]
        opaques := [] }
    mechanisms := pureMechs (iso := true) (sameTy := true) }

/-- `arith.divsi`: `NoMemoryEffect`, but ONLY `ConditionallySpeculatable` (UB on div-by-0),
    hence NOT `Pure`! -/
def arithDivsiSchema : OpSchema :=
  { dialect  := "arith"
    name     := "divsi"
    operands := [
      { name := "lhs", rangeVar := "lhs_r", elemVar? := some "lhs_t" },
      { name := "rhs", rangeVar := "rhs_r", elemVar? := some "rhs_t" }
    ]
    results  := [{ name := "result", rangeVar := "res_r", elemVar? := some "res_t" }]
    formula  :=
      { core := [
          .termSat "lhs_t" (signlessIntLikeC "s" "w"),
          .termEq "lhs_t" "rhs_t",
          .termEq "lhs_t" "res_t"
        ]
        opaques := [] }
    mechanisms :=
      { placement := { isolatedFromAbove := true }
        effect    := { effects := .known [], speculatability := .conditional }
        algebraic := { sameOperandsAndResultType := true } } }

def arithConstF32Schema : OpSchema :=
  { dialect    := "arith"
    name       := "constant"
    results    := [{ name := "result", rangeVar := "res_r", elemVar? := some "res_t" }]
    formula    := { core := [.termSat "res_t" (.eqConst f32Term)], opaques := [] }
    mechanisms := pureMechs (iso := true) (sameTy := false) (constLike := true) }

def tensorConcatSchema : OpSchema :=
  { dialect    := "tensor"
    name       := "concat"
    operands   := [{ name := "inputs", rangeVar := "ins_r", variadicity := .variadic }]
    results    := [{ name := "result", rangeVar := "res_r", elemVar? := some "res_t" }]
    properties := [{ name := "dim", termVar := "dim_p" }]
    formula    :=
      { core := [
          .termSat "dim_p" (.intVal (.var "ax")),
          .rangeSat "ins_r" (.rangeOf (.param "builtin" "tensor" [.any, .var "elem" .any, .any])),
          .termSat "res_t" (.param "builtin" "tensor" [.var "out_shp" .any, .var "elem" .any, .any]),
          .dimSum "ins_r" (.var "ax") (.var "out_dim"),
          .intRel .le (.const 0) (.var "ax")
        ]
        opaques := [] }
    mechanisms := pureMechs (iso := true) }

def tensorReshapeSchema : OpSchema :=
  { dialect  := "tensor"
    name     := "reshape"
    operands := [
      { name := "source", rangeVar := "src_r", elemVar? := some "src_t" },
      { name := "shape",  rangeVar := "shp_r", elemVar? := some "shp_t" }
    ]
    results  := [{ name := "result", rangeVar := "res_r", elemVar? := some "res_t" }]
    formula  :=
      { core := [
          .termSat "src_t" (.param "builtin" "tensor" [.var "s_src" .any, .var "elem" .any, .any]),
          .termSat "shp_t" (.param "builtin" "tensor" [.any, .eqConst Term.indexTy, .any]),
          .termSat "res_t" (.param "builtin" "tensor" [.var "s_dst" .any, .var "elem" .any, .any]),
          -- Nonlinear element-count conservation residual (`d0 * d1 = r0 * r1`)
          .intRel .eq (.mul (.var "d0") (.var "d1")) (.mul (.var "r0") (.var "r1"))
        ]
        opaques := [
          { id := "verify_tensor_reshape_dynamic"
            termDeps := ["src_t", "shp_t", "res_t"]
            intDeps := [.var "d0", .var "d1", .var "r0", .var "r1"]
            rangeDeps := [] }
        ] }
    mechanisms := pureMechs (iso := true) }

def memrefAllocSchema : OpSchema :=
  { dialect := "memref"
    name    := "alloc"
    results := [{ name := "memref", rangeVar := "res_r", elemVar? := some "res_t" }]
    formula :=
      { core := [
          .termSat "res_t" (.param "builtin" "memref" [.var "shp" .any, .var "elem" .any, .any, .any])
        ]
        opaques := [] }
    mechanisms :=
      { placement := { isolatedFromAbove := true }
        effect    :=
          { effects := .known [{ kind := .alloc, target := .resultSlot 0 }]
            speculatability := .always } } }

def memrefStoreSchema : OpSchema :=
  { dialect  := "memref"
    name     := "store"
    operands := [
      { name := "value",  rangeVar := "val_r", elemVar? := some "val_t" },
      { name := "memref", rangeVar := "mem_r", elemVar? := some "mem_t" }
    ]
    formula  :=
      { core := [
          .termSat "mem_t" (.param "builtin" "memref" [.any, .var "val_t" .any, .any, .any])
        ]
        opaques := [] }
    mechanisms :=
      { placement := { isolatedFromAbove := true }
        effect    :=
          { effects := .known [{ kind := .write, target := .operandSlot 1 }]
            speculatability := .always } } }

def memrefLoadSchema : OpSchema :=
  { dialect  := "memref"
    name     := "load"
    operands := [{ name := "memref", rangeVar := "mem_r", elemVar? := some "mem_t" }]
    results  := [{ name := "result", rangeVar := "res_r", elemVar? := some "res_t" }]
    formula  :=
      { core := [
          .termSat "mem_t" (.param "builtin" "memref" [.any, .var "res_t" .any, .any, .any])
        ]
        opaques := [] }
    mechanisms :=
      { placement := { isolatedFromAbove := true }
        effect    :=
          { effects := .known [{ kind := .read, target := .operandSlot 0 }]
            speculatability := .always } } }

def memrefDeallocSchema : OpSchema :=
  { dialect  := "memref"
    name     := "dealloc"
    operands := [{ name := "memref", rangeVar := "mem_r", elemVar? := some "mem_t" }]
    formula  :=
      { core := [.termSat "mem_t" (.base "builtin" "memref")]
        opaques := [] }
    mechanisms :=
      { placement := { isolatedFromAbove := true }
        effect    :=
          { effects := .known [{ kind := .free, target := .operandSlot 0 }]
            speculatability := .always } } }

/-- `memref.subview`: creates a view aliasing its source memref (`resultSlot 0 ← operandSlot 0`). -/
def memrefSubviewSchema : OpSchema :=
  { dialect  := "memref"
    name     := "subview"
    operands := [{ name := "source", rangeVar := "src_r", elemVar? := some "src_t" }]
    results  := [{ name := "result", rangeVar := "res_r", elemVar? := some "res_t" }]
    formula  :=
      { core := [
          .termSat "src_t" (.param "builtin" "memref" [.any, .var "elem" .any, .any, .any]),
          .termSat "res_t" (.param "builtin" "memref" [.any, .var "elem" .any, .any, .any])
        ]
        opaques := [] }
    mechanisms :=
      { placement := { isolatedFromAbove := true }
        effect    :=
          { effects := .known []
            aliasing := [{ resultSlot := 0, operandSlot := 0 }]
            speculatability := .always } } }

def scfYieldSchema : OpSchema :=
  { dialect  := "scf"
    name     := "yield"
    operands := [{ name := "results", rangeVar := "vals_r", variadicity := .variadic }]
    formula  := Formula.empty
    mechanisms :=
      { placement := { isTerminator := true, isolatedFromAbove := false }
        flow      := { isRegionBranchTerminator := true }
        effect    := { effects := .known [], speculatability := .always } } }

def scfIfSchema : OpSchema :=
  { dialect  := "scf"
    name     := "if"
    operands := [{ name := "condition", rangeVar := "cond_r", elemVar? := some "cond_t" }]
    results  := [{ name := "results",   rangeVar := "res_r",  variadicity := .variadic }]
    regions  := [
      { name := "thenRegion", entryArgRange := "then_args", yieldedRange := "then_yield" },
      { name := "elseRegion", entryArgRange := "else_args", yieldedRange := "else_yield" }
    ]
    formula  :=
      { core := [.termSat "cond_t" (.eqConst i1Term)], opaques := [] }
    mechanisms :=
      { placement := { isolatedFromAbove := false }
        flow      :=
          { regionBranches := [
              { src := .regionTerm 0 (some "scf.yield"), dst := .parentExit,
                srcRangeVar := "then_yield", dstRangeVar := "res_r" },
              { src := .regionTerm 1 (some "scf.yield"), dst := .parentExit,
                srcRangeVar := "else_yield", dstRangeVar := "res_r" }
            ] }
        effect    :=
          { effects := .known []
            recursiveMemoryEffects := true
            speculatability := .recursive } } }

def funcCall1Schema : OpSchema :=
  { dialect    := "func"
    name       := "call"
    operands   := [{ name := "arg", rangeVar := "arg_r", elemVar? := some "arg_t" }]
    results    := [{ name := "res", rangeVar := "res_r", elemVar? := some "res_t" }]
    properties := [{ name := "callee", termVar := "callee_p" }]
    formula    :=
      { core := [
          .termSat "fn_sig" (fnSigC [.var "arg_t" .any] [.var "res_t" .any])
        ]
        opaques := [] }
    mechanisms :=
      { placement := { isolatedFromAbove := true }
        symbol    :=
          { symbolUses := [
              { propVar := "callee", sigVar? := some "fn_sig", expectedOp? := some "func.func" }
            ] }
        effect    := { effects := .unknown, speculatability := .never } } }

def funcDefSchema (vis : Visibility := .priv) : OpSchema :=
  { dialect    := "func"
    name       := "func"
    properties := [
      { name := "sym_name",      termVar := "sym_name_p" },
      { name := "function_type", termVar := "fn_ty_p" }
    ]
    formula    := Formula.empty
    mechanisms :=
      { placement := { isolatedFromAbove := true }
        symbol    := { symbolDef? := some vis, symbolNameVar := some "sym_name_p" }
        effect    := { effects := .known [], speculatability := .always } } }

end Essence.Examples
