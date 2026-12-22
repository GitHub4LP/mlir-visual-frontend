import Essence.Term
import Essence.IR
import Essence.Unify
import Essence.MetaTheory

/-!
# MLIR Essence Metamodel — Cross-Mechanism Walkthroughs (`Examples.lean`)

End-to-end verification of all **4 hard cross-mechanism walkthroughs** from
`spec/mlir-essence-v1.md` §6 plus **4 negative counterexamples** (8 scenarios),
demonstrating:
- Walkthrough 1a/1b: Container-polymorphic `arith.extsi → arith.addi` (`w₁ < w₂`,
  `b = z`, `InferTypeOpInterface`, `Pure`) + contradictory bitwidth cycle (`unsat`).
- Walkthrough 2: Variadic `RangeVar` + `dimSum` + nonlinear product & `OpaquePred`
  conservation (`tensor.concat → tensor.reshape`).
- Walkthrough 3a/3b/3c: `scf.if` `RegionBranch` + recursive effects + local `Alloc`
  elimination (`Pure`) vs `arith.divsi` (`NoMemoryEffect ∧ ¬Pure`) vs aliased
  `memref.subview` escape (`Alloc` conserved, `¬NoMemoryEffect`).
- Walkthrough 4a/4b: Open inter-procedural `call_twice(x) = helper(helper(x))`
  (`x = y`, `SameOperandsAndResultType`, unresolved `@helper`, `effects = unknown`)
  nested as a first-class derived `IRNode` inside `builtin.module` (`SymbolTable`)
  with `func.func private @helper : (i32) -> i32` (`x = y = i32`, `symbolUses = []`).
-/

namespace Essence.Examples

-- ============================================================================
-- Reusable Upstream MLIR Dialect Term & Constraint Helpers
-- ============================================================================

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

-- ============================================================================
-- Walkthrough 1a: `arith.extsi → arith.addi` (Polymorphic Principal Signature)
-- ============================================================================

def walkthrough1aDef : CompositeDef :=
  { dialect := "demo"
    name    := "ext_add"
    boundary :=
      { operands := [
          ({ name := "a", rangeVar := "a_r", elemVar? := some "a" }, ["%a"]),
          ({ name := "b", rangeVar := "b_r", elemVar? := some "b" }, ["%b"])
        ]
        results := [
          ({ name := "z", rangeVar := "z_r", elemVar? := some "z" }, ["%z"])
        ]
        regionKind := .graphRegion }
    body :=
      { id := "w1a_body"
        kind := .graphRegion
        blocks := [{
          id := "bb0"
          args := []
          nodes := [
            { id := "n1", schema := arithExtsiSchema, operandVals := [["%a"]], resultVals := [["%mid"]] },
            { id := "n2", schema := arithAddiSchema,  operandVals := [["%mid"], ["%b"]], resultVals := [["%z"]] }
          ]
        }] } }

-- ============================================================================
-- Walkthrough 1b (Negative): Contradictory Bitwidth Cycle (`w₁ < w₂ < w₁`)
-- ============================================================================

def walkthrough1bCycleDef : CompositeDef :=
  { dialect := "demo"
    name    := "bad_ext_cycle"
    boundary :=
      { operands := [({ name := "a", rangeVar := "a_r", elemVar? := some "a" }, ["%a"])]
        results  := [({ name := "z", rangeVar := "z_r", elemVar? := some "z" }, ["%z"])]
        regionKind := .graphRegion }
    body :=
      { id := "w1b_body"
        kind := .graphRegion
        blocks := [{
          id := "bb0"
          args := []
          nodes := [
            { id := "n1", schema := arithExtsiSchema, operandVals := [["%a"]], resultVals := [["%m"]] },
            { id := "n2", schema := arithExtsiSchema, operandVals := [["%m"]], resultVals := [["%z"]] },
            -- Forces `%z` and `%a` to have the same type (`w1 < w2 < w3 = w1` -> negative cycle!)
            { id := "n3", schema := arithAddiSchema,  operandVals := [["%a"], ["%z"]], resultVals := [["%dummy"]] }
          ]
        }] } }

-- ============================================================================
-- Walkthrough 2: `tensor.concat → tensor.reshape` (RangeVar + Nonlinear Residual)
-- ============================================================================

def walkthrough2Def : CompositeDef :=
  { dialect := "demo"
    name    := "concat_reshape"
    boundary :=
      { operands := [
          ({ name := "xs",    rangeVar := "xs_r",  variadicity := .variadic }, ["%x0", "%x1"]),
          ({ name := "shape", rangeVar := "shp_r", elemVar? := some "shp" },   ["%shp"])
        ]
        results := [
          ({ name := "out", rangeVar := "out_r", elemVar? := some "out" }, ["%out"])
        ]
        properties := [
          ({ name := "dim", termVar := "dim" }, some ("n1", "dim_p"))
        ]
        regionKind := .graphRegion }
    body :=
      { id := "w2_body"
        kind := .graphRegion
        blocks := [{
          id := "bb0"
          args := []
          nodes := [
            { id := "n1", schema := tensorConcatSchema,
              operandVals := [["%x0", "%x1"]], resultVals := [["%cat"]] },
            { id := "n2", schema := tensorReshapeSchema,
              operandVals := [["%cat"], ["%shp"]], resultVals := [["%out"]] }
          ]
        }] } }

-- ============================================================================
-- Walkthrough 3a: `scf.if` + Local Scratch `memref.alloc/store/load/dealloc` -> Pure
-- ============================================================================

def walkthrough3aDef : CompositeDef :=
  { dialect := "demo"
    name    := "local_scratch_if"
    boundary :=
      { operands := [
          ({ name := "cond", rangeVar := "cond_r", elemVar? := some "cond" }, ["%cond"]),
          ({ name := "x",    rangeVar := "x_r",    elemVar? := some "x" },    ["%x"])
        ]
        results := [
          ({ name := "out", rangeVar := "out_r", elemVar? := some "out" }, ["%out"])
        ]
        regionKind := .graphRegion }
    body :=
      { id := "w3a_body"
        kind := .graphRegion
        blocks := [{
          id := "bb0"
          args := []
          nodes := [{
            id := "n_if"
            schema := scfIfSchema
            operandVals := [["%cond"]]
            resultVals  := [["%out"]]
            regions := [
              -- thenRegion: alloc %buf -> store %x -> load %v -> dealloc %buf -> yield %v
              { id := "w3a_then"
                kind := .ssaCFG
                blocks := [{
                  id := "then_bb"
                  args := []
                  nodes := [
                    { id := "t_alloc",   schema := memrefAllocSchema,   operandVals := [], resultVals := [["%buf"]] },
                    { id := "t_store",   schema := memrefStoreSchema,   operandVals := [["%x"], ["%buf"]], resultVals := [] },
                    { id := "t_load",    schema := memrefLoadSchema,    operandVals := [["%buf"]], resultVals := [["%v"]] },
                    { id := "t_dealloc", schema := memrefDeallocSchema, operandVals := [["%buf"]], resultVals := [] },
                    { id := "t_yield",   schema := scfYieldSchema,      operandVals := [["%v"]], resultVals := [] }
                  ]
                }] },
              -- elseRegion: const 0.0 : f32 -> yield %c
              { id := "w3a_else"
                kind := .ssaCFG
                blocks := [{
                  id := "else_bb"
                  args := []
                  nodes := [
                    { id := "e_const", schema := arithConstF32Schema, operandVals := [], resultVals := [["%c"]] },
                    { id := "e_yield", schema := scfYieldSchema,      operandVals := [["%c"]], resultVals := [] }
                  ]
                }] }
            ]
          }]
        }] } }

-- ============================================================================
-- Walkthrough 3b (Negative): `arith.divsi` inside `then` -> NoMemoryEffect ∧ ¬Pure
-- ============================================================================

def walkthrough3bDivsiDef : CompositeDef :=
  { dialect := "demo"
    name    := "local_scratch_if_divsi"
    boundary :=
      { operands := [
          ({ name := "cond", rangeVar := "cond_r", elemVar? := some "cond" }, ["%cond"]),
          ({ name := "x",    rangeVar := "x_r",    elemVar? := some "x" },    ["%x"]),
          ({ name := "n",    rangeVar := "n_r",    elemVar? := some "n" },    ["%n"]),
          ({ name := "d",    rangeVar := "d_r",    elemVar? := some "d" },    ["%d"])
        ]
        results := [
          ({ name := "out", rangeVar := "out_r", elemVar? := some "out" }, ["%out"])
        ]
        regionKind := .graphRegion }
    body :=
      { id := "w3b_body"
        kind := .graphRegion
        blocks := [{
          id := "bb0"
          args := []
          nodes := [{
            id := "n_if"
            schema := scfIfSchema
            operandVals := [["%cond"]]
            resultVals  := [["%out"]]
            regions := [
              { id := "w3b_then"
                kind := .ssaCFG
                blocks := [{
                  id := "then_bb"
                  args := []
                  nodes := [
                    { id := "t_div",     schema := arithDivsiSchema,    operandVals := [["%n"], ["%d"]], resultVals := [["%q"]] },
                    { id := "t_alloc",   schema := memrefAllocSchema,   operandVals := [], resultVals := [["%buf"]] },
                    { id := "t_store",   schema := memrefStoreSchema,   operandVals := [["%x"], ["%buf"]], resultVals := [] },
                    { id := "t_load",    schema := memrefLoadSchema,    operandVals := [["%buf"]], resultVals := [["%v"]] },
                    { id := "t_dealloc", schema := memrefDeallocSchema, operandVals := [["%buf"]], resultVals := [] },
                    { id := "t_yield",   schema := scfYieldSchema,      operandVals := [["%v"]], resultVals := [] }
                  ]
                }] },
              { id := "w3b_else"
                kind := .ssaCFG
                blocks := [{
                  id := "else_bb"
                  args := []
                  nodes := [
                    { id := "e_const", schema := arithConstF32Schema, operandVals := [], resultVals := [["%c"]] },
                    { id := "e_yield", schema := scfYieldSchema,      operandVals := [["%c"]], resultVals := [] }
                  ]
                }] }
            ]
          }]
        }] } }

-- ============================================================================
-- Walkthrough 3c (Negative): Escaping Alias (`memref.subview` yielded out!)
-- ============================================================================

def walkthrough3cEscapeDef : CompositeDef :=
  { dialect := "demo"
    name    := "escaping_subview_if"
    boundary :=
      { operands := [
          ({ name := "cond",     rangeVar := "cond_r", elemVar? := some "cond" },     ["%cond"]),
          ({ name := "fallback", rangeVar := "fb_r",   elemVar? := some "fallback" }, ["%fb"])
        ]
        results := [
          ({ name := "out", rangeVar := "out_r", elemVar? := some "out" }, ["%out"])
        ]
        regionKind := .graphRegion }
    body :=
      { id := "w3c_body"
        kind := .graphRegion
        blocks := [{
          id := "bb0"
          args := []
          nodes := [{
            id := "n_if"
            schema := scfIfSchema
            operandVals := [["%cond"]]
            resultVals  := [["%out"]]
            regions := [
              { id := "w3c_then"
                kind := .ssaCFG
                blocks := [{
                  id := "then_bb"
                  args := []
                  nodes := [
                    { id := "t_alloc",   schema := memrefAllocSchema,   operandVals := [], resultVals := [["%buf"]] },
                    { id := "t_subview", schema := memrefSubviewSchema, operandVals := [["%buf"]], resultVals := [["%view"]] },
                    { id := "t_yield",   schema := scfYieldSchema,      operandVals := [["%view"]], resultVals := [] }
                  ]
                }] },
              { id := "w3c_else"
                kind := .ssaCFG
                blocks := [{
                  id := "else_bb"
                  args := []
                  nodes := [
                    { id := "e_yield", schema := scfYieldSchema, operandVals := [["%fb"]], resultVals := [] }
                  ]
                }] }
            ]
          }]
        }] } }

-- ============================================================================
-- Walkthrough 4a: Open Inter-Procedural Composite `call_twice(x) = helper(helper(x))`
-- ============================================================================

def walkthrough4aCallTwiceDef : CompositeDef :=
  { dialect := "demo"
    name    := "call_twice"
    boundary :=
      { operands := [({ name := "x", rangeVar := "x_r", elemVar? := some "x" }, ["%x"])]
        results  := [({ name := "y", rangeVar := "y_r", elemVar? := some "y" }, ["%y"])]
        regionKind := .graphRegion }
    body :=
      { id := "w4a_body"
        kind := .graphRegion
        blocks := [{
          id := "bb0"
          args := []
          nodes := [
            { id := "c1", schema := funcCall1Schema,
              operandVals := [["%x"]], resultVals := [["%mid"]],
              propTerms := [("callee", some (Term.symRefAtom ["helper"]))] },
            { id := "c2", schema := funcCall1Schema,
              operandVals := [["%mid"]], resultVals := [["%y"]],
              propTerms := [("callee", some (Term.symRefAtom ["helper"]))] }
          ]
        }] } }

-- ============================================================================
-- Walkthrough 4b: Multi-Level Nesting (`builtin.module` SymbolTable + Derived `call_twice`)
-- ============================================================================

def walkthrough4bModuleDef : CompositeDef :=
  let callTwiceSchema := (deriveComposite walkthrough4aCallTwiceDef).schema
  { dialect := "builtin"
    name    := "module_closed"
    boundary :=
      { operands := [({ name := "x", rangeVar := "x_r", elemVar? := some "x" }, ["%x"])]
        results  := [({ name := "y", rangeVar := "y_r", elemVar? := some "y" }, ["%y"])]
        isSymbolTable := true
        regionKind := .graphRegion }
    body :=
      { id := "w4b_body"
        kind := .graphRegion
        blocks := [{
          id := "mod_bb"
          args := []
          nodes := [
            { id := "fn_helper", schema := funcDefSchema .priv,
              operandVals := [], resultVals := [],
              propTerms := [
                ("sym_name",      some (Term.strAtom "helper")),
                ("function_type", some (fnSigTerm [i32Term] [i32Term]))
              ] },
            -- Instantiating the DERIVED composite OpSchema as a first-class node!
            { id := "n_twice", schema := callTwiceSchema,
              operandVals := [["%x"]], resultVals := [["%y"]] }
          ]
        }] } }

-- ============================================================================
-- Executable Verification Suite & Kernel-Checked Soundness Witness
-- ============================================================================

structure WalkthroughCheck where
  name   : String
  passed : Bool
  detail : String
  deriving Repr

def runAllWalkthroughs : List WalkthroughCheck :=
  let d1a := deriveComposite walkthrough1aDef
  let w1aEqBZ := d1a.interPortEqs.any fun e =>
    (e.lhs == "b" && e.rhs == "z") || (e.lhs == "z" && e.rhs == "b")
  let w1aStrict := d1a.intOrders.any fun o => o.strict
  let w1aOk :=
    !d1a.unsat && d1a.wellFormed &&
    w1aEqBZ && w1aStrict &&
    d1a.schema.mechanisms.algebraic.inferableResultSlots == [0] &&
    !d1a.schema.mechanisms.algebraic.sameOperandsAndResultType &&
    d1a.schema.mechanisms.placement.isolatedFromAbove &&
    d1a.schema.mechanisms.effect.isPure

  let d1b := deriveComposite walkthrough1bCycleDef
  let w1bOk := d1b.unsat

  let d2 := deriveComposite walkthrough2Def
  let w2HasDimSum := d2.schema.formula.core.any fun c =>
    match c with | .dimSum _ _ _ => true | _ => false
  let w2HasMul := d2.schema.formula.core.any fun c =>
    match c with | .intRel .eq (.mul _ _) (.mul _ _) => true | _ => false
  let w2HasOpaque := d2.schema.formula.opaques.any fun o =>
    o.id == "verify_tensor_reshape_dynamic"
  let w2Ok :=
    !d2.unsat && d2.wellFormed &&
    w2HasDimSum && w2HasMul && w2HasOpaque &&
    d2.schema.mechanisms.effect.isPure

  let d3a := deriveComposite walkthrough3aDef
  let w3aOutF32 := d3a.portDomains.any fun p =>
    p.slotName == "out" && p.domain == .eqConst f32Term
  let w3aXF32 := d3a.portDomains.any fun p =>
    p.slotName == "x" && p.domain == .eqConst f32Term
  let w3aOk :=
    !d3a.unsat && d3a.wellFormed &&
    w3aOutF32 && w3aXF32 &&
    d3a.localAllocs.contains "%buf" &&
    !d3a.escapingVals.contains "%buf" &&
    d3a.schema.mechanisms.effect.effects == .known [] &&
    d3a.schema.mechanisms.effect.speculatability == .always &&
    d3a.schema.mechanisms.effect.isPure

  let d3b := deriveComposite walkthrough3bDivsiDef
  let w3bOk :=
    !d3b.unsat && d3b.wellFormed &&
    d3b.schema.mechanisms.effect.effects == .known [] &&
    d3b.schema.mechanisms.effect.speculatability == .conditional &&
    !d3b.schema.mechanisms.effect.isPure

  let d3c := deriveComposite walkthrough3cEscapeDef
  let w3cOk :=
    !d3c.unsat && d3c.wellFormed &&
    d3c.localAllocs.contains "%buf" &&
    d3c.escapingVals.contains "%buf" &&
    d3c.schema.mechanisms.effect.effects != .known [] &&
    !d3c.schema.mechanisms.effect.isPure

  let d4a := deriveComposite walkthrough4aCallTwiceDef
  let w4aEqXY := d4a.interPortEqs.any fun e =>
    (e.lhs == "x" && e.rhs == "y") || (e.lhs == "y" && e.rhs == "x")
  let w4aHasHelper := d4a.schema.mechanisms.symbol.symbolUses.any fun u =>
    u.symName? == some ["helper"]
  let w4aOk :=
    !d4a.unsat && d4a.wellFormed &&
    w4aEqXY && w4aHasHelper &&
    d4a.schema.mechanisms.algebraic.sameOperandsAndResultType &&
    d4a.schema.mechanisms.symbol.isSymbolTable == false &&
    d4a.schema.mechanisms.effect.effects == .unknown &&
    !d4a.schema.mechanisms.effect.isPure &&
    d4a.schema.mechanisms.placement.isolatedFromAbove

  let d4b := deriveComposite walkthrough4bModuleDef
  let w4bXI32 := d4b.portDomains.any fun p =>
    p.slotName == "x" && p.domain == .eqConst i32Term
  let w4bYI32 := d4b.portDomains.any fun p =>
    p.slotName == "y" && p.domain == .eqConst i32Term
  let w4bPrivHidden :=
    (lookupSymbolInTable (collectSymbolTableEntries walkthrough4bModuleDef.body) "helper" false).isNone
  let w4bOk :=
    !d4b.unsat && d4b.wellFormed &&
    w4bXI32 && w4bYI32 &&
    d4b.schema.mechanisms.symbol.isSymbolTable &&
    d4b.schema.mechanisms.symbol.symbolUses.isEmpty &&
    w4bPrivHidden

  [ { name   := "1a_arith_extsi_addi_polymorphic"
      passed := w1aOk
      detail := s!"unsat={d1a.unsat} wf={d1a.wellFormed} eqBZ={w1aEqBZ} strictW={w1aStrict} infer={repr d1a.schema.mechanisms.algebraic.inferableResultSlots} pure={d1a.schema.mechanisms.effect.isPure}" },
    { name   := "1b_arith_extsi_cycle_unsat"
      passed := w1bOk
      detail := s!"unsat={d1b.unsat}" },
    { name   := "2_tensor_concat_reshape_residual"
      passed := w2Ok
      detail := s!"unsat={d2.unsat} wf={d2.wellFormed} dimSum={w2HasDimSum} mul={w2HasMul} opaque={w2HasOpaque} pure={d2.schema.mechanisms.effect.isPure}" },
    { name   := "3a_scf_if_local_alloc_pure"
      passed := w3aOk
      detail := s!"unsat={d3a.unsat} wf={d3a.wellFormed} outF32={w3aOutF32} xF32={w3aXF32} localAllocs={repr d3a.localAllocs} escaping={repr d3a.escapingVals} pure={d3a.schema.mechanisms.effect.isPure}" },
    { name   := "3b_scf_if_divsi_no_mem_not_pure"
      passed := w3bOk
      detail := s!"unsat={d3b.unsat} wf={d3b.wellFormed} noMem={d3b.schema.mechanisms.effect.effects == .known []} spec={repr d3b.schema.mechanisms.effect.speculatability} pure={d3b.schema.mechanisms.effect.isPure}" },
    { name   := "3c_scf_if_subview_escape_conserved"
      passed := w3cOk
      detail := s!"unsat={d3c.unsat} wf={d3c.wellFormed} localAllocs={repr d3c.localAllocs} escaping={repr d3c.escapingVals} noMem={d3c.schema.mechanisms.effect.effects == .known []}" },
    { name   := "4a_open_call_twice_symbol_use"
      passed := w4aOk
      detail := s!"unsat={d4a.unsat} wf={d4a.wellFormed} eqXY={w4aEqXY} hasHelper={w4aHasHelper} sameTy={d4a.schema.mechanisms.algebraic.sameOperandsAndResultType} effUnknown={d4a.schema.mechanisms.effect.effects == .unknown}" },
    { name   := "4b_closed_module_nested_symboltable"
      passed := w4bOk
      detail := s!"unsat={d4b.unsat} wf={d4b.wellFormed} xI32={w4bXI32} yI32={w4bYI32} symUses={d4b.schema.mechanisms.symbol.symbolUses.length} privHidden={w4bPrivHidden}" }
  ]

/-- Kernel-checked formal instantiation of Theorem 2a on Walkthrough 1b:
    if `deriveComposite walkthrough1bCycleDef` flags `unsat = true`, then
    no oracle and no environment can satisfy `walkthrough1bCycleDef`. -/
theorem walkthrough1b_no_model
    (huns : (deriveComposite walkthrough1bCycleDef).unsat = true) :
    ∀ 𝒪 ρ, ¬ (compositeInlinedFormula walkthrough1bCycleDef).Accepts 𝒪 ρ :=
  principal_unsat_sound walkthrough1bCycleDef 8 huns

end Essence.Examples
