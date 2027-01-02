module

public import Essence.Examples.Schemas
public import Essence.Unify.Canonical

/-! Compose and inspect example graphs used by the command-line selftest. -/

public section

namespace Essence.Examples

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

end Essence.Examples
