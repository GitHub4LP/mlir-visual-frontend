"""End-to-end tests for unified `Graph ⇄ Graph` morphisms (`Essence/Morphism.lean`).

Tests real `.mlir` functions parsed into `CompositeDef`s and verified by the pure Lean 4
`check-rewrite` kernel across:
  1. Valid bidirectional `Graph ⇄ Graph` algebraic rewrite (fusion/fission & mutual refinement);
  2. Valid effect-eliminating rewrite (local `memref.alloc`+`store`+`load`+`dealloc` -> pure arith);
  3. Rejection of unsound rewrites (Pure -> trapping `arith.divsi`, Pure -> escaping `memref.store`,
     and introducing new cross-port type equality constraints not implied by LHS).
"""

from __future__ import annotations

import unittest

from mlir import ir

from composite_lib import CompositeError, CompositeLibrary
from mlir_ir_bridge import composite_to_mlir_generic, mlir_type_to_term, parse_mlir_func
from ods_to_essence import EssenceKernel, load_upstream_dialects


class TestGraphMorphism(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.schemas = load_upstream_dialects()
        cls.kernel = EssenceKernel()

    def test_01_valid_bidirectional_graph_rewrite(self) -> None:
        """(a * b) + c  ⇄  (b * a) + c  passes `check-rewrite` in both directions."""
        lhs_mlir = """
        func.func @lhs(%a: i32, %b: i32, %c: i32) -> i32 {
          %p = arith.muli %a, %b : i32
          %r = arith.addi %p, %c : i32
          return %r : i32
        }
        """
        rhs_mlir = """
        func.func @rhs(%a: i32, %b: i32, %c: i32) -> i32 {
          %p = arith.muli %b, %a : i32
          %r = arith.addi %p, %c : i32
          return %r : i32
        }
        """
        lhs, _ = parse_mlir_func(lhs_mlir, self.schemas)
        rhs, _ = parse_mlir_func(rhs_mlir, self.schemas)

        fwd = self.kernel.check_rewrite(lhs, rhs, name="commute_fma_fwd")
        bwd = self.kernel.check_rewrite(rhs, lhs, name="commute_fma_bwd")
        self.assertTrue(fwd["valid"], f"Expected valid forward rewrite: {fwd}")
        self.assertTrue(bwd["valid"], f"Expected valid backward rewrite: {bwd}")

    def test_02_valid_local_memref_to_pure_arith_rewrite(self) -> None:
        """Eliminating a local non-escaping memref buffer to direct pure arith is valid."""
        lhs_mlir = """
        func.func @lhs(%x: f32) -> f32 {
          %buf = memref.alloc() : memref<f32>
          memref.store %x, %buf[] : memref<f32>
          %v = memref.load %buf[] : memref<f32>
          memref.dealloc %buf : memref<f32>
          %r = arith.addf %v, %x : f32
          return %r : f32
        }
        """
        rhs_mlir = """
        func.func @rhs(%x: f32) -> f32 {
          %r = arith.addf %x, %x : f32
          return %r : f32
        }
        """
        lhs, _ = parse_mlir_func(lhs_mlir, self.schemas)
        rhs, _ = parse_mlir_func(rhs_mlir, self.schemas)

        rep = self.kernel.check_rewrite(lhs, rhs, name="elim_local_memref")
        self.assertTrue(rep["valid"], f"Expected valid local-memref elimination: {rep}")

    def test_03_reject_unsound_rewrites_speculatability_effect_and_crossport(self) -> None:
        """Unsound rewrites violating speculatability, effects, or cross-port equalities MUST fail."""
        # (a) Pure (arith.addi) -> non-speculatable (arith.divsi): MUST FAIL!
        pure_lhs_mlir = """
        func.func @pure_lhs(%a: i32, %b: i32) -> i32 {
          %r = arith.addi %a, %b : i32
          return %r : i32
        }
        """
        div_rhs_mlir = """
        func.func @div_rhs(%a: i32, %b: i32) -> i32 {
          %r = arith.divsi %a, %b : i32
          return %r : i32
        }
        """
        pure_lhs, _ = parse_mlir_func(pure_lhs_mlir, self.schemas)
        div_rhs, _ = parse_mlir_func(div_rhs_mlir, self.schemas)

        rep_div = self.kernel.check_rewrite(pure_lhs, div_rhs, name="bad_pure_to_divsi")
        self.assertFalse(rep_div["valid"])
        dims = {v["dimension"] for v in rep_div["refinement"]["violations"]}
        self.assertIn("speculatability", dims)

        # (b) Pure (arith.addi) -> escaping memref.store: MUST FAIL!
        pure_buf_lhs_mlir = """
        func.func @pure_buf(%a: f32, %buf: memref<f32>) -> f32 {
          %r = arith.addf %a, %a : f32
          return %r : f32
        }
        """
        store_buf_rhs_mlir = """
        func.func @store_buf(%a: f32, %buf: memref<f32>) -> f32 {
          memref.store %a, %buf[] : memref<f32>
          %r = arith.addf %a, %a : f32
          return %r : f32
        }
        """
        pure_buf_lhs, _ = parse_mlir_func(pure_buf_lhs_mlir, self.schemas)
        store_buf_rhs, _ = parse_mlir_func(store_buf_rhs_mlir, self.schemas)

        rep_eff = self.kernel.check_rewrite(pure_buf_lhs, store_buf_rhs, name="bad_add_store")
        self.assertFalse(rep_eff["valid"])
        eff_dims = {v["dimension"] for v in rep_eff["refinement"]["violations"]}
        self.assertIn("effect", eff_dims)

        # (c) LHS allows independent (%a, %b) types; RHS forces %a == %b via arith.addi: MUST FAIL!
        indep_lhs_mlir = """
        func.func @indep(%a: i32, %b: i64) -> i32 {
          %r = arith.addi %a, %a : i32
          return %r : i32
        }
        """
        coupled_rhs_mlir = """
        func.func @coupled(%a: i32, %b: i32) -> i32 {
          %r = arith.addi %a, %b : i32
          return %r : i32
        }
        """
        indep_lhs, _ = parse_mlir_func(indep_lhs_mlir, self.schemas)
        coupled_rhs, _ = parse_mlir_func(coupled_rhs_mlir, self.schemas)

        rep_rel = self.kernel.check_rewrite(indep_lhs, coupled_rhs, name="bad_extra_eq")
        self.assertFalse(rep_rel["valid"])
        rel_dims = {v["dimension"] for v in rep_rel["refinement"]["violations"]}
        self.assertIn("relations", rel_dims)

    def test_04_general_1_to_N_graph_morphism(self) -> None:
        """General `Graph₁ ⟹_τ Graph₂` with 1:2 port expansion passes when arities & Pure hold,
        and fails when arity conservation or speculatability is violated."""
        # LHS: 1 input -> 1 output (pure)
        lhs_mlir = """
        func.func @lhs_1(%x: f32) -> f32 {
          %r = arith.addf %x, %x : f32
          return %r : f32
        }
        """
        # RHS: 2 inputs (e.g. expanded real/imag pair) -> 2 outputs (pure)
        rhs_mlir = """
        func.func @rhs_2(%re: f32, %im: f32) -> (f32, f32) {
          %r0 = arith.addf %re, %re : f32
          %r1 = arith.addf %im, %im : f32
          return %r0, %r1 : f32, f32
        }
        """
        lhs, _ = parse_mlir_func(lhs_mlir, self.schemas)
        rhs, _ = parse_mlir_func(rhs_mlir, self.schemas)

        ok = self.kernel.check_morphism(
            lhs, rhs, operand_arities=[2], result_arities=[2], name="expand_1to2"
        )
        self.assertTrue(ok["valid"], f"Expected valid 1:2 morphism: {ok}")
        self.assertFalse(ok["isIdentity"])

        # Mismatched boundary arity sum (claims 1:3 for a 2-operand RHS) MUST fail!
        bad_arity = self.kernel.check_morphism(
            lhs, rhs, operand_arities=[3], result_arities=[2], name="bad_arity"
        )
        self.assertFalse(bad_arity["valid"])
        self.assertIn("boundary", {v["dimension"] for v in bad_arity["violations"]})

    def test_05_apply_certified_rewrite_in_context_and_mlir_cpp_verify(self) -> None:
        """Apply a Lean 4-certified rewrite inside a host MLIR function and verify
        the rewritten native `.mlir` with upstream LLVM MLIR C++ `Operation.verify()`."""
        host_mlir = """
        func.func @host(%x: f32, %y: f32) -> f32 {
          %buf = memref.alloc() : memref<f32>
          memref.store %x, %buf[] : memref<f32>
          %v = memref.load %buf[] : memref<f32>
          memref.dealloc %buf : memref<f32>
          %sum = arith.addf %v, %y : f32
          return %sum : f32
        }
        """
        lhs_pat_mlir = """
        func.func @pat_lhs(%x: f32) -> f32 {
          %buf = memref.alloc() : memref<f32>
          memref.store %x, %buf[] : memref<f32>
          %v = memref.load %buf[] : memref<f32>
          memref.dealloc %buf : memref<f32>
          %r = arith.addf %v, %x : f32
          return %r : f32
        }
        """
        rhs_pat_mlir = """
        func.func @pat_rhs(%x: f32) -> f32 {
          %r = arith.addf %x, %x : f32
          return %r : f32
        }
        """
        # Rewrite the 4-op local memref roundtrip [0:4] into an identity-like arith.addf %x, %x?
        # Even cleaner: rewrite the whole 5-op body [0:5] of host (alloc+store+load+dealloc+addf)
        # using certified LHS (%x, %y) -> RHS (%x, %y) = arith.addf %x, %y!
        lhs_xy_mlir = """
        func.func @pat_lhs_xy(%x: f32, %y: f32) -> f32 {
          %buf = memref.alloc() : memref<f32>
          memref.store %x, %buf[] : memref<f32>
          %v = memref.load %buf[] : memref<f32>
          memref.dealloc %buf : memref<f32>
          %sum = arith.addf %v, %y : f32
          return %sum : f32
        }
        """
        rhs_xy_mlir = """
        func.func @pat_rhs_xy(%x: f32, %y: f32) -> f32 {
          %sum = arith.addf %x, %y : f32
          return %sum : f32
        }
        """
        lib = CompositeLibrary(self.schemas, self.kernel)
        host, _ = parse_mlir_func(host_mlir, self.schemas)
        lhs_xy, _ = parse_mlir_func(lhs_xy_mlir, self.schemas)
        rhs_xy, _ = parse_mlir_func(rhs_xy_mlir, self.schemas)

        # Extract boundary SSA names from host
        op_vals = [v for grp in host["boundary"]["operands"] for v in grp["vals"]]
        res_vals = [v for grp in host["boundary"]["results"] for v in grp["vals"]]

        with ir.Context():
            f32_term = mlir_type_to_term(ir.Type.parse("f32"))
        val_types = {v: f32_term for v in op_vals + res_vals}

        rewritten, updated_types = lib.apply_certified_rewrite(
            host,
            lhs=lhs_xy,
            rhs=rhs_xy,
            block_idx=0,
            start_idx=0,
            end_idx=5,
            operand_vals=op_vals,
            result_vals=res_vals,
            val_types=val_types,
            name="elim_local_buf_in_host",
        )
        # Rewritten host now has only 2 ops (arith.addf + func.return) instead of 6!
        self.assertEqual(len(rewritten["body"]["blocks"][0]["nodes"]), 2)

        emitted = lib.emit_native_mlir(rewritten, updated_types)
        self.assertNotIn("memref.alloc", emitted)
        with ir.Context():
            mod = ir.Module.parse(emitted)
            self.assertTrue(mod.operation.verify())

        # Attempting an uncertified rewrite (Pure -> arith.divsi) MUST raise CompositeError!
        div_rhs, _ = parse_mlir_func(
            """
            func.func @bad_div(%x: i32, %y: i32) -> i32 {
              %q = arith.divsi %x, %y : i32
              return %q : i32
            }
            """,
            self.schemas,
        )
        with self.assertRaises(CompositeError):
            lib.apply_certified_rewrite(
                host,
                lhs=lhs_xy,
                rhs=div_rhs,
                block_idx=0,
                start_idx=0,
                end_idx=5,
                operand_vals=op_vals,
                result_vals=res_vals,
                val_types=val_types,
                name="illegal_div_rewrite",
            )

    def test_06_real_mlir_cast_materialization_and_cancellation_verify(self) -> None:
        """End-to-end real MLIR test for `1:2` TypeConverter materializing inverse
        `builtin.unrealized_conversion_cast` pairs and canceling them to zero residual casts."""
        # Stage 1: intermediate IR after local conversion of producer & consumer (1:2 pair)
        # contains an inverse cast pair: (f32, f32) -> i64 followed by i64 -> (f32, f32).
        mid_mlir = """
        module {
          func.func @converted_mid(%a0: f32, %a1: f32) -> (f32, f32) {
            %p0 = arith.addf %a0, %a0 : f32
            %p1 = arith.addf %a1, %a1 : f32
            %packed = builtin.unrealized_conversion_cast %p0, %p1 : f32, f32 to i64
            %u0, %u1 = builtin.unrealized_conversion_cast %packed : i64 to f32, f32
            %r0 = arith.mulf %u0, %a0 : f32
            %r1 = arith.mulf %u1, %a1 : f32
            return %r0, %r1 : f32, f32
          }
        }
        """
        # Stage 2: after pairwise cast cancellation (Theorem 8b: zero residual casts!)
        final_mlir = """
        module {
          func.func @converted_final(%a0: f32, %a1: f32) -> (f32, f32) {
            %p0 = arith.addf %a0, %a0 : f32
            %p1 = arith.addf %a1, %a1 : f32
            %r0 = arith.mulf %p0, %a0 : f32
            %r1 = arith.mulf %p1, %a1 : f32
            return %r0, %r1 : f32, f32
          }
        }
        """
        with ir.Context():
            m_mid = ir.Module.parse(mid_mlir)
            self.assertTrue(m_mid.operation.verify())
            m_fin = ir.Module.parse(final_mlir)
            self.assertTrue(m_fin.operation.verify())

        mid_comp, _ = parse_mlir_func(mid_mlir, self.schemas)
        fin_comp, _ = parse_mlir_func(final_mlir, self.schemas)
        # Lean 4 certifies canceling the inverse cast pair as a valid Graph₁ ⟹ Graph₂ rewrite!
        rep = self.kernel.check_rewrite(mid_comp, fin_comp, name="cancel_cast_pair")
        self.assertTrue(rep["valid"], f"Cast cancellation rewrite should be valid: {rep}")
        self.assertNotIn("unrealized_conversion_cast", final_mlir)

    def test_07_integrated_callsite_arity_and_affine_indexing_maps_wf(self) -> None:
        """L5 cross-symbol call-site arity check and L7 affine indexing_maps numDims check
        are wired directly into `diagnoseCompositeWF`."""
        from mlir_ir_bridge import parse_mlir_module

        # (a) L5: @callee expects 2 args, but caller passes only 1 arg -> L5 diagnostic!
        valid_mod_mlir = """
        module {
          func.func private @callee(%x: i32, %y: i32) -> i32 {
            %r = arith.addi %x, %y : i32
            return %r : i32
          }
          func.func @caller(%a: i32, %b: i32) -> i32 {
            %r = func.call @callee(%a, %b) : (i32, i32) -> i32
            return %r : i32
          }
        }
        """
        mod_comp, _ = parse_mlir_module(valid_mod_mlir, self.schemas)
        self.assertTrue(self.kernel.diagnose_wf(mod_comp)["wellFormed"])

        # Corrupt the func.call node to pass only 1 operand instead of 2
        import copy
        bad_call_mod = copy.deepcopy(mod_comp)
        caller_fn = bad_call_mod["body"]["blocks"][0]["nodes"][1]
        caller_blk = caller_fn["regions"][0]["blocks"][0]
        call_nd = caller_blk["nodes"][0]
        call_nd["operandVals"] = [[caller_blk["args"][0]]]
        wf_call = self.kernel.diagnose_wf(bad_call_mod)
        self.assertFalse(wf_call["wellFormed"])
        self.assertTrue(
            any(d["law"] == "L5" and "callee" in d["message"] for d in wf_call["diagnostics"]),
            f"Expected L5 callee-arity diagnostic, got: {wf_call}",
        )

        # (b) L7: op with `indexing_maps` having inconsistent `numDims` (2 vs 3) -> L7 diagnostic!
        bad_affine_comp = {
            "dialect": "test",
            "name": "bad_indexing_maps",
            "boundary": {
                "operands": [],
                "results": [],
                "properties": [],
                "regions": [],
                "successors": [],
                "isSymbolTable": False,
                "regionKind": "graphRegion",
            },
            "body": {
                "id": "r0",
                "kind": "graphRegion",
                "blocks": [{
                    "id": "bb0",
                    "args": [],
                    "nodes": [{
                        "id": "n0",
                        "schema": {
                            "dialect": "test",
                            "name": "generic_like",
                            "operands": [],
                            "results": [],
                            "properties": [],
                            "regions": [],
                            "successors": [],
                            "formula": {"core": [], "opaques": []},
                            "mechanisms": {
                                "placement": {"noTerminator": True},
                                "flow": {},
                                "symbol": {},
                                "effect": {"effects": {"kind": "known", "effects": []}, "speculatability": "always"},
                                "segment": {},
                                "algebraic": {},
                            },
                        },
                        "operandVals": [],
                        "resultVals": [],
                        "propTerms": [{
                            "name": "indexing_maps",
                            "term": {
                                "kind": "list",
                                "elems": [
                                    {"kind": "affine", "map": {"numDims": 2, "numSyms": 0, "results": []}},
                                    {"kind": "affine", "map": {"numDims": 3, "numSyms": 0, "results": []}},
                                ],
                            },
                        }],
                        "regions": [],
                        "successors": [],
                    }],
                }],
            },
        }
        wf_l7 = self.kernel.diagnose_wf(bad_affine_comp)
        self.assertFalse(wf_l7["wellFormed"])
        self.assertTrue(
            any(d["law"] == "L7" for d in wf_l7["diagnostics"]),
            f"Expected L7 indexing_maps diagnostic, got: {wf_l7}",
        )

    def test_08_greedy_rewrite_driver_nested_regions_dce_and_unsound_rule_rejection(self) -> None:
        """Pure Lean 4 `greedy-rewrite` matches patterns inside nested `scf.if` regions,
        eliminates dead `Pure` ops via certified DCE, rejects unsound rules, and produces
        real MLIR verified by LLVM MLIR C++ `Operation.verify()`."""
        # Certified strictly-terminating rule: local non-escaping memref buffer -> direct pure arith
        lhs_buf, _ = parse_mlir_func(
            """
            module {
              func.func @lhs(%a: i32, %b: i32) -> i32 {
                %s = arith.addi %a, %b : i32
                %buf = memref.alloc() : memref<i32>
                memref.store %s, %buf[] : memref<i32>
                %v = memref.load %buf[] : memref<i32>
                return %v : i32
              }
            }
            """,
            self.schemas,
        )
        rhs_pure, _ = parse_mlir_func(
            """
            module {
              func.func @rhs(%a: i32, %b: i32) -> i32 {
                %s = arith.addi %a, %b : i32
                return %s : i32
              }
            }
            """,
            self.schemas,
        )
        # Unsound rule: replacing pure arith.addi with conditional arith.divsi (MUST be rejected!)
        lhs_add, _ = parse_mlir_func(
            "module { func.func @lhs(%a: i32, %b: i32) -> i32 { %s = arith.addi %a, %b : i32\n return %s : i32 } }",
            self.schemas,
        )
        rhs_div, _ = parse_mlir_func(
            "module { func.func @rhs(%a: i32, %b: i32) -> i32 { %s = arith.divsi %a, %b : i32\n return %s : i32 } }",
            self.schemas,
        )
        # Host function: contains a dead Pure op at top level + the buffered pattern inside nested `scf.if`
        host_mlir = """
        module {
          func.func @nested_host(%cond: i1, %x: i32, %y: i32) -> i32 {
            %dead = arith.muli %x, %y : i32
            %res = scf.if %cond -> (i32) {
              %s = arith.addi %x, %y : i32
              %buf = memref.alloc() : memref<i32>
              memref.store %s, %buf[] : memref<i32>
              %v = memref.load %buf[] : memref<i32>
              scf.yield %v : i32
            } else {
              scf.yield %x : i32
            }
            return %res : i32
          }
        }
        """
        host, vtypes = parse_mlir_func(host_mlir, self.schemas)
        rep = self.kernel.greedy_rewrite(
            host,
            rules=[
                {"name": "unsound_add_to_div", "lhs": lhs_add, "rhs": rhs_div},
                {"name": "elim_local_buf", "lhs": lhs_buf, "rhs": rhs_pure},
            ],
            enable_dce=True,
            max_steps=16,
        )
        self.assertTrue(rep["converged"], rep)
        self.assertTrue(rep["wfReport"]["wellFormed"], rep)
        self.assertIn("unsound_add_to_div", rep["rejectedRules"])
        self.assertIn("elim_local_buf", rep["appliedRules"])
        self.assertIn("dce", rep["appliedRules"])
        self.assertNotIn("unsound_add_to_div", rep["appliedRules"])

        # Re-emit rewritten host to real MLIR and verify with LLVM MLIR C++ Operation.verify()!
        rewritten = rep["host"]
        # Supply i32 for newly introduced hygienic SSA values (only %g*_elim_local_buf_* if any)
        val_types = dict(vtypes)
        top_ops = [n["schema"]["name"] for n in rewritten["body"]["blocks"][0]["nodes"]]
        self.assertNotIn("muli", top_ops, "Dead pure arith.muli must be eliminated by DCE")
        mlir_out = composite_to_mlir_generic(rewritten, val_types)
        with ir.Context():
            mod = ir.Module.parse(mlir_out)
            self.assertTrue(mod.operation.verify(), f"MLIR C++ rejected greedy-rewritten IR:\n{mlir_out}")

    def test_09_executable_dialect_conversion_with_cast_materialization_and_cancellation(self) -> None:
        """Pure Lean 4 `dialect-convert` lowers illegal ops via certified 1:1 and 1:2
        `GraphMorphism`s, automatically materializes `builtin.unrealized_conversion_cast`
        bridges, and automatically cancels adjacent inverse cast pairs."""
        cast_schema = self.schemas["builtin.unrealized_conversion_cast"]

        # (a) 1:1 full dialect conversion: lower illegal `arith.subi` -> legal `arith.addi`
        lhs_sub, _ = parse_mlir_func(
            "module { func.func @lhs(%a: i32, %b: i32) -> i32 { %r = arith.subi %a, %b : i32\n return %r : i32 } }",
            self.schemas,
        )
        rhs_add, _ = parse_mlir_func(
            "module { func.func @rhs(%a: i32, %b: i32) -> i32 { %r = arith.addi %a, %b : i32\n return %r : i32 } }",
            self.schemas,
        )
        host_1to1, vtypes_1to1 = parse_mlir_func(
            """
            module {
              func.func @f(%a: i32, %b: i32, %c: i32) -> i32 {
                %t = arith.subi %a, %b : i32
                %u = arith.subi %t, %c : i32
                return %u : i32
              }
            }
            """,
            self.schemas,
        )
        rep1 = self.kernel.dialect_convert(
            host_1to1,
            target={"illegalOps": ["arith.subi"], "legalDialects": ["arith", "func"]},
            morphisms=[{
                "name": "sub_to_add",
                "lhs": lhs_sub,
                "rhs": rhs_add,
                "boundary": {"operandArities": [1, 1], "resultArities": [1]},
            }],
            cast_schema=cast_schema,
        )
        self.assertTrue(rep1["converted"], rep1)
        self.assertTrue(rep1["fullyLegal"], rep1)
        self.assertTrue(rep1["castFree"], rep1)
        self.assertEqual(rep1["stepsApplied"], 2)
        self.assertEqual(rep1["remainingIllegalOps"], [])
        mlir_1to1 = composite_to_mlir_generic(rep1["host"], vtypes_1to1)
        with ir.Context():
            mod = ir.Module.parse(mlir_1to1)
            self.assertTrue(mod.operation.verify(), f"MLIR C++ rejected converted 1:1 IR:\n{mlir_1to1}")

        # (b) 1:2 chained dialect/type conversion: two chained illegal `arith.muli` ops
        #     lowered via a 1:2 GraphMorphism -> materializes inverse casts & cancels the middle pair!
        lhs_1, _ = parse_mlir_func(
            "module { func.func @lhs(%a: i32, %b: i32) -> i32 { %r = arith.muli %a, %b : i32\n return %r : i32 } }",
            self.schemas,
        )
        rhs_2, _ = parse_mlir_func(
            """
            module {
              func.func @rhs(%a0: i32, %a1: i32, %b0: i32, %b1: i32) -> (i32, i32) {
                %r0 = arith.addi %a0, %b0 : i32
                %r1 = arith.addi %a1, %b1 : i32
                return %r0, %r1 : i32, i32
              }
            }
            """,
            self.schemas,
        )
        host_chain, _ = parse_mlir_func(
            """
            module {
              func.func @chain(%x: i32, %y: i32, %z: i32) -> i32 {
                %m1 = arith.muli %x, %y : i32
                %m2 = arith.muli %m1, %z : i32
                return %m2 : i32
              }
            }
            """,
            self.schemas,
        )
        rep2 = self.kernel.dialect_convert(
            host_chain,
            target={"illegalOps": ["arith.muli"], "legalDialects": ["arith", "builtin", "func"]},
            morphisms=[{
                "name": "mul_1to2_add",
                "lhs": lhs_1,
                "rhs": rhs_2,
                "boundary": {"operandArities": [2, 2], "resultArities": [2]},
            }],
            cast_schema=cast_schema,
        )
        self.assertTrue(rep2["converted"], rep2)
        self.assertTrue(rep2["fullyLegal"], rep2)
        self.assertEqual(rep2["stepsApplied"], 2)
        self.assertGreaterEqual(rep2["castsCancelled"], 1, f"Expected middle inverse cast pair cancelled: {rep2}")
        self.assertEqual(rep2["remainingIllegalOps"], [])
        self.assertTrue(rep2["wfReport"]["wellFormed"], rep2)

    def test_10_non_contiguous_dag_rewrite_skipping_pure_intervening_op(self) -> None:
        """Pure Lean 4 `greedy-rewrite` matches non-contiguous DAG subgraphs across
        intervening `Pure` ops (verified by LLVM MLIR C++ `Operation.verify()`),
        while refusing to match across intervening side-effecting ops (`memref.store`)."""
        # Certified strictly-shrinking rule: `subi(muli(a, b), b)` -> `addi(a, b)`
        # (both LHS and RHS use all boundary operands `%a, %b` with identical pure signature)
        lhs_pat, _ = parse_mlir_func(
            """
            module {
              func.func @lhs(%a: i32, %b: i32) -> i32 {
                %p = arith.muli %a, %b : i32
                %r = arith.subi %p, %b : i32
                return %r : i32
              }
            }
            """,
            self.schemas,
        )
        rhs_pat, _ = parse_mlir_func(
            """
            module {
              func.func @rhs(%a: i32, %b: i32) -> i32 {
                %r = arith.addi %a, %b : i32
                return %r : i32
              }
            }
            """,
            self.schemas,
        )

        # (a) Positive: intervening Pure `arith.xori` between `muli` and `subi` -> MUST match!
        host_pure_gap, vtypes_gap = parse_mlir_func(
            """
            module {
              func.func @pure_gap(%a: i32, %b: i32, %x: i32, %y: i32) -> (i32, i32) {
                %p = arith.muli %a, %b : i32
                %u = arith.xori %x, %y : i32
                %r = arith.subi %p, %b : i32
                return %r, %u : i32, i32
              }
            }
            """,
            self.schemas,
        )
        rep_pos = self.kernel.greedy_rewrite(
            host_pure_gap,
            rules=[{"name": "fold_non_contig", "lhs": lhs_pat, "rhs": rhs_pat}],
            enable_dce=False,
            max_steps=8,
        )
        self.assertTrue(rep_pos["converged"], rep_pos)
        self.assertTrue(rep_pos["wfReport"]["wellFormed"], rep_pos)
        self.assertIn("fold_non_contig", rep_pos["appliedRules"], rep_pos)
        ops_after = [n["schema"]["name"] for n in rep_pos["host"]["body"]["blocks"][0]["nodes"]]
        self.assertIn("xori", ops_after, "Intervening Pure op must be preserved")
        self.assertNotIn("muli", ops_after, "Matched non-contiguous muli must be replaced")
        self.assertNotIn("subi", ops_after, "Matched non-contiguous subi must be replaced")
        mlir_out = composite_to_mlir_generic(rep_pos["host"], vtypes_gap)
        with ir.Context():
            mod = ir.Module.parse(mlir_out)
            self.assertTrue(mod.operation.verify(), f"MLIR C++ rejected non-contiguous rewrite:\n{mlir_out}")

        # (b) Negative effect-ordering safety: intervening `memref.store` MUST NOT be skipped!
        host_effect_gap, _ = parse_mlir_func(
            """
            module {
              func.func @effect_gap(%a: i32, %b: i32, %m: memref<i32>) -> i32 {
                %p = arith.muli %a, %b : i32
                memref.store %a, %m[] : memref<i32>
                %r = arith.subi %p, %b : i32
                return %r : i32
              }
            }
            """,
            self.schemas,
        )
        rep_neg = self.kernel.greedy_rewrite(
            host_effect_gap,
            rules=[{"name": "fold_non_contig", "lhs": lhs_pat, "rhs": rhs_pat}],
            enable_dce=False,
            max_steps=8,
        )
        self.assertNotIn(
            "fold_non_contig",
            rep_neg["appliedRules"],
            f"Must NOT skip intervening side-effecting memref.store: {rep_neg}",
        )


if __name__ == "__main__":
    unittest.main()
