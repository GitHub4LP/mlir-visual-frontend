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
from copy import deepcopy

from mlir import ir

from composite_lib import CompositeError, CompositeLibrary
from essence_session import tensor_to_memref_type
from mlir_ir_bridge import composite_to_mlir_generic, mlir_type_to_term, parse_mlir_func, parse_mlir_module
from ods_to_essence import EssenceKernel, load_upstream_dialects, tc_base, term_atom


def require_equal_inputs(fragment):
    """State the polymorphic premise on the leading application's inputs."""
    node = fragment["body"]["blocks"][0]["nodes"][0]
    schema = node["schema"] = deepcopy(node["schema"])
    schema["formula"]["core"].append(dict(kind="share", select=[
        dict(slot=["operand", i]) for i in range(len(schema["operands"]))
    ]))


class TestGraphMorphism(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.schemas = load_upstream_dialects(
            ("builtin", "arith", "tensor", "scf", "memref", "func", "cf", "affine", "complex")
        )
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

        # Swapping compatible shapes can change the generated result type.
        unresolved = self.kernel.check_rewrite(lhs, rhs)
        self.assertFalse(unresolved["valid"])
        self.assertEqual(unresolved["verdict"], "unknown")
        self.assertIn("relations", {v["dimension"] for v in unresolved["refinement"]["violations"]})
        require_equal_inputs(lhs)
        require_equal_inputs(rhs)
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

        # (c) LHS allows independent (%a, %b) types; the RHS explicitly requires equal types.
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

        require_equal_inputs(coupled_rhs)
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

    def test_independent_input_and_result_materialization(self):
        from ods_to_essence import term_int

        lhs, types = parse_mlir_func("""module { func.func @src(%a: i32, %b: i32) -> i32 {
          %v = arith.muli %a, %b : i32
          return %v : i32
        }}""", self.schemas)
        rhs, _ = parse_mlir_func("""module { func.func @dst(%a: i32, %c: i1, %b: i32) -> (i32, i32) {
          %s = arith.select %c, %a, %b : i32
          %v = arith.addi %a, %s : i32
          return %s, %v : i32, i32
        }}""", self.schemas)
        boundary = dict(operandArities=[1, 1], resultArities=[1], createdOperands=[1], createdResults=[0])
        # The new consumer needs exact type agreement between the two inputs.
        require_equal_inputs(lhs)
        rule = dict(name="grow", lhs=lhs, rhs=rhs, boundary=boundary)
        target = dict(mode="partial", legalDialects=["arith", "func"], illegalOps=["arith.muli"])
        cast = self.schemas["builtin.unrealized_conversion_cast"]
        rep = self.kernel.dialect_convert(lhs, target, [rule], cast)
        self.assertEqual((rep["status"], rep["pathVerdict"], rep["contractVerdict"]),
                         ("castResidue", "unknown", "unknown"))
        self.assertEqual(rep["appliedMorphisms"], ["grow"])
        self.assertFalse(rep["castFree"])
        block = rep["host"]["body"]["blocks"][0]
        bridge, select, add, ret = block["nodes"]
        cond, temp = bridge["resultVals"][0], select["resultVals"][0]
        self.assertEqual(bridge["operandVals"], [[]])
        self.assertEqual(select["operandVals"], [cond, *[[v] for v in block["args"]]])
        self.assertEqual(add["operandVals"][1], temp)
        self.assertEqual(ret["operandVals"], add["resultVals"])
        pending = [o for o in bridge["schema"]["formula"]["opaques"] if o["id"] == "tau.create.input:grow:1"]
        self.assertEqual([o["rangeDeps"] for o in pending], [[bridge["schema"]["results"][0]["rangeVar"]]])
        types.update({cond[0]: term_int(1), temp[0]: term_int(32)})
        with ir.Context():
            self.assertTrue(ir.Module.parse(composite_to_mlir_generic(rep["host"], types)).operation.verify())

        strict = self.kernel.dialect_convert(lhs, dict(target, mode="full", atomic=True), [rule], cast)
        self.assertTrue(strict["rolledBack"])
        self.assertEqual(strict["remainingIllegalOps"], ["builtin.unrealized_conversion_cast"])
        self.assertEqual(strict["host"]["body"]["blocks"][0]["nodes"][0]["schema"]["name"], "muli")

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
        # An unrealized cast alone promises no link between the two signatures.
        unresolved = self.kernel.check_rewrite(mid_comp, fin_comp)
        self.assertFalse(unresolved["valid"])
        self.assertEqual(unresolved["refinement"]["constraintVerdict"], "unknown")
        mid_comp, _ = parse_mlir_func(mid_mlir, self.schemas, preserve_concrete_types=True)
        fin_comp, _ = parse_mlir_func(final_mlir, self.schemas, preserve_concrete_types=True)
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

    def test_11_nested_region_pattern_matching_and_rewriting(self) -> None:
        """Pure Lean 4 `greedy-rewrite` recursively matches entire region-bearing ops
        (e.g. `scf.if` with both `then`/`else` regions and shared captured operands),
        rewrites identical branches into a flat op verified by LLVM MLIR C++, and
        rejects non-identical branches via monotone SSA env consistency."""
        lhs_if, _ = parse_mlir_func(
            """
            module {
              func.func @lhs(%c: i1, %a: i32, %b: i32) -> i32 {
                %r = scf.if %c -> (i32) {
                  %p = arith.addi %a, %b : i32
                  scf.yield %p : i32
                } else {
                  %q = arith.addi %a, %b : i32
                  scf.yield %q : i32
                }
                return %r : i32
              }
            }
            """,
            self.schemas,
        )
        rhs_flat, _ = parse_mlir_func(
            """
            module {
              func.func @rhs(%c: i1, %a: i32, %b: i32) -> i32 {
                %r = arith.addi %a, %b : i32
                return %r : i32
              }
            }
            """,
            self.schemas,
        )

        # (a) Positive: host has identical branches using `%x, %y` -> matched & simplified!
        host_same, vtypes_same = parse_mlir_func(
            """
            module {
              func.func @same_branches(%cond: i1, %x: i32, %y: i32) -> i32 {
                %res = scf.if %cond -> (i32) {
                  %t1 = arith.addi %x, %y : i32
                  scf.yield %t1 : i32
                } else {
                  %t2 = arith.addi %x, %y : i32
                  scf.yield %t2 : i32
                }
                %out = arith.muli %res, %x : i32
                return %out : i32
              }
            }
            """,
            self.schemas,
        )
        rep_pos = self.kernel.greedy_rewrite(
            host_same,
            rules=[{"name": "fold_identical_if", "lhs": lhs_if, "rhs": rhs_flat}],
            enable_dce=False,
            max_steps=8,
        )
        self.assertTrue(rep_pos["converged"], rep_pos)
        self.assertTrue(rep_pos["wfReport"]["wellFormed"], rep_pos)
        self.assertIn("fold_identical_if", rep_pos["appliedRules"], rep_pos)
        ops_after = [n["schema"]["name"] for n in rep_pos["host"]["body"]["blocks"][0]["nodes"]]
        self.assertNotIn("if", ops_after, "Identical-branch scf.if must be simplified away")
        self.assertIn("addi", ops_after)
        mlir_out = composite_to_mlir_generic(rep_pos["host"], vtypes_same)
        with ir.Context():
            mod = ir.Module.parse(mlir_out)
            self.assertTrue(mod.operation.verify(), f"MLIR C++ rejected nested-region rewrite:\n{mlir_out}")

        # (b) Negative: else branch uses `%z` instead of `%y` -> MUST NOT match!
        host_diff, _ = parse_mlir_func(
            """
            module {
              func.func @diff_branches(%cond: i1, %x: i32, %y: i32, %z: i32) -> i32 {
                %res = scf.if %cond -> (i32) {
                  %t1 = arith.addi %x, %y : i32
                  scf.yield %t1 : i32
                } else {
                  %t2 = arith.addi %x, %z : i32
                  scf.yield %t2 : i32
                }
                return %res : i32
              }
            }
            """,
            self.schemas,
        )
        rep_neg = self.kernel.greedy_rewrite(
            host_diff,
            rules=[{"name": "fold_identical_if", "lhs": lhs_if, "rhs": rhs_flat}],
            enable_dce=False,
            max_steps=8,
        )
        self.assertNotIn(
            "fold_identical_if",
            rep_neg["appliedRules"],
            f"Must NOT match scf.if with non-identical branches: {rep_neg}",
        )

    def test_12_recursively_pure_region_dce_and_effect_safety(self) -> None:
        """Certified recursive-purity DCE (`isNodeEffectivelyPure`) deletes dead pure
        `scf.if` ops, refuses to delete dead `scf.if` ops containing `arith.divsi`
        or `memref.store`, and refuses to skip impure `scf.if` in non-contiguous matching."""
        # (a) Dead pure scf.if -> MUST be eliminated by DCE
        host_dead_pure_if, vtypes_pure = parse_mlir_func(
            """
            module {
              func.func @dead_pure_if(%cond: i1, %a: i32, %b: i32) -> i32 {
                %unused = scf.if %cond -> (i32) {
                  %s = arith.addi %a, %b : i32
                  scf.yield %s : i32
                } else {
                  %m = arith.muli %a, %b : i32
                  scf.yield %m : i32
                }
                return %a : i32
              }
            }
            """,
            self.schemas,
        )
        rep_pure = self.kernel.greedy_rewrite(
            host_dead_pure_if, rules=[], enable_dce=True, max_steps=8
        )
        self.assertTrue(rep_pure["converged"], rep_pure)
        self.assertIn("dce", rep_pure["appliedRules"], rep_pure)
        ops_pure = [n["schema"]["name"] for n in rep_pure["host"]["body"]["blocks"][0]["nodes"]]
        self.assertNotIn("if", ops_pure, "Dead pure scf.if must be eliminated by recursive DCE")
        mlir_pure = composite_to_mlir_generic(rep_pure["host"], vtypes_pure)
        with ir.Context():
            mod = ir.Module.parse(mlir_pure)
            self.assertTrue(mod.operation.verify(), f"MLIR C++ rejected recursive DCE IR:\n{mlir_pure}")

        # (b) Dead scf.if containing conditional-speculatable `arith.divsi` -> MUST NOT be deleted!
        host_dead_div_if, _ = parse_mlir_func(
            """
            module {
              func.func @dead_div_if(%cond: i1, %a: i32, %b: i32) -> i32 {
                %unused = scf.if %cond -> (i32) {
                  %q = arith.divsi %a, %b : i32
                  scf.yield %q : i32
                } else {
                  scf.yield %a : i32
                }
                return %a : i32
              }
            }
            """,
            self.schemas,
        )
        rep_div = self.kernel.greedy_rewrite(
            host_dead_div_if, rules=[], enable_dce=True, max_steps=8
        )
        ops_div = [n["schema"]["name"] for n in rep_div["host"]["body"]["blocks"][0]["nodes"]]
        self.assertIn("if", ops_div, "Dead scf.if containing arith.divsi MUST NOT be deleted by DCE")

        # (c) Dead scf.if containing `memref.store` -> MUST NOT be deleted!
        host_dead_store_if, _ = parse_mlir_func(
            """
            module {
              func.func @dead_store_if(%cond: i1, %a: i32, %m: memref<i32>) -> i32 {
                scf.if %cond {
                  memref.store %a, %m[] : memref<i32>
                  scf.yield
                }
                return %a : i32
              }
            }
            """,
            self.schemas,
        )
        rep_store = self.kernel.greedy_rewrite(
            host_dead_store_if, rules=[], enable_dce=True, max_steps=8
        )
        ops_store = [n["schema"]["name"] for n in rep_store["host"]["body"]["blocks"][0]["nodes"]]
        self.assertIn("if", ops_store, "Dead scf.if containing memref.store MUST NOT be deleted by DCE")

    def test_13_tensor_to_memref_dynamic_legality_full_conversion(self) -> None:
        """Real cross-type `tensor -> memref` bufferization with `DynamicallyLegal` `scf.if`
        in closed-world `full` mode:
        - `scf.if` on `i32` is dynamically legal and MUST remain untouched;
        - `scf.if` on `tensor<4xf32>` is dynamically illegal and MUST convert to `memref<4xf32>`;
        - Both conversion orders (`empty` first vs `if` first) cancel all 3 inverse casts,
          reach `castFree = True`, `fullyLegal = True`, and pass real LLVM MLIR C++ `Operation.verify()`!"""
        host_mlir = """
        module {
          func.func @buf_if(%cond: i1, %a: i32, %b: i32, %idx: index) -> (i32, f32) {
            %s = arith.addi %a, %b : i32
            %k = scf.if %cond -> (i32) {
              scf.yield %s : i32
            } else {
              scf.yield %b : i32
            }
            %t0 = tensor.empty() : tensor<4xf32>
            %t1 = tensor.empty() : tensor<4xf32>
            %t_sel = scf.if %cond -> (tensor<4xf32>) {
              scf.yield %t0 : tensor<4xf32>
            } else {
              scf.yield %t1 : tensor<4xf32>
            }
            %v = tensor.extract %t_sel[%idx] : tensor<4xf32>
            return %k, %v : i32, f32
          }
        }
        """
        lhs_empty, _ = parse_mlir_func(
            """
            module {
              func.func @lhs() -> tensor<4xf32> {
                %t = tensor.empty() : tensor<4xf32>
                return %t : tensor<4xf32>
              }
            }
            """,
            self.schemas,
        )
        rhs_alloc, rhs_alloc_vt = parse_mlir_func(
            """
            module {
              func.func @rhs() -> memref<4xf32> {
                %m = memref.alloc() : memref<4xf32>
                return %m : memref<4xf32>
              }
            }
            """,
            self.schemas,
        )
        lhs_if, _ = parse_mlir_func(
            """
            module {
              func.func @lhs(%c: i1, %x: tensor<4xf32>, %y: tensor<4xf32>) -> tensor<4xf32> {
                %r = scf.if %c -> (tensor<4xf32>) {
                  scf.yield %x : tensor<4xf32>
                } else {
                  scf.yield %y : tensor<4xf32>
                }
                return %r : tensor<4xf32>
              }
            }
            """,
            self.schemas,
        )
        rhs_if, rhs_if_vt = parse_mlir_func(
            """
            module {
              func.func @rhs(%c: i1, %x: memref<4xf32>, %y: memref<4xf32>) -> memref<4xf32> {
                %r = scf.if %c -> (memref<4xf32>) {
                  scf.yield %x : memref<4xf32>
                } else {
                  scf.yield %y : memref<4xf32>
                }
                return %r : memref<4xf32>
              }
            }
            """,
            self.schemas,
        )
        lhs_extract, _ = parse_mlir_func(
            """
            module {
              func.func @lhs(%t: tensor<4xf32>, %i: index) -> f32 {
                %v = tensor.extract %t[%i] : tensor<4xf32>
                return %v : f32
              }
            }
            """,
            self.schemas,
        )
        rhs_load, rhs_load_vt = parse_mlir_func(
            """
            module {
              func.func @rhs(%m: memref<4xf32>, %i: index) -> f32 {
                %v = memref.load %m[%i] : memref<4xf32>
                return %v : f32
              }
            }
            """,
            self.schemas,
        )

        m_empty = {
            "name": "empty_to_alloc",
            "lhs": lhs_empty,
            "rhs": rhs_alloc,
            "boundary": {
                "operandArities": [],
                "resultArities": [1],
                "changesTypes": True,
                "resultCastMask": [True],
                "targetResDomains": [tc_base("builtin", "memref")],
                "allowedAddedEffects": ["alloc"],
                "allowWeakerSpec": True,
            },
        }
        m_if = {
            "name": "if_tensor_to_memref",
            "lhs": lhs_if,
            "rhs": rhs_if,
            "boundary": {
                "operandArities": [1, 1, 1],
                "resultArities": [1],
                "changesTypes": True,
                "operandCastMask": [False, True, True],
                "resultCastMask": [True],
            },
        }
        m_extract = {
            "name": "extract_to_load",
            "lhs": lhs_extract,
            "rhs": rhs_load,
            "boundary": {
                "operandArities": [1, 1],
                "resultArities": [1],
                "changesTypes": True,
                "operandCastMask": [True, False],
                "resultCastMask": [False],
                "targetOpDomains": [tc_base("builtin", "memref"), tc_base("builtin", "index")],
                "allowedAddedEffects": ["read"],
                "allowWeakerSpec": True,
            },
        }
        target = {
            "mode": "full",
            "legalDialects": ["arith", "memref", "func"],
            "illegalDialects": ["tensor"],
            "dynamicRules": [
                {
                    "dialect": "scf",
                    "pred": {
                        "kind": "forbidPortDomain",
                        "domain": tc_base("builtin", "tensor"),
                    },
                }
            ],
        }
        rhs_vt_by_name = {
            "empty_to_alloc": (rhs_alloc, rhs_alloc_vt),
            "if_tensor_to_memref": (rhs_if, rhs_if_vt),
            "extract_to_load": (rhs_load, rhs_load_vt),
        }

        host, host_vt = parse_mlir_func(host_mlir, self.schemas)
        cast_schema = self.schemas["builtin.unrealized_conversion_cast"]

        # Test BOTH morphism application orders (empty-first AND if-first) to verify
        # domain-specialized cast preservation makes dynamic legality order-independent!
        for order_name, morph_list in [
            ("empty_first", [m_empty, m_if, m_extract]),
            ("if_first", [m_if, m_empty, m_extract]),
        ]:
            with self.subTest(order=order_name):
                rep = self.kernel.dialect_convert(
                    host, target, morph_list, cast_schema, max_steps=16, value_types=host_vt
                )
                self.assertTrue(rep["converted"], rep)
                self.assertTrue(rep["fullyLegal"], rep)
                self.assertTrue(rep["castFree"], rep)
                self.assertEqual(rep["rejectedMorphisms"], [], rep)
                self.assertEqual(rep["remainingIllegalOps"], [], rep)
                self.assertGreaterEqual(rep["castsCancelled"], 3, rep)
                # `if_tensor_to_memref` must run ONCE (only on the tensor scf.if, NOT the i32 scf.if!)
                self.assertEqual(
                    rep["appliedMorphisms"].count("if_tensor_to_memref"),
                    1,
                    f"i32 scf.if must NOT be rewritten: {rep['appliedMorphisms']}",
                )
                out_nodes = rep["host"]["body"]["blocks"][0]["nodes"]
                out_ops = [f"{n['schema']['dialect']}.{n['schema']['name']}" for n in out_nodes]
                self.assertEqual(out_ops.count("scf.if"), 2, out_ops)
                self.assertEqual(out_ops.count("memref.alloc"), 2, out_ops)
                self.assertEqual(out_ops.count("memref.load"), 1, out_ops)
                self.assertFalse(any(op.startswith("tensor.") for op in out_ops), out_ops)
                self.assertNotIn("builtin.unrealized_conversion_cast", out_ops)

                # Emit real MLIR and verify with upstream LLVM MLIR C++ `Operation.verify()`
                merged_vt = dict(host_vt)
                for step_idx, mname in enumerate(rep["appliedMorphisms"]):
                    r_comp, r_vt = rhs_vt_by_name[mname]
                    r_ops = [v for o in r_comp["boundary"]["operands"] for v in o["vals"]]
                    r_res = [v for r in r_comp["boundary"]["results"] for v in r["vals"]]
                    pfx = f"%c{step_idx}_{mname}"
                    for i, rv in enumerate(r_ops):
                        if rv in r_vt:
                            merged_vt.setdefault(f"{pfx}_sc_{i}", r_vt[rv])
                    for j, rv in enumerate(r_res):
                        if rv in r_vt:
                            merged_vt.setdefault(f"{pfx}_tc_{j}", r_vt[rv])
                mlir_out = composite_to_mlir_generic(rep["host"], merged_vt)
                with ir.Context():
                    mod = ir.Module.parse(mlir_out)
                    self.assertTrue(
                        mod.operation.verify(),
                        f"LLVM MLIR C++ rejected bufferized IR ({order_name}):\n{mlir_out}",
                    )

    def test_14_partial_vs_full_conversion_and_morphism_certification(self) -> None:
        """Verifies Partial vs closed-world Full conversion mode (Theorem 15), plus
        negative certification tests for effect accounting (Theorem 9c) and target domain
        refinement (Theorem 9d)."""
        host_partial, host_vt = parse_mlir_func(
            """
            module {
              func.func @part(%t_in: tensor<4xf32>, %idx: index) -> f32 {
                %v = tensor.extract %t_in[%idx] : tensor<4xf32>
                return %v : f32
              }
            }
            """,
            self.schemas,
        )
        lhs_extract, _ = parse_mlir_func(
            """
            module {
              func.func @lhs(%t: tensor<4xf32>, %i: index) -> f32 {
                %v = tensor.extract %t[%i] : tensor<4xf32>
                return %v : f32
              }
            }
            """,
            self.schemas,
        )
        rhs_load, rhs_load_vt = parse_mlir_func(
            """
            module {
              func.func @rhs(%m: memref<4xf32>, %i: index) -> f32 {
                %v = memref.load %m[%i] : memref<4xf32>
                return %v : f32
              }
            }
            """,
            self.schemas,
        )
        m_extract = {
            "name": "extract_to_load",
            "lhs": lhs_extract,
            "rhs": rhs_load,
            "boundary": {
                "operandArities": [1, 1],
                "resultArities": [1],
                "changesTypes": True,
                "operandCastMask": [True, False],
                "resultCastMask": [False],
                "targetOpDomains": [tc_base("builtin", "memref"), tc_base("builtin", "index")],
                "allowedAddedEffects": ["read"],
                "allowWeakerSpec": True,
            },
        }
        cast_schema = self.schemas["builtin.unrealized_conversion_cast"]

        # (a) Partial mode: residual boundary cast is legal -> converted=True, castFree=False, MLIR C++ verifies!
        rep_part = self.kernel.dialect_convert(
            host_partial,
            {"mode": "partial", "legalDialects": ["memref", "func"], "illegalDialects": ["tensor"]},
            [m_extract],
            cast_schema,
        )
        self.assertTrue(rep_part["converted"], rep_part)
        self.assertTrue(rep_part["fullyLegal"], rep_part)
        self.assertFalse(rep_part["castFree"], "Boundary cast must remain in partial conversion")
        merged_vt = dict(host_vt)
        r_ops = [v for o in rhs_load["boundary"]["operands"] for v in o["vals"]]
        merged_vt["%c0_extract_to_load_sc_0"] = rhs_load_vt[r_ops[0]]
        mlir_part = composite_to_mlir_generic(rep_part["host"], merged_vt)
        self.assertIn("builtin.unrealized_conversion_cast", mlir_part)
        with ir.Context():
            mod = ir.Module.parse(mlir_part)
            self.assertTrue(mod.operation.verify(), f"LLVM MLIR C++ rejected partial IR:\n{mlir_part}")

        # (b) Full closed-world mode: residual boundary cast is NOT legal -> converted=False!
        rep_full = self.kernel.dialect_convert(
            host_partial,
            {"mode": "full", "legalDialects": ["memref", "func"], "illegalDialects": ["tensor"]},
            [m_extract],
            cast_schema,
        )
        self.assertFalse(rep_full["converted"], rep_full)
        self.assertFalse(rep_full["fullyLegal"], rep_full)
        self.assertIn("builtin.unrealized_conversion_cast", rep_full["remainingIllegalOps"])

        # (c) Negative certification tests: unlicensed effect & invalid target domain
        lhs_empty, _ = parse_mlir_func(
            """
            module {
              func.func @lhs() -> tensor<4xf32> {
                %t = tensor.empty() : tensor<4xf32>
                return %t : tensor<4xf32>
              }
            }
            """,
            self.schemas,
        )
        rhs_alloc, _ = parse_mlir_func(
            """
            module {
              func.func @rhs() -> memref<4xf32> {
                %m = memref.alloc() : memref<4xf32>
                return %m : memref<4xf32>
              }
            }
            """,
            self.schemas,
        )
        # Unlicensed `alloc` effect (none allowed)
        bad_eff_none = self.kernel.check_morphism(
            lhs_empty, rhs_alloc, [], [1],
            name="bad_eff_none", changes_types=True, allow_weaker_spec=True,
        )
        self.assertFalse(bad_eff_none["valid"], bad_eff_none)
        self.assertTrue(any(v["dimension"] == "effect" for v in bad_eff_none["violations"]), bad_eff_none)

        # Wrong licensed effect (`read` instead of `alloc`)
        bad_eff_wrong = self.kernel.check_morphism(
            lhs_empty, rhs_alloc, [], [1],
            name="bad_eff_wrong", changes_types=True,
            allowed_added_effects=["read"], allow_weaker_spec=True,
        )
        self.assertFalse(bad_eff_wrong["valid"], bad_eff_wrong)
        self.assertTrue(any(v["dimension"] == "effect" for v in bad_eff_wrong["violations"]), bad_eff_wrong)

        # False targetResDomains claim (`tensor` instead of `memref`)
        bad_dom = self.kernel.check_morphism(
            lhs_empty, rhs_alloc, [], [1],
            name="bad_dom", changes_types=True,
            target_res_domains=[tc_base("builtin", "tensor")],
            allowed_added_effects=["alloc"], allow_weaker_spec=True,
        )
        self.assertFalse(bad_dom["valid"], bad_dom)
        self.assertTrue(any(v["dimension"] == "target_domains" for v in bad_dom["violations"]), bad_dom)

    def test_15_signature_conversion_and_scf_for_iter_args_bufferization(self) -> None:
        """Universal function signature conversion + structural `scf.for` (`iter_args`) + nested
        `scf.if` bufferization using ONLY leaf morphisms (`empty_to_alloc`, `extract_to_load`)
        and declarative `TypeConversionRule` (`builtin.tensor ↦ builtin.memref`), verified by
        real LLVM MLIR C++ `Operation.verify()`."""
        host_loop, host_vt = parse_mlir_func(
            """
            module {
              func.func @loop_buf(%lb: index, %ub: index, %step: index, %cond: i1,
                                  %t0: tensor<4xf32>, %acc0: f32) -> (tensor<4xf32>, f32) {
                %res_t, %res_f = scf.for %iv = %lb to %ub step %step
                    iter_args(%cur_t = %t0, %cur_f = %acc0) -> (tensor<4xf32>, f32) {
                  %v = tensor.extract %cur_t[%iv] : tensor<4xf32>
                  %next_f = arith.addf %cur_f, %v : f32
                  %next_t = scf.if %cond -> (tensor<4xf32>) {
                    scf.yield %cur_t : tensor<4xf32>
                  } else {
                    %fresh = tensor.empty() : tensor<4xf32>
                    scf.yield %fresh : tensor<4xf32>
                  }
                  scf.yield %next_t, %next_f : tensor<4xf32>, f32
                }
                return %res_t, %res_f : tensor<4xf32>, f32
              }
            }
            """,
            self.schemas,
        )
        lhs_empty, _ = parse_mlir_func(
            "module { func.func @lhs() -> tensor<4xf32> { %t = tensor.empty() : tensor<4xf32>\n return %t : tensor<4xf32> } }",
            self.schemas,
        )
        rhs_alloc, rhs_alloc_vt = parse_mlir_func(
            "module { func.func @rhs() -> memref<4xf32> { %m = memref.alloc() : memref<4xf32>\n return %m : memref<4xf32> } }",
            self.schemas,
        )
        lhs_extract, _ = parse_mlir_func(
            "module { func.func @lhs(%t: tensor<4xf32>, %i: index) -> f32 { %v = tensor.extract %t[%i] : tensor<4xf32>\n return %v : f32 } }",
            self.schemas,
        )
        rhs_load, rhs_load_vt = parse_mlir_func(
            "module { func.func @rhs(%m: memref<4xf32>, %i: index) -> f32 { %v = memref.load %m[%i] : memref<4xf32>\n return %v : f32 } }",
            self.schemas,
        )
        morphisms = [
            {
                "name": "empty_to_alloc",
                "lhs": lhs_empty,
                "rhs": rhs_alloc,
                "boundary": {
                    "operandArities": [],
                    "resultArities": [1],
                    "changesTypes": True,
                    "resultCastMask": [True],
                    "targetResDomains": [tc_base("builtin", "memref")],
                    "allowedAddedEffects": ["alloc"],
                    "allowWeakerSpec": True,
                },
            },
            {
                "name": "extract_to_load",
                "lhs": lhs_extract,
                "rhs": rhs_load,
                "boundary": {
                    "operandArities": [1, 1],
                    "resultArities": [1],
                    "changesTypes": True,
                    "operandCastMask": [True, False],
                    "resultCastMask": [False],
                    "targetOpDomains": [tc_base("builtin", "memref"), tc_base("builtin", "index")],
                    "allowedAddedEffects": ["read"],
                    "allowWeakerSpec": True,
                },
            },
        ]
        target_spec = {
            "mode": "full",
            "legalDialects": ["arith", "memref", "func"],
            "illegalDialects": ["tensor"],
            "dynamicRules": [
                {
                    "dialect": "scf",
                    "pred": {"kind": "forbidPortDomain", "domain": tc_base("builtin", "tensor")},
                }
            ],
            "typeConversions": [
                {
                    "sourceDomain": tc_base("builtin", "tensor"),
                    "targetDomain": tc_base("builtin", "memref"),
                }
            ],
            "convertSignature": True,
            "atomic": True,
        }
        rep = self.kernel.dialect_convert(
            host_loop, target_spec, morphisms,
            self.schemas["builtin.unrealized_conversion_cast"], max_steps=32, value_types=host_vt,
        )
        self.assertTrue(rep["converted"], rep)
        self.assertTrue(rep["fullyLegal"], rep)
        self.assertTrue(rep["castFree"], rep)
        self.assertFalse(rep["rolledBack"], rep)
        self.assertEqual(rep["remainingIllegalOps"], [], rep)
        self.assertIn("structural:func_sig", rep["appliedMorphisms"])
        self.assertIn("structural:region_sig", rep["appliedMorphisms"])
        self.assertGreaterEqual(rep["castsCancelled"], 5, rep)

        # Emit real MLIR using convertedValues + tensor_to_memref_type and C++ verify!
        merged_vt = dict(host_vt)
        rhs_map = {"empty_to_alloc": (rhs_alloc, rhs_alloc_vt), "extract_to_load": (rhs_load, rhs_load_vt)}
        loop_step = 0
        for mname in rep["appliedMorphisms"]:
            if mname == "structural:func_sig":
                continue
            if mname in rhs_map:
                r_comp, r_vt = rhs_map[mname]
                r_ops = [v for o in r_comp["boundary"]["operands"] for v in o["vals"]]
                r_res = [v for r in r_comp["boundary"]["results"] for v in r["vals"]]
                pfx = f"%c{loop_step}_{mname}"
                for i, rv in enumerate(r_ops):
                    if rv in r_vt:
                        merged_vt.setdefault(f"{pfx}_sc_{i}", r_vt[rv])
                for j, rv in enumerate(r_res):
                    if rv in r_vt:
                        merged_vt.setdefault(f"{pfx}_tc_{j}", r_vt[rv])
            loop_step += 1
        for entry in rep["convertedValues"]:
            if entry["origVal"] in merged_vt:
                merged_vt[entry["newVal"]] = tensor_to_memref_type(merged_vt[entry["origVal"]])

        mlir_out = composite_to_mlir_generic(rep["host"], merged_vt)
        self.assertNotIn("tensor.", mlir_out)
        self.assertNotIn("tensor<", mlir_out)
        self.assertNotIn("unrealized_conversion_cast", mlir_out)
        self.assertIn("scf.for", mlir_out)
        self.assertIn("scf.if", mlir_out)
        self.assertIn("memref.alloc", mlir_out)
        self.assertIn("memref.load", mlir_out)
        self.assertIn("function_type = (index, index, index, i1, memref<4xf32>, f32) -> (memref<4xf32>, f32)", mlir_out)
        with ir.Context():
            mod = ir.Module.parse(mlir_out)
            self.assertTrue(mod.operation.verify(), f"LLVM MLIR C++ rejected loop IR:\n{mlir_out}")

    def test_16_multiblock_cfg_block_args_and_transactional_rollback(self) -> None:
        """(a) Multi-block CFG block-argument conversion (`cf.cond_br` -> `^bb1(%arg)`)
        with zero `cf.*` morphisms, C++ verified; (b) Atomic transactional rollback
        (Theorem 17) guarantees bit-for-bit restoration of untouched `host` on failure."""
        host_cfg, host_cfg_vt = parse_mlir_func(
            """
            module {
              func.func @cfg_buf(%cond: i1, %idx: index) -> f32 {
                %t0 = tensor.empty() : tensor<4xf32>
                %t1 = tensor.empty() : tensor<4xf32>
                cf.cond_br %cond, ^bb1(%t0 : tensor<4xf32>), ^bb1(%t1 : tensor<4xf32>)
              ^bb1(%arg: tensor<4xf32>):
                %v = tensor.extract %arg[%idx] : tensor<4xf32>
                return %v : f32
              }
            }
            """,
            self.schemas,
        )
        lhs_empty, _ = parse_mlir_func(
            "module { func.func @lhs() -> tensor<4xf32> { %t = tensor.empty() : tensor<4xf32>\n return %t : tensor<4xf32> } }",
            self.schemas,
        )
        rhs_alloc, rhs_alloc_vt = parse_mlir_func(
            "module { func.func @rhs() -> memref<4xf32> { %m = memref.alloc() : memref<4xf32>\n return %m : memref<4xf32> } }",
            self.schemas,
        )
        lhs_extract, _ = parse_mlir_func(
            "module { func.func @lhs(%t: tensor<4xf32>, %i: index) -> f32 { %v = tensor.extract %t[%i] : tensor<4xf32>\n return %v : f32 } }",
            self.schemas,
        )
        rhs_load, rhs_load_vt = parse_mlir_func(
            "module { func.func @rhs(%m: memref<4xf32>, %i: index) -> f32 { %v = memref.load %m[%i] : memref<4xf32>\n return %v : f32 } }",
            self.schemas,
        )
        morphisms = [
            {
                "name": "empty_to_alloc",
                "lhs": lhs_empty,
                "rhs": rhs_alloc,
                "boundary": {
                    "operandArities": [],
                    "resultArities": [1],
                    "changesTypes": True,
                    "resultCastMask": [True],
                    "targetResDomains": [tc_base("builtin", "memref")],
                    "allowedAddedEffects": ["alloc"],
                    "allowWeakerSpec": True,
                },
            },
            {
                "name": "extract_to_load",
                "lhs": lhs_extract,
                "rhs": rhs_load,
                "boundary": {
                    "operandArities": [1, 1],
                    "resultArities": [1],
                    "changesTypes": True,
                    "operandCastMask": [True, False],
                    "resultCastMask": [False],
                    "targetOpDomains": [tc_base("builtin", "memref"), tc_base("builtin", "index")],
                    "allowedAddedEffects": ["read"],
                    "allowWeakerSpec": True,
                },
            },
        ]
        cast_schema = self.schemas["builtin.unrealized_conversion_cast"]

        # (a) Multi-block CFG block-arg conversion
        rep_cfg = self.kernel.dialect_convert(
            host_cfg,
            {
                "mode": "full",
                "legalDialects": ["memref", "func", "cf"],
                "illegalDialects": ["tensor"],
                "typeConversions": [
                    {
                        "sourceDomain": tc_base("builtin", "tensor"),
                        "targetDomain": tc_base("builtin", "memref"),
                    }
                ],
                "atomic": True,
            },
            morphisms,
            cast_schema,
            max_steps=32,
        )
        self.assertTrue(rep_cfg["converted"], rep_cfg)
        self.assertTrue(rep_cfg["fullyLegal"], rep_cfg)
        self.assertTrue(rep_cfg["castFree"], rep_cfg)
        self.assertFalse(rep_cfg["rolledBack"], rep_cfg)
        self.assertIn("structural:cfg_block_args", rep_cfg["appliedMorphisms"])
        self.assertGreaterEqual(rep_cfg["castsCancelled"], 3, rep_cfg)

        merged_vt = dict(host_cfg_vt)
        rhs_map = {"empty_to_alloc": (rhs_alloc, rhs_alloc_vt), "extract_to_load": (rhs_load, rhs_load_vt)}
        for loop_step, mname in enumerate(rep_cfg["appliedMorphisms"]):
            if mname in rhs_map:
                r_comp, r_vt = rhs_map[mname]
                r_ops = [v for o in r_comp["boundary"]["operands"] for v in o["vals"]]
                r_res = [v for r in r_comp["boundary"]["results"] for v in r["vals"]]
                pfx = f"%c{loop_step}_{mname}"
                for i, rv in enumerate(r_ops):
                    if rv in r_vt:
                        merged_vt.setdefault(f"{pfx}_sc_{i}", r_vt[rv])
                for j, rv in enumerate(r_res):
                    if rv in r_vt:
                        merged_vt.setdefault(f"{pfx}_tc_{j}", r_vt[rv])
        for entry in rep_cfg["convertedValues"]:
            if entry["origVal"] in merged_vt:
                merged_vt[entry["newVal"]] = tensor_to_memref_type(merged_vt[entry["origVal"]])

        mlir_cfg = composite_to_mlir_generic(rep_cfg["host"], merged_vt)
        self.assertNotIn("tensor.", mlir_cfg)
        self.assertNotIn("tensor<", mlir_cfg)
        self.assertNotIn("unrealized_conversion_cast", mlir_cfg)
        self.assertIn("cf.cond_br", mlir_cfg)
        self.assertIn("memref.alloc", mlir_cfg)
        self.assertIn("memref.load", mlir_cfg)
        with ir.Context():
            mod = ir.Module.parse(mlir_cfg)
            self.assertTrue(mod.operation.verify(), f"LLVM MLIR C++ rejected CFG IR:\n{mlir_cfg}")

        # (b) Transactional atomic rollback: full mode + convertSignature=False leaves boundary cast
        #     -> MUST roll back cleanly with rep["host"] == host_rb!
        host_rb, _ = parse_mlir_func(
            """
            module {
              func.func @rollback(%t: tensor<4xf32>, %idx: index) -> f32 {
                %v = tensor.extract %t[%idx] : tensor<4xf32>
                return %v : f32
              }
            }
            """,
            self.schemas,
        )
        rep_rb = self.kernel.dialect_convert(
            host_rb,
            {
                "mode": "full",
                "legalDialects": ["memref", "func"],
                "illegalDialects": ["tensor"],
                "convertSignature": False,
                "atomic": True,
            },
            [morphisms[1]],
            cast_schema,
        )
        self.assertFalse(rep_rb["converted"], rep_rb)
        self.assertFalse(rep_rb["fullyLegal"], rep_rb)
        self.assertTrue(rep_rb["rolledBack"], rep_rb)
        self.assertIn("builtin.unrealized_conversion_cast", rep_rb["remainingIllegalOps"])
        self.assertEqual(rep_rb["convertedValues"], [])
        self.assertEqual(
            rep_rb["host"]["body"]["blocks"][0]["nodes"][0]["schema"]["name"],
            "extract",
            "Atomic rollback must restore original untouched host IR",
        )
        self.assertEqual(
            len(rep_rb["host"]["body"]["blocks"][0]["nodes"]),
            len(host_rb["body"]["blocks"][0]["nodes"]),
        )

    def test_17_module_level_cross_function_signature_and_call_conversion(self) -> None:
        """Module-level cross-function signature & call-site co-conversion (`builtin.module`
        with `func.func @callee` + `func.func @caller` calling `@callee`), using ONLY leaf
        morphisms (`empty_to_alloc`, `extract_to_load`), verified by LLVM MLIR C++."""
        mod_comp, mod_vt = parse_mlir_module(
            """
            module {
              func.func @callee(%t: tensor<4xf32>, %idx: index) -> (tensor<4xf32>, f32) {
                %v = tensor.extract %t[%idx] : tensor<4xf32>
                return %t, %v : tensor<4xf32>, f32
              }
              func.func @caller(%i: index) -> f32 {
                %t0 = tensor.empty() : tensor<4xf32>
                %t1, %v1 = func.call @callee(%t0, %i) : (tensor<4xf32>, index) -> (tensor<4xf32>, f32)
                %v2 = tensor.extract %t1[%i] : tensor<4xf32>
                %sum = arith.addf %v1, %v2 : f32
                return %sum : f32
              }
            }
            """,
            self.schemas,
        )
        lhs_empty, _ = parse_mlir_func(
            "module { func.func @lhs() -> tensor<4xf32> { %t = tensor.empty() : tensor<4xf32>\n return %t : tensor<4xf32> } }",
            self.schemas,
        )
        rhs_alloc, rhs_alloc_vt = parse_mlir_func(
            "module { func.func @rhs() -> memref<4xf32> { %m = memref.alloc() : memref<4xf32>\n return %m : memref<4xf32> } }",
            self.schemas,
        )
        lhs_extract, _ = parse_mlir_func(
            "module { func.func @lhs(%t: tensor<4xf32>, %i: index) -> f32 { %v = tensor.extract %t[%i] : tensor<4xf32>\n return %v : f32 } }",
            self.schemas,
        )
        rhs_load, rhs_load_vt = parse_mlir_func(
            "module { func.func @rhs(%m: memref<4xf32>, %i: index) -> f32 { %v = memref.load %m[%i] : memref<4xf32>\n return %v : f32 } }",
            self.schemas,
        )
        morphisms = [
            {
                "name": "empty_to_alloc",
                "lhs": lhs_empty,
                "rhs": rhs_alloc,
                "boundary": {
                    "operandArities": [],
                    "resultArities": [1],
                    "changesTypes": True,
                    "resultCastMask": [True],
                    "targetResDomains": [tc_base("builtin", "memref")],
                    "allowedAddedEffects": ["alloc"],
                    "allowWeakerSpec": True,
                },
            },
            {
                "name": "extract_to_load",
                "lhs": lhs_extract,
                "rhs": rhs_load,
                "boundary": {
                    "operandArities": [1, 1],
                    "resultArities": [1],
                    "changesTypes": True,
                    "operandCastMask": [True, False],
                    "resultCastMask": [False],
                    "targetOpDomains": [tc_base("builtin", "memref"), tc_base("builtin", "index")],
                    "allowedAddedEffects": ["read"],
                    "allowWeakerSpec": True,
                },
            },
        ]
        rep = self.kernel.dialect_convert(
            mod_comp,
            {
                "mode": "full",
                "legalDialects": ["arith", "memref", "func"],
                "illegalDialects": ["tensor"],
                "typeConversions": [
                    {
                        "sourceDomain": tc_base("builtin", "tensor"),
                        "targetDomain": tc_base("builtin", "memref"),
                    }
                ],
                "convertSignature": True,
                "atomic": True,
            },
            morphisms,
            self.schemas["builtin.unrealized_conversion_cast"],
            max_steps=32,
        )
        self.assertTrue(rep["converted"], rep)
        self.assertTrue(rep["fullyLegal"], rep)
        self.assertTrue(rep["castFree"], rep)
        self.assertFalse(rep["rolledBack"], rep)
        self.assertIn("structural:module_sig", rep["appliedMorphisms"])
        self.assertEqual(rep["coConversion"]["callSiteVerdict"], "unknown")
        self.assertEqual(rep["contractVerdict"], "unknown")
        self.assertEqual(rep["remainingIllegalOps"], [])
        self.assertGreaterEqual(rep["castsCancelled"], 4, rep)

        merged_vt = dict(mod_vt)
        rhs_map = {"empty_to_alloc": (rhs_alloc, rhs_alloc_vt), "extract_to_load": (rhs_load, rhs_load_vt)}
        loop_step = 0
        for mname in rep["appliedMorphisms"]:
            if mname in ("structural:func_sig", "structural:module_sig"):
                continue
            if mname in rhs_map:
                r_comp, r_vt = rhs_map[mname]
                r_ops = [v for o in r_comp["boundary"]["operands"] for v in o["vals"]]
                r_res = [v for r in r_comp["boundary"]["results"] for v in r["vals"]]
                pfx = f"%c{loop_step}_{mname}"
                for i, rv in enumerate(r_ops):
                    if rv in r_vt:
                        merged_vt.setdefault(f"{pfx}_sc_{i}", r_vt[rv])
                for j, rv in enumerate(r_res):
                    if rv in r_vt:
                        merged_vt.setdefault(f"{pfx}_tc_{j}", r_vt[rv])
            loop_step += 1
        changed = True
        while changed:
            changed = False
            for entry in rep["convertedValues"]:
                if entry["newVal"] not in merged_vt and entry["origVal"] in merged_vt:
                    merged_vt[entry["newVal"]] = tensor_to_memref_type(merged_vt[entry["origVal"]])
                    changed = True

        mlir_mod = composite_to_mlir_generic(rep["host"], merged_vt)
        self.assertNotIn("tensor.", mlir_mod)
        self.assertNotIn("tensor<", mlir_mod)
        self.assertNotIn("unrealized_conversion_cast", mlir_mod)
        self.assertIn("func.call", mlir_mod)
        self.assertIn("function_type = (memref<4xf32>, index) -> (memref<4xf32>, f32)", mlir_mod)
        self.assertIn("(memref<4xf32>, index) -> (memref<4xf32>, f32)", mlir_mod)
        with ir.Context():
            mod = ir.Module.parse(mlir_mod)
            self.assertTrue(mod.operation.verify(), f"LLVM MLIR C++ rejected converted module:\n{mlir_mod}")

    def test_18_property_aware_prop_transforms_maptable_and_copy(self) -> None:
        """Declarative `PropTransform` (`mapTable` and `copy`) in pure Lean 4 `greedy-rewrite`:
        (a) Single `arith.cmpi` operand-commute rule maps `slt(2) -> sgt(4)` and `sle(3) -> sge(5)`
            via `mapTable`, while cleanly rejecting unmapped `ult(6)`!
        (b) `PropTransform.copy` forwards an arbitrary matched host property onto the RHS op,
            verified by real LLVM MLIR C++ `Operation.verify()`."""
        lhs_cmp, _ = parse_mlir_func(
            """
            module {
              func.func @lhs(%a: i32, %b: i32) -> i1 {
                %c = arith.cmpi slt, %a, %b : i32
                return %c : i1
              }
            }
            """,
            self.schemas,
        )
        rhs_cmp_swap, _ = parse_mlir_func(
            """
            module {
              func.func @rhs(%a: i32, %b: i32) -> i1 {
                %c = arith.cmpi sgt, %b, %a : i32
                return %c : i1
              }
            }
            """,
            self.schemas,
        )
        rule_flip = {
            "name": "flip_cmpi",
            "lhs": lhs_cmp,
            "rhs": rhs_cmp_swap,
            "propTransforms": [
                {
                    "kind": "mapTable",
                    "srcNodeIdx": 0,
                    "srcProp": "predicate",
                    "dstNodeIdx": 0,
                    "dstProp": "predicate",
                    "table": [
                        {"from": term_atom("int", value=2), "to": term_atom("int", value=4)},
                        {"from": term_atom("int", value=3), "to": term_atom("int", value=5)},
                    ],
                }
            ],
        }

        # (a1) Host with `sle` (predicate=3) -> rewrites to `sge` (predicate=5) with swapped operands!
        host_sle, host_sle_vt = parse_mlir_func(
            """
            module {
              func.func @cmp_sle(%x: i32, %y: i32) -> i1 {
                %c = arith.cmpi sle, %x, %y : i32
                return %c : i1
              }
            }
            """,
            self.schemas,
        )
        rep_sle = self.kernel.greedy_rewrite(host_sle, [rule_flip], enable_dce=False, max_steps=4)
        self.assertTrue(rep_sle["converged"], rep_sle)
        self.assertEqual(rep_sle["appliedRules"], ["flip_cmpi"], rep_sle)
        cmp_node = rep_sle["host"]["body"]["blocks"][0]["nodes"][0]
        pred_vals = [p["term"] for p in cmp_node["propTerms"] if p["name"] == "predicate"]
        self.assertEqual(pred_vals, [term_atom("int", value=5)], cmp_node["propTerms"])
        mlir_sle = composite_to_mlir_generic(rep_sle["host"], host_sle_vt)
        with ir.Context():
            mod = ir.Module.parse(mlir_sle)
            self.assertTrue(mod.operation.verify(), f"LLVM MLIR C++ rejected flipped cmpi:\n{mlir_sle}")
            self.assertIn("arith.cmpi sge, %arg1, %arg0", str(mod))

        # (a2) Host with `ult` (predicate=6, NOT in table) -> cleanly rejected (0 steps applied)!
        host_ult, _ = parse_mlir_func(
            """
            module {
              func.func @cmp_ult(%x: i32, %y: i32) -> i1 {
                %c = arith.cmpi ult, %x, %y : i32
                return %c : i1
              }
            }
            """,
            self.schemas,
        )
        rep_ult = self.kernel.greedy_rewrite(host_ult, [rule_flip], enable_dce=False, max_steps=4)
        self.assertEqual(rep_ult["stepsApplied"], 0, rep_ult)

        # (b) `PropTransform.copy`: eliminate dead add before cmpi while copying arbitrary `ne` (1) predicate
        lhs_add_cmp, _ = parse_mlir_func(
            """
            module {
              func.func @lhs(%a: i32, %b: i32) -> i1 {
                %dead = arith.addi %a, %b : i32
                %c = arith.cmpi eq, %a, %b : i32
                return %c : i1
              }
            }
            """,
            self.schemas,
        )
        rhs_cmp_only, _ = parse_mlir_func(
            """
            module {
              func.func @rhs(%a: i32, %b: i32) -> i1 {
                %c = arith.cmpi eq, %a, %b : i32
                return %c : i1
              }
            }
            """,
            self.schemas,
        )
        rule_copy = {
            "name": "drop_dead_keep_pred",
            "lhs": lhs_add_cmp,
            "rhs": rhs_cmp_only,
            "propTransforms": [
                {"kind": "copy", "srcNodeIdx": 1, "srcProp": "predicate", "dstNodeIdx": 0, "dstProp": "predicate"}
            ],
        }
        host_ne, host_ne_vt = parse_mlir_func(
            """
            module {
              func.func @cmp_ne(%x: i32, %y: i32) -> i1 {
                %d = arith.addi %x, %y : i32
                %c = arith.cmpi ne, %x, %y : i32
                return %c : i1
              }
            }
            """,
            self.schemas,
        )
        rep_ne = self.kernel.greedy_rewrite(host_ne, [rule_copy], enable_dce=False, max_steps=4)
        self.assertEqual(rep_ne["appliedRules"], ["drop_dead_keep_pred"], rep_ne)
        mlir_ne = composite_to_mlir_generic(rep_ne["host"], host_ne_vt)
        with ir.Context():
            mod = ir.Module.parse(mlir_ne)
            self.assertTrue(mod.operation.verify(), f"LLVM MLIR C++ rejected copied-prop IR:\n{mlir_ne}")
            self.assertIn("arith.cmpi ne, %arg0, %arg1", str(mod))
            self.assertNotIn("arith.addi", str(mod))

    def test_19_affine_map_composition_prop_transform(self) -> None:
        """L7 `PropTransform.composeAffine` (Theorem 21): fuses two chained `affine.apply`
        ops by composing their `AffineMapTerm` properties (`f ∘ g`) in pure Lean 4 and
        verifying the emitted fused MLIR with LLVM MLIR C++ `Operation.verify()`."""
        lhs_comp, _ = parse_mlir_func(
            """
            module {
              func.func @lhs(%x: index) -> index {
                %1 = affine.apply affine_map<(d0) -> (d0)>(%x)
                %2 = affine.apply affine_map<(d0) -> (d0)>(%1)
                return %2 : index
              }
            }
            """,
            self.schemas,
        )
        rhs_comp, _ = parse_mlir_func(
            """
            module {
              func.func @rhs(%x: index) -> index {
                %2 = affine.apply affine_map<(d0) -> (d0)>(%x)
                return %2 : index
              }
            }
            """,
            self.schemas,
        )
        rule_fuse = {
            "name": "fuse_affine_apply",
            "lhs": lhs_comp,
            "rhs": rhs_comp,
            "propTransforms": [
                {
                    "kind": "composeAffine",
                    "outerNodeIdx": 1,
                    "outerProp": "map",
                    "innerNodeIdx": 0,
                    "innerProp": "map",
                    "dstNodeIdx": 0,
                    "dstProp": "map",
                }
            ],
        }
        host_comp, host_vt = parse_mlir_func(
            """
            module {
              func.func @chain(%x: index) -> index {
                %1 = affine.apply affine_map<(d0) -> (d0 * 2 + 1)>(%x)
                %2 = affine.apply affine_map<(d0) -> (d0 + 3)>(%1)
                return %2 : index
              }
            }
            """,
            self.schemas,
        )
        rep = self.kernel.greedy_rewrite(host_comp, [rule_fuse], enable_dce=False, max_steps=4)
        self.assertEqual(rep["appliedRules"], ["fuse_affine_apply"], rep)
        self.assertTrue(rep["wfReport"]["wellFormed"], rep["wfReport"])
        mlir_out = composite_to_mlir_generic(rep["host"], host_vt)
        with ir.Context():
            mod = ir.Module.parse(mlir_out)
            self.assertTrue(mod.operation.verify(), f"LLVM MLIR C++ rejected fused affine IR:\n{mlir_out}")
            mod_str = str(mod)
            # Only one affine.apply remains, with composed map (d0 * 2 + 1) + 3 == d0 * 2 + 4
            self.assertEqual(mod_str.count("affine.apply"), 1, mod_str)
            self.assertIn("d0 * 2 + 4", mod_str)

    def test_20_one_to_n_complex_unpacking_module_and_calls(self) -> None:
        """True `1:N` type unpacking (`complex<f32> -> (f32, f32)`, Theorem 22) across a
        multi-function `builtin.module` (`@add_c` + `@caller` + `func.call @add_c`), with
        ZERO `func.*` morphisms, 0 remaining casts, and LLVM MLIR C++ `Operation.verify()`."""
        mod_src = """
        module {
          func.func @add_c(%a: complex<f32>, %b: complex<f32>) -> complex<f32> {
            %s = complex.add %a, %b : complex<f32>
            return %s : complex<f32>
          }
          func.func @caller(%x: complex<f32>, %y: complex<f32>) -> complex<f32> {
            %r = func.call @add_c(%x, %y) : (complex<f32>, complex<f32>) -> complex<f32>
            return %r : complex<f32>
          }
        }
        """
        host, host_vt = parse_mlir_module(mod_src, self.schemas, name="complex_mod")

        lhs_add, _ = parse_mlir_func(
            """
            module {
              func.func @lhs(%a: complex<f32>, %b: complex<f32>) -> complex<f32> {
                %s = complex.add %a, %b : complex<f32>
                return %s : complex<f32>
              }
            }
            """,
            self.schemas,
        )
        rhs_add, rhs_vt = parse_mlir_func(
            """
            module {
              func.func @rhs(%ar: f32, %ai: f32, %br: f32, %bi: f32) -> (f32, f32) {
                %sr = arith.addf %ar, %br : f32
                %si = arith.addf %ai, %bi : f32
                return %sr, %si : f32, f32
              }
            }
            """,
            self.schemas,
        )
        f32_tc = tc_base("builtin", "float")
        morph_add = {
            "name": "complex_add_to_arith",
            "lhs": lhs_add,
            "rhs": rhs_add,
            "boundary": {
                "operandArities": [2, 2],
                "resultArities": [2],
                "changesTypes": True,
                "operandCastMask": [True, True],
                "resultCastMask": [True],
            },
        }
        target = {
            "mode": "full",
            "legalDialects": ["arith", "func"],
            "illegalDialects": ["complex"],
            "typeConversions": [
                {
                    "sourceDomain": tc_base("builtin", "complex"),
                    "targetDomains": [f32_tc, f32_tc],
                }
            ],
            "convertSignature": True,
            "atomic": True,
        }
        cast_schema = self.schemas["builtin.unrealized_conversion_cast"]
        rep = self.kernel.dialect_convert(host, target, [morph_add], cast_schema, max_steps=32)
        self.assertTrue(rep["converted"], rep)
        self.assertTrue(rep["fullyLegal"], rep)
        self.assertTrue(rep["castFree"], rep)
        self.assertFalse(rep["rolledBack"], rep)
        self.assertIn("structural:module_sig", rep["appliedMorphisms"])
        self.assertIn("complex_add_to_arith", rep["appliedMorphisms"])
        self.assertTrue(rep["wfReport"]["wellFormed"], rep["wfReport"])

        # Populate unpacked f32 types for converted SSA values
        with ir.Context():
            f32_term = mlir_type_to_term(ir.F32Type.get())
        merged_vt = dict(host_vt)
        for entry in rep.get("convertedValues", []):
            merged_vt[entry["newVal"]] = f32_term
        for j in range(2):
            merged_vt[f"%c0_complex_add_to_arith_tc_{j}"] = f32_term
        for rv, rty in rhs_vt.items():
            bare = rv[1:] if rv.startswith("%") else rv
            merged_vt.setdefault(f"%c0_complex_add_to_arith_{bare}", rty)

        mlir_out = composite_to_mlir_generic(rep["host"], merged_vt)
        with ir.Context():
            mod = ir.Module.parse(mlir_out)
            self.assertTrue(mod.operation.verify(), f"LLVM MLIR C++ rejected 1:N unpacked module:\n{mlir_out}")
            mod_str = str(mod)
            self.assertNotIn("complex", mod_str)
            self.assertNotIn("unrealized_conversion_cast", mod_str)
            self.assertIn("call @add_c(%arg0, %arg1, %arg2, %arg3) : (f32, f32, f32, f32) -> (f32, f32)", mod_str)
            self.assertEqual(mod_str.count("arith.addf"), 2, mod_str)

    def test_module_conversion_respects_shadowing(self) -> None:
        host, types = parse_mlir_module("""
        module {
          func.func @f(%x: complex<f32>) -> complex<f32> { return %x : complex<f32> }
          module @nested {
            func.func @f(%x: i32) -> i32 { return %x : i32 }
            func.func @caller(%x: i32) -> i32 {
              %r = func.call @f(%x) : (i32) -> i32
              return %r : i32
            }
          }
        }
        """, self.schemas)
        f32 = tc_base("builtin", "float")
        rule = dict(sourceDomain=tc_base("builtin", "complex"), targetDomains=[f32, f32])
        target = dict(mode="full", legalDialects=["func", "builtin"], typeConversions=[rule],
                      convertSignature=True, atomic=True)
        rep = self.kernel.dialect_convert(host, target, [], self.schemas["builtin.unrealized_conversion_cast"])
        self.assertTrue(rep["converted"])
        self.assertIn("structural:module_sig", rep["appliedMorphisms"])
        with ir.Context():
            for entry in rep["convertedValues"]:
                types[entry["newVal"]] = mlir_type_to_term(ir.F32Type.get())
            mod = ir.Module.parse(composite_to_mlir_generic(rep["host"], types))
            self.assertTrue(mod.operation.verify())
            self.assertIn("-> (f32, f32)", str(mod))
            self.assertIn("call @f(%arg0) : (i32) -> i32", str(mod))

    def test_21_first_class_type_converter_tau_drives_checker_and_driver(self) -> None:
        """A single first-class `TypeConverterSpec` (`τ`) drives `checkGraphMorphism`,
        `runDialectConversion`, and cast materialization WITHOUT manually duplicating
        `operandArities`/`resultArities`/`operandCastMask`/`targetOpDomains`:
        - Positive: `complex<f32> ↦ (f32, f32)` specified ONCE on `target.typeConverter`
          certifies & lowers `complex.add` with omitted boundary arities to clean, cast-free MLIR;
        - Negative: a morphism whose RHS violates `τ`'s target domain or arity is rejected."""
        lhs_add, _ = parse_mlir_func(
            """
            module {
              func.func @lhs(%a: complex<f32>, %b: complex<f32>) -> complex<f32> {
                %s = complex.add %a, %b : complex<f32>
                return %s : complex<f32>
              }
            }
            """,
            self.schemas,
        )
        rhs_add, rhs_vt = parse_mlir_func(
            """
            module {
              func.func @rhs(%ar: f32, %ai: f32, %br: f32, %bi: f32) -> (f32, f32) {
                %sr = arith.addf %ar, %br : f32
                %si = arith.addf %ai, %bi : f32
                return %sr, %si : f32, f32
              }
            }
            """,
            self.schemas,
            preserve_concrete_types=True,
        )
        rhs_wrong_dom, _ = parse_mlir_func(
            """
            module {
              func.func @rhs_bad(%ar: i32, %ai: i32, %br: i32, %bi: i32) -> (i32, i32) {
                %sr = arith.addi %ar, %br : i32
                %si = arith.addi %ai, %bi : i32
                return %sr, %si : i32, i32
              }
            }
            """,
            self.schemas,
            preserve_concrete_types=True,
        )
        f32_tc = tc_base("builtin", "float")
        tau = {
            "rules": [
                {
                    "sourceDomain": tc_base("builtin", "complex"),
                    "targetDomains": [f32_tc, f32_tc],
                }
            ]
        }

        # (a) Direct `checkGraphMorphism` with `typeConverter = τ` and NO manual arities
        chk_ok = self.kernel.check_morphism(
            lhs_add, rhs_add, name="tau_derived_ok", type_converter=tau
        )
        self.assertTrue(chk_ok["valid"], chk_ok)

        # (b) Negative: RHS uses `i32` (`arith.addi`) while `τ` requires `float` -> REJECTED!
        chk_bad_dom = self.kernel.check_morphism(
            lhs_add, rhs_wrong_dom, name="tau_bad_dom", type_converter=tau
        )
        self.assertFalse(chk_bad_dom["valid"], chk_bad_dom)
        self.assertTrue(
            any(v["dimension"] == "target_domains" for v in chk_bad_dom["violations"]),
            chk_bad_dom,
        )

        # (c) Negative: manual arities `[1, 1]` contradict `τ` (`1:2`) -> REJECTED!
        chk_bad_arity = self.kernel.check_morphism(
            lhs_add, rhs_add, operand_arities=[1, 1], result_arities=[1],
            name="tau_bad_arity", type_converter=tau, changes_types=True,
        )
        self.assertFalse(chk_bad_arity["valid"], chk_bad_arity)
        self.assertTrue(
            any(v["dimension"] == "type_converter" for v in chk_bad_arity["violations"]),
            chk_bad_arity,
        )

        # (d) End-to-end `runDialectConversion`: `τ` declared ONCE on `target.typeConverter`,
        #     morphism omits manual boundary arities/masks/domains completely!
        host, host_vt = parse_mlir_func(
            """
            module {
              func.func @add_c(%a: complex<f32>, %b: complex<f32>) -> complex<f32> {
                %s = complex.add %a, %b : complex<f32>
                return %s : complex<f32>
              }
            }
            """,
            self.schemas,
        )
        target = {
            "mode": "full",
            "legalDialects": ["arith", "func"],
            "illegalDialects": ["complex"],
            "typeConverter": tau,
            "convertSignature": True,
            "atomic": True,
        }
        morph_no_boundary = {
            "name": "complex_add_by_tau",
            "lhs": lhs_add,
            "rhs": rhs_add,
        }
        cast_schema = self.schemas["builtin.unrealized_conversion_cast"]
        rep = self.kernel.dialect_convert(host, target, [morph_no_boundary], cast_schema, max_steps=16)
        self.assertTrue(rep["converted"], rep)
        self.assertTrue(rep["fullyLegal"], rep)
        self.assertTrue(rep["castFree"], rep)
        self.assertEqual(rep["rejectedMorphisms"], [])
        self.assertIn("complex_add_by_tau", rep["appliedMorphisms"])
        self.assertTrue(rep["wfReport"]["wellFormed"], rep["wfReport"])

        with ir.Context():
            f32_term = mlir_type_to_term(ir.F32Type.get())
        merged_vt = dict(host_vt)
        for entry in rep.get("convertedValues", []):
            merged_vt[entry["newVal"]] = f32_term
        for j in range(2):
            merged_vt[f"%c0_complex_add_by_tau_tc_{j}"] = f32_term
        for rv, rty in rhs_vt.items():
            bare = rv[1:] if rv.startswith("%") else rv
            merged_vt.setdefault(f"%c0_complex_add_by_tau_{bare}", rty)
        mlir_out = composite_to_mlir_generic(rep["host"], merged_vt)
        with ir.Context():
            mod = ir.Module.parse(mlir_out)
            self.assertTrue(mod.operation.verify(), mlir_out)
            self.assertNotIn("complex", str(mod))
            self.assertNotIn("unrealized_conversion_cast", str(mod))

    def test_22_wf_backtracking_and_honest_converged_flag(self) -> None:
        """WF failure MUST backtrack to remaining candidates and MUST NEVER report
        a false-positive `converged = True`:
        1. `runGreedyRewrites`: when candidate #1 matches an op inside a host whose
           resulting splice fails global WF (e.g. `HasParent` violation), the loop
           backtracks and applies candidate #2 instead of halting early!
        2. `runGreedyRewrites`: when ONLY a WF-failing candidate matches, `converged`
           MUST be `False` (never a false-positive fixed point!).
        3. `runDialectConversion`: when morphism #1 produces a WF-violating splice,
           the conversion loop backtracks and applies morphism #2 cleanly!"""
        # Build a custom parent-restricted op schema (`custom.only_in_foo`) whose
        # `HasParent = ["custom.foo"]` makes it WF-invalid inside a top-level function,
        # while having identical type signature & effects to `arith.addi`.
        import copy

        addi_schema = self.schemas["arith.addi"]
        bad_parent_schema = copy.deepcopy(addi_schema)
        bad_parent_schema["dialect"] = "custom"
        bad_parent_schema["name"] = "only_in_foo"
        bad_parent_schema["mechanisms"]["placement"]["hasParent"] = ["custom.foo"]
        # Strip `ods.trait:arith.addi:Elementwise` so LHS->RHS refinement passes cleanly
        bad_parent_schema["formula"]["opaques"] = []
        good_alt_schema = copy.deepcopy(bad_parent_schema)
        good_alt_schema["name"] = "good_add"
        good_alt_schema["mechanisms"]["placement"]["hasParent"] = None

        src_schema = copy.deepcopy(good_alt_schema)
        src_schema["name"] = "src_add"

        def mk_single_op_comp(
            op_schema: Dict[str, Any], name: str, enclosing_op: Optional[str] = None
        ) -> Dict[str, Any]:
            boundary: Dict[str, Any] = {
                "operands": [
                    {"slot": {"name": "a", "variadicity": "single", "rangeVar": "r_a", "elemVar": "e_a"}, "vals": ["%a"]},
                    {"slot": {"name": "b", "variadicity": "single", "rangeVar": "r_b", "elemVar": "e_b"}, "vals": ["%b"]},
                ],
                "results": [
                    {"slot": {"name": "c", "variadicity": "single", "rangeVar": "r_c", "elemVar": "e_c"}, "vals": ["%c"]},
                ],
                "isSymbolTable": False,
                "regionKind": "ssaCFG",
            }
            if enclosing_op is not None:
                boundary["enclosingOp"] = enclosing_op
            return {
                "dialect": "user",
                "name": name,
                "boundary": boundary,
                "body": {
                    "id": "r0",
                    "kind": "ssaCFG",
                    "blocks": [
                        {
                            "id": "bb0",
                            "args": ["%a", "%b"],
                            "nodes": [
                                {
                                    "id": "n0",
                                    "schema": op_schema,
                                    "operandVals": [["%a"], ["%b"]],
                                    "resultVals": [["%c"]],
                                    "propTerms": [],
                                    "regions": [],
                                    "successors": [],
                                    "discardableAttrs": [],
                                },
                                {
                                    "id": "n_ret",
                                    "schema": self.schemas["func.return"],
                                    "operandVals": [["%c"]],
                                    "resultVals": [],
                                    "propTerms": [],
                                    "regions": [],
                                    "successors": [],
                                    "discardableAttrs": [],
                                },
                            ],
                        }
                    ],
                },
            }

        host = mk_single_op_comp(src_schema, "host_fn", enclosing_op="func.func")
        lhs_src = mk_single_op_comp(src_schema, "lhs_src")
        rhs_bad_parent = mk_single_op_comp(bad_parent_schema, "rhs_bad_parent")
        rhs_good_alt = mk_single_op_comp(good_alt_schema, "rhs_good_alt")

        # (1) Only WF-failing rule matches -> MUST NOT claim `converged = True`!
        rep_stuck = self.kernel.greedy_rewrite(
            host,
            rules=[{"name": "bad_parent_rule", "lhs": lhs_src, "rhs": rhs_bad_parent}],
            enable_dce=False,
            max_steps=4,
        )
        self.assertEqual(rep_stuck["rejectedRules"], [], rep_stuck)
        self.assertEqual(rep_stuck["stepsApplied"], 0, rep_stuck)
        self.assertFalse(
            rep_stuck["converged"],
            f"Must NOT report converged=True when a match failed global WF: {rep_stuck}",
        )
        self.assertTrue(rep_stuck["wfReport"]["wellFormed"])

        # (2) WF-failing rule FIRST + valid rule SECOND -> MUST backtrack to rule #2 and converge!
        rep_bt = self.kernel.greedy_rewrite(
            host,
            rules=[
                {"name": "bad_parent_rule", "lhs": lhs_src, "rhs": rhs_bad_parent},
                {"name": "good_alt_rule", "lhs": lhs_src, "rhs": rhs_good_alt},
            ],
            enable_dce=False,
            max_steps=4,
        )
        self.assertEqual(rep_bt["rejectedRules"], [], rep_bt)
        self.assertEqual(rep_bt["appliedRules"], ["good_alt_rule"], rep_bt)
        self.assertTrue(rep_bt["converged"], rep_bt)
        self.assertTrue(rep_bt["wfReport"]["wellFormed"], rep_bt)

        # (3) `runDialectConversion`: WF-failing morphism FIRST + valid morphism SECOND -> backtracks!
        target = {
            "mode": "partial",
            "illegalOps": ["custom.src_add"],
            "legalOps": ["custom.good_add", "func.return"],
        }
        morphs = [
            {
                "name": "morph_bad_parent",
                "lhs": lhs_src,
                "rhs": rhs_bad_parent,
                "boundary": {"operandArities": [1, 1], "resultArities": [1]},
            },
            {
                "name": "morph_good_alt",
                "lhs": lhs_src,
                "rhs": rhs_good_alt,
                "boundary": {"operandArities": [1, 1], "resultArities": [1]},
            },
        ]
        cast_schema = self.schemas["builtin.unrealized_conversion_cast"]
        rep_conv = self.kernel.dialect_convert(host, target, morphs, cast_schema, max_steps=4)
        self.assertEqual(rep_conv["rejectedMorphisms"], [], rep_conv)
        self.assertTrue(rep_conv["converted"], rep_conv)
        self.assertTrue(rep_conv["fullyLegal"], rep_conv)
        self.assertEqual(rep_conv["appliedMorphisms"], ["morph_good_alt"], rep_conv)
        self.assertTrue(rep_conv["wfReport"]["wellFormed"], rep_conv)

    def test_cross_block_cast_redirects_and_fanout(self):
        for fanout in (False, True):
            args = "%y, %m : i8, index" if fanout else "%y : i8"
            params = "%z: i8, %n: index" if fanout else "%z: i8"
            src = f"""module {{ func.func @through(%x: i8) -> i8 {{
              %m = builtin.unrealized_conversion_cast %x : i8 to index
              cf.br ^next
            ^next:
              %y = builtin.unrealized_conversion_cast %m : index to i8
              cf.br ^end({args})
            ^end({params}):
              return %z : i8
            }} }}"""
            host, types = parse_mlir_func(src, self.schemas)
            entry, middle, _ = host["body"]["blocks"]
            x, y = entry["args"][0], middle["nodes"][0]["resultVals"][0][0]
            cast = self.schemas["builtin.unrealized_conversion_cast"]
            symbolic = self.kernel.dialect_convert(host, dict(mode="partial"), [], cast)
            self.assertEqual(symbolic["castsCancelled"], 0)
            rep = self.kernel.dialect_convert(host, dict(mode="partial"), [], cast, value_types=types)
            self.assertEqual(rep["castRedirects"], [dict(redirects=[[y, x]], verdict="accept")])
            self.assertEqual(rep["castFree"], not fanout)
            branch = rep["host"]["body"]["blocks"][1]["nodes"][-1]
            self.assertEqual(branch["operandVals"][0][0], x)
            self.assertEqual(branch["successors"][0]["args"], branch["operandVals"][0])
            with ir.Context():
                self.assertTrue(ir.Module.parse(composite_to_mlir_generic(rep["host"], types)).operation.verify())

    def test_23_cast_roundtrip_legality_prevents_mismatched_cancel(self) -> None:
        """Verifies `castRoundTripLegal`: a type-mismatched cast pair (`int -> index -> float`)
        must NOT be silently canceled, whereas a matching round-trip (`int -> index -> int`)
        IS canceled cleanly."""
        import copy

        cast_schema = copy.deepcopy(self.schemas["builtin.unrealized_conversion_cast"])
        ret_schema = copy.deepcopy(self.schemas["func.return"])

        def mk_typed_cast_schema(in_dom: dict, out_dom: dict) -> dict:
            s = copy.deepcopy(cast_schema)
            in_rvar = s["operands"][0]["rangeVar"]
            out_rvar = s["results"][0]["rangeVar"]
            extra = [
                {"kind": "rangeAt", "range": in_rvar, "index": {"kind": "const", "value": 0}, "var": "cast_in_0"},
                {"kind": "termSat", "var": "cast_in_0", "constraint": in_dom},
                {"kind": "rangeAt", "range": out_rvar, "index": {"kind": "const", "value": 0}, "var": "cast_out_0"},
                {"kind": "termSat", "var": "cast_out_0", "constraint": out_dom},
            ]
            s["formula"]["core"] = list(s["formula"]["core"]) + extra
            return s

        def mk_cast_chain_host(c1_in: dict, c1_out: dict, c2_in: dict, c2_out: dict) -> dict:
            return {
                "dialect": "func",
                "name": "cast_chain",
                "boundary": {
                    "operands": [{"slot": {"name": "a", "variadicity": "single", "rangeVar": "r_a", "elemVar": "a"}, "vals": ["%a"]}],
                    "results": [{"slot": {"name": "r", "variadicity": "single", "rangeVar": "r_r", "elemVar": "r"}, "vals": ["%c2"]}],
                    "properties": [],
                    "regions": [],
                    "successors": [],
                    "isSymbolTable": False,
                    "regionKind": "ssaCFG",
                    "enclosingOp": "func.func",
                },
                "body": {
                    "id": "entry",
                    "kind": "ssaCFG",
                    "blocks": [
                        {
                            "id": "bb0",
                            "args": ["%a"],
                            "nodes": [
                                {
                                    "id": "n_c1",
                                    "schema": mk_typed_cast_schema(c1_in, c1_out),
                                    "operandVals": [["%a"]],
                                    "resultVals": [["%c1"]],
                                    "propTerms": [],
                                    "regions": [],
                                    "successors": [],
                                    "discardableAttrs": [],
                                },
                                {
                                    "id": "n_c2",
                                    "schema": mk_typed_cast_schema(c2_in, c2_out),
                                    "operandVals": [["%c1"]],
                                    "resultVals": [["%c2"]],
                                    "propTerms": [],
                                    "regions": [],
                                    "successors": [],
                                    "discardableAttrs": [],
                                },
                                {
                                    "id": "n_ret",
                                    "schema": ret_schema,
                                    "operandVals": [["%c2"]],
                                    "resultVals": [],
                                    "propTerms": [],
                                    "regions": [],
                                    "successors": [],
                                    "discardableAttrs": [],
                                },
                            ],
                        }
                    ],
                },
            }

        target = {"mode": "partial", "legalDialects": ["func"], "illegalDialects": []}
        int_tc = tc_base("builtin", "int")
        idx_tc = tc_base("builtin", "index")
        flt_tc = tc_base("builtin", "float")

        # (1) Mismatched round-trip: int -> index -> float MUST NOT cancel!
        host_bad = mk_cast_chain_host(int_tc, idx_tc, idx_tc, flt_tc)
        rep_bad = self.kernel.dialect_convert(host_bad, target, [], cast_schema, max_steps=4)
        self.assertEqual(rep_bad["castsCancelled"], 0, rep_bad)
        self.assertFalse(rep_bad["castFree"], rep_bad)

        # (2) Valid round-trip: int -> index -> int MUST cancel both casts cleanly!
        host_ok = mk_cast_chain_host(int_tc, idx_tc, idx_tc, int_tc)
        rep_ok = self.kernel.dialect_convert(host_ok, target, [], cast_schema, max_steps=4)
        self.assertEqual(rep_ok["castsCancelled"], 1, rep_ok)
        # Equal type families alone cannot prove the widths agree.
        self.assertEqual(rep_ok["castRedirects"][0]["verdict"], "unknown")
        self.assertEqual(rep_ok["pathVerdict"], "unknown")
        self.assertTrue(rep_ok["castFree"], rep_ok)
        self.assertTrue(rep_ok["wfReport"]["wellFormed"], rep_ok)

        # (3) Three-valued `legalityVerdict`: partial mode with unlisted op -> `unknown`,
        #     full mode with all ops legal -> `accept`, illegal op -> `reject`.
        self.assertEqual(rep_ok["legalityVerdict"], "accept", rep_ok)
        self.assertEqual(rep_bad["legalityVerdict"], "unknown", rep_bad)
        rep_full_rej = self.kernel.dialect_convert(
            host_bad,
            {"mode": "full", "legalDialects": ["func"], "illegalDialects": []},
            [],
            cast_schema,
            max_steps=4,
        )
        self.assertEqual(rep_full_rej["legalityVerdict"], "reject", rep_full_rej)
        self.assertFalse(rep_full_rej["converted"], rep_full_rej)

        # (4) Unified three-valued `coConversion` report is surfaced on DialectConversionReport
        self.assertIn("coConversion", rep_ok)
        self.assertEqual(rep_ok["coConversion"]["verdict"], "accept", rep_ok["coConversion"])
        self.assertEqual(rep_ok["coConversion"]["callSiteVerdict"], "accept")
        self.assertEqual(rep_ok["coConversion"]["regionVerdict"], "accept")
        self.assertEqual(rep_ok["coConversion"]["successorVerdict"], "accept")

        # (5) Broken CFG successor arity (branch forwards 1 val to 0-arg target block) ->
        #     `coConversion.successorVerdict == "reject"` and overall `verdict == "reject"`!
        br_mlir = """
        module {
          func.func @cfg_ok(%a: i32) -> i32 {
            cf.br ^bb1(%a : i32)
          ^bb1(%x: i32):
            return %x : i32
          }
        }
        """
        cfg_host, cfg_vt = parse_mlir_func(br_mlir, self.schemas)
        rep_cfg_ok = self.kernel.dialect_convert(
            cfg_host,
            {"mode": "partial", "legalDialects": ["cf", "func"], "illegalDialects": []},
            [],
            cast_schema,
            max_steps=2,
            value_types=cfg_vt,
        )
        self.assertIn(rep_cfg_ok["coConversion"]["successorVerdict"], ("accept", "unknown"))
        self.assertNotEqual(rep_cfg_ok["coConversion"]["successorVerdict"], "reject")

        cfg_broken = copy.deepcopy(cfg_host)
        cfg_broken["body"]["blocks"][1]["args"] = []  # drop target block arg -> arity mismatch!
        rep_cfg_bad = self.kernel.dialect_convert(
            cfg_broken,
            {"mode": "partial", "legalDialects": ["cf", "func"], "illegalDialects": []},
            [],
            cast_schema,
            max_steps=2,
            value_types=cfg_vt,
        )
        self.assertEqual(rep_cfg_bad["coConversion"]["successorVerdict"], "reject")
        self.assertEqual(rep_cfg_bad["coConversion"]["verdict"], "reject")


if __name__ == "__main__":
    unittest.main()
