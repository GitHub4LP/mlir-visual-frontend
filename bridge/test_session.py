"""End-to-end tests for the thin declarative `EssenceSession` facade & CLI,
plus Family 7 high-level OpInterface synthesis (`isBufferizable`,
`isDestinationStyle`, `isInferShapedType`) in pure Lean 4 `deriveComposite`.
"""

from __future__ import annotations

import io
import json
import os
import tempfile
import unittest
from contextlib import redirect_stdout
from pathlib import Path

from essence_session import EssenceSession, _cli_main, tensor_to_memref_type
from mlir_ir_bridge import composite_to_mlir_generic, parse_mlir_with_status
from ods_to_essence import (
    audit_schema_import,
    load_upstream_dialects,
    tc_base,
    tc_eq_const,
    tc_param,
    term_atom,
    term_float,
    term_int,
)


class TestEssenceSession(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.session = EssenceSession(
            dialects=("builtin", "arith", "memref", "scf", "func", "cf")
        )

    def test_01_derive_synthesizes_family7_interfaces(self) -> None:
        """Lean 4 `deriveComposite` synthesizes `isBufferizable`, `isDestinationStyle`,
        and `isInferShapedType` with machine-checked soundness theorems."""
        # The first input determines the result. The tail may have a more precise shape.
        rep_fma = self.session.derive(
            """
            module {
              func.func @fma(%a: i32, %b: i32, %c: i32) -> i32 {
                %p = arith.muli %a, %b : i32
                %s = arith.addi %p, %c : i32
                return %s : i32
              }
            }
            """
        )
        self.assertTrue(rep_fma["wellFormed"], rep_fma)
        self.assertFalse(rep_fma["unsat"], rep_fma)
        ifaces_fma = rep_fma["schema"]["mechanisms"]["interfaces"]
        self.assertTrue(ifaces_fma["isBufferizable"], ifaces_fma)
        self.assertFalse(ifaces_fma["isDestinationStyle"])
        self.assertFalse(ifaces_fma["derivedFacts"]["trailingTypesEqual"])
        self.assertTrue(ifaces_fma["isInferShapedType"], ifaces_fma)

        # (b) Local non-escaping buffer alloc+store+load: netEffects == [] -> isBufferizable=True!
        rep_local = self.session.derive(
            """
            module {
              func.func @local_buf(%a: i32, %b: i32) -> i32 {
                %s = arith.addi %a, %b : i32
                %buf = memref.alloc() : memref<i32>
                memref.store %s, %buf[] : memref<i32>
                %v = memref.load %buf[] : memref<i32>
                return %v : i32
              }
            }
            """
        )
        self.assertTrue(rep_local["wellFormed"], rep_local)
        self.assertTrue(rep_local["schema"]["mechanisms"]["interfaces"]["isBufferizable"])

        # (c) Escaping external memref.store -> netEffects non-empty -> isBufferizable=False!
        rep_store = self.session.derive(
            """
            module {
              func.func @ext_store(%v: i32, %m: memref<i32>) -> i32 {
                memref.store %v, %m[] : memref<i32>
                return %v : i32
              }
            }
            """
        )
        self.assertTrue(rep_store["wellFormed"], rep_store)
        self.assertFalse(rep_store["schema"]["mechanisms"]["interfaces"]["isBufferizable"])

        # (d) `arith.cmpi` returns `i1` from `(i32, i32)` -> tail operand type != result type -> isDestinationStyle=False!
        rep_cmp = self.session.derive(
            """
            module {
              func.func @cmp(%a: i32, %b: i32) -> i1 {
                %c = arith.cmpi eq, %a, %b : i32
                return %c : i1
              }
            }
            """
        )
        self.assertTrue(rep_cmp["wellFormed"], rep_cmp)
        self.assertFalse(rep_cmp["schema"]["mechanisms"]["interfaces"]["isDestinationStyle"])

    def test_02_define_op_can_connect_and_inline_to_mlir(self) -> None:
        """`EssenceSession.define_op` + `can_connect` + `inline_to_mlir` (verified by MLIR C++)."""
        sess = EssenceSession(dialects=("builtin", "arith", "memref", "scf", "func", "cf"))
        od = sess.define_op(
            """
            module {
              func.func @fma(%a: i32, %b: i32, %c: i32) -> i32 {
                %p = arith.muli %a, %b : i32
                %s = arith.addi %p, %c : i32
                return %s : i32
              }
            }
            """,
            dialect="custom",
        )
        self.assertEqual(od.schema["dialect"], "custom")
        self.assertTrue(od.schema["mechanisms"]["interfaces"]["isBufferizable"])
        self.assertTrue(sess.can_connect("arith.addi", 0, "custom.fma", 0)["connectable"])
        self.assertFalse(sess.can_connect("arith.addf", 0, "custom.fma", 0)["connectable"])

        # Build a caller using custom.fma and inline it down to MLIR C++-verified IR
        caller = {
            "dialect": "custom",
            "name": "caller",
            "boundary": {
                "operands": [
                    {"slot": {"name": "x", "variadicity": "single", "rangeVar": "r_x", "elemVar": "x"}, "vals": ["%x"]},
                    {"slot": {"name": "y", "variadicity": "single", "rangeVar": "r_y", "elemVar": "y"}, "vals": ["%y"]},
                    {"slot": {"name": "z", "variadicity": "single", "rangeVar": "r_z", "elemVar": "z"}, "vals": ["%z"]},
                ],
                "results": [
                    {"slot": {"name": "out", "variadicity": "single", "rangeVar": "r_out", "elemVar": "out"}, "vals": ["%out"]},
                ],
                "regionKind": "ssaCFG",
            },
            "body": {
                "id": "b0",
                "kind": "ssaCFG",
                "blocks": [{
                    "id": "bb0",
                    "args": ["%x", "%y", "%z"],
                    "nodes": [
                        {
                            "id": "call_fma",
                            "schema": od.schema,
                            "operandVals": [["%x"], ["%y"], ["%z"]],
                            "resultVals": [["%out"]],
                            "propTerms": [],
                            "regions": [],
                            "successors": [],
                            "discardableAttrs": [],
                        },
                        {
                            "id": "ret",
                            "schema": sess.library.get("func.return").schema,
                            "operandVals": [["%out"]],
                            "resultVals": [],
                            "propTerms": [],
                            "regions": [],
                            "successors": [],
                            "discardableAttrs": [],
                        },
                    ],
                }],
            },
        }
        i32 = term_int(32)
        mlir_out = sess.inline_to_mlir(
            caller,
            {"%x": i32, "%y": i32, "%z": i32, "%out": i32},
            verify_cpp=True,
        )
        self.assertIn("arith.muli", mlir_out)
        self.assertIn("arith.addi", mlir_out)

    def test_conversion_preserves_the_requested_signature(self):
        target = dict(mode="partial", legalDialects=["func", "builtin"])
        for width in (8, 16):
            src = f"""module {{ func.func @f(%x: i8) -> i{width} {{
              %m = builtin.unrealized_conversion_cast %x : i8 to index
              %r = builtin.unrealized_conversion_cast %m : index to i{width}
              return %r : i{width}
            }} }}"""
            out, rep = self.session.convert(src, target, [])
            self.assertIn(f"function_type = (i8) -> (i{width})", out)
            self.assertEqual(rep["castsCancelled"], int(width == 8))
            self.assertEqual(rep["castFree"], width == 8)
            if width == 8:
                self.assertEqual(rep["castRedirects"][0]["verdict"], "accept")

    def test_created_and_private_values_use_the_actual_splice(self):
        lhs = """module { func.func @src(%a: i32, %b: i32) -> i32 {
          %v = arith.muli %a, %b : i32
          return %v : i32
        }}"""
        rhs = """module { func.func @dst(%a: i32, %c: i1, %b: i32) -> (i32, i32) {
          %s = arith.select %c, %a, %b : i32
          %p = arith.addi %a, %s : i32
          %v = arith.addi %p, %a : i32
          return %s, %v : i32, i32
        }}"""
        rule = dict(name="grow", lhs=lhs, rhs=rhs, createdOperands=[1], createdResults=[0],
                    operandArities=[1, 1], resultArities=[1])
        target = dict(mode="partial", legalDialects=["func", "arith"], illegalOps=["arith.muli"])
        out, rep = self.session.convert(lhs, target, [rule])
        self.assertEqual((rep["status"], rep["pathVerdict"]), ("castResidue", "unknown"))
        self.assertIn("() -> (i1)", out)
        create, select, private, _, _ = rep["host"]["body"]["blocks"][0]["nodes"]
        generated = dict(rep["generatedTypes"])
        for n, width in ((create, 1), (select, 32), (private, 32)):
            self.assertEqual(generated[n["resultVals"][0][0]], term_int(width))
        out, rep = self.session.convert(lhs, dict(target, mode="full", atomic=True), [rule])
        self.assertIsNone(out)
        self.assertTrue(rep["rolledBack"])
        self.assertEqual(rep["generatedTypes"], [])

    def test_signature_providers_after_each_cancellation(self):
        src = "module { func.func @f(%x: i8, %y: index) -> (i8, index, i8) { return %x, %y, %x : i8, index, i8 } }"
        rule = dict(sourceDomain=tc_eq_const(term_int(8)),
                    targetDomains=[tc_eq_const(term_int(i)) for i in (16, 32)])
        target = dict(mode="full", convertSignature=True, legalDialects=["func", "builtin"],
                      typeConversions=[rule])
        for steps in range(3):
            out, rep = self.session.convert(src, target, [], max_steps=steps)
            self.assertIsNotNone(out)
            self.assertEqual(rep["signatureVerdict"], "accept")
            self.assertEqual(rep["castsCancelled"], steps)
            entries = rep["convertedValues"]
            args, first, second = [e["newVal"] for e in entries[:2]], entries[2:4], entries[4:]
            providers = [args if i < steps else [e["newVal"] for e in group]
                         for i, group in enumerate((first, second))]
            self.assertEqual([e["finalVal"] for e in entries], args + providers[0] + providers[1])
            block = rep["host"]["body"]["blocks"][0]
            expected = providers[0] + [block["args"][-1]] + providers[1]
            self.assertEqual(block["nodes"][-1]["operandVals"], [expected])
            self.assertEqual([s["vals"][0] for s in rep["host"]["boundary"]["results"]], expected)

        out, rep = self.session.convert(src, dict(target, atomic=True, legalDialects=["func"]), [], max_steps=1)
        self.assertIsNone(out)
        self.assertTrue(rep["rolledBack"])
        self.assertEqual(rep["castsCancelled"], 1)
        self.assertEqual(rep["convertedValues"], [])
        self.assertEqual(rep["generatedTypes"], [])

    def test_ordered_structural_transfers(self):
        src = "module { func.func @f(%x: i8) -> (i8, i8) { return %x, %x : i8, i8 } }"
        rule = dict(sourceDomain=tc_eq_const(term_int(8)),
                    targetDomains=[tc_eq_const(term_int(i)) for i in (16, 32)])
        target = dict(mode="full", convertSignature=True, legalDialects=["func"], typeConversions=[rule])
        out, rep = self.session.convert(src, target, [], type_map=lambda _: [term_int(16), term_int(32)])
        self.assertEqual([e["position"] for e in rep["convertedValues"]], [0, 1] * 3)
        self.assertEqual([e["verdict"] for e in rep["castRedirects"]], ["accept", "accept"])
        self.assertIn("function_type = (i16, i32) -> (i16, i32, i16, i32)", out)
        self.assertEqual(self.session.convert(src, target, [])[0], out)
        with self.assertRaisesRegex(ValueError, "expected 2"):
            self.session.convert(src, target, [], type_map=lambda _: term_int(16))
        out, bad = self.session.convert(src, dict(target, atomic=True), [],
                                        type_map=lambda _: [term_int(32), term_int(16)])
        self.assertIsNone(out)
        self.assertTrue(bad["rolledBack"])
        self.assertEqual(bad["contractVerdict"], "reject")
        rule["targetDomains"] = [tc_base("builtin", "int")] * 2
        with self.assertRaisesRegex(ValueError, "missing concrete type"):
            self.session.convert(src, target, [])

    def test_03_rewrite_and_convert_end_to_end_cpp_verified(self) -> None:
        """`EssenceSession.rewrite` and `EssenceSession.convert` run Lean 4 executable
        engines and pass LLVM MLIR C++ `Operation.verify()`."""
        lhs_buf = """
        module {
          func.func @lhs(%a: i32, %b: i32) -> i32 {
            %s = arith.addi %a, %b : i32
            %buf = memref.alloc() : memref<i32>
            memref.store %s, %buf[] : memref<i32>
            %v = memref.load %buf[] : memref<i32>
            return %v : i32
          }
        }
        """
        rhs_pure = """
        module {
          func.func @rhs(%a: i32, %b: i32) -> i32 {
            %s = arith.addi %a, %b : i32
            return %s : i32
          }
        }
        """
        host_rw = """
        module {
          func.func @host(%a: i32, %b: i32) -> i32 {
            %dead = arith.muli %a, %b : i32
            %s = arith.addi %a, %b : i32
            %buf = memref.alloc() : memref<i32>
            memref.store %s, %buf[] : memref<i32>
            %v = memref.load %buf[] : memref<i32>
            return %v : i32
          }
        }
        """
        self.assertTrue(self.session.check_rewrite(lhs_buf, rhs_pure)["valid"])
        rw_mlir, rw_rep = self.session.rewrite(
            host_rw,
            [("elim_buf", lhs_buf, rhs_pure)],
            enable_dce=True,
            verify_cpp=True,
        )
        self.assertTrue(rw_rep["converged"], rw_rep)
        self.assertIn("elim_buf", rw_rep["appliedRules"])
        self.assertNotIn("memref.alloc", rw_mlir)
        self.assertNotIn("arith.muli", rw_mlir)

        # Dialect conversion: arith.subi -> arith.addi
        lhs_sub = "module { func.func @lhs(%a: i32, %b: i32) -> i32 { %r = arith.subi %a, %b : i32\n return %r : i32 } }"
        rhs_add = "module { func.func @rhs(%a: i32, %b: i32) -> i32 { %r = arith.addi %a, %b : i32\n return %r : i32 } }"
        host_conv = "module { func.func @f(%a: i32, %b: i32) -> i32 { %r = arith.subi %a, %b : i32\n return %r : i32 } }"
        conv_mlir, conv_rep = self.session.convert(
            host_conv,
            target={"illegalOps": ["arith.subi"], "legalDialects": ["arith", "func"]},
            morphisms=[("sub_to_add", lhs_sub, rhs_add, [1, 1], [1])],
            verify_cpp=True,
        )
        self.assertTrue(conv_rep["fullyLegal"], conv_rep)
        self.assertTrue(conv_rep["castFree"], conv_rep)
        self.assertIsNotNone(conv_mlir)
        assert conv_mlir is not None
        self.assertNotIn("arith.subi", conv_mlir)
        self.assertIn("arith.addi", conv_mlir)

    def test_04_cli_derive_and_check_wf(self) -> None:
        """CLI subcommands `derive` and `check-wf` execute cleanly and output JSON."""
        sample = """
        module {
          func.func @add2(%a: i32, %b: i32) -> i32 {
            %s = arith.addi %a, %b : i32
            return %s : i32
          }
        }
        """
        with tempfile.TemporaryDirectory() as td:
            p = Path(td) / "sample.mlir"
            p.write_text(sample, encoding="utf-8")

            buf_der = io.StringIO()
            with redirect_stdout(buf_der):
                rc_der = _cli_main(["derive", str(p)])
            self.assertEqual(rc_der, 0)
            der_json = json.loads(buf_der.getvalue())
            self.assertTrue(der_json["wellFormed"])
            self.assertTrue(der_json["schema"]["mechanisms"]["interfaces"]["isBufferizable"])

            buf_wf = io.StringIO()
            with redirect_stdout(buf_wf):
                rc_wf = _cli_main(["check-wf", str(p)])
            self.assertEqual(rc_wf, 0)
            wf_json = json.loads(buf_wf.getvalue())
            self.assertTrue(wf_json["wellFormed"])

    def test_05_session_nested_region_rewrite_and_expanded_ods_checks(self) -> None:
        """`EssenceSession.rewrite` simplifies nested-region `scf.if` (verified by MLIR C++),
        and expanded generic ODS compilation catches shape/element/container mismatches across
        `arith.cmpi`, `vector`, and `tosa`."""
        lhs_if = """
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
        """
        rhs_flat = """
        module {
          func.func @rhs(%c: i1, %a: i32, %b: i32) -> i32 {
            %r = arith.addi %a, %b : i32
            return %r : i32
          }
        }
        """
        host_if = """
        module {
          func.func @host(%c: i1, %x: i32, %y: i32) -> i32 {
            %r = scf.if %c -> (i32) {
              %p = arith.addi %x, %y : i32
              scf.yield %p : i32
            } else {
              %q = arith.addi %x, %y : i32
              scf.yield %q : i32
            }
            return %r : i32
          }
        }
        """
        out_mlir, rep = self.session.rewrite(
            host_if,
            [("fold_if", lhs_if, rhs_flat)],
            enable_dce=False,
            verify_cpp=True,
        )
        self.assertTrue(rep["converged"], rep)
        self.assertIn("fold_if", rep["appliedRules"])
        self.assertNotIn("scf.if", out_mlir)
        self.assertIn("arith.addi", out_mlir)

        # Expanded ODS precision checks across vector, tosa, and arith.cmpi getI1SameShape
        sess_ext = EssenceSession(dialects=("builtin", "arith", "memref", "vector", "tosa", "func"))
        # (a) TOSA op rejects non-tensor input (memref.alloc -> tosa.add) as unsat!
        self.assertFalse(sess_ext.can_connect("memref.alloc", 0, "tosa.add", 0)["connectable"])
        # (b) vector.broadcast element-type coupling (`getElementTypeOrSelf`):
        #     valid f32 -> vector<4xf32> is sat, while mismatched f32 -> vector<4xi32> is caught as unsat by Lean 4!
        valid_vec_src = """
        module {
          func.func @ok_bcast(%x: f32) -> vector<4xf32> {
            %v = vector.broadcast %x : f32 to vector<4xf32>
            return %v : vector<4xf32>
          }
        }
        """
        ok_vec_rep = sess_ext.derive(valid_vec_src, preserve_concrete_types=True)
        self.assertFalse(ok_vec_rep["unsat"], ok_vec_rep)
        from mlir_ir_bridge import parse_mlir_func, mlir_type_to_term
        from mlir import ir
        def _override_ret_pin(comp: dict, new_ty_term: dict) -> None:
            for n in comp["body"]["blocks"][0]["nodes"]:
                if n["id"] == "n_concrete_pins":
                    n["schema"]["formula"]["core"][-1]["constraint"] = {
                        "kind": "eqConst",
                        "term": new_ty_term,
                    }

        bad_vec_comp, _ = parse_mlir_func(valid_vec_src, sess_ext.native_schemas, preserve_concrete_types=True)
        with ir.Context():
            bad_vec_ty = mlir_type_to_term(ir.Type.parse("vector<4xi32>"))
        _override_ret_pin(bad_vec_comp, bad_vec_ty)
        bad_vec_rep = sess_ext.kernel.derive(bad_vec_comp)
        self.assertTrue(bad_vec_rep["unsat"], bad_vec_rep)

        # (c) arith.cmpi `getI1SameShape`: valid tensor<4xi32> -> tensor<4xi1> is sat,
        #     while mismatched tensor<4xi32> -> tensor<8xi1> is caught as unsat by Lean 4!
        valid_cmp_src = """
        module {
          func.func @ok_cmp(%a: tensor<4xi32>, %b: tensor<4xi32>) -> tensor<4xi1> {
            %c = arith.cmpi eq, %a, %b : tensor<4xi32>
            return %c : tensor<4xi1>
          }
        }
        """
        ok_cmp_rep = sess_ext.derive(valid_cmp_src, preserve_concrete_types=True)
        self.assertFalse(ok_cmp_rep["unsat"], ok_cmp_rep)
        bad_cmp_comp, _ = parse_mlir_func(valid_cmp_src, sess_ext.native_schemas, preserve_concrete_types=True)
        with ir.Context():
            bad_cmp_ty = mlir_type_to_term(ir.Type.parse("tensor<8xi1>"))
        _override_ret_pin(bad_cmp_comp, bad_cmp_ty)
        bad_cmp_rep = sess_ext.kernel.derive(bad_cmp_comp)
        self.assertTrue(bad_cmp_rep["unsat"], bad_cmp_rep)

    def test_06_session_tensor_to_memref_and_expanded_ods_preds(self) -> None:
        """Exercises `EssenceSession.convert` rich dict morphisms (full `tensor -> memref`
        bufferization with `DynamicallyLegal` `scf.if` + partial cast-preserving conversion,
        both verified by real LLVM MLIR C++ `Operation.verify()`), plus expanded generic
        ODS `PredOpTrait` precision across `arith.extsi`, `vector.contract`, and `linalg.softmax`."""
        sess_buf = EssenceSession(
            dialects=("builtin", "arith", "tensor", "memref", "scf", "func", "vector", "linalg")
        )

        # (a) Full tensor -> memref bufferization via `EssenceSession.convert`
        host_buf = """
        module {
          func.func @buf_session(%cond: i1, %a: i32, %b: i32, %idx: index) -> (i32, f32) {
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
        morphs = [
            {
                "name": "empty_to_alloc",
                "lhs": """
                module {
                  func.func @lhs() -> tensor<4xf32> {
                    %t = tensor.empty() : tensor<4xf32>
                    return %t : tensor<4xf32>
                  }
                }
                """,
                "rhs": """
                module {
                  func.func @rhs() -> memref<4xf32> {
                    %m = memref.alloc() : memref<4xf32>
                    return %m : memref<4xf32>
                  }
                }
                """,
                "operandArities": [],
                "resultArities": [1],
                "changesTypes": True,
                "resultCastMask": [True],
                "targetResDomains": [tc_base("builtin", "memref")],
                "allowedAddedEffects": ["alloc"],
                "allowWeakerSpec": True,
            },
            {
                "name": "if_tensor_to_memref",
                "lhs": """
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
                "rhs": """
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
                "operandArities": [1, 1, 1],
                "resultArities": [1],
                "changesTypes": True,
                "operandCastMask": [False, True, True],
                "resultCastMask": [True],
            },
            {
                "name": "extract_to_load",
                "lhs": """
                module {
                  func.func @lhs(%t: tensor<4xf32>, %i: index) -> f32 {
                    %v = tensor.extract %t[%i] : tensor<4xf32>
                    return %v : f32
                  }
                }
                """,
                "rhs": """
                module {
                  func.func @rhs(%m: memref<4xf32>, %i: index) -> f32 {
                    %v = memref.load %m[%i] : memref<4xf32>
                    return %v : f32
                  }
                }
                """,
                "operandArities": [1, 1],
                "resultArities": [1],
                "changesTypes": True,
                "operandCastMask": [True, False],
                "resultCastMask": [False],
                "targetOpDomains": [tc_base("builtin", "memref"), tc_base("builtin", "index")],
                "allowedAddedEffects": ["read"],
                "allowWeakerSpec": True,
            },
        ]
        target_full = {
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
        full_mlir, full_rep = sess_buf.convert(host_buf, target_full, morphs, verify_cpp=True)
        self.assertIsNotNone(full_mlir)
        self.assertTrue(full_rep["converted"], full_rep)
        self.assertTrue(full_rep["fullyLegal"], full_rep)
        self.assertTrue(full_rep["castFree"], full_rep)
        self.assertNotIn("tensor.", full_mlir)
        self.assertNotIn("unrealized_conversion_cast", full_mlir)
        self.assertIn("memref.alloc", full_mlir)
        self.assertIn("memref.load", full_mlir)

        # (b) Partial conversion via `EssenceSession.convert` (preserves boundary cast & passes C++ verify)
        host_partial = """
        module {
          func.func @part_session(%t: tensor<4xf32>, %i: index) -> f32 {
            %v = tensor.extract %t[%i] : tensor<4xf32>
            return %v : f32
          }
        }
        """
        part_mlir, part_rep = sess_buf.convert(
            host_partial,
            {"mode": "partial", "legalDialects": ["memref", "func"], "illegalDialects": ["tensor"]},
            [morphs[2]],
            verify_cpp=True,
        )
        self.assertIsNotNone(part_mlir)
        self.assertTrue(part_rep["converted"], part_rep)
        self.assertFalse(part_rep["castFree"], part_rep)
        self.assertIn("builtin.unrealized_conversion_cast", part_mlir)
        self.assertIn("memref.load", part_mlir)

        # (c) Expanded generic ODS `PredOpTrait` precision checks
        from mlir import ir
        from mlir_ir_bridge import mlir_type_to_term, parse_mlir_func

        def _override_pin(comp: dict, idx: int, new_ty_term: dict) -> None:
            for n in comp["body"]["blocks"][0]["nodes"]:
                if n["id"] == "n_concrete_pins":
                    n["schema"]["formula"]["core"][idx]["constraint"] = {
                        "kind": "eqConst",
                        "term": new_ty_term,
                    }

        # (c1) `arith.extsi` (`SameInputOutputTensorDims`):
        #      tensor<4xi16> -> tensor<4xi32> and tensor<?xi16> -> tensor<?xi32> are SAT,
        #      while tensor<4xi16> -> tensor<?xi32> MUST be rejected as UNSAT!
        extsi_static = """
        module {
          func.func @ok_extsi(%x: tensor<4xi16>) -> tensor<4xi32> {
            %y = arith.extsi %x : tensor<4xi16> to tensor<4xi32>
            return %y : tensor<4xi32>
          }
        }
        """
        extsi_dyn = """
        module {
          func.func @ok_extsi_dyn(%x: tensor<?xi16>) -> tensor<?xi32> {
            %y = arith.extsi %x : tensor<?xi16> to tensor<?xi32>
            return %y : tensor<?xi32>
          }
        }
        """
        self.assertFalse(sess_buf.derive(extsi_static, preserve_concrete_types=True)["unsat"])
        self.assertFalse(sess_buf.derive(extsi_dyn, preserve_concrete_types=True)["unsat"])
        bad_extsi_comp, _ = parse_mlir_func(
            extsi_static, sess_buf.native_schemas, preserve_concrete_types=True
        )
        with ir.Context():
            bad_extsi_ty = mlir_type_to_term(ir.Type.parse("tensor<?xi32>"))
        _override_pin(bad_extsi_comp, -1, bad_extsi_ty)
        bad_extsi_rep = sess_buf.kernel.derive(bad_extsi_comp)
        self.assertTrue(bad_extsi_rep["unsat"], bad_extsi_rep)

        # (c2) `vector.contract` (`SubstLeaves` + `And`):
        #      mismatched `rhs` element type (`vector<4xi32>` vs `vector<4xf32>`) -> UNSAT!
        ok_contract_src = """
        #map0 = affine_map<(d0) -> (d0)>
        #map1 = affine_map<(d0) -> ()>
        module {
          func.func @ok_contract(%lhs: vector<4xf32>, %rhs: vector<4xf32>, %acc: f32) -> f32 {
            %r = vector.contract {
              indexing_maps = [#map0, #map0, #map1],
              iterator_types = ["reduction"]
            } %lhs, %rhs, %acc : vector<4xf32>, vector<4xf32> into f32
            return %r : f32
          }
        }
        """
        self.assertFalse(sess_buf.derive(ok_contract_src, preserve_concrete_types=True)["unsat"])
        bad_contract_comp, _ = parse_mlir_func(
            ok_contract_src, sess_buf.native_schemas, preserve_concrete_types=True
        )
        with ir.Context():
            bad_rhs_ty = mlir_type_to_term(ir.Type.parse("vector<4xi32>"))
        _override_pin(bad_contract_comp, 1, bad_rhs_ty)
        bad_contract_rep = sess_buf.kernel.derive(bad_contract_comp)
        self.assertTrue(bad_contract_rep["unsat"], bad_contract_rep)

        # (c3) `linalg.softmax` (`SubstLeaves` + `And`):
        #      mismatched output element type (`tensor<4xf16>` vs `tensor<4xf32>`) -> UNSAT!
        ok_softmax_src = """
        module {
          func.func @ok_softmax(%in: tensor<4xf32>, %out: tensor<4xf32>) -> tensor<4xf32> {
            %r = linalg.softmax dimension(0) ins(%in : tensor<4xf32>) outs(%out : tensor<4xf32>) -> tensor<4xf32>
            return %r : tensor<4xf32>
          }
        }
        """
        self.assertFalse(sess_buf.derive(ok_softmax_src, preserve_concrete_types=True)["unsat"])
        bad_softmax_comp, _ = parse_mlir_func(
            ok_softmax_src, sess_buf.native_schemas, preserve_concrete_types=True
        )
        with ir.Context():
            bad_out_ty = mlir_type_to_term(ir.Type.parse("tensor<4xf16>"))
        _override_pin(bad_softmax_comp, 1, bad_out_ty)
        bad_softmax_rep = sess_buf.kernel.derive(bad_softmax_comp)
        self.assertTrue(bad_softmax_rep["unsat"], bad_softmax_rep)

    def test_07_session_signature_scf_for_cfg_and_atomic_rollback(self) -> None:
        """Exercises `EssenceSession.convert(..., type_map=tensor_to_memref_type)` end-to-end
        on (a) function signature + `scf.for` (`iter_args`) + nested `scf.if` bufferization,
        (b) multi-block CFG `cf.cond_br` block-arg bufferization, and (c) `atomic=True` rollback,
        with real LLVM MLIR C++ `Operation.verify()`."""
        sess = EssenceSession(dialects=("builtin", "arith", "tensor", "memref", "scf", "func", "cf"))
        leaf_morphs = [
            {
                "name": "empty_to_alloc",
                "lhs": "module { func.func @lhs() -> tensor<4xf32> { %t = tensor.empty() : tensor<4xf32>\n return %t : tensor<4xf32> } }",
                "rhs": "module { func.func @rhs() -> memref<4xf32> { %m = memref.alloc() : memref<4xf32>\n return %m : memref<4xf32> } }",
                "operandArities": [],
                "resultArities": [1],
                "changesTypes": True,
                "resultCastMask": [True],
                "targetResDomains": [tc_base("builtin", "memref")],
                "allowedAddedEffects": ["alloc"],
                "allowWeakerSpec": True,
            },
            {
                "name": "extract_to_load",
                "lhs": "module { func.func @lhs(%t: tensor<4xf32>, %i: index) -> f32 { %v = tensor.extract %t[%i] : tensor<4xf32>\n return %v : f32 } }",
                "rhs": "module { func.func @rhs(%m: memref<4xf32>, %i: index) -> f32 { %v = memref.load %m[%i] : memref<4xf32>\n return %v : f32 } }",
                "operandArities": [1, 1],
                "resultArities": [1],
                "changesTypes": True,
                "operandCastMask": [True, False],
                "resultCastMask": [False],
                "targetOpDomains": [tc_base("builtin", "memref"), tc_base("builtin", "index")],
                "allowedAddedEffects": ["read"],
                "allowWeakerSpec": True,
            },
        ]

        # (a) Function signature + scf.for iter_args + nested scf.if
        host_loop = """
        module {
          func.func @sess_loop(%lb: index, %ub: index, %step: index, %cond: i1,
                               %t0: tensor<4xf32>, %acc0: f32) -> (tensor<4xf32>, f32) {
            %rt, %rf = scf.for %iv = %lb to %ub step %step
                iter_args(%ct = %t0, %cf = %acc0) -> (tensor<4xf32>, f32) {
              %v = tensor.extract %ct[%iv] : tensor<4xf32>
              %nf = arith.addf %cf, %v : f32
              %nt = scf.if %cond -> (tensor<4xf32>) {
                scf.yield %ct : tensor<4xf32>
              } else {
                %e = tensor.empty() : tensor<4xf32>
                scf.yield %e : tensor<4xf32>
              }
              scf.yield %nt, %nf : tensor<4xf32>, f32
            }
            return %rt, %rf : tensor<4xf32>, f32
          }
        }
        """
        loop_mlir, loop_rep = sess.convert(
            host_loop,
            {
                "mode": "full",
                "legalDialects": ["arith", "memref", "func"],
                "illegalDialects": ["tensor"],
                "dynamicRules": [
                    {"dialect": "scf", "pred": {"kind": "forbidPortDomain", "domain": tc_base("builtin", "tensor")}},
                ],
                "typeConversions": [
                    {"sourceDomain": tc_base("builtin", "tensor"), "targetDomain": tc_base("builtin", "memref")},
                ],
                "convertSignature": True,
                "atomic": True,
            },
            leaf_morphs,
            max_steps=32,
            type_map=tensor_to_memref_type,
            verify_cpp=True,
        )
        self.assertIsNotNone(loop_mlir)
        assert loop_mlir is not None
        self.assertTrue(loop_rep["converted"], loop_rep)
        self.assertTrue(loop_rep["castFree"], loop_rep)
        self.assertFalse(loop_rep["rolledBack"], loop_rep)
        self.assertNotIn("tensor", loop_mlir)
        self.assertIn("function_type = (index, index, index, i1, memref<4xf32>, f32) -> (memref<4xf32>, f32)", loop_mlir)

        # (b) Multi-block CFG block-arg conversion
        host_cfg = """
        module {
          func.func @sess_cfg(%cond: i1, %idx: index) -> f32 {
            %t0 = tensor.empty() : tensor<4xf32>
            %t1 = tensor.empty() : tensor<4xf32>
            cf.cond_br %cond, ^bb1(%t0 : tensor<4xf32>), ^bb1(%t1 : tensor<4xf32>)
          ^bb1(%arg: tensor<4xf32>):
            %v = tensor.extract %arg[%idx] : tensor<4xf32>
            return %v : f32
          }
        }
        """
        cfg_mlir, cfg_rep = sess.convert(
            host_cfg,
            {
                "mode": "full",
                "legalDialects": ["memref", "func", "cf"],
                "illegalDialects": ["tensor"],
                "typeConversions": [
                    {"sourceDomain": tc_base("builtin", "tensor"), "targetDomain": tc_base("builtin", "memref")},
                ],
                "atomic": True,
            },
            leaf_morphs,
            max_steps=32,
            type_map=tensor_to_memref_type,
            verify_cpp=True,
        )
        self.assertIsNotNone(cfg_mlir)
        assert cfg_mlir is not None
        self.assertTrue(cfg_rep["converted"], cfg_rep)
        self.assertTrue(cfg_rep["castFree"], cfg_rep)
        self.assertNotIn("tensor", cfg_mlir)
        self.assertIn("cf.cond_br", cfg_mlir)

        # (c) Atomic rollback returns (None, rep) with rolledBack=True
        host_rb = """
        module {
          func.func @sess_rb(%t: tensor<4xf32>, %idx: index) -> f32 {
            %v = tensor.extract %t[%idx] : tensor<4xf32>
            return %v : f32
          }
        }
        """
        rb_mlir, rb_rep = sess.convert(
            host_rb,
            {
                "mode": "full",
                "legalDialects": ["memref", "func"],
                "illegalDialects": ["tensor"],
                "convertSignature": False,
                "atomic": True,
            },
            [leaf_morphs[1]],
            type_map=tensor_to_memref_type,
            verify_cpp=True,
        )
        self.assertIsNone(rb_mlir)
        self.assertFalse(rb_rep["converted"], rb_rep)
        self.assertTrue(rb_rep["rolledBack"], rb_rep)

    def test_08_session_module_conversion_and_prop_transforms(self) -> None:
        """End-to-end `EssenceSession.convert(..., is_module=True)` cross-function bufferization
        (`@callee` + `@caller` + `func.call`) and `EssenceSession.rewrite` with `PropTransform`,
        both verified by real LLVM MLIR C++ `Operation.verify()`."""
        sess = EssenceSession(dialects=("builtin", "arith", "tensor", "memref", "func"))
        mod_src = """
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
        """
        leaf_morphs = [
            {
                "name": "empty_to_alloc",
                "lhs": "module { func.func @lhs() -> tensor<4xf32> { %t = tensor.empty() : tensor<4xf32>\n return %t : tensor<4xf32> } }",
                "rhs": "module { func.func @rhs() -> memref<4xf32> { %m = memref.alloc() : memref<4xf32>\n return %m : memref<4xf32> } }",
                "operandArities": [],
                "resultArities": [1],
                "changesTypes": True,
                "resultCastMask": [True],
                "targetResDomains": [tc_base("builtin", "memref")],
                "allowedAddedEffects": ["alloc"],
                "allowWeakerSpec": True,
            },
            {
                "name": "extract_to_load",
                "lhs": "module { func.func @lhs(%t: tensor<4xf32>, %i: index) -> f32 { %v = tensor.extract %t[%i] : tensor<4xf32>\n return %v : f32 } }",
                "rhs": "module { func.func @rhs(%m: memref<4xf32>, %i: index) -> f32 { %v = memref.load %m[%i] : memref<4xf32>\n return %v : f32 } }",
                "operandArities": [1, 1],
                "resultArities": [1],
                "changesTypes": True,
                "operandCastMask": [True, False],
                "resultCastMask": [False],
                "targetOpDomains": [tc_base("builtin", "memref"), tc_base("builtin", "index")],
                "allowedAddedEffects": ["read"],
                "allowWeakerSpec": True,
            },
        ]
        mod_mlir, mod_rep = sess.convert(
            mod_src,
            {
                "mode": "full",
                "legalDialects": ["arith", "memref", "func"],
                "illegalDialects": ["tensor"],
                "typeConversions": [
                    {"sourceDomain": tc_base("builtin", "tensor"), "targetDomain": tc_base("builtin", "memref")},
                ],
                "convertSignature": True,
                "atomic": True,
            },
            leaf_morphs,
            is_module=True,
            max_steps=32,
            type_map=tensor_to_memref_type,
            verify_cpp=True,
        )
        self.assertIsNotNone(mod_mlir)
        assert mod_mlir is not None
        self.assertTrue(mod_rep["converted"], mod_rep)
        self.assertTrue(mod_rep["castFree"], mod_rep)
        self.assertIn("structural:module_sig", mod_rep["appliedMorphisms"])
        self.assertNotIn("tensor", mod_mlir)
        self.assertIn("func.call", mod_mlir)
        self.assertIn("function_type = (memref<4xf32>, index) -> (memref<4xf32>, f32)", mod_mlir)

        # PropTransform via EssenceSession.rewrite
        rw_mlir, rw_rep = sess.rewrite(
            """
            module {
              func.func @f(%x: i32, %y: i32) -> i1 {
                %c = arith.cmpi slt, %x, %y : i32
                return %c : i1
              }
            }
            """,
            [
                {
                    "name": "flip_cmpi",
                    "lhs": "module { func.func @l(%a: i32, %b: i32) -> i1 { %c = arith.cmpi slt, %a, %b : i32\n return %c : i1 } }",
                    "rhs": "module { func.func @r(%a: i32, %b: i32) -> i1 { %c = arith.cmpi sgt, %b, %a : i32\n return %c : i1 } }",
                    "propTransforms": [
                        {
                            "kind": "mapTable",
                            "srcNodeIdx": 0,
                            "srcProp": "predicate",
                            "dstNodeIdx": 0,
                            "dstProp": "predicate",
                            "table": [
                                {"from": term_atom("int", value=2), "to": term_atom("int", value=4)},
                            ],
                        }
                    ],
                }
            ],
            enable_dce=False,
            verify_cpp=True,
        )
        self.assertEqual(rw_rep["appliedRules"], ["flip_cmpi"], rw_rep)
        self.assertIn("predicate = 4 : i64", rw_mlir)

    def test_09_session_affine_compose_and_1_to_n_complex_unpacking(self) -> None:
        """End-to-end `EssenceSession.rewrite` with L7 `composeAffine` AND
        `EssenceSession.convert(..., is_module=True)` with `1:N` `complex<f32> -> [f32, f32]`
        type unpacking, both verified by LLVM MLIR C++ `Operation.verify()`."""
        sess = EssenceSession(dialects=("builtin", "arith", "func", "affine", "complex"))

        # (a) L7 AffineMap composition via EssenceSession.rewrite
        fused_mlir, fused_rep = sess.rewrite(
            """
            module {
              func.func @idx(%x: index) -> index {
                %1 = affine.apply affine_map<(d0) -> (d0 * 4 + 2)>(%x)
                %2 = affine.apply affine_map<(d0) -> (d0 + 6)>(%1)
                return %2 : index
              }
            }
            """,
            [
                {
                    "name": "fuse_affine",
                    "lhs": """
                    module {
                      func.func @l(%x: index) -> index {
                        %1 = affine.apply affine_map<(d0) -> (d0)>(%x)
                        %2 = affine.apply affine_map<(d0) -> (d0)>(%1)
                        return %2 : index
                      }
                    }
                    """,
                    "rhs": """
                    module {
                      func.func @r(%x: index) -> index {
                        %2 = affine.apply affine_map<(d0) -> (d0)>(%x)
                        return %2 : index
                      }
                    }
                    """,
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
            ],
            enable_dce=False,
            verify_cpp=True,
        )
        self.assertEqual(fused_rep["appliedRules"], ["fuse_affine"], fused_rep)
        self.assertIn("affine.apply", fused_mlir)

        # (b) 1:N complex<f32> -> [f32, f32] unpacking across module + func.call
        def complex_to_f32_pair(t: dict):
            if t.get("kind") == "ctor" and t.get("dialect") == "builtin" and t.get("name") == "complex":
                elem = t["params"][0]
                return [elem, elem]
            return t

        f32_tc = tc_base("builtin", "float")
        mod_mlir, mod_rep = sess.convert(
            """
            module {
              func.func @add_c(%a: complex<f32>, %b: complex<f32>) -> complex<f32> {
                %s = complex.add %a, %b : complex<f32>
                return %s : complex<f32>
              }
              func.func @main(%x: complex<f32>, %y: complex<f32>) -> complex<f32> {
                %r = func.call @add_c(%x, %y) : (complex<f32>, complex<f32>) -> complex<f32>
                return %r : complex<f32>
              }
            }
            """,
            {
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
            },
            [
                {
                    "name": "complex_add_to_arith",
                    "lhs": "module { func.func @l(%a: complex<f32>, %b: complex<f32>) -> complex<f32> { %s = complex.add %a, %b : complex<f32>\n return %s : complex<f32> } }",
                    "rhs": "module { func.func @r(%ar: f32, %ai: f32, %br: f32, %bi: f32) -> (f32, f32) { %sr = arith.addf %ar, %br : f32\n %si = arith.addf %ai, %bi : f32\n return %sr, %si : f32, f32 } }",
                    "operandArities": [2, 2],
                    "resultArities": [2],
                    "changesTypes": True,
                    "operandCastMask": [True, True],
                    "resultCastMask": [True],
                }
            ],
            is_module=True,
            max_steps=32,
            type_map=complex_to_f32_pair,
            verify_cpp=True,
        )
        self.assertIsNotNone(mod_mlir)
        assert mod_mlir is not None
        self.assertTrue(mod_rep["converted"], mod_rep)
        self.assertTrue(mod_rep["castFree"], mod_rep)
        self.assertNotIn("complex.", mod_mlir)
        self.assertNotIn("complex<", mod_mlir)
        self.assertIn("function_type = (f32, f32, f32, f32) -> (f32, f32)", mod_mlir)

    def test_10_1_to_n_control_flow_scf_and_cf_unpacking(self) -> None:
        """End-to-end 1:N `complex<f32> -> [f32, f32]` type unpacking symmetrically across:
        (a) nested `scf.for` (`iter_args`) + `scf.if` (`RegionBranchOpInterface` / `LoopLikeOpInterface`), and
        (b) multi-block CFG `cf.cond_br` (`BranchOpInterface` with updated `operandSegmentSizes`),
        both cast-free and verified by LLVM MLIR 22 C++ `Operation.verify()`."""
        sess = EssenceSession(dialects=("builtin", "arith", "func", "scf", "cf", "complex"))

        def complex_to_f32_pair(t: dict):
            if t.get("kind") == "ctor" and t.get("dialect") == "builtin" and t.get("name") == "complex":
                elem = t["params"][0]
                return [elem, elem]
            return t

        f32_tc = tc_base("builtin", "float")
        complex_add_morph = {
            "name": "complex_add_to_arith",
            "lhs": "module { func.func @l(%a: complex<f32>, %b: complex<f32>) -> complex<f32> { %s = complex.add %a, %b : complex<f32>\n return %s : complex<f32> } }",
            "rhs": "module { func.func @r(%ar: f32, %ai: f32, %br: f32, %bi: f32) -> (f32, f32) { %sr = arith.addf %ar, %br : f32\n %si = arith.addf %ai, %bi : f32\n return %sr, %si : f32, f32 } }",
            "operandArities": [2, 2],
            "resultArities": [2],
            "changesTypes": True,
            "operandCastMask": [True, True],
            "resultCastMask": [True],
        }
        complex_illegal_dyn = [
            {
                "opName": "scf.for",
                "pred": {"kind": "forbidPortDomain", "domain": tc_base("builtin", "complex")},
            },
            {
                "opName": "scf.if",
                "pred": {"kind": "forbidPortDomain", "domain": tc_base("builtin", "complex")},
            },
        ]

        # (a) 1:N unpacking through nested scf.for + scf.if
        scf_mlir, scf_rep = sess.convert(
            """
            module {
              func.func @loop_if(%lb: index, %ub: index, %step: index, %cond: i1,
                                 %init: complex<f32>, %delta: complex<f32>) -> complex<f32> {
                %res = scf.for %iv = %lb to %ub step %step iter_args(%acc = %init) -> (complex<f32>) {
                  %next = scf.if %cond -> (complex<f32>) {
                    %s = complex.add %acc, %delta : complex<f32>
                    scf.yield %s : complex<f32>
                  } else {
                    scf.yield %acc : complex<f32>
                  }
                  scf.yield %next : complex<f32>
                }
                return %res : complex<f32>
              }
            }
            """,
            {
                "mode": "full",
                "legalDialects": ["arith", "func", "scf"],
                "illegalDialects": ["complex"],
                "dynamicRules": complex_illegal_dyn,
                "typeConversions": [
                    {
                        "sourceDomain": tc_base("builtin", "complex"),
                        "targetDomains": [f32_tc, f32_tc],
                    }
                ],
                "convertSignature": True,
                "atomic": True,
            },
            [complex_add_morph],
            max_steps=32,
            type_map=complex_to_f32_pair,
            verify_cpp=True,
        )
        self.assertIsNotNone(scf_mlir)
        assert scf_mlir is not None
        self.assertTrue(scf_rep["converted"], scf_rep)
        self.assertTrue(scf_rep["castFree"], scf_rep)
        self.assertNotIn("complex.", scf_mlir)
        self.assertNotIn("complex<", scf_mlir)
        self.assertIn("scf.for", scf_mlir)
        self.assertIn("scf.if", scf_mlir)

        # (b) 1:N unpacking through multi-block CFG cf.cond_br
        cfg_mlir, cfg_rep = sess.convert(
            """
            module {
              func.func @cfg_select(%cond: i1, %a: complex<f32>, %b: complex<f32>) -> complex<f32> {
                cf.cond_br %cond, ^bb1(%a : complex<f32>), ^bb1(%b : complex<f32>)
              ^bb1(%x: complex<f32>):
                %s = complex.add %x, %x : complex<f32>
                return %s : complex<f32>
              }
            }
            """,
            {
                "mode": "full",
                "legalDialects": ["arith", "func", "cf"],
                "illegalDialects": ["complex"],
                "typeConversions": [
                    {
                        "sourceDomain": tc_base("builtin", "complex"),
                        "targetDomains": [f32_tc, f32_tc],
                    }
                ],
                "convertSignature": True,
                "atomic": True,
            },
            [complex_add_morph],
            max_steps=32,
            type_map=complex_to_f32_pair,
            verify_cpp=True,
        )
        self.assertIsNotNone(cfg_mlir)
        assert cfg_mlir is not None
        self.assertTrue(cfg_rep["converted"], cfg_rep)
        self.assertTrue(cfg_rep["castFree"], cfg_rep)
        self.assertNotIn("complex.", cfg_mlir)
        self.assertNotIn("complex<", cfg_mlir)
        self.assertIn("cf.cond_br", cfg_mlir)
        self.assertIn("operandSegmentSizes = array<i32: 1, 2, 2>", cfg_mlir)

    def test_11_custom_td_dialect_end_to_end_pilot(self) -> None:
        """Full zero-code custom `.td` dialect pilot through `EssenceSession`:
        1. Ingest a real custom TableGen dialect (`mymath`) via `extra_td_paths`;
        2. Compose & derive `mymath.linear` (`Pure` + `SameOperandsAndResultType`, zero opaques);
        3. Run Lean 4 nested-region greedy fusion (`mymath.mul` + `mymath.add` -> `mymath.fma`)
           + recursive-purity DCE inside `scf.for`;
        4. Lower `mymath.fma` completely to upstream `arith` (`mode="full"`, `atomic=True`)
           and verify the final pure-upstream MLIR with strict LLVM MLIR 22 C++ `Operation.verify()`."""
        custom_td = r"""
include "mlir/IR/OpBase.td"
include "mlir/Interfaces/InferTypeOpInterface.td"
include "mlir/Interfaces/SideEffectInterfaces.td"

def MyMath_Dialect : Dialect {
  let name = "mymath";
  let cppNamespace = "::mymath";
}

class MyMath_Op<string mnemonic, list<Trait> traits = []> :
    Op<MyMath_Dialect, mnemonic, traits>;

def MyMath_AddOp : MyMath_Op<"add", [Pure, SameOperandsAndResultType]> {
  let arguments = (ins AnyFloat:$lhs, AnyFloat:$rhs);
  let results = (outs AnyFloat:$result);
}

def MyMath_MulOp : MyMath_Op<"mul", [Pure, SameOperandsAndResultType]> {
  let arguments = (ins AnyFloat:$lhs, AnyFloat:$rhs);
  let results = (outs AnyFloat:$result);
}

def MyMath_FmaOp : MyMath_Op<"fma", [Pure, SameOperandsAndResultType]> {
  let arguments = (ins AnyFloat:$a, AnyFloat:$b, AnyFloat:$c);
  let results = (outs AnyFloat:$result);
}
"""
        with tempfile.TemporaryDirectory() as tmpdir:
            td_path = str(Path(tmpdir) / "MyMathOps.td")
            Path(td_path).write_text(custom_td, encoding="utf-8")

            # 1. Zero-code `.td` ingestion
            sess = EssenceSession(
                dialects=("builtin", "arith", "func", "scf"),
                extra_td_paths=[td_path],
            )
            schemas = sess.library.schema_map()
            for op_name in ("mymath.add", "mymath.mul", "mymath.fma"):
                self.assertIn(op_name, schemas)
                self.assertEqual(schemas[op_name]["formula"]["opaques"], [])

            # 2. Compose & derive `mymath.linear`
            linear_mlir = """
            module {
              func.func @linear(%x: f32, %w: f32, %b: f32) -> f32 {
                %p = "mymath.mul"(%x, %w) : (f32, f32) -> f32
                %y = "mymath.add"(%p, %b) : (f32, f32) -> f32
                return %y : f32
              }
            }
            """
            op_def = sess.define_op(linear_mlir, dialect="mymath")
            # Zero `mymath.*` opaques (only upstream `func.return`'s C++ verifier may appear)
            self.assertFalse(
                any("mymath" in o["id"] for o in op_def.schema["formula"]["opaques"]),
                op_def.schema["formula"]["opaques"],
            )
            mechs = op_def.schema["mechanisms"]
            self.assertEqual(mechs["effect"]["effects"], {"kind": "known", "effects": []})
            self.assertEqual(mechs["effect"]["speculatability"], "always")
            self.assertTrue(mechs["algebraic"]["sameOperandsAndResultType"])
            # Cross-dialect port connectability via Lean 4 `checkPortConnectable`
            self.assertTrue(sess.can_connect("mymath.linear", 0, "arith.addf", 0)["connectable"])
            self.assertFalse(sess.can_connect("mymath.linear", 0, "arith.addi", 0)["connectable"])

            # 3. Greedy nested-region fusion + DCE inside `scf.for`
            host_loop_mlir = """
            module {
              func.func @accum(%lb: index, %ub: index, %step: index,
                               %init: f32, %w: f32, %b: f32) -> f32 {
                %res = scf.for %iv = %lb to %ub step %step iter_args(%acc = %init) -> (f32) {
                  %dead = "mymath.add"(%w, %b) : (f32, f32) -> f32
                  %p = "mymath.mul"(%acc, %w) : (f32, f32) -> f32
                  %y = "mymath.add"(%p, %b) : (f32, f32) -> f32
                  scf.yield %y : f32
                }
                return %res : f32
              }
            }
            """
            fused_mlir, rw_rep = sess.rewrite(
                host_loop_mlir,
                [
                    (
                        "fuse_mymath_fma",
                        linear_mlir,
                        """
                        module {
                          func.func @r(%x: f32, %w: f32, %b: f32) -> f32 {
                            %y = "mymath.fma"(%x, %w, %b) : (f32, f32, f32) -> f32
                            return %y : f32
                          }
                        }
                        """,
                    )
                ],
                enable_dce=True,
                verify_cpp=False,  # still contains custom unregistered `mymath.fma`
            )
            self.assertEqual(rw_rep["appliedRules"], ["fuse_mymath_fma", "dce"], rw_rep)
            self.assertIn("mymath.fma", fused_mlir)
            self.assertNotIn("mymath.mul", fused_mlir)
            self.assertNotIn("mymath.add", fused_mlir)

            # 4. Full atomic dialect conversion to pure upstream `arith` + strict MLIR C++ verify
            lowered_mlir, conv_rep = sess.convert(
                fused_mlir,
                {
                    "mode": "full",
                    "legalDialects": ["arith", "func", "scf"],
                    "illegalDialects": ["mymath"],
                    "atomic": True,
                },
                [
                    {
                        "name": "lower_mymath_fma_to_arith",
                        "lhs": """
                        module {
                          func.func @l(%x: f32, %w: f32, %b: f32) -> f32 {
                            %y = "mymath.fma"(%x, %w, %b) : (f32, f32, f32) -> f32
                            return %y : f32
                          }
                        }
                        """,
                        "rhs": """
                        module {
                          func.func @r(%x: f32, %w: f32, %b: f32) -> f32 {
                            %p = arith.mulf %x, %w : f32
                            %y = arith.addf %p, %b : f32
                            return %y : f32
                          }
                        }
                        """,
                        "operandArities": [1, 1, 1],
                        "resultArities": [1],
                    }
                ],
                max_steps=16,
                verify_cpp=True,
            )
            self.assertIsNotNone(lowered_mlir)
            assert lowered_mlir is not None
            self.assertTrue(conv_rep["converted"], conv_rep)
            self.assertTrue(conv_rep["castFree"], conv_rep)
            self.assertNotIn("mymath.", lowered_mlir)
            self.assertIn("arith.mulf", lowered_mlir)
            self.assertIn("arith.addf", lowered_mlir)
            self.assertIn("scf.for", lowered_mlir)

    def test_12_unified_import_status_no_silent_constraint_drop(self) -> None:
        """Unified ImportStatus audit guarantees zero silent constraint drops:
        - Non-trivial ODS attribute constraints (`ods.attr:...`) emit explicit `OpaquePred`s
          rather than silently degrading to unconstrained `Any`;
        - `EssenceSession.import_status()` classifies all loaded ops into `exact` /
          `opaque_boundary` / `fallback` with `silentDrops == 0`;
        - `parse_mlir_with_status` explicitly flags unregistered ops as `fallback`."""
        # 1. ODS attribute constraint is NEVER silently dropped
        cmpi_schema = self.session.native_schemas["arith.cmpi"]
        cmpi_audit = audit_schema_import(cmpi_schema)
        self.assertEqual(cmpi_audit["status"], "opaque_boundary", cmpi_audit)
        self.assertIn("ods.attr", cmpi_audit["opaqueByCategory"], cmpi_audit)

        # 2. Session-wide unified import status
        st = self.session.import_status()
        self.assertEqual(st["silentDrops"], 0)
        self.assertEqual(
            st["exactCount"] + st["opaqueBoundaryCount"] + st["fallbackCount"],
            st["totalOps"],
        )
        self.assertEqual(st["fallbackCount"], 0)
        self.assertIn("ods.attr", st["opaqueByCategory"])

        # 3. Unregistered op in IR explicitly triggers `fallback` status (never silent)
        _, _, ir_status = parse_mlir_with_status(
            """
            module {
              func.func @unknown_op(%x: i32) -> i32 {
                %y = "mystery.op"(%x) : (i32) -> i32
                return %y : i32
              }
            }
            """,
            self.session.native_schemas,
        )
        self.assertEqual(ir_status["status"], "fallback", ir_status)
        self.assertEqual(ir_status["fallbackOps"], ["mystery.op"], ir_status)
        self.assertEqual(ir_status["silentDrops"], 0)

    def test_13_multihop_lowering_pipeline_and_exact_ods_lift(self) -> None:
        """End-to-end 2-hop dialect lowering pipeline + exact ODS attr/type compilation lift:
        1. Verify exact structural compilation of builtin container types (`AnyRankedTensor`,
           `AnyMemRef`, `AnyShaped` via unwrapped `CPred<"(true)">`) and builtin attributes
           (`UnitAttr`, `BoolAttr`, `I64Attr`, `IndexAttr`) with `silentDrops == 0`;
        2. Hop 1 (`mycx` custom `.td` dialect -> `complex` intermediate dialect inside `scf.for`):
           full atomic dialect conversion verified by LLVM MLIR 22 C++ `Operation.verify()`;
        3. Hop 2 (`complex` -> pure `arith` with 1:N `complex<f32> -> [f32, f32]` type unpacking
           across `func.func` + `scf.for` + `scf.yield`): cast-free, verified by MLIR 22 C++."""
        # 1. Exact ODS compilation lift checks (zero silent drops)
        # `tensor.rank` (`AnyTensor`) and `memref.rank` (`AnyRankedOrUnrankedMemRef`)
        # now compile with zero `ods.type` opaques after `CPred<"(true)">` unwrapping!
        tm_schemas = load_upstream_dialects(("tensor", "memref"))
        rank_audit = audit_schema_import(tm_schemas["tensor.rank"])
        self.assertNotIn("ods.type", rank_audit["opaqueByCategory"], rank_audit)
        mrank_audit = audit_schema_import(tm_schemas["memref.rank"])
        self.assertNotIn("ods.type", mrank_audit["opaqueByCategory"], mrank_audit)

        # 2. Multi-hop lowering: custom `mycx.add` -> `complex.add` -> 1:N `arith.addf` inside `scf.for`
        td_src = """
include "mlir/IR/OpBase.td"
include "mlir/Interfaces/SideEffectInterfaces.td"
include "mlir/Interfaces/InferTypeOpInterface.td"

def MyCx_Dialect : Dialect {
  let name = "mycx";
  let cppNamespace = "::mycx";
}

class MyCx_Op<string mnemonic, list<Trait> traits = []> :
    Op<MyCx_Dialect, mnemonic, traits>;

def MyCx_AddOp : MyCx_Op<"add", [Pure, SameOperandsAndResultType]> {
  let arguments = (ins Complex<AnyFloat>:$lhs, Complex<AnyFloat>:$rhs);
  let results = (outs Complex<AnyFloat>:$result);
}
"""
        with tempfile.TemporaryDirectory() as tmpdir:
            td_path = os.path.join(tmpdir, "MyCxOps.td")
            with open(td_path, "w", encoding="utf-8") as f:
                f.write(td_src)

            sess = EssenceSession(
                dialects=("builtin", "arith", "complex", "func", "scf"),
                extra_td_paths=(td_path,),
            )
            self.assertEqual(sess.import_status()["silentDrops"], 0)
            self.assertEqual(
                audit_schema_import(sess.native_schemas["mycx.add"])["status"],
                "exact",
            )

            host_hop0 = """
            module {
              func.func @cx_loop(%lb: index, %ub: index, %step: index,
                                 %init: complex<f32>, %delta: complex<f32>) -> complex<f32> {
                %res = scf.for %i = %lb to %ub step %step iter_args(%acc = %init) -> (complex<f32>) {
                  %next = "mycx.add"(%acc, %delta) : (complex<f32>, complex<f32>) -> complex<f32>
                  scf.yield %next : complex<f32>
                }
                return %res : complex<f32>
              }
            }
            """

            # Hop 1: `mycx` -> `complex` (1:1 atomic full conversion, C++ verified!)
            hop1_mlir, hop1_rep = sess.convert(
                host_hop0,
                {
                    "mode": "full",
                    "legalDialects": ["complex", "func", "scf"],
                    "illegalDialects": ["mycx"],
                    "atomic": True,
                },
                [
                    {
                        "name": "lower_mycx_add_to_complex",
                        "lhs": """
                        module {
                          func.func @l(%a: complex<f32>, %b: complex<f32>) -> complex<f32> {
                            %c = "mycx.add"(%a, %b) : (complex<f32>, complex<f32>) -> complex<f32>
                            return %c : complex<f32>
                          }
                        }
                        """,
                        "rhs": """
                        module {
                          func.func @r(%a: complex<f32>, %b: complex<f32>) -> complex<f32> {
                            %c = complex.add %a, %b : complex<f32>
                            return %c : complex<f32>
                          }
                        }
                        """,
                        "operandArities": [1, 1],
                        "resultArities": [1],
                    }
                ],
                max_steps=16,
                verify_cpp=True,
            )
            self.assertIsNotNone(hop1_mlir)
            assert hop1_mlir is not None
            self.assertTrue(hop1_rep["converted"], hop1_rep)
            self.assertTrue(hop1_rep["castFree"], hop1_rep)
            self.assertNotIn("mycx.", hop1_mlir)
            self.assertIn("complex.add", hop1_mlir)

            # Hop 2: `complex` -> pure `arith` with 1:N `complex<f32> -> [f32, f32]` unpacking!
            complex_tc = tc_base("builtin", "complex")
            float_tc = tc_base("builtin", "float")
            hop2_mlir, hop2_rep = sess.convert(
                hop1_mlir,
                {
                    "mode": "full",
                    "legalDialects": ["arith", "func", "scf"],
                    "illegalDialects": ["complex"],
                    "dynamicRules": [
                        {
                            "opName": "scf.for",
                            "pred": {"kind": "forbidPortDomain", "domain": complex_tc},
                        },
                        {
                            "opName": "scf.yield",
                            "pred": {"kind": "forbidPortDomain", "domain": complex_tc},
                        },
                    ],
                    "typeConversions": [
                        {
                            "sourceDomain": complex_tc,
                            "targetDomains": [float_tc, float_tc],
                        }
                    ],
                    "convertSignature": True,
                    "atomic": True,
                },
                [
                    {
                        "name": "unpack_complex_add_to_arith",
                        "lhs": """
                        module {
                          func.func @l(%a: complex<f32>, %b: complex<f32>) -> complex<f32> {
                            %c = complex.add %a, %b : complex<f32>
                            return %c : complex<f32>
                          }
                        }
                        """,
                        "rhs": """
                        module {
                          func.func @r(%ar: f32, %ai: f32, %br: f32, %bi: f32) -> (f32, f32) {
                            %cr = arith.addf %ar, %br : f32
                            %ci = arith.addf %ai, %bi : f32
                            return %cr, %ci : f32, f32
                          }
                        }
                        """,
                        "operandArities": [2, 2],
                        "resultArities": [2],
                        "changesTypes": True,
                        "operandCastMask": [True, True],
                        "resultCastMask": [True],
                    }
                ],
                type_map=lambda t: (
                    [t["params"][0], t["params"][0]]
                    if t.get("kind") == "ctor" and t.get("dialect") == "builtin" and t.get("name") == "complex"
                    else t
                ),
                max_steps=32,
                verify_cpp=True,
            )
            self.assertIsNotNone(hop2_mlir)
            assert hop2_mlir is not None
            self.assertTrue(hop2_rep["converted"], hop2_rep)
            self.assertTrue(hop2_rep["castFree"], hop2_rep)
            self.assertNotIn("complex<f32>", hop2_mlir)
            self.assertNotIn("complex.add", hop2_mlir)
            self.assertIn("arith.addf", hop2_mlir)
            self.assertIn("scf.for", hop2_mlir)

    def test_14_real_tiled_linalg_tensor_scf_roundtrip_and_rewrite(self) -> None:
        """Real-world high-level MLIR stress test (`linalg.generic` with `indexing_maps` +
        `iterator_types` + `tensor.extract_slice` + `tensor.insert_slice` + `scf.for` +
        `arith.constant : index`):
        - Validates `DenseI64ArrayAttr` (`array<i64: ...>`), non-`i64` typed `IntegerAttr`
          (`0 : index`), and `<{properties}>` before `({regions})` generic syntax order;
        - Synthesizes `isDestinationStyle`, `isInferShapedType`, `isolatedFromAbove`;
        - Runs nested-region rewrite + recursive-purity DCE inside `linalg.generic` inside
          `scf.for`, verified by LLVM MLIR 22 C++ `Operation.verify()`."""
        sess = EssenceSession(
            dialects=("builtin", "arith", "tensor", "scf", "memref", "func", "linalg", "affine")
        )
        real_mlir = """
        #map = affine_map<(d0, d1) -> (d0, d1)>
        module {
          func.func @tiled_eltwise(%A: tensor<64x64xf32>, %B: tensor<64x64xf32>, %init: tensor<64x64xf32>) -> tensor<64x64xf32> {
            %c0 = arith.constant 0 : index
            %c16 = arith.constant 16 : index
            %c64 = arith.constant 64 : index
            %res = scf.for %iv = %c0 to %c64 step %c16 iter_args(%acc = %init) -> (tensor<64x64xf32>) {
              %a_tile = tensor.extract_slice %A[%iv, 0] [16, 64] [1, 1] : tensor<64x64xf32> to tensor<16x64xf32>
              %b_tile = tensor.extract_slice %B[%iv, 0] [16, 64] [1, 1] : tensor<64x64xf32> to tensor<16x64xf32>
              %o_tile = tensor.extract_slice %acc[%iv, 0] [16, 64] [1, 1] : tensor<64x64xf32> to tensor<16x64xf32>
              %sum_tile = linalg.generic {
                  indexing_maps = [#map, #map, #map],
                  iterator_types = ["parallel", "parallel"]
              } ins(%a_tile, %b_tile : tensor<16x64xf32>, tensor<16x64xf32>)
                outs(%o_tile : tensor<16x64xf32>) {
              ^bb0(%in0: f32, %in1: f32, %out: f32):
                %dead = arith.mulf %in0, %in1 : f32
                %add = arith.addf %in0, %in1 : f32
                linalg.yield %add : f32
              } -> tensor<16x64xf32>
              %updated = tensor.insert_slice %sum_tile into %acc[%iv, 0] [16, 64] [1, 1] : tensor<16x64xf32> into tensor<64x64xf32>
              scf.yield %updated : tensor<64x64xf32>
            }
            return %res : tensor<64x64xf32>
          }
        }
        """
        _, _, ist = parse_mlir_with_status(real_mlir, sess.native_schemas)
        self.assertEqual(ist["fallbackOps"], [])
        self.assertEqual(ist["silentDrops"], 0)

        der = sess.derive(real_mlir)
        self.assertFalse(der["unsat"])
        self.assertTrue(der["wellFormed"])
        self.assertTrue(der["schema"]["mechanisms"]["placement"]["isolatedFromAbove"])
        self.assertTrue(der["schema"]["mechanisms"]["interfaces"]["isDestinationStyle"])
        self.assertTrue(der["schema"]["mechanisms"]["interfaces"]["isInferShapedType"])

        out_mlir, rw_rep = sess.rewrite(
            real_mlir,
            [
                {
                    "name": "replace_addf_with_subf_inside_linalg",
                    "lhs": "module { func.func @l(%x: f32, %y: f32) -> f32 { %s = arith.addf %x, %y : f32\n return %s : f32 } }",
                    "rhs": "module { func.func @r(%x: f32, %y: f32) -> f32 { %s = arith.subf %x, %y : f32\n return %s : f32 } }",
                }
            ],
            enable_dce=True,
            max_steps=4,
            verify_cpp=True,
        )
        self.assertIsNotNone(out_mlir)
        assert out_mlir is not None
        self.assertEqual(rw_rep["appliedRules"], ["replace_addf_with_subf_inside_linalg", "dce"])
        self.assertNotIn("arith.mulf", out_mlir)
        self.assertIn("arith.subf", out_mlir)
        self.assertIn("linalg.generic", out_mlir)
        self.assertIn("tensor.extract_slice", out_mlir)

        # Also verify roundtrip + C++ verification on strided memref.subview, affine_set + IndexAttr,
        # and vector.transfer_read/write (catching layout, IntegerSet, and IntegerAttr type regressions).
        from mlir import ir

        sess_full = EssenceSession(
            dialects=("builtin", "arith", "tensor", "scf", "memref", "func", "linalg", "affine", "vector")
        )
        extra_real_cases = [
            """
            #map = affine_map<(d0, d1) -> (d0, d1)>
            module {
              func.func @buf_tiled(%A: memref<64x64xf32>, %C: memref<64x64xf32>) {
                %c0 = arith.constant 0 : index
                %c16 = arith.constant 16 : index
                %c64 = arith.constant 64 : index
                %tmp = memref.alloc() : memref<16x64xf32>
                scf.for %iv = %c0 to %c64 step %c16 {
                  %a_sub = memref.subview %A[%iv, 0] [16, 64] [1, 1] : memref<64x64xf32> to memref<16x64xf32, strided<[64, 1], offset: ?>>
                  %c_sub = memref.subview %C[%iv, 0] [16, 64] [1, 1] : memref<64x64xf32> to memref<16x64xf32, strided<[64, 1], offset: ?>>
                  memref.copy %a_sub, %tmp : memref<16x64xf32, strided<[64, 1], offset: ?>> to memref<16x64xf32>
                  memref.copy %tmp, %c_sub : memref<16x64xf32> to memref<16x64xf32, strided<[64, 1], offset: ?>>
                }
                memref.dealloc %tmp : memref<16x64xf32>
                return
              }
            }
            """,
            """
            #set = affine_set<(d0) : (d0 - 4 >= 0)>
            module {
              func.func @affine_cond(%M: memref<16xf32>) {
                affine.for %i = 0 to 16 {
                  affine.if #set(%i) {
                    %v = affine.load %M[%i] : memref<16xf32>
                    %w = arith.addf %v, %v : f32
                    affine.store %w, %M[%i] : memref<16xf32>
                  }
                }
                return
              }
            }
            """,
            """
            #map_r = affine_map<(d0, d1) -> (d0, d1)>
            module {
              func.func @vec_copy(%src: memref<16x16xf32>, %dst: memref<16x16xf32>) {
                %c0 = arith.constant 0 : index
                %pad = arith.constant 0.0 : f32
                %v = vector.transfer_read %src[%c0, %c0], %pad {in_bounds = [true, true], permutation_map = #map_r} : memref<16x16xf32>, vector<4x4xf32>
                vector.transfer_write %v, %dst[%c0, %c0] {in_bounds = [true, true], permutation_map = #map_r} : vector<4x4xf32>, memref<16x16xf32>
                return
              }
            }
            """,
        ]
        for case_src in extra_real_cases:
            c_comp, c_types, c_ist = parse_mlir_with_status(case_src, sess_full.native_schemas)
            self.assertEqual(c_ist["fallbackOps"], [])
            c_der = sess_full.derive(case_src)
            self.assertTrue(c_der["wellFormed"])
            self.assertFalse(c_der["unsat"])
            rt = composite_to_mlir_generic(c_comp, c_types)
            with ir.Context() as ctx:
                mod = ir.Module.parse(rt, context=ctx)
                self.assertTrue(mod.operation.verify())


if __name__ == "__main__":
    unittest.main()
