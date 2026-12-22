"""End-to-end tests for the thin declarative `EssenceSession` facade & CLI,
plus Family 7 high-level OpInterface synthesis (`isBufferizable`,
`isDestinationStyle`, `isInferShapedType`) in pure Lean 4 `deriveComposite`.
"""

from __future__ import annotations

import io
import json
import tempfile
import unittest
from contextlib import redirect_stdout
from pathlib import Path

from essence_session import EssenceSession, _cli_main
from ods_to_essence import term_int


class TestEssenceSession(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.session = EssenceSession(
            dialects=("builtin", "arith", "memref", "scf", "func", "cf")
        )

    def test_01_derive_synthesizes_family7_interfaces(self) -> None:
        """Lean 4 `deriveComposite` synthesizes `isBufferizable`, `isDestinationStyle`,
        and `isInferShapedType` with machine-checked soundness theorems."""
        # (a) Pure arith FMA: bufferizable, DPS (tail operand matches result type), inferShapedType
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
        self.assertTrue(ifaces_fma["isDestinationStyle"], ifaces_fma)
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


if __name__ == "__main__":
    unittest.main()
