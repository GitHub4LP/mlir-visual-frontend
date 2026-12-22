"""End-to-end tests for `CompositeLibrary`: multi-level composite ops,
refinement-checked registration, cross-level connectability, hygienic inlining,
and real LLVM MLIR C++ `Operation.verify()` of lowered native IR.
"""

from __future__ import annotations

import copy
import unittest

from mlir import ir

from composite_lib import CompositeError, CompositeLibrary
from mlir_ir_bridge import mlir_type_to_term
from ods_to_essence import (
    EssenceKernel,
    load_upstream_dialects,
    term_int,
)


class TestCompositeLibrary(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.schemas = load_upstream_dialects(("builtin", "arith", "memref", "scf", "func"))
        cls.kernel = EssenceKernel()

    def test_01_multilevel_composite_inline_and_mlir_cpp_verify(self) -> None:
        """Define L1 `custom.fma_int` -> L2 `custom.horner2` (2x nested L1),
        check connectability, check Theorem 1 composite==inlined equivalence,
        inline to native MLIR, and verify with REAL MLIR C++ `Operation.verify()`
        for BOTH `i32` and `tensor<4x8xi64>`!"""
        lib = CompositeLibrary(self.schemas, self.kernel)

        # Level 1: custom.fma_int(a, b, c) = a * b + c (defined from real .mlir)
        fma_od = lib.define_from_mlir(
            """
            module {
              func.func @fma_int(%a: i32, %b: i32, %c: i32) -> i32 {
                %p = arith.muli %a, %b : i32
                %s = arith.addi %p, %c : i32
                return %s : i32
              }
            }
            """,
            dialect="custom",
        )
        self.assertEqual(fma_od.schema["mechanisms"]["effect"]["speculatability"], "always")
        self.assertEqual(fma_od.schema["mechanisms"]["effect"]["effects"], {"kind": "known", "effects": []})
        self.assertTrue(fma_od.schema["mechanisms"]["algebraic"]["sameOperandsAndResultType"])

        # Level 2: custom.horner2(x, a, b, c) = fma_int(fma_int(a, x, b), x, c)
        # Uses `custom.fma_int` as a first-class IRNode!
        horner_comp = {
            "dialect": "custom",
            "name": "horner2",
            "boundary": {
                "operands": [
                    {"slot": {"name": "x", "variadicity": "single", "rangeVar": "r_x", "elemVar": "x"}, "vals": ["%x"]},
                    {"slot": {"name": "a", "variadicity": "single", "rangeVar": "r_a", "elemVar": "a"}, "vals": ["%a"]},
                    {"slot": {"name": "b", "variadicity": "single", "rangeVar": "r_b", "elemVar": "b"}, "vals": ["%b"]},
                    {"slot": {"name": "c", "variadicity": "single", "rangeVar": "r_c", "elemVar": "c"}, "vals": ["%c"]},
                ],
                "results": [
                    {"slot": {"name": "out", "variadicity": "single", "rangeVar": "r_out", "elemVar": "out"}, "vals": ["%out"]},
                ],
                "regionKind": "ssaCFG",
            },
            "body": {
                "id": "horner_body",
                "kind": "ssaCFG",
                "blocks": [{
                    "id": "bb0",
                    "args": ["%x", "%a", "%b", "%c"],
                    "nodes": [
                        {
                            "id": "step1",
                            "schema": lib.get("custom.fma_int").schema,
                            "operandVals": [["%a"], ["%x"], ["%b"]],
                            "resultVals": [["%t1"]],
                            "propTerms": [],
                            "regions": [],
                            "successors": [],
                            "discardableAttrs": [],
                        },
                        {
                            "id": "step2",
                            "schema": lib.get("custom.fma_int").schema,
                            "operandVals": [["%t1"], ["%x"], ["%c"]],
                            "resultVals": [["%out"]],
                            "propTerms": [],
                            "regions": [],
                            "successors": [],
                            "discardableAttrs": [],
                        },
                        {
                            "id": "ret",
                            "schema": lib.get("func.return").schema,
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
        horner_od = lib.define_composite(horner_comp)
        self.assertTrue(horner_od.schema["mechanisms"]["algebraic"]["sameOperandsAndResultType"])
        self.assertEqual(horner_od.schema["mechanisms"]["effect"]["speculatability"], "always")
        self.assertEqual(horner_od.schema["mechanisms"]["effect"]["effects"], {"kind": "known", "effects": []})

        # Cross-level port connectability via Lean 4
        self.assertTrue(lib.can_connect("custom.fma_int", 0, "custom.horner2", 0)["connectable"])
        self.assertTrue(lib.can_connect("arith.addi", 0, "custom.horner2", 0)["connectable"])
        self.assertFalse(lib.can_connect("arith.addf", 0, "custom.horner2", 0)["connectable"])

        # Hygienic inlining down to native MLIR ops
        inlined_comp, _ = lib.inline_to_native(horner_comp)
        inlined_ops = [
            f"{n['schema']['dialect']}.{n['schema']['name']}"
            for n in inlined_comp["body"]["blocks"][0]["nodes"]
        ]
        self.assertEqual(
            inlined_ops,
            ["arith.muli", "arith.addi", "arith.muli", "arith.addi", "func.return"],
        )

        # Theorem 1 empirical check: derived schema of nested composite == derived schema of inlined graph
        inlined_derived = self.kernel.derive(inlined_comp)
        self.assertTrue(inlined_derived["wellFormed"])
        self.assertFalse(inlined_derived["unsat"])
        self.assertEqual(
            horner_od.schema["mechanisms"]["algebraic"]["sameOperandsAndResultType"],
            inlined_derived["schema"]["mechanisms"]["algebraic"]["sameOperandsAndResultType"],
        )
        self.assertEqual(
            horner_od.schema["mechanisms"]["effect"],
            inlined_derived["schema"]["mechanisms"]["effect"],
        )

        # Emit lowered native MLIR for BOTH scalar `i32` AND polymorphic `tensor<4x8xi64>`
        # and verify directly with REAL upstream LLVM MLIR C++ `Operation.verify()`!
        with ir.Context():
            tensor_ty = mlir_type_to_term(ir.Type.parse("tensor<4x8xi64>"))
        for label, ty in [
            ("scalar_i32", term_int(32)),
            ("tensor_4x8_i64", tensor_ty),
        ]:
            with self.subTest(instantiation=label):
                vtypes = {v: ty for v in ("%x", "%a", "%b", "%c", "%t1", "%out")}
                mlir_asm = lib.emit_native_mlir(horner_comp, vtypes)
                with ir.Context():
                    mod = ir.Module.parse(mlir_asm)
                    self.assertTrue(mod.operation.verify(), f"Lowered {label} failed MLIR C++ verify:\n{mlir_asm}")

    def test_02_refinement_checked_registration_rejects_false_claims(self) -> None:
        """Registering a composite with a false claimed schema raises structured CompositeError."""
        lib = CompositeLibrary(self.schemas, self.kernel)
        div_mlir = """
        module {
          func.func @safe_div(%a: i32, %b: i32) -> i32 {
            %q = arith.divsi %a, %b : i32
            return %q : i32
          }
        }
        """
        od = lib.define_from_mlir(div_mlir, dialect="custom")
        false_pure = copy.deepcopy(od.schema)
        false_pure["mechanisms"]["effect"]["speculatability"] = "always"
        with self.assertRaises(CompositeError) as ctx:
            lib.define_from_mlir(div_mlir, dialect="custom", claimed_schema=false_pure)
        dims = {v["dimension"] for v in ctx.exception.details}
        self.assertIn("speculatability", dims)


if __name__ == "__main__":
    unittest.main()
