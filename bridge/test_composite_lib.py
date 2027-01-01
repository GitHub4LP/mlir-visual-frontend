"""End-to-end tests for `CompositeLibrary`: multi-level composite ops,
refinement-checked registration, cross-level connectability, hygienic inlining,
and real LLVM MLIR C++ `Operation.verify()` of lowered native IR.
"""

from __future__ import annotations

import copy
import unittest

from mlir import ir

from composite_lib import CompositeError, CompositeLibrary
from mlir_ir_bridge import mlir_type_to_term, parse_mlir_func
from ods_to_essence import (
    EssenceKernel,
    load_upstream_dialects,
    term_int,
)


class TestCompositeLibrary(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.schemas = load_upstream_dialects(("builtin", "arith", "memref", "scf", "func", "cf"))
        cls.kernel = EssenceKernel()

    def test_function_publishes_only_supported_equations(self):
        lib = CompositeLibrary(self.schemas, self.kernel)
        swap = dict(inputs=[1, 1], outputs=[1], arguments=[1, 0], results=[0])
        lib.declare_observation("arith.andi", [swap])
        op = lib.define_from_mlir("""
            module {
              func.func @mixed(%a: i32, %b: i32) -> (i32, i32) {
                %x = arith.andi %a, %b : i32
                %y = arith.xori %a, %b : i32
                return %x, %y : i32, i32
              }
            }
        """)
        result = lib.observe("custom.mixed", [1, 0])
        self.assertEqual(result["correspondence"], [["proved", "unknown"], ["unknown", "unknown"]])
        self.assertEqual(result["transport"]["verdict"], "unknown")
        self.assertEqual(op.contract["terms"][1]["pending"][0]["name"], "xori")
        self.assertEqual(op.impl["body"]["blocks"][0]["nodes"][-1]["schema"]["name"], "return")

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
        self.assertFalse(fma_od.schema["mechanisms"]["algebraic"]["sameOperandsAndResultType"])
        self.assertEqual(fma_od.schema["mechanisms"]["algebraic"]["inferableResultSlots"], [0])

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
        self.assertFalse(horner_od.schema["mechanisms"]["algebraic"]["sameOperandsAndResultType"])
        self.assertEqual(horner_od.schema["mechanisms"]["algebraic"]["inferableResultSlots"], [0])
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

    def test_inline_types_are_specific_to_the_call(self):
        lib = CompositeLibrary(self.schemas, self.kernel)
        lib.define_from_mlir("""module { func.func @widen(%x: i8) -> i16 {
          %v = arith.extsi %x : i8 to i16
          %y = arith.addi %v, %v : i16
          return %y : i16
        }}""")
        lib.define_from_mlir("""module { func.func @choose(%x: i8, %y: i8) -> i8 {
          %p = arith.cmpi slt, %x, %y : i8
          %v = arith.select %p, %x, %y : i8
          return %v : i8
        }}""")
        for src, dst in [("i8", "i16"), ("i16", "i32"), ("vector<4xi8>", "vector<4xi16>")]:
            with self.subTest(src=src):
                text = f"""module {{ func.func @caller(%a: {src}) -> {dst} {{
                  %r = "custom.widen"(%a) : ({src}) -> {dst}
                  return %r : {dst}
                }}}}"""
                host, types = parse_mlir_func(text, lib.schema_map())
                report = lib.inline_report(host, types)
                self.assertTrue(report["forward"]["valid"] and report["reverse"]["valid"])
                self.assertEqual(report["pathVerdict"], "unknown")
                asm = lib.emit_native_mlir(host, types)
                self.assertIn(f": ({src}) -> ({dst})", asm)
                with ir.Context():
                    self.assertTrue(ir.Module.parse(asm).operation.verify())
        host, types = parse_mlir_func("""module { func.func @caller(%a: i8, %b: i8) -> i8 {
          %r = "custom.choose"(%a, %b) : (i8, i8) -> i8
          return %r : i8
        }}""", lib.schema_map())
        asm = lib.emit_native_mlir(host, types)
        self.assertIn(": (i8, i8) -> (i1)", asm)
        with ir.Context():
            self.assertTrue(ir.Module.parse(asm).operation.verify())

    def test_multi_exit_shared_and_distinct_results(self):
        lib = CompositeLibrary(self.schemas, self.kernel)
        choice = lib.define_from_mlir("""module { func.func @choose(%c: i1, %x: i8, %y: i8) -> (i8, i8) {
            cf.cond_br %c, ^left, ^right
          ^left:
            return %x, %x : i8, i8
          ^right:
            return %x, %y : i8, i8
          }}""")
        effect = choice.schema["mechanisms"]["effect"]
        pairs = [dict(resultSlot=i, operandSlot=j) for i, j in ((0, 1), (1, 1), (1, 2))]
        self.assertEqual(effect["aliasing"], pairs)
        self.assertEqual(effect["forwarding"], pairs[:1])
        host, types = parse_mlir_func("""module { func.func @caller(%c: i1, %a: i16, %b: i16) -> (i16, i16) {
            %u, %v = "custom.choose"(%c, %a, %b) : (i1, i16, i16) -> (i16, i16)
            return %u, %v : i16, i16
          }}""", lib.schema_map())
        report = lib.inline_report(host, types)
        self.assertEqual(report["pathVerdict"], "unknown")
        self.assertEqual(self.kernel.derive(report["host"])["schema"]["mechanisms"]["effect"], effect)
        with ir.Context():
            self.assertTrue(ir.Module.parse(lib.emit_native_mlir(host, types)).operation.verify())

    def test_unused_cfg_result_keeps_types_and_successor_obligations(self):
        lib = CompositeLibrary(self.schemas, self.kernel)
        lib.define_from_mlir("""module { func.func @pick(%c: i1, %x: i8, %y: i8) -> i8 {
            cf.cond_br %c, ^left(%x : i8), ^right(%y : i8)
          ^left(%v: i8):
            return %v : i8
          ^right(%w: i8):
            return %w : i8
          }}""")
        host, types = parse_mlir_func("""module { func.func @caller(%c: i1, %a: i16, %b: i16) -> i16 {
            %unused = "custom.pick"(%c, %a, %b) : (i1, i16, i16) -> i16
            return %a : i16
          }}""", lib.schema_map())
        report = lib.inline_report(host, types)
        self.assertEqual(report["pathVerdict"], "unknown")
        out = report["host"]
        blocks = out["body"]["blocks"]
        result = host["body"]["blocks"][0]["nodes"][0]["resultVals"][0][0]
        self.assertEqual(blocks[-1]["args"], [result])
        for block in blocks[-3:]:
            self.assertEqual(dict(report["valueTypes"])[block["args"][0]], term_int(16))

        def hook(g):
            predicates = self.kernel.derive(g)["schema"]["formula"]["opaques"]
            return next(p for p in predicates if "getSuccessorOperands" in p["id"])

        before, after = hook(host), hook(out)
        fork = blocks[1]["nodes"][-1]
        slots = fork["schema"]["operands"] + fork["schema"]["successors"]
        expected = [fork["id"] + "." + (s.get("rangeVar") or s["argRange"]) for s in slots]
        self.assertEqual(after, dict(before, rangeDeps=expected))
        with ir.Context():
            self.assertTrue(ir.Module.parse(lib.emit_native_mlir(host, types)).operation.verify())

    def test_returned_inputs_and_shared_results(self):
        lib = CompositeLibrary(self.schemas, self.kernel)
        lib.define_from_mlir("""module { func.func @id(%x: i8) -> i8 {
          return %x : i8
        }}""")
        lib.define_from_mlir("""module { func.func @pair(%x: i8) -> (i8, i8) {
          %v = "custom.id"(%x) : (i8) -> i8
          return %v, %v : i8, i8
        }}""")
        host, types = parse_mlir_func("""module { func.func @caller(%a: i16) -> (i16, i16) {
          %u = "custom.id"(%a) : (i16) -> i16
          %v, %w = "custom.pair"(%u) : (i16) -> (i16, i16)
          return %v, %w : i16, i16
        }}""", lib.schema_map())
        report = lib.inline_report(host, types)
        self.assertEqual(report["pathVerdict"], "accept")
        out = report["host"]
        arg = host["boundary"]["operands"][0]["vals"][0]
        self.assertEqual([s["vals"] for s in out["boundary"]["results"]], [[arg], [arg]])
        self.assertEqual(out["body"]["blocks"][0]["nodes"][0]["operandVals"], [[arg, arg]])
        with ir.Context():
            self.assertTrue(ir.Module.parse(lib.emit_native_mlir(host, types)).operation.verify())

    def test_no_guess_for_unresolved_or_conflicting_types(self):
        lib = CompositeLibrary(self.schemas, self.kernel)
        lib.define_from_mlir("""module { func.func @roundtrip(%x: i8) -> i8 {
          %v = arith.extsi %x : i8 to i16
          %y = arith.trunci %v : i16 to i8
          return %y : i8
        }}""")
        lib.define_from_mlir("""module { func.func @id(%x: i8) -> i8 { return %x : i8 } }""")
        for name, src, dst in [("roundtrip", "i32", "i32"), ("id", "i8", "i16")]:
            with self.subTest(name=name):
                host, types = parse_mlir_func(f"""module {{ func.func @caller(%a: {src}) -> {dst} {{
                  %v = "custom.{name}"(%a) : ({src}) -> {dst}
                  return %v : {dst}
                }}}}""", lib.schema_map())
                original = copy.deepcopy((host, types))
                with self.assertRaises(CompositeError) as err:
                    lib.inline_to_native(host, types)
                self.assertEqual(err.exception.details["pathVerdict"], "unknown" if name == "roundtrip" else "reject")
                self.assertEqual((host, types), original)

    def test_nested_region_and_successor_redirects(self):
        lib = CompositeLibrary(self.schemas, self.kernel)
        lib.define_from_mlir("module { func.func @id(%x: i8) -> i8 { return %x : i8 } }")
        text = """module { func.func @nested(%c: i1, %a: i8) -> i8 {
          %x = "custom.id"(%a) : (i8) -> i8
          cf.br ^next(%x : i8)
        ^next(%y: i8):
          %r = scf.if %c -> (i8) {
            %z = "custom.id"(%x) : (i8) -> i8
            scf.yield %z : i8
          } else {
            scf.yield %y : i8
          }
          return %r : i8
        }}"""
        host, types = parse_mlir_func(text, lib.schema_map())
        report = lib.inline_report(host, types)
        self.assertEqual(report["steps"], 2)
        entry, following = report["host"]["body"]["blocks"]
        arg = entry["args"][1]
        self.assertEqual(entry["nodes"][0]["successors"][0]["args"], [arg])
        then = following["nodes"][0]["regions"][0]
        self.assertEqual(then["blocks"][0]["nodes"][0]["operandVals"], [[arg]])
        with ir.Context():
            self.assertTrue(ir.Module.parse(lib.emit_native_mlir(host, types)).operation.verify())

    def test_incompatible_redefinition_and_recursion(self):
        lib = CompositeLibrary(self.schemas, self.kernel)
        lib.define_from_mlir("module { func.func @op(%x: i8) -> i8 { return %x : i8 } }")
        host, types = parse_mlir_func("""module { func.func @caller(%x: i8) -> i8 {
          %y = "custom.op"(%x) : (i8) -> i8
          return %y : i8
        }}""", lib.schema_map())
        for expr, verdict in [("arith.divsi %x, %x : i8", "reject"),
                              ('"custom.op"(%x) : (i8) -> i8', "unknown")]:
            lib.define_from_mlir(f"""module {{ func.func @op(%x: i8) -> i8 {{
              %y = {expr}
              return %y : i8
            }}}}""")
            report = lib.inline_report(host, types)
            self.assertEqual(report["pathVerdict"], verdict)
            self.assertNotIn("host", report)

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

    def test_03_multiblock_cfg_composite_inline_and_mlir_cpp_verify(self) -> None:
        """Define a multi-block CFG composite op (`cf.cond_br`), call it from a host function,
        inline it into multi-block native CFG, and verify with real LLVM MLIR C++ `Operation.verify()`."""
        lib = CompositeLibrary(self.schemas, self.kernel)
        cfg_mlir = """
        module {
          func.func @select_cfg(%c: i1, %a: i32, %b: i32) -> i32 {
            cf.cond_br %c, ^bb1(%a : i32), ^bb2(%b : i32)
          ^bb1(%x: i32):
            %r1 = arith.addi %x, %x : i32
            return %r1 : i32
          ^bb2(%y: i32):
            return %y : i32
          }
        }
        """
        sel_od = lib.define_from_mlir(cfg_mlir, dialect="custom")
        self.assertTrue(sel_od.derived_report["wellFormed"])
        self.assertFalse(sel_od.derived_report["unsat"])
        self.assertEqual(len(sel_od.impl["body"]["blocks"]), 3)

        # Build a host function calling `custom.select_cfg` followed by `arith.addi`
        host_comp = {
            "dialect": "custom",
            "name": "host_uses_cfg",
            "boundary": {
                "operands": [
                    {"slot": {"name": "c", "variadicity": "single", "rangeVar": "r_c", "elemVar": "op_c"}, "vals": ["%c"]},
                    {"slot": {"name": "a", "variadicity": "single", "rangeVar": "r_a", "elemVar": "op_a"}, "vals": ["%a"]},
                    {"slot": {"name": "b", "variadicity": "single", "rangeVar": "r_b", "elemVar": "op_b"}, "vals": ["%b"]},
                ],
                "results": [
                    {"slot": {"name": "out", "variadicity": "single", "rangeVar": "r_out", "elemVar": "res_out"}, "vals": ["%out"]},
                ],
                "properties": [],
                "regions": [],
                "successors": [],
                "isSymbolTable": False,
                "regionKind": "ssaCFG",
            },
            "body": {
                "id": "entry_reg",
                "kind": "ssaCFG",
                "blocks": [{
                    "id": "bb0",
                    "args": ["%c", "%a", "%b"],
                    "nodes": [
                        {
                            "id": "call_sel",
                            "schema": sel_od.schema,
                            "operandVals": [["%c"], ["%a"], ["%b"]],
                            "resultVals": [["%mid"]],
                            "propTerms": [],
                            "regions": [],
                            "successors": [],
                        },
                        {
                            "id": "post_add",
                            "schema": self.schemas["arith.addi"],
                            "operandVals": [["%mid"], ["%b"]],
                            "resultVals": [["%out"]],
                            "propTerms": [],
                            "regions": [],
                            "successors": [],
                        },
                        {
                            "id": "ret",
                            "schema": self.schemas["func.return"],
                            "operandVals": [["%out"]],
                            "resultVals": [],
                            "propTerms": [],
                            "regions": [],
                            "successors": [],
                        },
                    ],
                }],
            },
        }
        vtypes = {
            "%c": term_int(1),
            "%a": term_int(32),
            "%b": term_int(32),
            "%mid": term_int(32),
            "%out": term_int(32),
        }
        inlined, updated_types = lib.inline_to_native(host_comp, vtypes)
        # Host block split into entry + 3 callee blocks + continuation block = 5 blocks!
        self.assertEqual(len(inlined["body"]["blocks"]), 5)
        self.assertTrue(self.kernel.check_wf(inlined))

        mlir_asm = lib.emit_native_mlir(host_comp, vtypes)
        with ir.Context():
            mod = ir.Module.parse(mlir_asm)
            self.assertTrue(mod.operation.verify(), f"Multi-block inlined MLIR failed verify:\n{mlir_asm}")


if __name__ == "__main__":
    unittest.main()
