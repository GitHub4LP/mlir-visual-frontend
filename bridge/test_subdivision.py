"""Declared subdivisions constrain the range and travel with its occurrences."""

import unittest
from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory

from composite_lib import CompositeLibrary
from mlir_ir_bridge import composite_to_mlir_generic, parse_mlir_func
from ods_to_essence import EssenceKernel, audit_schema_import, load_dialect_schemas, load_upstream_dialects
from term_json import term_atom, term_ctor, term_int
from test_invocation import split
from verification import verify_mlir_cpp


def cuts(*sizes):
    xs = [term_atom("int", value=n) for n in sizes]
    return term_ctor("builtin", "denseI32Array", [dict(kind="list", elems=xs)])


class TestSubdivision(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.kernel = EssenceKernel()
        with TemporaryDirectory() as tmp:
            path = Path(tmp) / "groups.td"
            path.write_text("""include "mlir/IR/OpBase.td"
            def D : Dialect { let name = "trial"; let cppNamespace = "::trial"; }
            def Pack : Op<D, "pack"> {
              let arguments = (ins I1:$gate, VariadicOfVariadic<AnyType, "cuts">:$batch,
                                   DenseI32ArrayAttr:$cuts);
            }
            """)
            cls.schema = load_dialect_schemas(str(path))["trial.pack"]

    def test_declaration_integrity(self):
        s = deepcopy(self.schema)
        self.assertEqual(audit_schema_import(s)["silentDrops"], 0)
        bindings = s["mechanisms"]["segment"]["subdivisions"]
        self.assertEqual(bindings, [dict(slot=1, field="cuts")])
        bindings.clear()
        self.assertGreater(audit_schema_import(s)["silentDrops"], 0)
        report = self.kernel.refine(self.schema, s)
        self.assertFalse(report["refines"])
        self.assertIn("slots", {v["dimension"] for v in report["violations"]})

    def test_size_equation_decides_widths_and_survives_reuse(self):
        lib = CompositeLibrary({"trial.pack": self.schema})
        for widths in ([2, 0, 1], [0, 1, 2], [0], []):
            value = cuts(*widths)
            op = lib.compose("g", {"p": "trial.pack"}, [], properties={"p": {"cuts": value}})
            self.assertEqual(len(op.schema["operands"]), 1 + sum(widths))
            body = op.impl
            for _ in range(2):
                body = lib.inline_report(body)["host"]
                node, = body["body"]["blocks"][0]["nodes"]
                self.assertEqual(node["propTerms"][0]["term"], value)
                self.assertEqual([len(xs) for xs in node["operandVals"]], [1, sum(widths)])
                self.assertEqual(sum(c["kind"] == "sum" for c in node["schema"]["formula"]["core"]), 1)
            body["body"]["blocks"][0]["nodes"][0]["propTerms"][0]["term"] = cuts(sum(widths) + 1)
            report = self.kernel.derive(body)
            self.assertTrue(report["unsat"])
            self.assertFalse(report["wellFormed"])

    def test_invalid_lengths_and_materialization_budget(self):
        def build(ws, budget):
            return self.kernel.assemble("g", {"p": self.schema}, [], [],
                                        properties={"p": {"cuts": cuts(*ws)}}, budget=budget)

        for widths in ([-1, 4], [2**31]):
            self.assertEqual(build(widths, 4)["verdict"], "reject")
        over = build([2, 2], 4)
        self.assertIsNone(over["graph"])
        self.assertEqual(over["verdict"], "unknown")
        self.assertIn("budget", over["issue"])
        self.assertIsNotNone(build([2, 2], 5)["graph"])
        for widths in ([1, 2], [3, 1], [-1, 4]):
            r = self.kernel.instantiate(self.schema, terms={"prop:cuts": cuts(*widths)},
                                        ranges={"in_r:batch": [term_int(8)] * 3})
            self.assertEqual(r["constraintVerdict"] == "reject", widths != [1, 2])

    def test_repeated_predecessor_edits_and_empty_middle_group(self):
        schemas = load_upstream_dialects(["cf", "func", "builtin"])
        src = """module { func.func @f(%i: i32, %x: i8, %z: i8) -> i8 {
          cf.switch %i : i32, [default: ^b0(%x : i8), 1: ^b1(%x,%z : i8,i8),
                               2: ^b2, 3: ^b3(%x : i8)]
        ^b0(%u:i8): return %u:i8
        ^b1(%y:i8,%w:i8): return %y:i8
        ^b2: return %z:i8
        ^b3(%v:i8): return %v:i8
        }}"""
        g, types = parse_mlir_func(src, schemas, preserve_concrete_types=True)
        target = dict(split(), mode="partial", legalDialects=["cf", "func", "builtin"], convertSignature=False)
        cast = schemas["builtin.unrealized_conversion_cast"]
        for limit, expected in [(1, [2, 0, 1]), (2, [4, 0, 1]), (3, [4, 0, 2])]:
            r = self.kernel.dialect_convert(g, target, [], cast, max_steps=limit, value_types=types)
            self.assertTrue(r["converted"])
            term = r["host"]["body"]["blocks"][0]["nodes"][-1]
            prop = next(p for p in term["propTerms"] if p["name"] == "case_operand_segments")
            self.assertEqual(prop["term"], cuts(*expected))
            text = composite_to_mlir_generic(r["host"], {**types, **dict(r["generatedTypes"])})
            verify_mlir_cpp(text, r["host"])
