"""An attribute can vary independently in payload and MLIR type."""

import unittest
from copy import deepcopy

from mlir import ir

from mlir_ir_bridge import parse_mlir_func
from ods_to_essence import EssenceKernel, load_upstream_dialects, term_int, term_float, tc_eq_const
from test_boundary import graph, node, port


def export(kernel, schema):
    g = graph("wrapper", [node("site", schema, None, "x")], [], ["x"])
    g["boundary"]["properties"] = [dict(
        slot=dict(name="value", termVar="payload", typeVar="type"),
        binding=dict(nodeId="site", propName="value"),
    )]
    return kernel.derive(g)


class PropertyTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.schemas = load_upstream_dialects(["arith", "func"])
        cls.kernel = EssenceKernel()

    def literal(self, value, ty):
        body = f"func.func @f() -> {ty} {{ %v = arith.constant {value} return %v : {ty} }}"
        comp, _ = parse_mlir_func("module {" + body + "}", self.schemas)
        return comp["body"]["blocks"][0]["nodes"][0]

    def test_declared_type_through_abstraction(self):
        narrow = self.literal("7 : i8", "i8")
        wide = self.literal("7 : i16", "i16")
        self.assertEqual(narrow["propTerms"], wide["propTerms"])
        self.assertNotEqual(narrow["propTypes"], wide["propTypes"])
        with ir.Context():
            text = 'module { %x = "arith.constant"() <{value = 7 : i8}> : () -> i8 }'
            self.assertTrue(ir.Module.parse(text).operation.verify())
            with self.assertRaisesRegex(ir.MLIRError, "same type"):
                ir.Module.parse(text.replace("7 : i8", "7 : i16"))

        s = narrow["schema"]
        first = export(self.kernel, s)
        second = export(self.kernel, first["schema"])
        for report in (first, second):
            self.assertEqual(report["resultTypeSources"], [{"var": "type"}])
            self.assertEqual(report["schema"]["mechanisms"]["algebraic"]["inferableResultSlots"], [])
            self.assertEqual({p["varId"] for p in report["portDomains"]}, {"b0", "payload", "type"})
        sink = dict(dialect="check", name="sink", operands=[port("v")],
                    formula=dict(core=[dict(kind="termSat", var="v", constraint=tc_eq_const(term_int(8)))]))
        for schema in (s, first["schema"], second["schema"]):
            for sample, width in ((narrow, 8), (wide, 16)):
                n = dict(sample, schema=schema, resultVals=[["x"]])
                result = self.kernel.derive(graph("emit", [n], [], ["x"]))
                self.assertEqual(result["portDomains"][0]["domain"], tc_eq_const(term_int(width)))
                self.assertEqual(result["resultTypeSources"], [{"term": term_int(width)}])
                self.assertTrue(result["schema"]["formula"]["opaques"])
                use = dict(id="read", schema=sink, operandVals=[["x"]])
                self.assertEqual(self.kernel.derive(graph("read", [n, use], [], []))["unsat"], width != 8)

    def test_missing_and_independent_fields(self):
        for value, ty, expected in (("true", "i1", term_int(1)), ("3.0 : f32", "f32", term_float("f32", 32))):
            n = self.literal(value, ty)
            self.assertEqual(n["propTypes"], [["value", expected]])

        s = deepcopy(self.schemas["arith.constant"])
        s["formula"]["opaques"] = []
        n = dict(self.literal("7 : i8", "i8"), schema=s, propTypes=[], resultVals=[["x"]])
        result = self.kernel.derive(graph("open", [n], [], ["x"]))
        self.assertEqual(result["wfVerdict"], "unknown")
        hook, = result["schema"]["formula"]["opaques"]
        self.assertEqual(hook["id"], "property.type:value")
        self.assertEqual(len(set(hook["termDeps"])), 2)
