"""Position-indexed attributes follow a signature's ordered correspondence."""

import unittest
from copy import deepcopy

from mlir import ir

from mlir_ir_bridge import composite_to_mlir_generic, parse_mlir_func, parse_mlir_module
from ods_to_essence import EssenceKernel, load_upstream_dialects
from test_invocation import split


SOURCE = """module {
  func.func @mark(%a: i8, %b: i64 {trial.id = 17 : i8}) -> (i8, i64 {trial.tag = "second"}) {
    return %a, %b : i8, i64
  }
  func.func @use(%x: i8, %y: i64) -> (i8, i64) {
    %a, %b = "func.call"(%x, %y) {callee = @mark,
      arg_attrs = [{}, {trial.id = 19 : i16}], res_attrs = [{}, {trial.tag = "end"}]
    } : (i8, i64) -> (i8, i64)
    return %a, %b : i8, i64
  }
}"""


class TestIndexedFields(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.kernel = EssenceKernel()
        cls.schemas = load_upstream_dialects(["builtin", "func"])
        cls.cast = cls.schemas["builtin.unrealized_conversion_cast"]
        cls.target = dict(split(), mode="full", legalDialects=["func", "builtin"])

    def convert(self, parser, text=SOURCE):
        host, types = parser(text, self.schemas)
        report = self.kernel.dialect_convert(host, self.target, [], self.cast, value_types=types)
        self.assertTrue(report["converted"])
        types.update(report["generatedTypes"])
        return composite_to_mlir_generic(report["host"], types)

    def test_move_surviving_annotations(self):
        with ir.Context():
            for parser in (parse_mlir_func, parse_mlir_module):
                m = ir.Module.parse(self.convert(parser))
                self.assertTrue(m.operation.verify())
                mark = m.body.operations[0]
                self.assertEqual(str(mark.attributes["arg_attrs"]), "[{}, {}, {trial.id = 17 : i8}]")
                self.assertEqual(str(mark.attributes["res_attrs"]), '[{}, {}, {trial.tag = "second"}]')
                if parser == parse_mlir_module:
                    caller = m.body.operations[1]
                    call, = [op for op in caller.regions[0].blocks[0].operations
                             if op.operation.name == "func.call"]
                    self.assertEqual(str(call.attributes["arg_attrs"]), "[{}, {}, {trial.id = 19 : i16}]")
                    self.assertEqual(str(call.attributes["res_attrs"]), '[{}, {}, {trial.tag = "end"}]')

    def test_nonempty_annotations_need_a_split_rule(self):
        for parser in (parse_mlir_func, parse_mlir_module):
            text = SOURCE.replace("%a: i8,", '%a: i8 {trial.split = "once"},')
            host, types = parser(text, self.schemas)
            result = self.kernel.dialect_convert(host, self.target, [], self.cast, value_types=types)
            self.assertTrue(result["rolledBack"])
            self.assertFalse(result["converted"])
            self.assertEqual(result["signatureVerdict"], "unknown")
            issue, = result["pendingSignatureUses"]
            self.assertEqual(issue["field"], "arg_attrs")
            self.assertIn("position 0", issue["reason"])
        text = SOURCE.replace('res_attrs = [{},', 'res_attrs = [{trial.mode = "once"},')
        host, types = parse_mlir_module(text, self.schemas)
        result = self.kernel.dialect_convert(host, self.target, [], self.cast, value_types=types)
        issue, = result["pendingSignatureUses"]
        self.assertEqual(issue["field"], "res_attrs")
        self.assertNotEqual(issue["user"], issue["target"])

    def test_role_survives_renaming(self):
        h, types = parse_mlir_module(SOURCE, deepcopy(self.schemas))
        mark = h["body"]["blocks"][0]["nodes"][0]
        props = mark["schema"]["properties"]
        next(p for p in props if p["name"] == "arg_attrs")["name"] = "labels"
        actual = next(p for p in mark["propTerms"] if p["name"] == "arg_attrs")
        actual["name"] = "labels"
        r = self.kernel.dialect_convert(h, self.target, [], self.cast, value_types=types)
        changed = r["host"]["body"]["blocks"][0]["nodes"][0]
        new = next(p for p in changed["propTerms"] if p["name"] == "labels")
        self.assertEqual(new["term"]["elems"], [dict(kind="dict", entries=[]), *actual["term"]["elems"]])
        actual["term"]["elems"].pop()
        self.assertFalse(self.kernel.derive(h)["wellFormed"])
