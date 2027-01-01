"""Type observations stay on ordered boundary positions, outside the operation list."""

import unittest

from mlir import ir

from mlir_ir_bridge import composite_to_mlir_generic, parse_mlir_func
from ods_to_essence import EssenceKernel, load_upstream_dialects
from term_json import tc_base, tc_eq_const, tc_var, term_float, term_int
from test_boundary import cfg, declaration, graph, node, transfer


CHOICE = """module {
  func.func @choice(%p:i1, %x:i8, %y:i8) -> (i8, i8) {
    cf.cond_br %p, ^a, ^b
  ^a: return %x, %x : i8, i8
  ^b: return %x, %y : i8, i8
  }
}"""


class BoundaryTypeTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.kernel = EssenceKernel()
        cls.schemas = load_upstream_dialects(("builtin", "func", "cf"))
        cls.cast = cls.schemas["builtin.unrealized_conversion_cast"]

    def convert(self, body, domains, steps=16):
        rule = dict(sourceDomain=tc_eq_const(term_int(8)), targetDomains=domains)
        target = dict(convertSignature=True, atomic=True, typeConversions=[rule])
        return self.kernel.dialect_convert(body, target, [], self.cast, max_steps=steps)

    def test_import_and_repeated_providers(self):
        generic, _ = parse_mlir_func(CHOICE, self.schemas)
        body, _ = parse_mlir_func(CHOICE, self.schemas, preserve_concrete_types=True)
        self.assertEqual(generic["body"], body["body"])
        b = body["boundary"]
        self.assertEqual(b["resultTypes"], [[0, term_int(8)], [1, term_int(8)]])
        b["resultTypes"][1][1] = term_int(16)
        self.assertTrue(self.kernel.derive(body)["unsat"])
        b["resultTypes"][1] = [2, term_int(8)]
        self.assertFalse(self.kernel.derive(body)["wellFormed"])

    def test_split_and_redirect(self):
        body, _ = parse_mlir_func(CHOICE, self.schemas, preserve_concrete_types=True)
        types = [term_int(16), term_int(32)]
        for fuel in (0, 1, 8):
            r = self.convert(body, list(map(tc_eq_const, types)), fuel)
            self.assertTrue(r["converted"])
            self.assertEqual(r["signatureVerdict"], "accept")
            b = r["host"]["boundary"]
            self.assertEqual(b["resultTypes"], [[i, t] for i, t in enumerate(types * 2)])
            self.assertEqual([t for _, t in b["inputTypes"]], [term_int(1)] + types * 2)
        self.assertTrue(r["castFree"])
        text = composite_to_mlir_generic(r["host"], dict(b["inputTypes"]), require_types=True)
        with ir.Context():
            self.assertTrue(ir.Module.parse(text).operation.verify())

    def test_partial_type_survives_cast_removal(self):
        text = "module { func.func @id(%x:i8) -> i8 { return %x : i8 } }"
        body, _ = parse_mlir_func(text, self.schemas, preserve_concrete_types=True)
        r = self.convert(body, [tc_base("builtin", "float")])
        self.assertTrue(r["castFree"])
        self.assertEqual(r["signatureVerdict"], "unknown")
        d = self.kernel.derive(r["host"])
        for t, expected in [(term_int(32), "reject"), (term_float("f", 32), "accept")]:
            self.assertEqual(self.kernel.instantiate(d["schema"], terms={"ext:arg0": t})["verdict"], expected)

    def test_fresh_parameters_even_without_source_pins(self):
        # A local use determines the source type without specializing its signature.
        read = dict(declaration("read"), results=[], formula=dict(core=[
            dict(kind="termSat", var="i", constraint=tc_eq_const(term_int(8)))]))
        give = dict(transfer("yield"), operands=[dict(name="vals", rangeVar="vs", variadicity="variadic")])
        body = cfg("host", [dict(id="use", schema=read, operandVals=[["x"]]),
                            dict(id="out", schema=give, operandVals=[["x"]])], ["x"], ["x"])
        r = self.convert(body, [tc_var("a0"), tc_var("a0")])
        self.assertTrue(r["converted"])
        pins = r["host"]["boundary"]["portConstraints"]
        self.assertEqual([(key["side"], key["index"]) for key, _ in pins],
                         [("input", 0), ("input", 1), ("output", 0), ("output", 1)])
        a, b, c, d = [t["var"] for _, t in pins]
        self.assertEqual((a, c), (b, d))
        self.assertNotEqual(a, c)
        self.assertNotIn("a0", (a, c))

    def test_pinned_result_is_a_match_premise(self):
        def fragment(name, width=None):
            body = graph(name, [node("use", declaration(name), "x", "out")], ["x"], ["out"])
            if width:
                body["boundary"]["resultTypes"] = [[0, term_int(width)]]
            return body

        lhs, rhs = fragment("old", 8), fragment("new", 8)
        for width in (None, 8, 16):
            body = fragment("old", width)
            one = self.kernel.apply_rewrite(body, lhs, rhs, block_idx=0, start_idx=0, end_idx=1,
                                            operand_vals=["x"], result_vals=["out"])
            many = self.kernel.greedy_rewrite(body, [dict(name="replace", lhs=lhs, rhs=rhs)], enable_dce=False)
            self.assertEqual(one["applied"], width == 8)
            self.assertEqual(many["stepsApplied"], int(width == 8))
