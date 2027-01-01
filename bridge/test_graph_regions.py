"""Storage order, result dependencies and feedback are different relations."""

import unittest
from itertools import permutations

from mlir import ir
from mlir_ir_bridge import parse_mlir_with_status
from ods_to_essence import EssenceKernel, load_upstream_dialects
from test_observation import declaration, graph, slot, use


class GraphRegions(unittest.TestCase):
    kernel = EssenceKernel()
    primitive = declaration("f")

    def observe(self, body, **kwargs):
        return self.kernel.observe([self.primitive], body, [0, 1], **kwargs)

    def test_storage_order(self):
        nodes = [use("f", "xy", "a"), use("f", "yx", "b"), use("f", "ba", "z")]
        direct = self.observe(graph("forward", nodes))["contract"]["terms"]
        for order in permutations(nodes):
            with self.subTest(order=[n["id"] for n in order]):
                answer = self.observe(graph("reordered", list(order)))
                self.assertEqual(answer["contract"]["terms"], direct)
                self.assertEqual(answer["correspondence"], [["proved"]])

    def test_real_dependency_is_a_result_position(self):
        pair = graph("pair", [use("f", "xx", "u"), use("f", "yy", "v")], "uv")
        provider = self.observe(pair)["contract"]
        # A node reads its own first result to compute its second.
        call = graph("call", [use("pair", "xu", "uv")], "uv")
        flat = graph("flat", [use("f", "xx", "u"), use("f", "uu", "v")], "uv")
        self.assertEqual(self.observe(call, contracts=[provider])["contract"]["terms"],
                         self.observe(flat)["contract"]["terms"])

        # Feed the second result back to itself. Only that observation stays open.
        cyclic = graph("cyclic", [use("pair", "xv", "uv")], "uv")
        result = self.observe(cyclic, contracts=[provider])
        self.assertEqual(result["correspondence"], [["proved", "unknown"], ["unknown", "unknown"]])
        contract = result["contract"]
        reason, = contract["terms"][1]["pending"]
        self.assertEqual((reason["feedback"]["name"], reason["feedback"]["position"]), ("pair", 1))
        outer = graph("outer", [use("cyclic", "xy", "uv")], "vu")
        reloaded = self.observe(outer, contracts=[contract])
        self.assertEqual(reloaded["contract"]["terms"], contract["terms"][::-1])

    def test_feedback_follows_actual_reads(self):
        # Two declarations form a cycle. A third reads it but is outside it.
        left, right = use("p", "xb", "a"), use("q", "ay", "b")
        reader = use("f", "ax", "z")
        env = [declaration(n) for n in ("p", "q", "f")]
        for nodes in ([left, right, reader], [reader, right, left, use("f", "xy", "w")]):
            summary = self.kernel.observe(env, graph("feedback", nodes), [0, 1])["contract"]
            needs = summary["terms"][0]["pending"]
            self.assertCountEqual([n["feedback"]["name"] for n in needs], ["p", "q"])

    def test_unread_feedback_and_failed_binding(self):
        good = use("f", "xy", "z")
        # The feedback is irrelevant to z. The declaration must still match.
        loop = use("f", "uy", "u")
        nodes = [good, loop]
        out = self.observe(graph("keep", nodes))
        self.assertEqual(out["contract"]["terms"], self.observe(graph("direct", [good]))["contract"]["terms"])
        loop["operandVals"].pop()
        with self.assertRaises(RuntimeError):
            self.observe(graph("broken", nodes))

    def test_registered_graph_region(self):
        schemas = load_upstream_dialects(["builtin", "arith"])
        env = [dict(schema=schemas[key]) for key in ("arith.addi", "arith.constant")]
        for lhs in ("%one", "%sum"):
            text = f"""module {{
              %sum = arith.addi {lhs}, %one : i32
              %one = arith.constant 1 : i32
            }}"""
            with ir.Context():
                self.assertTrue(ir.Module.parse(text).operation.verify())
            body, _, status = parse_mlir_with_status(text, schemas, is_module=True)
            self.assertNotEqual(status["status"], "fallback")
            total, one = body["body"]["blocks"][0]["nodes"]
            self.assertEqual(total["operandVals"][1], one["resultVals"][0])
            body["boundary"]["results"] = [dict(slot=slot("out"), vals=total["resultVals"][0])]
            report = self.kernel.derive(body)
            self.assertTrue(report["wellFormed"])
            self.assertFalse(report["unsat"])
            term, = self.kernel.observe(env, body, [])["contract"]["terms"]
            if lhs == "%one":
                self.assertEqual(term["args"][0], term["args"][1])
            else:
                self.assertEqual(term["pending"][0]["feedback"]["position"], 0)

    def test_cfg_still_requires_dominance(self):
        reverse = graph("bad", [use("f", "uy", "z"), use("f", "xy", "u")])
        reverse["boundary"]["regionKind"] = reverse["body"]["kind"] = "ssaCFG"
        for n in reverse["body"]["blocks"][0]["nodes"]:
            n.pop("use")
            n["schema"] = self.primitive["schema"]
        d = self.kernel.derive(reverse)
        self.assertEqual(d["wfVerdict"], "reject")
        self.assertTrue(any(m["law"] == "L1" for m in d["wfDiagnostics"]))
