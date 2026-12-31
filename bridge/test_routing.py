"""Transfer positions drive equality, origins and conversion under one routing premise."""

import copy
import unittest
from unittest.mock import patch

from mlir_ir_bridge import parse_mlir_with_status
from ods_to_essence import EssenceKernel, load_upstream_dialects

LOOP = """module {
func.func @foo(%c : i1, %a : i32, %b : i64) -> i64 {
  %result = scf.while (%x = %a) : (i32) -> i64 {
    scf.condition(%c) %b : i64
  } do {
  ^bb0(%y: i64):
    scf.yield %a : i32
  }
  return %result : i64
}
}"""


class RoutingTest(unittest.TestCase):
    kernel = EssenceKernel()

    @classmethod
    def setUpClass(cls):
        cls.schemas = load_upstream_dialects(["arith", "func", "scf", "builtin"])

    def lower(self):
        return parse_mlir_with_status(LOOP, self.schemas, preserve_concrete_types=True)

    def convert(self, graph):
        target = dict(legalDialects=["scf", "func", "arith", "essence"], mode="full", atomic=True)
        return self.kernel.dialect_convert(graph, target, [], self.schemas["builtin.unrealized_conversion_cast"])

    @staticmethod
    def flow(graph):
        return graph["body"]["blocks"][0]["nodes"][0]["schema"]["mechanisms"]["flow"]

    def test_region_points(self):
        g, _, status = self.lower()
        self.assertTrue(any(e.get("hook", "").endswith(".getLoopResults") and
                            e["answer"] == "absent" for e in status["events"]))
        d = self.kernel.derive(g)
        self.assertFalse(d["unsat"])
        self.assertEqual(d["schema"]["mechanisms"]["effect"]["aliasing"],
                         [dict(resultSlot=0, operandSlot=2)])
        converted = self.convert(g)
        self.assertTrue(converted["converted"])
        self.assertEqual(converted["coConversion"]["regionVerdict"], "accept")
        plan = self.flow(g)["routing"]["observed"]["plan"]
        exits = [e for e in plan["edges"] if not e["target"]["point"]]
        self.assertEqual([e["source"] for e in exits], [dict(point=1, indices=[1])])
        # Feed the boolean control instead. The same evidence changes type
        # constraints and provenance. Custom compatibility stays open.
        exits[0]["source"]["indices"] = [0]
        self.assertTrue(self.kernel.derive(g)["unsat"])
        plan["exact"] = False
        custom = self.kernel.derive(g)
        self.assertFalse(custom["unsat"])
        self.assertEqual(custom["schema"]["mechanisms"]["effect"]["aliasing"],
                         [dict(resultSlot=0, operandSlot=0)])
        self.assertEqual(self.convert(g)["coConversion"]["regionVerdict"], "unknown")

    def test_incomplete_or_mismatched_plan(self):
        with patch("roles.read_routes", None):
            g, _, _ = self.lower()
        self.assertEqual(self.flow(g)["routing"], "pending")
        d = self.kernel.derive(g)
        self.assertFalse(d["unsat"])
        self.assertEqual({e["operandSlot"] for e in d["schema"]["mechanisms"]["effect"]["aliasing"]},
                         {0, 1, 2})
        self.assertEqual(self.convert(g)["coConversion"]["regionVerdict"], "unknown")
        g, _, _ = self.lower()
        for bad in ([], [99]):
            h = copy.deepcopy(g)
            edge = self.flow(h)["routing"]["observed"]["plan"]["edges"][0]
            edge["source"]["indices"] = bad
            self.assertFalse(self.kernel.diagnose_wf(h)["wellFormed"])
