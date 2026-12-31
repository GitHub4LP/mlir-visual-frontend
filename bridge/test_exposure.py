"""The visibility of a local effect depends on the caller's whole selection."""

import unittest

from test_boundary import declaration, graph, node, returned_tuples
from ods_to_essence import EssenceKernel


def access(kind):
    s = declaration(kind)
    s["mechanisms"]["effect"]["effects"]["effects"] = [
        dict(kind=kind, target=dict(kind="operandSlot", index=0))]
    return s


def producer():
    return node("new", declaration("A", allocate=True), None, "v")


def call(schema, *names):
    return dict(id="use", schema=schema, operandVals=[], resultVals=[[x] for x in names])


class ExposureTest(unittest.TestCase):
    kernel = EssenceKernel()

    def publish(self, g):
        d = self.kernel.derive(g)
        self.assertTrue(d["wellFormed"], d["wfDiagnostics"])
        return d["schema"]

    def effects(self, g):
        return self.publish(g)["mechanisms"]["effect"]["effects"]

    def test_repeated_positions_and_consumers(self):
        # Retain no private graph. Compare effects on both sides of each cut.
        read = access("read")
        direct = [producer(), node("r", read, "v", "unused")]
        pair = self.publish(graph("pair", [producer()], [], ["v", "v"]))
        inside = self.publish(graph("inside", direct, [], ["v", "v"]))
        swapped = self.publish(graph("swap", [call(pair, "l", "r")], [], ["r", "l"]))
        for outputs in ([], ["x"], ["y"], ["x", "y"], ["y", "x", "y"]):
            expected = self.effects(graph("flat", direct, [], ["v"] * len(outputs)))
            for nodes in ([call(inside, "x", "y")],
                          [call(swapped, "x", "y"), node("r", read, "y", "unused")]):
                self.assertEqual(self.effects(graph("reused", nodes, [], outputs)), expected)
            if len(outputs) > 1:
                self.assertEqual([e["kind"] for e in expected["effects"]], ["alloc", "read"])
                for support in expected["supports"]:
                    self.assertEqual(support["owners"], list(range(len(outputs))))

    def test_possible_is_not_definite(self):
        # The first result can carry either a local resource or the input.
        g = returned_tuples(["v", "%x"], ["%x", "%y"])
        g["body"]["blocks"][1]["nodes"].insert(0, producer())
        schema = self.publish(g)
        support, = schema["mechanisms"]["effect"]["effects"]["supports"]
        self.assertEqual((support["positions"], support["owners"]), ([0], []))
        choice = dict(call(schema, "x", "y"), operandVals=[["a"], ["b"]])
        write = node("write", access("write"), "x", "unused")
        for outs, kinds in (([], ["write"]), (["y"], ["write"]), (["x"], ["alloc", "write"])):
            actual = self.effects(graph("use", [choice, write], ["a", "b"], outs))
            self.assertCountEqual([e["kind"] for e in actual["effects"]], kinds)

    def test_distinct_resources_and_unconditional_effect(self):
        other = node("second", declaration("A", allocate=True), None, "w")
        ambient = declaration("write")
        ambient["mechanisms"]["effect"]["effects"]["effects"] = [
            dict(kind="write", target=dict(kind="global"))]
        pair = self.publish(graph("pair", [producer(), other, node("io", ambient, "w", "unused")],
                                  [], ["v", "v", "w", "w"]))
        for outputs in ([], ["l"], ["r"], ["l", "r"]):
            outer = graph("outer", [call(pair, "l", "x", "y", "r")], [], outputs)
            es = self.effects(outer)["effects"]
            self.assertCountEqual([e["kind"] for e in es], ["write"] + ["alloc"] * len(outputs))

    def test_one_element_is_not_a_fixed_slot(self):
        g = graph("packed", [producer()], [], ["v"])
        g["boundary"]["results"][0]["slot"] = dict(name="pack", rangeVar="vs", variadicity="variadic")
        schema = self.publish(g)
        support, = schema["mechanisms"]["effect"]["effects"]["supports"]
        self.assertEqual(support, dict(widths=[1], positions=[0], owners=[0]))
        for names in ([], ["x"], ["x", "y"]):
            use = dict(call(schema), resultVals=[names])
            events = self.effects(graph("caller", [use], [], []))["effects"]
            self.assertEqual([e["target"] for e in events], [] if len(names) == 1 else [dict(kind="global")])

    def test_untrusted_partition(self):
        pair = self.publish(graph("pair", [producer()], [], ["v", "v"]))
        evidence = pair["mechanisms"]["effect"]["effects"]["supports"]
        evidence[0]["widths"] = [2]
        use = graph("use", [call(pair, "a", "b")], [], [])
        self.assertEqual(self.effects(use)["effects"][0]["target"], dict(kind="global"))
        evidence[0]["positions"] = [9]
        with self.assertRaisesRegex(RuntimeError, "Invalid effect support"):
            self.kernel.derive(use)
