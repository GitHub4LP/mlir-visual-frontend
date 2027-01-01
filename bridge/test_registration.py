"""Ordinary publication and symbolic reuse must share one declaration."""

import unittest

from composite_lib import CompositeError, CompositeLibrary
from test_observation import declaration, graph, use


class RegistrationTest(unittest.TestCase):
    swap = dict(inputs=[1, 1], outputs=[1], arguments=[1, 0], results=[0])

    def setUp(self):
        self.lib = CompositeLibrary({"trial." + n: declaration(n)["schema"] for n in ("f", "s")})

    def test_publish_once(self):
        lib = self.lib
        for primitive in ("trial.f", "trial.s"):
            lib.declare_observation(primitive)
        pair = [use("f", "xy", "u"), use("f", "yx", "v")]
        tail = use("s", "uv", "z")
        for g in [graph("pair", pair, "uv"), graph("wrap", [use("pair", "xy", "uv"), tail]),
                  graph("outer", [use("wrap", "xy", "z")]), graph("flat", pair + [tail])]:
            d = lib.define_composite(g)
            self.assertEqual(d.schema, d.contract["schema"])
            self.assertEqual(d.schema, lib.kernel.derive(d.impl)["schema"])
            self.assertEqual(lib.kernel.formation(d.schema)["verdict"], d.derived_report["wfVerdict"])
        self.assertNotIn("schema", tail)
        with self.assertRaises(CompositeError):
            lib.declare_observation("trial.wrap", [self.swap])
        # Changing the theory never requires republishing the terms.
        for laws, expected in [([], "unknown"), ([self.swap], "accept"), ([], "unknown")]:
            lib.declare_observation("trial.s", laws)
            answer = lib.observe("trial.outer", [1, 0], replacement="trial.flat")
            self.assertEqual(answer["transport"]["verdict"], expected)
            self.assertEqual(answer["wellFormedness"], [])
        lib.get("trial.f").schema["formula"]["opaques"].append(dict(id="new"))
        first = lib.get("trial.pair").impl["body"]["blocks"][0]["nodes"][0]
        self.assertEqual(first["schema"]["formula"]["opaques"], [])
        with self.assertRaisesRegex(RuntimeError, "dependency trial.f"):
            lib.observe("trial.outer", [1, 0])

    def test_missing_provider_keeps_static_contract(self):
        primitive = self.lib.get("trial.f").schema
        primitive["mechanisms"] = dict(placement=dict(hasParent=["owner"]))
        op = self.lib.define_composite(graph("first", [use("f", "xy", "z")]))
        self.assertEqual(op.derived_report["wfVerdict"], "unknown")
        wrong = self.lib.kernel.formation(op.schema, environment=dict(owners=["elsewhere"]))
        self.assertEqual(wrong["verdict"], "reject")
        need, = op.contract["terms"][0]["pending"]
        self.assertEqual((need["dialect"], need["name"], need["position"]), ("trial", "f", 0))
        # Even the identity wiring needs a stable value at this position.
        self.assertEqual(self.lib.observe("trial.first", [0, 1])["correspondence"], [["unknown"]])

    def test_result_support_across_publications(self):
        lib = self.lib
        lib.declare_observation("trial.s", [self.swap])
        mixed = graph("mixed", [use("f", "xy", "u"), use("s", "xy", "v")], "uv")
        part = lib.define_composite(mixed)
        self.assertIn("pending", part.contract["terms"][0])
        self.assertEqual(lib.observe("trial.mixed", [1, 0])["correspondence"],
                         [["unknown", "unknown"], ["unknown", "proved"]])
        lib.define_composite(graph("swap", [use("mixed", "xy", "uv")], "vu"))
        lib.define_composite(graph("pick", [], "y"))
        for args, expected in [("vu", "accept"), ("uv", "unknown")]:
            name = "wrapper_" + args
            lib.define_composite(graph(name, [use("swap", "xy", "uv"), use("pick", args, "z")]))
            report = lib.observe("trial." + name, [1, 0])
            self.assertEqual(report["transport"]["verdict"], expected)

    def test_unknown_value_still_restricts_types_and_effects(self):
        from ods_to_essence import tc_eq_const, term_int

        f = self.lib.get("trial.f").schema
        f["formula"]["core"] = [dict(kind="termSat", var="a", constraint=tc_eq_const(term_int(8)))]
        write = dict(kind="write", target=dict(kind="global"))
        f["mechanisms"] = dict(effect=dict(effects=dict(kind="known", effects=[write])))
        self.lib.define_composite(graph("hidden", [use("f", "xy", "u")], "x"))
        rep = self.lib.observe("trial.hidden", [1, 0])
        self.assertEqual(rep["transport"]["types"], "reject")
        self.assertEqual(rep["contract"]["terms"], [0])
        self.assertEqual(rep["schema"]["mechanisms"]["effect"]["effects"]["effects"][0]["kind"], "write")

    def test_unbound_results_do_not_gain_equations(self):
        body = graph("pair", [use("f", "xy", "u"), use("f", "xy", "v")], "uv")
        op = self.lib.define_composite(body)
        self.assertEqual(op.contract["terms"][0], op.contract["terms"][1])
        report = self.lib.observe("trial.pair", [0, 1], results=[1, 0])
        self.assertEqual(report["transport"]["equations"], "unknown")
        self.assertEqual(report["correspondence"], [["unknown", "unknown"]] * 2)

    def test_ill_sized_public_binding(self):
        for key in ("operands", "results"):
            g = graph("ports", [], "x")
            g["boundary"][key][0]["vals"] = ["x", "y"]
            with self.assertRaises(CompositeError) as err:
                self.lib.define_composite(g)
            self.assertIn("Boundary", [item["law"] for item in err.exception.details])
