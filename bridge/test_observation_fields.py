"""Use the same term sources as static inference, including construction and projection."""

import unittest
from copy import deepcopy

from composite_lib import CompositeLibrary
from term_json import tc_param, tc_var, term_ctor, term_int
from test_observation import declaration, graph, use


class FieldTest(unittest.TestCase):
    def setUp(self):
        s = declaration("combine")["schema"]
        s["properties"] = [dict(name=a, termVar=a) for a in ("box", "value")]
        s["formula"]["core"] = [dict(kind="termSat", var="box",
                                     constraint=tc_param("fresh", "Box", [tc_var("value")]))]
        self.lib = CompositeLibrary({"trial.combine": s})
        swap = dict(inputs=[1, 1], outputs=[1], arguments=[1, 0], results=[0],
                    conditions=[["allowed", [2, 3]]])
        self.lib.declare_observation("trial.combine", [swap])

    def publish(self, key):
        g = graph("read_" + key, [use("combine", "xy", "z")])
        g["boundary"]["properties"] = [
            dict(slot=dict(name="slot", termVar="formal"), binding=dict(nodeId="make_z", propName=key))]
        return self.lib.define_composite(g)

    def test_independent_sources_compose(self):
        value = term_int(19)
        box = term_ctor("fresh", "Box", [value])
        fixed = [dict(parameter=dict(term=t)) for t in [box, value]]
        for key, argument, other, constructor in [("box", box, 3, "field"), ("value", value, 2, "ctor")]:
            d = self.publish(key)
            args = d.contract["terms"][0]["args"]
            self.assertIn(constructor, args[other]["parameter"])
            n = use(d.schema["name"], "xy", "z")
            n["propTerms"] = [dict(name="slot", term=argument)]
            caller = self.lib.define_composite(graph("actual_" + key, [n]))
            self.assertEqual(caller.contract["terms"][0]["args"], [0, 1] + fixed)
            answer = self.lib.observe("trial.actual_" + key, [1, 0])
            for premise in answer["transport"]["equations"]["any"]:
                self.assertEqual(premise["args"], fixed)
        same = self.lib.observe("trial.actual_box", [0, 1], replacement="trial.actual_value")
        self.assertEqual(same["transport"]["equations"], "proved")

    def test_scope_and_missing_arguments(self):
        op = self.publish("box")
        g = graph("unfilled", [use("read_box", "xy", "z")])
        d = self.lib.define_composite(g)
        self.assertEqual(d.contract["terms"][0]["pending"],
                         [dict(dialect="trial", name="read_box", field="formal")])
        broken = deepcopy(op.contract)
        broken["terms"][0]["args"][-1]["parameter"]["field"]["of"]["var"] = "private"
        env = [dict(schema=self.lib.get("trial.combine").schema, actions=[])]
        with self.assertRaisesRegex(RuntimeError, "Unbound contract field"):
            self.lib.kernel.observe(env, g, [0, 1], contracts=[broken])
