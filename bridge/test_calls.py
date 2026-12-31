"""Reuse external requirements under a single joint assignment."""

import unittest

from ods_to_essence import EssenceKernel, ie_var, tc_base, tc_param, tc_var
from test_boundary import declaration, port
from test_signature import field, wrap


def call(term="a", size="i", group="ra"):
    return dict(id="external", termDeps=[term, "c"], intDeps=[ie_var(size)], rangeDeps=[group, "rc"])


class TestCalls(unittest.TestCase):
    kernel = EssenceKernel()

    def test_only_proved_equal_arguments_can_replace_each_other(self):
        def schema(*calls):
            core = [dict(kind="termEq", lhs="a", rhs="b")]
            core.extend(dict(kind="intRel", cmp="le", lhs=ie_var(x), rhs=ie_var(y))
                        for x, y in [("i", "j"), ("j", "i"), ("i", "k")])
            return dict(dialect="user", name="request", operands=[port(x) for x in "abc"],
                        formula=dict(core=core, opaques=list(calls)))

        source, equivalent = call(), call("b", "j", "rb")
        self.assertEqual(self.kernel.refine(schema(source), schema(equivalent, equivalent))["verdict"], "accept")
        for new in [dict(equivalent, id="other"), dict(equivalent, termDeps=["c", "b"]),
                    dict(equivalent, intDeps=[ie_var("k")]), dict(equivalent, rangeDeps=["rc", "ra"]),
                    dict(equivalent, rangeDeps=["ra"])]:
            with self.subTest(request=new):
                target = schema(equivalent, new)
                r = self.kernel.refine(schema(source), target)
                self.assertEqual(r["verdict"], "unknown")
                self.assertEqual(r["unmatchedCalls"], [new])
                strengthened = schema(source, *r["unmatchedCalls"])
                self.assertEqual(self.kernel.refine(strengthened, target)["verdict"], "accept")

    def test_private_inputs_used_only_by_a_verifier(self):
        def schema(x):
            p = dict(id="external", termDeps=[x], intDeps=[ie_var(x)], rangeDeps=[x])
            return dict(dialect="user", name="hidden", formula=dict(core=[], opaques=[p]))

        self.assertEqual(self.kernel.refine(schema("before"), schema("after"))["verdict"], "accept")

    def test_joint_domain_and_opaque_inputs_across_abstractions(self):
        box = tc_param("user", "box", [tc_var("o")])
        core = [dict(kind="termSat", var="i", constraint=box),
                dict(kind="termSat", var="o", constraint=tc_base("user", "value"))]
        hook = dict(id="read", termDeps=["i", "o"], rangeDeps=["ri", "ro"], intDeps=[])
        for atoms in [core, [dict(kind="termEq", lhs="i", rhs="o")]]:
            raw = dict(declaration("fresh"), properties=[field("a")], formula=dict(core=atoms, opaques=[hook]))
            previous = raw
            for key in ["b", "c"]:
                d = self.kernel.derive(wrap(previous, key))
                self.assertEqual(d["wfVerdict"], "unknown")
                self.assertEqual([p["id"] for p in d["schema"]["formula"]["opaques"]], ["read"])
                previous = d["schema"]
                self.assertEqual(self.kernel.refine(raw, previous)["verdict"], "accept")
