"""Check one declaration across renaming, abstraction and a port conversion."""

import unittest

from ods_to_essence import EssenceKernel
from test_boundary import declaration, graph, node, port


def field(prefix, key="data"):
    return dict(name=key, termVar=prefix + "payload", typeVar=prefix + "type")


def wrap(schema, prefix, key="data"):
    g = graph(prefix, [node("use", schema, "%x", "%y")], ["%x"], ["%y"])
    g["boundary"]["properties"] = [
        dict(slot=field(prefix, key), binding=dict(nodeId="use", propName="data"))
    ]
    return g


class TestSignature(unittest.TestCase):
    kernel = EssenceKernel()

    def test_same_flat_values_do_not_determine_a_signature(self):
        def schema(**kwargs):
            return dict(dialect="fresh", name="s", **kwargs)

        region = dict(name="body", entryArgRange="in", yieldedRange="out")
        edge = dict(name="dst", argRange="r")
        payload = dict(name="data", termVar="x")
        for a, b in [
            (schema(properties=[dict(payload, typeVar="t")]),
             schema(properties=[payload, dict(name="tag", termVar="t")])),
            (schema(regions=[dict(region, kind="graphRegion")]),
             schema(regions=[dict(region, kind="ssaCFG")])),
            (schema(successors=[dict(edge, variadicity="variadic")]),
             schema(successors=[dict(edge, variadicity="single")])),
        ]:
            with self.subTest(source=a):
                r = self.kernel.refine(a, b)
                self.assertEqual(r["constraintVerdict"], "accept")
                self.assertEqual(r["verdict"], "reject")
                self.assertFalse(r["refines"])
                self.assertEqual([v["dimension"] for v in r["violations"]], ["slots"])

        a = schema(operands=[port("x"), dict(port("y"), elemVar=None)])
        b = schema(operands=[dict(port("x"), elemVar=None), port("y")])
        changed = self.kernel.refine(a, b)
        self.assertEqual(changed["verdict"], "reject")
        self.assertIn("slots", [v["dimension"] for v in changed["violations"]])

    def test_repeated_abstraction_and_explicit_port_conversion(self):
        raw = dict(declaration("seed"), properties=[field("a")])
        lhs = wrap(raw, "b")
        first = self.kernel.derive(lhs)["schema"]
        rhs = wrap(first, "c")
        second = self.kernel.derive(rhs)["schema"]
        for a, b in [(raw, first), (first, second), (raw, second)]:
            self.assertEqual(self.kernel.refine(a, b)["verdict"], "accept")

        for target, ok in [(rhs, True), (wrap(first, "d", "changed"), False)]:
            r = self.kernel.check_morphism(lhs, target, [1], [1], changes_types=True)
            self.assertFalse(r["isIdentity"])
            self.assertEqual(r["constraintVerdict"], "accept")
            self.assertEqual(r["valid"], ok)
            self.assertEqual(r["verdict"], "accept" if ok else "reject")
            if not ok:
                self.assertFalse(r["canSpecialize"])
