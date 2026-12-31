"""Type expressions across declaration, abstraction and physical expansion."""

import unittest

from ods_to_essence import EssenceKernel, tc_any, tc_eq_const, tc_param, tc_var, term_ctor, term_int
from test_boundary import declaration, graph, node


def sat(v, domain):
    return dict(kind="termSat", var=v, constraint=domain)


def box(x):
    return tc_param("trial", "Box", [x])


def schema(*core):
    return dict(declaration("step"), formula=dict(core=list(core), opaques=[]))


def chain(name, *schemas):
    nodes = [node(f"n{i}", s, f"%v{i}", f"%v{i+1}") for i, s in enumerate(schemas)]
    return graph(name, nodes, ["%v0"], [f"%v{len(nodes)}"])


class TestTypeSources(unittest.TestCase):
    kernel = EssenceKernel()

    def test_nested_construction_and_extraction(self):
        tag = term_int(32)
        pack = schema(sat("o", box(tc_var("i"))))
        use = schema(sat("o", tc_param("trial", "Pair", [tc_var("item"), tc_eq_const(tag)])),
                     sat("i", box(tc_var("item"))))
        read = self.kernel.derive(chain("read", use))["resultTypeSources"][0]
        self.assertEqual(read["ctor"]["params"][0]["field"],
                         dict(dialect="trial", name="Box", index=0, of={"var": "a0"}))

        body = chain("body", pack, use)
        first = self.kernel.derive(body)
        host = chain("host", first["schema"])
        again = self.kernel.derive(host)
        for d in (first, again):
            self.assertEqual(d["resultTypeSources"], [
                {"ctor": dict(dialect="trial", name="Pair", params=[{"var": "a0"}, {"term": tag}])}])
            self.assertEqual(d["schema"]["mechanisms"]["algebraic"]["inferableResultSlots"], [0])

        for value in [term_int(8), term_int(64)]:
            result = self.kernel.inline(host, [(body, [])], None, {"%v0": value})
            self.assertEqual(result["pathVerdict"], "accept")
            types = dict(result["valueTypes"])
            self.assertIn(term_ctor("trial", "Box", [value]), types.values())
            self.assertEqual(types["%v1"], term_ctor("trial", "Pair", [value, tag]))

    def test_only_forced_fields_can_supply_a_result(self):
        t = term_int(16)
        for rule, expected in [
            (schema(sat("o", box(tc_eq_const(t)))), {"term": term_ctor("trial", "Box", [t])}),
            (schema(sat("o", box(tc_any()))), None),
            (schema(sat("o", box(tc_var("x"))), sat("x", box(tc_var("o")))), None),
        ]:
            self.assertEqual(self.kernel.derive(chain("f", rule))["resultTypeSources"], [expected])
