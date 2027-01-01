"""Type expressions across declaration, abstraction and physical expansion."""

import unittest

from ods_to_essence import EssenceKernel, tc_any, tc_eq_const, tc_param, tc_var, term_ctor, term_int
from term_json import tc_all_of, tc_any_of, tc_base, tc_items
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

    def test_common_source_preserves_branch_guards(self):
        domain = tc_any_of([tc_var("i", tc_base("trial", k)) for k in ("A", "B")])
        g = chain("choice", schema(sat("o", domain)))
        public = self.kernel.derive(g)["schema"]
        reused = chain("again", public)
        self.assertEqual(self.kernel.derive(reused)["resultTypeSources"], [{"var": "a0"}])
        for name in ("A", "B", "C"):
            t = term_ctor("trial", name, [])
            result = self.kernel.inline(reused, [(g, [])], None, {"%v0": t})
            if name == "C":
                self.assertEqual(result["pathVerdict"], "reject")
            else:
                self.assertEqual(dict(result["valueTypes"])["%v1"], t)

    def test_uniform_value_across_distinct_expressions(self):
        tag = term_int(51)
        packet = term_ctor("trial", "Box", [dict(kind="list", elems=[tag, tag])])
        structure = box(tc_items([tc_eq_const(tag)] * 2))
        for other, expected in [(packet, {"term": packet}), (tag, None)]:
            choices = tc_any_of([tc_eq_const(other), structure])
            domain = tc_all_of([tc_var("private"), choices])
            body = chain("packet", schema(sat("o", domain)))
            self.assertEqual(self.kernel.derive(body)["resultTypeSources"], [expected])

    def test_project_through_alternatives_after_publication(self):
        tag = term_int(3)
        first = tc_param("trial", "Left", [tc_var("o"), tc_eq_const(tag)])
        second = tc_param("trial", "Right", [tc_eq_const(tag), tc_var("o")])
        for choices in ([first, second], [second, first]):
            g = chain("view", schema(sat("i", tc_any_of(choices))))
            outer = chain("again", self.kernel.derive(g)["schema"])
            public = self.kernel.derive(outer)
            self.assertIn("project", public["resultTypeSources"][0])
            for key, fields in (("Left", [term_int(9), tag]), ("Right", [tag, term_int(9)])):
                types = {"%v0": term_ctor("trial", key, fields)}
                r = self.kernel.inline(outer, [(g, [])], None, types)
                self.assertEqual(dict(r["valueTypes"])["%v1"], term_int(9))

        overlap = tc_param("trial", "Left", [tc_any(), tc_var("o")])
        missing = tc_param("trial", "Right", [tc_eq_const(tag), tc_any()])
        for branch in (overlap, missing):
            g = chain("open", schema(sat("i", tc_any_of([first, branch]))))
            self.assertEqual(self.kernel.derive(g)["resultTypeSources"], [None])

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

    def test_ordered_fields_share_bindings_through_reuse(self):
        tag = term_int(3)
        pack = schema(sat("o", box(tc_items([tc_var("i"), tc_eq_const(tag), tc_var("i")]))))
        unpack = schema(sat("i", box(tc_items([tc_var("o"), tc_eq_const(tag), tc_var("o")]))))
        first = self.kernel.derive(chain("packet", pack))
        self.assertEqual(first["resultTypeSources"][0]["ctor"]["params"],
                         [{"list": [{"var": "a0"}, {"term": tag}, {"var": "a0"}]}])
        both = self.kernel.derive(chain("both", first["schema"], unpack))
        self.assertEqual(both["resultTypeSources"], [{"var": "a0"}])

        read = self.kernel.derive(chain("read", unpack))
        path = read["resultTypeSources"][0]["item"]
        self.assertEqual(path["of"]["field"]["name"], "Box")
        value = term_int(8)
        for fields, valid in [([value, tag, value], True), ([tag, value, value], False),
                              ([value, tag, tag], False), ([value, tag], False)]:
            t = term_ctor("trial", "Box", [dict(kind="list", elems=fields)])
            host = chain("used", read["schema"])
            host["boundary"]["inputTypes"] = [["%v0", t]]
            self.assertEqual(self.kernel.derive(host)["unsat"], not valid)

    def test_partial_products(self):
        tag = term_int(3)
        # The other field remains arbitrary. The observed field is forced
        # before a complete value can be constructed for either base.
        left = box(tc_items([tc_var("i"), tc_any()]))
        right = box(tc_items([tc_var("o"), tc_any()]))
        alias = dict(kind="termEq", lhs="left", rhs="right")
        for equations in ([alias], []):
            part = schema(sat("left", left), sat("right", right), *equations)
            g = chain("partial", part)
            result = self.kernel.inline(g, [], None, {"%v0": tag})
            expected = [{"var": "a0"}] if equations else [None]
            self.assertEqual(self.kernel.derive(g)["resultTypeSources"], expected)
            if equations:
                self.assertEqual(dict(result["valueTypes"])["%v1"], tag)
            else:
                self.assertIn("no type evidence", result["error"])

    def test_only_forced_fields_can_supply_a_result(self):
        t = term_int(16)
        for rule, expected in [
            (schema(sat("o", box(tc_eq_const(t)))), {"term": term_ctor("trial", "Box", [t])}),
            (schema(sat("o", box(tc_any()))), None),
            (schema(sat("o", box(tc_var("x"))), sat("x", box(tc_var("o")))), None),
        ]:
            self.assertEqual(self.kernel.derive(chain("f", rule))["resultTypeSources"], [expected])
