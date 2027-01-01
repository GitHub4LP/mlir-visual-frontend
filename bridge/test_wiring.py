"""One partial wiring question can constrain many uses before building IR."""

import unittest

from composite_lib import CompositeLibrary
from ods_to_essence import EssenceKernel, term_int
from test_boundary import declaration, graph, node
from test_construction import pin


def edge(a, b, i=0, j=0):
    return ((a, 0, i), (b, 0, j))


class TestWiring(unittest.TestCase):
    kernel = EssenceKernel()

    def test_joint_use_and_publication(self):
        forward = dict(declaration("forward"), formula=dict(core=[dict(kind="termEq", lhs="i", rhs="o")]))
        lib = CompositeLibrary({"decl.forward": forward})
        for name in ("inside", "middle"):
            wrapped = lib.define_composite(graph(name, [node("f", forward, "u", "v")], ["u"], ["v"]))
            forward = wrapped.schema
        uses = {"a": "decl.forward", "b": "sym.middle", "c": "sym.inside"}
        links = [edge("a", "b"), edge("b", "c")]
        pins = {"a": dict(terms={"i": term_int(8)}), "c": dict(terms={"b0": term_int(16)})}
        for link in links:
            self.assertEqual(lib.wiring(uses, [link], bindings=pins)["verdict"], "accept")
        self.assertEqual(lib.wiring(uses, links, bindings=pins)["verdict"], "reject")
        pins["c"]["terms"]["b0"] = term_int(8)
        answer = lib.wiring(uses, links, bindings=pins)
        self.assertEqual(answer["verdict"], "accept")
        self.assertEqual(answer["witness"]["terms"], [term_int(8)] * 2)

    def test_order_and_fan_out(self):
        group = dict(name="values", rangeVar="r", variadicity="variadic")
        instances = dict(p=dict(dialect="fresh", name="emit", results=[group]),
                         q=dict(dialect="fresh", name="consume", operands=[group]))
        types = [term_int(w) for w in (4, 8, 16)]
        links = [edge("p", "q", i, j) for j, i in enumerate((2, 0, 2))]
        bindings = dict(p=dict(ranges={"r": types}))
        r = self.kernel.wiring(instances, links, bindings=bindings)
        expected = [types[2], types[0], types[2]]
        self.assertEqual(r["verdict"], "accept")
        self.assertEqual(r["witness"]["terms"], expected)
        for target, result in [(expected, "accept"), (types, "reject"), ([], "reject")]:
            bindings["q"] = dict(ranges={"r": target})
            self.assertEqual(self.kernel.wiring(instances, links, bindings=bindings)["verdict"], result)

    def test_type_equality_does_not_merge_ssa_definitions(self):
        src = dict(declaration("src"), formula=dict(core=[pin("o", 8)]))
        nodes = {"x": src, "y": src, "dst": declaration("dst")}
        bad = self.kernel.wiring(nodes, [edge("x", "dst"), edge("y", "dst")])
        self.assertEqual(bad["verdict"], "reject")
        self.assertIn("sources", bad["issue"])
        self.assertEqual(self.kernel.wiring(nodes, [edge("x", "dst", 1, 0)])["verdict"], "reject")
        self.assertEqual(self.kernel.wiring(nodes, [edge("x", "dst")] * 2)["verdict"], "accept")

    def test_open_edges_keep_their_site_and_requests(self):
        src = dict(declaration("src"), formula=dict(core=[pin("o", 8)], opaques=[dict(id="guard", termDeps=["o"])]))
        dst = declaration("dst")
        dst["mechanisms"]["placement"] = dict(hasParent=["box"])
        nodes = {"src": src, "dst": dst}
        links = [edge("src", "dst")]
        old = self.kernel.connectable(src, 0, dst, 0)
        r = self.kernel.wiring(nodes, links)
        self.assertEqual((r["verdict"], old["verdict"]), ("unknown", "unknown"))
        self.assertEqual(r["mergedDomains"], [old["mergedDomain"]])
        self.assertEqual(r["witness"]["terms"], [old["witness"]["value"]])
        self.assertEqual(r["witness"]["requests"], old["witness"]["requests"])
        self.assertEqual(r["witness"]["requests"][0]["terms"], [term_int(8)])
        self.assertEqual(self.kernel.wiring(nodes, links, environment={"owners": ["other"]})["verdict"], "reject")
        dst["mechanisms"]["symbol"] = dict(symbolUses=[dict(propVar="ref", symName=["target"])])
        r = self.kernel.wiring(nodes, links, environment={"owners": ["box"]})
        self.assertEqual(r["pendingUses"][0][0], "dst")
        self.assertEqual(r["verdict"], "unknown")
