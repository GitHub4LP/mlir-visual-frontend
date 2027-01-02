"""One incidence relation, with independent containment and routing."""

import unittest
from copy import deepcopy

from mlir import ir

from composite_lib import CompositeError, CompositeLibrary
from mlir_ir_bridge import parse_mlir_func
from ods_to_essence import load_upstream_dialects, term_index, term_int
from test_assembly import at


def block(name, **options):
    return dict(nodes=[name], outputs=[at(name)], **options)


def transfers(edges):
    def point(index, positions):
        return dict(point=index, indices=positions)

    rows = [dict(source=point(a, src), target=point(b, dst)) for a, src, b, dst in edges]
    return dict(links=dict(edges=rows, exact=True))


def nodes(g):
    return g["body"]["blocks"][0]["nodes"]


def routing(n, key):
    return n["schema"]["mechanisms"]["flow"]["routing"][key]["plan"]


class TestRegionAssembly(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.schemas = load_upstream_dialects(["builtin", "func", "scf", "arith"])

    def setUp(self):
        self.lib = CompositeLibrary(self.schemas)

    def branch(self, **options):
        args = dict(name="branch", instances={"p": "scf.if", "a": "arith.addi", "b": "arith.muli"},
                    links=[], outputs=[at("p")],
                    inputs=[[at("p")], [at("a"), at("b")], [at("a", 1), at("b", 1)]],
                    regions={"p": [block("a"), block("b")]}, transfers={"p": "returns"})
        return self.lib.compose(**{**args, **options})

    def verify(self, graph, types):
        text = self.lib.emit_native_mlir(graph, types)
        with ir.Context():
            self.assertTrue(ir.Module.parse(text).operation.verify())
        return parse_mlir_func(text, self.schemas)[0]

    def test_captures_and_hidden_results(self):
        types = [term_int(w) for w in (1, 32, 32)]
        for selected in ([], [at("p")], [at("p"), at("p")]):
            f = self.branch(outputs=selected)
            gate, = nodes(f.impl)
            self.assertEqual(list(map(len, gate["resultVals"])), [1])
            self.assertEqual(len(gate["operandVals"]), 1)
            for body in gate["regions"]:
                b, = body["blocks"]
                self.assertFalse(b["args"])
                self.assertEqual(b["nodes"][0]["operandVals"], [["%arg1"], ["%arg2"]])
            read = self.verify(f, types)
            self.assertEqual(routing(gate, "declared"), routing(nodes(read)[0], "observed"))
        pending = self.branch(transfers={})
        self.assertEqual(pending.derived_report["resultTypeSources"], [None])
        self.assertIn("no type evidence", self.lib.native_report(pending, types)["error"])

    def test_reuse_inside_another_owner(self):
        self.branch()
        f = self.lib.compose("nested", {"p": "scf.execute_region", "x": "custom.branch"},
                             [], [at("p")], regions={"p": [block("x", exit="scf.yield")]},
                             transfers={"p": "returns"})
        self.assertEqual(f.derived_report["resultTypeSources"], [{"var": "a1"}])
        for width in (8, 64):
            read = self.verify(f, [term_int(w) for w in (1, width, width)])
            self.assertEqual(routing(nodes(f.impl)[0], "declared"), routing(nodes(read)[0], "observed"))

    def test_return_outer_arguments_without_forwarders(self):
        regions = {"c": [dict(nodes=[], outputs=[i]) for i in (1, 2)]}
        g = self.lib.compose("select", {"c": "scf.if"}, [], [at("c")],
                             regions=regions, transfers={"c": "returns"})
        self.verify(g, [term_int(w) for w in (1, 32, 32)])
        self.assertEqual(self.lib.native_report(g, [term_int(w) for w in (1, 8, 16)])["verdict"], "reject")

    def test_local_arguments_and_explicit_transfers(self):
        # The first argument has no user. The second is read twice.
        body = block("sum", arguments=[[], [at("sum"), at("sum", 1)]], argument_types={0: term_index()})
        routes = transfers([(0, [3], 1, [1]), (0, [3], 0, [0]), (1, [0], 1, [1]), (1, [0], 0, [0])])
        f = self.lib.compose("repeat", {"loop": "scf.for", "sum": "arith.addi"},
                             [], [at("loop")], regions={"loop": [body]}, transfers={"loop": routes})
        owner, = nodes(f.impl)
        self.assertEqual(len(f.schema["operands"]), 4)
        self.assertEqual(len(f.derived_report["assembly"]["inputs"]), 4)
        entry = owner["regions"][0]["blocks"][0]
        self.assertEqual(len(entry["args"]), 2)
        self.assertEqual(entry["nodes"][0]["operandVals"], [[entry["args"][1]]] * 2)
        read = self.verify(f, [term_index()] * 3 + [term_int(16)])
        self.assertEqual(routing(owner, "declared"), routing(nodes(read)[0], "observed"))
        # Equal bounds remove one path in the registered interface. This
        # is legal IR, but its possible transfers differ from this premise.
        aliases = [[at("loop"), at("loop", 1)], [at("loop", 2)], [at("loop", 3)]]
        fixed = self.lib.compose("equal", {"loop": "scf.for", "sum": "arith.addi"},
                                 [], [at("loop")], inputs=aliases,
                                 regions={"loop": [body]}, transfers={"loop": routes})
        types = [term_index(), term_index(), term_int(16)]
        with ir.Context():
            raw = self.lib.emit_native_mlir(fixed, types, verify_cpp=False)
            self.assertTrue(ir.Module.parse(raw).operation.verify())
        with self.assertRaisesRegex(ValueError, "Region transfers differ"):
            self.lib.emit_native_mlir(fixed, types)

    def test_no_cross_scope_reads_or_duplicate_members(self):
        for options in (dict(outputs=[at("a")]), dict(links=[(at("a"), at("b"))], inputs=None)):
            with self.assertRaises(CompositeError) as exc:
                self.branch(**options)
            self.assertIn("L1", {item["law"] for item in exc.exception.details})
        for bodies in ([block("a"), block("a")], [block("a"), dict(nodes=["b"], outputs=[])]):
            with self.assertRaises(CompositeError):
                self.branch(regions={"p": bodies})
        isolated = deepcopy(self.schemas["scf.if"])
        isolated["mechanisms"]["placement"]["isolatedFromAbove"] = True
        self.lib = CompositeLibrary({**self.schemas, "scf.if": isolated})
        with self.assertRaises(CompositeError) as exc:
            self.branch()
        self.assertIn("L1", {item["law"] for item in exc.exception.details})
