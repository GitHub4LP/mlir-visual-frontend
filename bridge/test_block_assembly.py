"""CFG edges, local arguments and nested regions share the same wires."""

import unittest

from mlir import ir

from composite_lib import CompositeError, CompositeLibrary
from mlir_ir_bridge import parse_mlir_func
from ods_to_essence import load_upstream_dialects, term_int
from test_assembly import at


class TestBlocks(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.schemas = load_upstream_dialects(["builtin", "func", "arith", "scf", "cf"])

    def setUp(self):
        self.lib = CompositeLibrary(self.schemas)
        self.ops = {"c": "cf.cond_br", "a": "arith.addi", "b": "arith.muli"}
        self.blocks = {"entry": dict(nodes=["c"], successors=[("left", 1), ("right", 2)])}
        for key, child in (("left", "a"), ("right", "b")):
            uses = [[at(child), at(child, 1)]]
            self.blocks[key] = dict(arguments=uses, nodes=[child], outputs=[at(child)])
        self.types = [term_int(1), term_int(32), term_int(32)]

    def test_shared_exit_signature_after_reuse(self):
        g = self.lib.compose("choose", self.ops, [], blocks=self.blocks)
        self.assertEqual(g.derived_report["resultTypeSources"], [{"var": "a1"}])
        self.assertEqual(g.derived_report["assembly"]["chosenWidths"], [])
        self.assertEqual(self.lib.native_report(g, [*self.types[:2], term_int(16)])["verdict"], "reject")
        for f in (g, self.lib.compose("again", {"n": "custom.choose"}, [], [at("n")])):
            text = self.lib.emit_native_mlir(f, self.types, verify_cpp=True)
            self.assertIn('"cf.cond_br"', text)

    def test_multi_block_child(self):
        for key in ("left", "right"):
            self.blocks[key]["exit"] = "scf.yield"
        g = self.lib.compose("child", {"owner": "scf.execute_region", **self.ops}, [], [at("owner")],
                             regions={"owner": [self.blocks]}, transfers={"owner": "returns"})
        text = self.lib.emit_native_mlir(g, self.types, verify_cpp=True)
        host, _ = parse_mlir_func(text, self.schemas)
        node = host["body"]["blocks"][0]["nodes"][0]
        self.assertEqual(len(node["regions"][0]["blocks"]), 3)
        self.assertEqual(g.derived_report["resultTypeSources"], [{"var": "a1"}])

    def test_backedge_and_forwarded_argument(self):
        ops = dict(go="cf.br", add="arith.addi", choose="cf.cond_br", out="func.return")
        links = [(at("add"), at("choose", j)) for j in (1, 2)]
        blocks = dict(entry=dict(nodes=["go"], successors=[("step", 0)]),
                      step=dict(nodes=["add", "choose"], arguments=[[at("add"), at("add", 1)]],
                                successors=[("step", 1), ("end", 2)]),
                      end=dict(nodes=["out"], arguments=[[at("out")]]))
        g = self.lib.compose("repeat", ops, links, blocks=blocks)
        self.assertEqual(g.derived_report["resultTypeSources"], [{"var": "a0"}])
        for f in (g, self.lib.compose("use", {"n": "custom.repeat"}, [], [at("n")])):
            self.lib.emit_native_mlir(f, [term_int(16), term_int(1)], verify_cpp=True)

    def test_readback_distinguishes_equal_types(self):
        self.blocks["entry"]["successors"] = [("left", 2), ("right", 1)]
        g = self.lib.compose("swap", self.ops, [], blocks=self.blocks)
        with ir.Context():
            text = self.lib.emit_native_mlir(g, self.types, verify_cpp=False)
            self.assertTrue(ir.Module.parse(text).operation.verify())
        with self.assertRaisesRegex(ValueError, "Forwarded positions differ"):
            self.lib.emit_native_mlir(g, self.types)

    def test_bad_structure_never_publishes(self):
        for target in ("absent", "entry"):
            self.blocks["entry"]["successors"] = [(target, 1), ("right", 2)]
            with self.assertRaises(CompositeError):
                self.lib.compose("bad", self.ops, [], blocks=self.blocks)
        self.blocks["entry"]["successors"] = [("left", 1), ("right", 2)]
        self.blocks["right"]["outputs"] = [at("a")]
        with self.assertRaises(CompositeError) as error:
            self.lib.compose("bad", self.ops, [], blocks=self.blocks)
        self.assertIn("L1", {d["law"] for d in error.exception.details})
        self.assertNotIn("custom.bad", self.lib.ops)

    def test_return_a_block_argument_without_a_computation(self):
        for key in ("left", "right"):
            self.blocks[key] = dict(nodes=[], arguments=[[]], outputs=[{"argument": 0}])
        g = self.lib.compose("choose", {"c": "cf.cond_br"}, [], blocks=self.blocks)
        self.lib.emit_native_mlir(g, self.types, verify_cpp=True)
        self.blocks["right"]["outputs"] = [{"argument": 1}]
        with self.assertRaises(CompositeError):
            self.lib.compose("bad", {"c": "cf.cond_br"}, [], blocks=self.blocks)
