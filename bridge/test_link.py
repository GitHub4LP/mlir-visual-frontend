"""Joint inference and symbol resolution in a generated table."""

import unittest

from mlir import ir
from composite_lib import CompositeError, CompositeLibrary
from mlir_ir_bridge import composite_to_mlir_generic, parse_mlir_func, parse_mlir_module
from ods_to_essence import load_upstream_dialects, term_int
from test_assembly import at
from test_invocation import split


def roles(node):
    return node["schema"]["mechanisms"]["symbol"]["invocation"]


class TestLink(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.schemas = load_upstream_dialects(["builtin", "func", "arith"])

    def setUp(self):
        self.lib = CompositeLibrary(self.schemas)
        self.step = self.lib.compose("step", {"a": "arith.muli"}, [], [at("a")],
                                     inputs=[[at("a"), at("a", 1)]])
        self.twice = self.lib.compose("twice", {"a": "func.call", "b": "func.call"},
                                      [(at("a"), at("b"))], [at("b")],
                                      calls={"a": self.step, "b": "custom.step"})

    def test_joint_signature_and_native_roles(self):
        for index in (0, 1):
            for order in (1, -1):
                parts = [(op, [term_int(32)] if i == index else [])
                         for i, op in enumerate((self.twice, self.step))]
                report = self.lib.module_report(parts[::order])
                self.assertEqual(report["scopedUses"], [])
                self.assertEqual(report["verdict"], "unknown")
                text = self.lib.emit_native_mlir(report["host"])
                with ir.Context():
                    module = ir.Module.parse(text)
                    self.assertTrue(module.operation.verify())
                    self.assertTrue(all(str(op.type) == "(i32) -> i32" for op in module.body.operations))
                parsed, _ = parse_mlir_module(text, self.schemas)
                caller = parsed["body"]["blocks"][0]["nodes"][0 if order == 1 else 1]
                actual = caller["regions"][0]["blocks"][0]["nodes"][:-1]
                expected = self.twice.impl["body"]["blocks"][0]["nodes"]
                for a, b in zip(actual, expected, strict=True):
                    self.assertEqual(roles(a), roles(b))
                    self.assertIn("direct", roles(a))
        self.assertEqual(self.lib.get("func.call").schema["mechanisms"]["symbol"]["invocation"], "pending")

    def test_isolation_and_shared_choice(self):
        # Independent definitions reuse the same local names at different types.
        other = self.lib.compose("other", {"a": "arith.addi"}, [], [at("a")],
                                 inputs=[[at("a"), at("a", 1)]])
        parts = [(self.step, [term_int(8)]), (other, [term_int(16)])]
        with ir.Context():
            m = ir.Module.parse(self.lib.emit_module(parts))
            self.assertTrue(m.operation.verify())
            self.assertEqual([str(op.type) for op in m.body.operations], ["(i8) -> i8", "(i16) -> i16"])
            self.assertTrue(ir.Module.parse(self.lib.emit_module([])).operation.verify())
        self.assertEqual(self.lib.module_report([parts[0]] * 2)["verdict"], "reject")
        for members in ([(self.step, [term_int(8)]), (self.twice, [term_int(16)])], [(self.twice, [])],
                        [(self.twice, {k: term_int(8) for k in ("%arg0", "%v0", "%v1")})]):
            r = self.lib.module_report(members)
            self.assertEqual(r["verdict"], "reject")
            self.assertNotIn("host", r)
        pending = self.lib.module_report([(self.twice, []), (self.step, [])])
        self.assertEqual(pending["verdict"], "unknown")
        self.assertNotIn("host", pending)
        with self.assertRaises(CompositeError):
            self.lib.compose("bad", {"a": "func.call"}, [], [at("a")],
                             calls={"a": self.step}, sizes={"a": ([2], [1])})

    def test_reuse_for_signature_conversion(self):
        program = self.lib.module_report([(self.twice, [term_int(8)]), (self.step, [])])
        rule = dict(split(), mode="full", legalDialects=["func", "arith", "builtin"])
        converted = self.lib.kernel.dialect_convert(program["host"], rule, [],
                                                     self.schemas["builtin.unrealized_conversion_cast"])
        self.assertEqual(converted["signatureVerdict"], "accept")
        self.assertEqual(converted["coConversion"]["callSiteVerdict"], "accept")
        types = dict(program["valueTypes"])
        types.update(converted["generatedTypes"])
        with ir.Context():
            m = ir.Module.parse(composite_to_mlir_generic(converted["host"], types))
            self.assertTrue(m.operation.verify())
            self.assertEqual([str(op.type) for op in m.body.operations], ["(i16, i32) -> (i16, i32)"] * 2)

    def test_call_a_republished_graph(self):
        self.lib.compose("mixed", {"m": "arith.muli", "a": "arith.addi"},
                         [(at("m"), at("a"))], [at("a")])
        target = self.lib.compose("reuse", {"p": "custom.mixed"}, [], [at("p")])
        caller = self.lib.compose("entry", {"c": "func.call"}, [], [at("c")], calls={"c": target})
        for first, second in ((caller, target), (target, caller)):
            text = self.lib.emit_module([(first, [term_int(32)] * 3), (second, [])])
            with ir.Context():
                m = ir.Module.parse(text)
                self.assertTrue(m.operation.verify())
                self.assertEqual([str(op.type) for op in m.body.operations], ["(i32, i32, i32) -> i32"] * 2)

    def test_nested_tables_keep_private_names_and_lookups(self):
        def scope(width, name):
            pairs = [(self.twice, [term_int(width)]), (self.step, [])]
            return self.lib.module_report(pairs, name=name)["host"]

        for x, y in ((None, None), ("left", "right")):
            children = [(scope(8, x), []), (scope(16, y), [])]
            outer = [(self.step, [term_int(32)]), (self.twice, [])]
            r = self.lib.module_report(children + outer, name="root")
            self.assertEqual(r["scopedUses"], [])
            with ir.Context():
                module = ir.Module.parse(self.lib.emit_native_mlir(r["host"]))
                self.assertTrue(module.operation.verify())
                a, b, step, _ = module.body.operations
                self.assertEqual(str(step.type), "(i32) -> i32")
                for inner, width in ((a, 8), (b, 16)):
                    self.assertEqual("sym_name" in inner.attributes, x is not None)
                    for fn in inner.regions[0].blocks[0].operations:
                        self.assertEqual(str(fn.type), f"(i{width}) -> i{width}")
        self.assertEqual(self.lib.module_report([children[0]] * 2)["verdict"], "reject")
        rule = dict(split(), mode="full", legalDialects=["func", "arith", "builtin"])
        result = self.lib.kernel.dialect_convert(r["host"], rule, [],
                                                self.schemas["builtin.unrealized_conversion_cast"])
        self.assertEqual(result["coConversion"]["callSiteVerdict"], "accept")
        with ir.Context():
            text = composite_to_mlir_generic(result["host"], dict(r["valueTypes"] + result["generatedTypes"]))
            module = ir.Module.parse(text)
            self.assertTrue(module.operation.verify())
            self.assertEqual(str(module.operation.attributes["sym_name"]), '"root"')
            inner = [op.regions[0].blocks[0].operations[0] for op in list(module.body.operations)[:2]]
            self.assertEqual([str(f.type) for f in inner], ["(i16, i32) -> (i16, i32)", "(i16) -> i16"])
        # The same name in the enclosing table cannot supply a missing local definition.
        children[0][0]["body"]["blocks"][0]["nodes"].pop()
        failed = self.lib.module_report(children + outer)
        self.assertEqual(failed["verdict"], "reject")
        self.assertIn("missing invocation target", failed["error"])

    def test_retain_imported_owner_fields(self):
        text = 'module @kept attributes {trial.mode = "checked"} {func.func private @ext(i8)}'
        host, types = parse_mlir_module(text, self.schemas)
        nested = self.lib.module_report([(host, types)], name="shell")
        with ir.Context():
            module = ir.Module.parse(self.lib.emit_native_mlir(nested["host"]))
            self.assertTrue(module.operation.verify())
            inner, = module.body.operations
            self.assertEqual(str(module.operation.attributes["sym_name"]), '"shell"')
            self.assertEqual(str(inner.attributes["sym_name"]), '"kept"')
            self.assertEqual(str(inner.attributes["trial.mode"]), '"checked"')

    def test_rebind_only_the_exposed_fields(self):
        text = """module {
          func.func private @step(%x: i32 {trial.tag = "a"}) -> i32
              attributes {trial.mode = "checked", no_inline} { return %x : i32 }
        }"""
        graph, types = parse_mlir_func(text, self.schemas)
        graph["name"] = "renamed"
        new_types = {v: term_int(64) for v in types}
        for out in (composite_to_mlir_generic(graph, new_types), self.lib.emit_native_mlir(graph, new_types)):
            with ir.Context():
                m = ir.Module.parse(out)
                self.assertTrue(m.operation.verify())
                fn, = m.body.operations
                self.assertEqual(str(fn.type), "(i64) -> i64")
                self.assertEqual(str(fn.attributes["sym_name"]), '"renamed"')
                self.assertEqual(str(fn.attributes["sym_visibility"]), '"private"')
                self.assertEqual(str(fn.attributes["trial.mode"]), '"checked"')
                self.assertIn("no_inline", fn.attributes)
                self.assertIn('trial.tag = "a"', str(fn.attributes["arg_attrs"]))
