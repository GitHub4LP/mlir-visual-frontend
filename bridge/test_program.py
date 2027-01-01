"""Realize free compositions in declared owners and reuse their signatures."""

import unittest
from copy import deepcopy

from mlir import ir

from composite_lib import CompositeError, CompositeLibrary
from mlir_ir_bridge import composite_to_mlir_generic, parse_mlir_module
from ods_to_essence import load_upstream_dialects, tc_base, term_int
from test_assembly import at
from test_boundary import declaration
from test_invocation import split


def region(name, kind):
    return dict(name=name, kind=kind, entryArgRange="in", yieldedRange="out")


def convention():
    table = dict(dialect="other", name="space", regions=[region("members", "graphRegion")],
                 mechanisms=dict(symbol=dict(isSymbolTable=True), placement=dict(noTerminator=True)))
    symbol = dict(symbolDef="pub", symbolNameVar="title", callable=dict(regionIdx=0, fnTypePropVar="contract"))
    owner = dict(dialect="other", name="definition", regions=[region("inner", "ssaCFG")],
                 properties=[dict(name="tag", termVar="title"), dict(name="sig", termVar="contract")],
                 mechanisms=dict(symbol=symbol, placement=dict(isolatedFromAbove=True)))
    placement = dict(isTerminator=True, returnLike=True, hasParent=["other.definition"])
    leave = dict(dialect="other", name="leave", mechanisms=dict(placement=placement,
                 effect=dict(effects=dict(kind="known", effects=[]), speculatability="always")),
                 operands=[dict(name=k, rangeVar=k, variadicity="variadic") for k in ("xs", "ys")])
    return {"other." + s["name"]: s for s in (table, owner, leave)}


def arguments(op, *widths):
    args = (v for g in op.impl["boundary"]["operands"] for v in g["vals"])
    return {k: term_int(w) for k, w in zip(args, widths, strict=True)}


class TestProgram(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.schemas = load_upstream_dialects(["builtin", "func", "arith", "cf", "math"])

    def test_nested_permutation_repetition_and_no_results(self):
        lib = CompositeLibrary(self.schemas)
        lib.compose("forward", {"z": "math.ctpop", "a": "arith.addi"},
                    [(at("a"), at("z"))], [at("z")])
        for outputs in ([], [at("q"), at("p"), at("q")]):
            g = lib.compose("entry", {"p": "custom.forward", "q": "math.ctlz"}, [], outputs)
            saved = deepcopy(g.impl)
            for width in (8, 32):
                types = arguments(g, width, width, 64)
                emitted = lib.emit_native_mlir(g, list(types.values()))
                self.assertLess(emitted.index("arith.addi"), emitted.index("math.ctpop"))
                results = f"i64, i{width}, i64" if outputs else ""
                self.assertIn(f"-> ({results})", emitted)
                with ir.Context():
                    self.assertTrue(ir.Module.parse(emitted).operation.verify())
            self.assertEqual(saved, g.impl)
        report = lib.native_report(g.impl, types)
        self.assertEqual(report["verdict"], "unknown")
        self.assertTrue(report["pending"])
        replay = lib.kernel.inline(report["host"], [], None, {})
        self.assertEqual(dict(replay["valueTypes"]), dict(report["valueTypes"]))
        mismatch = lib.kernel.inline(report["host"], [], None, arguments(g, 8, 8, 64))
        self.assertEqual(mismatch["pathVerdict"], "reject")
        with self.assertRaises(ValueError):
            lib.native_report(g, [term_int(8)])

    def test_fresh_roles_and_grouping(self):
        lib = CompositeLibrary(convention() | {"decl.f": declaration("f")})
        g = lib.compose("repeat", {"n": "decl.f"}, [], [at("n")] * 2)
        types = arguments(g, 8)
        opts = dict(table="other.space", owner="other.definition", exit="other.leave")
        self.assertEqual(lib.native_report(g.impl, types, **opts, sizes=[1, 1])["verdict"], "unknown")
        types["%v0"] = term_int(16)
        self.assertEqual(lib.native_report(g.impl, types, **opts)["verdict"], "unknown")
        report = lib.native_report(g.impl, types, **opts, sizes=[1, 1])
        self.assertEqual(report["verdict"], "accept")
        self.assertTrue(report["host"]["boundary"]["isSymbolTable"])
        fn, = report["host"]["body"]["blocks"][0]["nodes"]
        leave = fn["regions"][0]["blocks"][0]["nodes"][-1]
        self.assertEqual(leave["operandVals"], [["%v0"], ["%v0"]])
        self.assertNotIn("exactBody", lib.get("other.definition").schema["mechanisms"]["symbol"]["callable"])
        self.assertTrue(fn["schema"]["mechanisms"]["symbol"]["callable"]["exactBody"])
        self.assertEqual(lib.kernel.inline(report["host"], [], None, types)["pathVerdict"], "accept")
        self.assertEqual(lib.kernel.inline(report["host"], [], None, {"%v0": term_int(8)})["pathVerdict"],
                         "reject")
        text = lib.emit_native_mlir(g.impl, types, **opts, sizes=[1, 1])
        self.assertEqual(text, lib.emit_native_mlir(report["host"], **opts))
        self.assertIn('tag = "repeat"', text)
        self.assertIn('sig = (i8) -> (i16, i16)', text)
        self.assertEqual(lib.native_report(g.impl, types, **opts, sizes=[1, 0])["verdict"], "reject")
        opts["owner"] = "other.space"
        self.assertEqual(lib.native_report(g.impl, types, **opts, sizes=[1, 1])["verdict"], "reject")

    def test_graph_can_stay_unsequenced(self):
        restricted = declaration("f")
        restricted["mechanisms"]["effect"]["speculatability"] = "never"
        lib = CompositeLibrary(self.schemas | {"decl.f": restricted})
        for links in ([(at("b"), at("a"))], [(at("b"), at("a")), (at("a"), at("b"))]):
            g = lib.compose("graph", {"a": "decl.f", "b": "decl.f"}, links, [at("a")])
            report = lib.native_report(g.impl, {})
            self.assertEqual(report["verdict"], "unknown")
            self.assertIn("SSA order", report["error"])
            self.assertNotIn("host", report)
        g = lib.compose("one", {"a": "decl.f"}, [], [at("a")])
        with self.assertRaisesRegex(CompositeError, "no type evidence"):
            lib.emit_native_mlir(g.impl, arguments(g, 32))

    def test_reuse_cfg_without_a_handwritten_caller(self):
        lib = CompositeLibrary(self.schemas)
        lib.define_from_mlir("""module { func.func @choose(%c:i1, %x:i8, %y:i8) -> i8 {
          cf.cond_br %c, ^left(%x:i8), ^right(%y:i8)
        ^left(%a:i8): return %a:i8
        ^right(%b:i8): return %b:i8
        }}""")
        g = lib.compose("entry", {"n": "custom.choose"}, [], [at("n")])
        text = lib.emit_native_mlir(g.impl, arguments(g, 1, 32, 32))
        with ir.Context():
            self.assertTrue(ir.Module.parse(text).operation.verify())
        self.assertIn("cf.cond_br", text)
        self.assertNotIn("custom.", text)
        self.assertEqual(lib.native_report(g.impl, arguments(g, 1, 8, 32))["verdict"], "reject")

    def test_signature_needs_the_whole_family(self):
        g, types = parse_mlir_module("""module { func.func @choose(%c:i1, %x:i8, %y:i8) -> i8 {
          cf.cond_br %c, ^left, ^right
        ^left: return %x:i8
        ^right: return %y:i8
        }}""", self.schemas)
        fn, = g["body"]["blocks"][0]["nodes"]
        integer = tc_base("builtin", "int")
        fn["signatureDomains"] = [[integer] * 3, [integer]]
        field = next(p for p in fn["propTerms"] if p["name"] == "function_type")
        field["term"] = None
        with ir.Context():
            self.assertTrue(ir.Module.parse(composite_to_mlir_generic(g, types)).operation.verify())
        other = fn["regions"][0]["blocks"][-1]["nodes"][-1]["operandVals"][0][0]
        with self.assertRaisesRegex(ValueError, "returns"):
            composite_to_mlir_generic(g, {**types, other: term_int(16)})
        fn["signatureDomains"][1] = [tc_base("builtin", "float")]
        with self.assertRaisesRegex(ValueError, "returns"):
            composite_to_mlir_generic(g, types)

    def test_same_conversion_after_construction_and_import(self):
        lib = CompositeLibrary(self.schemas)
        g = lib.compose("mixed", {"m": "arith.muli", "a": "arith.addi"},
                        [(at("m"), at("a"))], [at("a")])
        args = [term_int(8)] * 3
        built = lib.native_report(g, args)
        imported = parse_mlir_module(lib.emit_native_mlir(g, args), self.schemas)
        rule = dict(split(), mode="full", legalDialects=["func", "arith", "builtin"])
        cast = self.schemas["builtin.unrealized_conversion_cast"]
        for host, types in [(built["host"], dict(built["valueTypes"])), imported]:
            result = lib.kernel.dialect_convert(host, rule, [], cast)
            self.assertIn("structural:module_sig", result["appliedMorphisms"])
            self.assertEqual(result["signatureVerdict"], "accept")
            types.update(result["generatedTypes"])
            with ir.Context():
                module = ir.Module.parse(composite_to_mlir_generic(result["host"], types))
                self.assertTrue(module.operation.verify())
                self.assertEqual(str(module.body.operations[0].type),
                                 "(i16, i32, i16, i32, i16, i32) -> (i16, i32)")
