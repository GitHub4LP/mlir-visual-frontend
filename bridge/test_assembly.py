"""Generate a definition once, then use its ordinary declaration."""

import unittest

from mlir import ir

from composite_lib import CompositeError, CompositeLibrary
from mlir_ir_bridge import parse_mlir_func
from ods_to_essence import ie_const, ie_var, load_upstream_dialects, term_int
from test_boundary import declaration
from test_observation import declaration as binary
from test_invocation import definition, host, invocation


def at(owner, slot=0, member=0):
    return owner, slot, member


class TestAssembly(unittest.TestCase):
    def test_permutation_and_identity_need_no_nodes(self):
        lib = CompositeLibrary(load_upstream_dialects(["builtin", "func"]))
        flip = lib.compose("flip", {}, [], [1, 0])
        identity = lib.compose("direct", {}, [], [0, 1])
        twice = lib.compose("twice", {"x": "custom.flip", "y": "custom.flip"},
                            [(at("x", i), at("y", i)) for i in (0, 1)], [at("y"), at("y", 1)])
        self.assertEqual(flip.impl["body"]["blocks"][0]["nodes"], [])
        effect = identity.schema["mechanisms"]["effect"]
        self.assertEqual(twice.schema["mechanisms"]["effect"], effect)
        self.assertEqual(lib.observe("custom.twice", [0, 1], replacement="custom.direct")["transport"]["verdict"],
                         "accept")
        duplicate = lib.compose("duplicate", {}, [], [1, 0, 1])
        self.assertEqual(duplicate.derived_report["resultTypeSources"],
                         [{"var": "a1"}, {"var": "a0"}, {"var": "a1"}])
        for graph in (twice, duplicate):
            lib.emit_native_mlir(graph, [term_int(8), term_int(32)], verify_cpp=True)
        with self.assertRaises(CompositeError):
            lib.compose("dangling", {}, [], [1], inputs=[[]])

    def test_shared_inputs_and_regrouping(self):
        lib = CompositeLibrary({"trial." + x: binary(x)["schema"] for x in ("f", "g")})
        for name in ("trial.f", "trial.g"):
            lib.declare_observation(name)
        pair = {"a": "trial.f", "a.b": "trial.f"}
        args = [[at("a"), at("a.b", 1)], [at("a", 1), at("a.b")]]
        first = lib.compose("pair", pair, [], [at("a"), at("a.b")], inputs=args)
        block = first.impl["body"]["blocks"][0]
        left, right = block["nodes"]
        self.assertEqual(left["operandVals"], list(reversed(right["operandVals"])))
        self.assertNotEqual(left["resultVals"], right["resultVals"])
        lib.compose("nested", {"u": "custom.pair", "z": "trial.g"},
                    [(at("u"), at("z")), (at("u", 1), at("z", 1))], [at("z")])
        lib.compose("flat", {**pair, "z": "trial.g"},
                    [(at("a"), at("z")), (at("a.b"), at("z", 1))], [at("z")], inputs=args)
        self.assertEqual(lib.observe("custom.nested", [0, 1],
                                     replacement="custom.flat")["transport"]["verdict"], "accept")
        with self.assertRaises(CompositeError):
            lib.compose("incomplete", pair, [], [at("a")], inputs=args[:1])
        self.assertNotIn("custom.incomplete", lib.ops)

    def test_chosen_widths_and_repeated_results(self):
        def group(k):
            return dict(name=k, rangeVar=k, variadicity="variadic")

        s = dict(dialect="fresh", name="pack", operands=[group("left"), group("right")],
                 results=[group("out")], mechanisms=dict(segment=dict(sameVariadicOperandSize=True)))
        lib = CompositeLibrary({"fresh.pack": s, "decl.f": declaration("f")})
        uses = {"p": "fresh.pack", "m": "decl.f"}
        links = [(at("m"), at("p", 1, 1))]
        outs = [at("p", 0, 1), at("p"), at("p", 0, 1)]
        op = lib.compose("pack", uses, links, outs)
        self.assertEqual(op.derived_report["assembly"]["chosenWidths"], ["p"])
        pack, src = op.impl["body"]["blocks"][0]["nodes"]
        self.assertEqual(list(map(len, pack["operandVals"])), [2, 2])
        self.assertEqual(pack["operandVals"][1][1], src["resultVals"][0][0])
        x, y = pack["resultVals"][0]
        self.assertEqual([r["vals"] for r in op.impl["boundary"]["results"]], [[y], [x], [y]])
        fixed = lib.compose("fixed", uses, links, outs, sizes={"p": ([2, 2], [4])})
        self.assertEqual(fixed.derived_report["assembly"]["chosenWidths"], [])
        with self.assertRaises(CompositeError) as conflict:
            lib.compose("bad", uses, links, outs, sizes={"p": ([1, 1], [4])})
        self.assertEqual(conflict.exception.details["verdict"], "reject")
        w = ie_var("w")
        square = dict(kind="intRel", cmp="eq", lhs=dict(kind="mul", lhs=w, rhs=w), rhs=ie_const(2))
        unresolved = dict(s, formula=dict(core=[square]))
        result = lib.kernel.assemble("unresolved", {"p": unresolved}, [], outs)
        self.assertEqual((result["graph"], result["verdict"]), (None, "unknown"))

    def test_public_property_is_not_a_search_choice(self):
        props = [dict(name="target", termVar="t"), dict(name="flag", termVar="flag", required=False)]
        eq = dict(kind="termEq", lhs="o", rhs="t")
        lib = CompositeLibrary({"decl.pick": dict(declaration("pick"), properties=props, formula=dict(core=[eq]))})
        first = lib.compose("pick", {"n": "decl.pick"}, [], [at("n")])
        field, = first.schema["properties"]
        self.assertEqual(first.derived_report["resultTypeSources"], [dict(var=field["termVar"])])
        for width in (8, 32):
            t = term_int(width)
            used = lib.compose(f"pick{width}", {"k": "custom.pick"}, [], [at("k")],
                               properties={"k": {field["name"]: t}})
            self.assertEqual(used.schema["properties"], [])
            self.assertEqual(used.derived_report["resultTypeSources"], [dict(term=t)])
            self.assertEqual(lib.inline_report(used.impl)["pathVerdict"], "accept")

    def test_delegated_callee_has_the_original_signature_obligation(self):
        native = invocation()
        lib = CompositeLibrary({"unseen.send": native["schema"]})
        op = lib.compose("invoke", {"send": "unseen.send"}, [], [at("send", 0, i) for i in range(3)],
                         sizes={"send": ([3], [3])})
        field, = op.schema["properties"]
        use = dict(id="call", schema=op.schema, operandVals=[["c"], ["x"], ["d"]],
                   resultVals=[["a"], ["y"], ["b"]],
                   propTerms=[dict(native["propTerms"][0], name=field["name"])])
        for arity in (1, 2):
            direct = lib.kernel.derive(host([definition(arity), native]))
            built = lib.kernel.derive(host([definition(arity), use]))
            for key in ("wfVerdict", "constructibility", "unsat"):
                self.assertEqual(built[key], direct[key])

    def test_allocation_visibility_through_reuse(self):
        lib = CompositeLibrary({"decl.alloc": declaration("alloc", allocate=True)})
        pair = lib.compose("pair", {"a": "decl.alloc"}, [], [at("a"), at("a")])
        hidden = lib.compose("hidden", {"k": "custom.pair"}, [], [])
        kept = lib.compose("one", {"k": "custom.pair"}, [], [at("k", 1)])

        def effects(op):
            return op.schema["mechanisms"]["effect"]["effects"]["effects"]

        self.assertEqual(effects(hidden), [])
        self.assertEqual([x["kind"] for x in effects(pair)], ["alloc"])
        self.assertEqual([x["kind"] for x in effects(kept)], ["alloc"])

    def test_inline_same_graph_at_new_types(self):
        lib = CompositeLibrary(load_upstream_dialects(["builtin", "func", "arith"]))
        lib.compose("mixed", {"m": "arith.muli", "a": "arith.addi"},
                    [(at("m"), at("a"))], [at("a")])
        op = lib.compose("twice", {"n": "custom.mixed", "s": "arith.addi"},
                         [(at("n"), at("s")), (at("n"), at("s", 1))], [at("s")])
        self.assertEqual(op.schema["properties"], [])
        for ty in ("i8", "i32", "vector<3xi32>"):
            text = f"""module {{ func.func @host(%x:{ty}, %y:{ty}, %z:{ty}) -> {ty} {{
              %r = "custom.twice"(%x, %y, %z) : ({ty}, {ty}, {ty}) -> {ty}
              return %r : {ty}
            }} }}"""
            host, types = parse_mlir_func(text, lib.schema_map())
            native = lib.emit_native_mlir(host, types)
            self.assertNotIn("custom.", native)
            with ir.Context():
                self.assertTrue(ir.Module.parse(native).operation.verify())
