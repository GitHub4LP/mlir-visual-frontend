"""A conditional example fixes all boundary readings in one assignment."""

import unittest

from mlir import ir

from mlir_ir_bridge import parse_mlir_with_status, term_to_mlir_type_str
from ods_to_essence import EssenceKernel, ie_const, ie_var, load_upstream_dialects, tc_eq_const, term_int
from test_boundary import declaration, graph, node, port


def pin(key, width):
    return dict(kind="termSat", var=key, constraint=tc_eq_const(term_int(width)))


def grouped(key, length, width=None):
    core = [dict(kind="rangeLenEq", range=key, len=ie_const(length))]
    if width:
        domain = dict(kind="rangeOf", constraint=tc_eq_const(term_int(width)))
        core.append(dict(kind="rangeSat", var=key, constraint=domain))
    return dict(dialect="trial", name=key, formula=dict(core=core),
                operands=[dict(name="args", rangeVar=key, variadicity="variadic")])


class TestConstruction(unittest.TestCase):
    kernel = EssenceKernel()

    def test_simultaneous_connections_require_one_model(self):
        eq = dict(kind="termEq", lhs="left", rhs="right")
        source = dict(dialect="trial", name="pair", results=[port("left"), port("right")],
                      formula=dict(core=[eq]))
        n = dict(id="source", schema=source, resultVals=[["u"], ["v"]])
        pair = self.kernel.derive(graph("wrapped", [n], [], ["v", "u"]))["schema"]

        def sink(width):
            return dict(declaration("sink"), formula=dict(core=[pin("i", width), pin("o", width)]))

        for i, width in enumerate((8, 16)):
            wire = self.kernel.connectable(pair, i, sink(width), 0)
            self.assertEqual(wire["verdict"], "accept")
            self.assertEqual(wire["witness"]["value"], term_int(width))
        self.assertEqual(self.kernel.instantiate(pair, terms={"b0": term_int(8)})["witness"]["terms"],
                         [term_int(8)] * 2)
        for width in (8, 16):
            wanted = "accept" if width == 8 else "reject"
            r = self.kernel.instantiate(pair, terms={"b0": term_int(8), "b1": term_int(width)})
            self.assertEqual(r["verdict"], wanted)
            for item in (n, dict(n, schema=pair)):
                body = graph("both", [item, node("a", sink(8), "u", "x"),
                                     node("b", sink(width), "v", "y")], [], ["x", "y"])
                d = self.kernel.derive(body)
                self.assertEqual(d["constructibility"], wanted)
                self.assertEqual(d["witness"] is None, width != 8)

    def test_hidden_requirements_recomputed_at_each_use(self):
        req = dict(id="verify", termDeps=["o", "i"], intDeps=[ie_const(2)], rangeDeps=["ri", "ro"])
        eq = dict(kind="termEq", lhs="i", rhs="o")
        schema = dict(declaration("echo"), formula=dict(core=[eq], opaques=[req]))
        for i in range(3):
            body = graph(f"wrap{i}", [node("inside", schema, "x", "z")], ["x"], ["z"])
            d = self.kernel.derive(body)
            self.assertEqual(d["constructibility"], "unknown")
            schema = d["schema"]
            r = self.kernel.instantiate(schema, terms={"a0": term_int(8)})
            self.assertEqual(r["verdict"], "unknown")
            w = r["witness"]
            self.assertEqual(w["terms"], [term_int(8)] * 2)
            self.assertEqual(w["ranges"], [[term_int(8)]] * 2)
            self.assertEqual(w["requests"], [dict(id="verify", terms=w["terms"],
                                                  integers=[2], ranges=w["ranges"])])
            replay = self.kernel.instantiate(schema, dict(w, requests=[]))
            self.assertEqual(replay["witness"], w)
            self.assertEqual(replay["verdict"], "unknown")

    def test_replay_counterexample_at_renamed_groups(self):
        for n, m in [(0, 1), (2, 1), (1, 1)]:
            source = grouped("from", n, 8 if n == m else None)
            target = grouped("to", m, 16 if n == m else None)
            ref = self.kernel.refine(source, target)
            self.assertEqual(ref["constraintVerdict"], "reject")
            example = ref["counterexample"]
            self.assertEqual(len(example["ranges"][0]), n)
            self.assertEqual(self.kernel.instantiate(source, example)["verdict"], "accept")
            self.assertEqual(self.kernel.instantiate(target, example)["verdict"], "reject")
        with self.assertRaisesRegex(RuntimeError, "public"):
            self.kernel.instantiate(source, ranges={"private": []})
        with self.assertRaisesRegex(RuntimeError, "number"):
            self.kernel.instantiate(source, dict(terms=[], ranges=[]))

    def test_no_witness_does_not_refute(self):
        w = ie_var("w")
        square = dict(kind="intRel", cmp="eq", lhs=dict(kind="mul", lhs=w, rhs=w), rhs=ie_const(2))
        op = dict(declaration("opaque_math"), formula=dict(core=[square]))
        d = self.kernel.derive(graph("probe", [node("n", op, "x", "y")], ["x"], ["y"]))
        self.assertTrue(d["wellFormed"])
        self.assertFalse(d["unsat"])
        self.assertEqual(d["constructibility"], "unknown")
        self.assertIsNone(d["witness"])

    def test_type_witness_does_not_discharge_placement_or_symbols(self):
        s = declaration("needs_owner")
        s["mechanisms"]["placement"] = dict(hasParent=["owner"])
        body = graph("body", [node("n", s, "v", "x")], ["v"], ["x"])
        d = self.kernel.derive(body)
        self.assertEqual((d["constraintVerdict"], d["constructibility"]), ("accept", "unknown"))
        for owner, verdict in [("owner", "accept"), ("other", "reject")]:
            answer = self.kernel.instantiate(d["schema"], d["witness"], environment={"owners": [owner]})
            self.assertEqual(answer["verdict"], verdict)
        s["mechanisms"].pop("placement")
        s["mechanisms"]["symbol"] = dict(symbolUses=[dict(propVar="entry", symName=["open"])])
        d = self.kernel.derive(body)
        self.assertEqual((d["constraintVerdict"], d["constructibility"]), ("accept", "unknown"))
        self.assertEqual(self.kernel.instantiate(d["schema"])["verdict"], "unknown")

    def test_native_boundary(self):
        schemas = load_upstream_dialects(["builtin", "func"])
        source = "module { func.func @use(%x: i32) -> i32 { return %x : i32 } }"
        body, _, _ = parse_mlir_with_status(source, schemas, preserve_concrete_types=True)
        d = self.kernel.derive(body)
        self.assertEqual(d["constructibility"], "accept")
        w = d["witness"]
        self.assertEqual(self.kernel.instantiate(d["schema"], w)["verdict"], "accept")
        x, y = map(term_to_mlir_type_str, w["terms"])
        with ir.Context():
            text = f"module {{ func.func @use(%x: {x}) -> {y} {{ return %x : {x} }} }}"
            self.assertTrue(ir.Module.parse(text).operation.verify())
        changed = dict(terms=[term_int(32), term_int(16)], ranges=[[term_int(32)], [term_int(16)]])
        self.assertEqual(self.kernel.instantiate(d["schema"], changed)["verdict"], "reject")
        with ir.Context(), self.assertRaises(ir.MLIRError):
            ir.Module.parse(source.replace("-> i32", "-> i16"))
