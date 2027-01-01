"""An attribute can vary independently in payload and MLIR type."""

import unittest
from copy import deepcopy

from mlir import ir

from mlir_ir_bridge import composite_to_mlir_generic, parse_mlir_func
from ods_to_essence import EssenceKernel, load_upstream_dialects, term_int, term_float, tc_eq_const
from test_boundary import cfg, declaration, graph, node, port, transfer, two_exits


def wrapper(schema, name="wrapper", field="value"):
    g = graph(name, [node("site", schema, None, "x")], [], ["x"])
    g["boundary"]["properties"] = [dict(
        slot=dict(name=field, termVar="payload", typeVar="type"),
        binding=dict(nodeId="site", propName=schema["properties"][0]["name"]),
    )]
    return g


class PropertyTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.schemas = load_upstream_dialects(["arith", "func"])
        cls.kernel = EssenceKernel()

    def literal(self, value, ty):
        body = f"func.func @f() -> {ty} {{ %v = arith.constant {value} return %v : {ty} }}"
        comp, _ = parse_mlir_func("module {" + body + "}", self.schemas)
        return comp["body"]["blocks"][0]["nodes"][0]

    def test_symbolic_fields_follow_the_same_bindings(self):
        from composite_lib import CompositeLibrary

        first = self.literal("7 : i8", "i8")
        lib = CompositeLibrary({"arith.constant": first["schema"]}, self.kernel)
        lib.declare_observation("arith.constant")
        s = first["schema"]
        for layer in ("first", "second"):
            d = lib.define_composite(wrapper(s, layer))
            self.assertEqual(d.contract["terms"][0]["args"],
                             [dict(parameter=dict(var=v)) for v in ("payload", "type")])
            s = d.schema
        for width in (8, 16):
            name = "i" + str(width)
            n = dict(self.literal("7 : " + name, name), schema=s, resultVals=[["x"]])
            d = lib.define_composite(graph(name, [n], [], ["x"]))
            self.assertEqual(d.contract["terms"][0]["args"][1],
                             dict(parameter=dict(term=term_int(width))))
        result = lib.observe("sym.i8", [], replacement="sym.i16")
        self.assertEqual(result["transport"]["equations"], "unknown")
        self.assertEqual(result["transport"]["types"], "reject")

    def test_declared_type_through_abstraction(self):
        narrow = self.literal("7 : i8", "i8")
        wide = self.literal("7 : i16", "i16")
        self.assertEqual(narrow["propTerms"], wide["propTerms"])
        self.assertNotEqual(narrow["propTypes"], wide["propTypes"])
        with ir.Context():
            text = 'module { %x = "arith.constant"() <{value = 7 : i8}> : () -> i8 }'
            self.assertTrue(ir.Module.parse(text).operation.verify())
            with self.assertRaisesRegex(ir.MLIRError, "same type"):
                ir.Module.parse(text.replace("7 : i8", "7 : i16"))

        s = narrow["schema"]
        first = self.kernel.derive(wrapper(s))
        second = self.kernel.derive(wrapper(first["schema"]))
        for report in (first, second):
            self.assertEqual(report["resultTypeSources"], [{"var": "type"}])
            self.assertEqual(report["schema"]["mechanisms"]["algebraic"]["inferableResultSlots"], [])
            self.assertEqual({p["varId"] for p in report["portDomains"]}, {"b0", "payload", "type"})
        sink = dict(dialect="check", name="sink", operands=[port("v")],
                    formula=dict(core=[dict(kind="termSat", var="v", constraint=tc_eq_const(term_int(8)))]))
        for schema in (s, first["schema"], second["schema"]):
            for sample, width in ((narrow, 8), (wide, 16)):
                n = dict(sample, schema=schema, resultVals=[["x"]])
                result = self.kernel.derive(graph("emit", [n], [], ["x"]))
                self.assertEqual(result["portDomains"][0]["domain"], tc_eq_const(term_int(width)))
                self.assertEqual(result["resultTypeSources"], [{"term": term_int(width)}])
                self.assertTrue(result["schema"]["formula"]["opaques"])
                use = dict(id="read", schema=sink, operandVals=[["x"]])
                self.assertEqual(self.kernel.derive(graph("read", [n, use], [], []))["unsat"], width != 8)

    def test_inline_delegated_attributes(self):
        inner = wrapper(self.schemas["arith.constant"], "inner", "item")
        outer = wrapper(self.kernel.derive(inner)["schema"], "outer", "source")
        schema = self.kernel.derive(outer)["schema"]
        host, types = parse_mlir_func("""module { func.func @caller() -> (i8, i16) {
          %a = arith.constant 7 : i8
          %b = arith.constant 301 : i16
          return %a, %b : i8, i16
        }}""", self.schemas)
        nodes = host["body"]["blocks"][0]["nodes"]
        originals = nodes[:2]
        for i, src in enumerate(originals):
            nodes[i] = dict(src, schema=schema,
                            propTerms=[dict(src["propTerms"][0], name="source")],
                            propTypes=[["source", dict(src["propTypes"])["value"]]])
        report = self.kernel.inline(host, [(inner, []), (outer, [])], None, types)
        self.assertNotIn("error", report)
        self.assertEqual(report["pathVerdict"], "unknown")  # native verifiers remain open
        out = report["host"]
        text = composite_to_mlir_generic(out, dict(report["valueTypes"]), require_types=True)
        with ir.Context():
            self.assertTrue(ir.Module.parse(text).operation.verify())
        emitted, _ = parse_mlir_func(text, self.schemas)
        for g in (out, emitted):
            lhs, rhs, _ = g["body"]["blocks"][0]["nodes"]
            self.assertNotEqual(lhs["id"], rhs["id"])
            for actual, src in zip((lhs, rhs), originals):
                self.assertEqual(actual["schema"]["dialect"], "arith")
                self.assertEqual(actual["schema"]["name"], "constant")
                self.assertEqual(actual["propTerms"], src["propTerms"])
                self.assertEqual(actual["propTypes"], src["propTypes"])

    def test_open_rebinding(self):
        atom = declaration("abstract", allocate=True)
        atom["properties"] = [dict(name="attr", termVar="field", typeVar="ty")]
        atom["formula"] = dict(core=[dict(kind="termEq", lhs="o", rhs="ty")])
        inner = wrapper(atom, "inner", "first")
        middle = wrapper(self.kernel.derive(inner)["schema"], "middle", "second")
        outer = wrapper(self.kernel.derive(middle)["schema"], "outer", "public")
        public = outer["boundary"]["properties"][0]
        public["binding"]["propName"] = "payload"  # select by the declared variable
        definitions = [(inner, []), (middle, [])]

        def expand():
            report = self.kernel.inline(outer, definitions, None)
            self.assertEqual(report["pathVerdict"], "accept", report.get("error"))
            host = report["host"]
            binding = host["boundary"]["properties"][0]
            owner, = host["body"]["blocks"][0]["nodes"]
            self.assertEqual(binding["binding"], dict(nodeId=owner["id"], propName="attr"))
            self.assertEqual(binding["slot"]["termVar"], public["slot"]["termVar"])
            self.assertEqual(self.kernel.derive(host)["resultTypeSources"], [{"var": "type"}])
            return host, owner["id"]

        _, old = expand()
        public["slot"]["termVar"] = old + ".ty"  # would capture the inner type
        host, fresh = expand()
        self.assertNotEqual(fresh, old)
        schema = self.kernel.derive(host)["schema"]
        call = node("again", schema, None, "y")
        call.update(propTerms=[dict(name="public", term=term_int(8))],
                    propTypes=[["public", term_int(16)]])
        caller = graph("caller", [call], [], ["y"])
        actual = self.kernel.inline(caller, [(host, [])], None)
        self.assertEqual(actual["pathVerdict"], "accept", actual.get("error"))
        result = self.kernel.derive(actual["host"])
        self.assertEqual(result["resultTypeSources"], [{"term": term_int(16)}])

    def test_public_aliases_keep_pins_and_hooks(self):
        atom = declaration("source", allocate=True)
        atom["properties"] = [dict(name="attr", termVar="v", typeVar="t")]
        atom["formula"] = dict(opaques=[dict(id="hook", termDeps=["v", "t"])])
        inner = wrapper(atom, "inner", "item")
        outer = wrapper(self.kernel.derive(inner)["schema"], "outer", "public")
        exposed = outer["boundary"]["properties"]
        exposed.append(dict(slot=dict(name="alias", termVar="v2", typeVar="t2"),
                            binding=dict(exposed[0]["binding"])))
        call, = outer["body"]["blocks"][0]["nodes"]
        call.update(propTerms=[dict(name="item", term=term_int(4))], propTypes=[["item", term_int(8)]])
        report = self.kernel.inline(outer, [(inner, [])], None)
        self.assertEqual(report["pathVerdict"], "unknown")
        result = report["host"]
        links = result["boundary"]["properties"]
        self.assertEqual([p["slot"]["name"] for p in links], ["public", "alias"])
        self.assertEqual(links[0]["binding"], links[1]["binding"])
        before, after = [self.kernel.derive(g) for g in (outer, result)]
        for key in ("portDomains", "interPortEqs"):
            self.assertEqual(before[key], after[key])
        self.assertEqual(before["schema"]["formula"]["opaques"], after["schema"]["formula"]["opaques"])

    def test_owner_must_survive_control_transfer(self):
        field = dict(name="key", termVar="k", typeVar="kt")
        end = dict(transfer("exit"), properties=[field])
        jump = dict(transfer("next", 1), properties=[field])
        d = two_exits(end, transfer("ret"))
        d["body"]["blocks"][0]["nodes"][0]["schema"]["properties"] = [field]
        public = dict(name="out", termVar="v", typeVar="vt")
        for owner in ("start", "left"):
            d["boundary"]["properties"] = [dict(slot=public, binding=dict(nodeId=owner, propName="key"))]
            call = node("call", self.kernel.derive(d)["schema"], "%a", "%b")
            tail = dict(id="tail", schema=transfer("ret"), operandVals=[["%b"]])
            host = cfg("host", [call, tail], ["%a"], ["%b"])
            host["boundary"]["properties"] = [dict(slot=dict(name="export", termVar="z", typeVar="zt"),
                                                    binding=dict(nodeId="call", propName="out"))]
            result = self.kernel.inline(host, [(d, [])], jump)
            if owner == "left":
                # Reusing the removed return's name must not transfer its field to the jump.
                self.assertEqual(result["pathVerdict"], "unknown")
                self.assertNotIn("host", result)
            else:
                self.assertEqual(result["pathVerdict"], "accept", result.get("error"))
                out = result["host"]
                binding = out["boundary"]["properties"][0]["binding"]
                retained = next(n for b in out["body"]["blocks"] for n in b["nodes"]
                                if n["schema"]["name"] == "fork")
                self.assertEqual(binding, dict(nodeId=retained["id"], propName="key"))

    def test_shared_destination(self):
        s = declaration("P")
        s["properties"] = [dict(name="inside", termVar="payload")]
        d = graph("pair", [node("site", s, "a", "b")], ["a"], ["b"])
        d["boundary"]["properties"] = [
            dict(slot=dict(name=x, termVar=x), binding=dict(nodeId="site", propName="payload"))
            for x in ("left", "right")
        ]
        call = node("use", self.kernel.derive(d)["schema"], "a", "b")
        host = graph("host", [call], ["a"], ["b"])
        for width, expected in ((None, "unknown"), (16, "reject"), (8, "accept")):
            call["propTerms"] = [dict(name="left", term=term_int(8)),
                                 dict(name="right", term=term_int(width) if width else None)]
            result = self.kernel.inline(host, [(d, [])], None)
            self.assertEqual(result["pathVerdict"], expected)
            self.assertEqual("host" in result, expected == "accept")

        call["schema"]["formula"]["opaques"].append(dict(id="extra", termDeps=["left"]))
        result = self.kernel.inline(host, [(d, [])], None)
        self.assertEqual(result["pathVerdict"], "unknown")
        self.assertNotIn("host", result)

    def test_missing_and_independent_fields(self):
        for value, ty, expected in (("true", "i1", term_int(1)), ("3.0 : f32", "f32", term_float("f32", 32))):
            n = self.literal(value, ty)
            self.assertEqual(n["propTypes"], [["value", expected]])

        s = deepcopy(self.schemas["arith.constant"])
        s["formula"]["opaques"] = []
        n = dict(self.literal("7 : i8", "i8"), schema=s, propTypes=[], resultVals=[["x"]])
        result = self.kernel.derive(graph("open", [n], [], ["x"]))
        self.assertEqual(result["wfVerdict"], "unknown")
        hook, = result["schema"]["formula"]["opaques"]
        self.assertEqual(hook["id"], "property.type:value")
        self.assertEqual(len(set(hook["termDeps"])), 2)
