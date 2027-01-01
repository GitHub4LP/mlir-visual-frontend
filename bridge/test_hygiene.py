"""Binding identities survive declaration, publication and reuse."""

import unittest

from ods_to_essence import EssenceKernel, tc_eq_const, tc_var, term_int
from term_json import ie_const, ie_var, tc_int_val, term_atom
from test_boundary import declaration, graph, nested_yield, node


def pin(name, width):
    return dict(kind="termSat", var=name, constraint=tc_eq_const(term_int(width)))


def checked(key, width):
    hook = dict(id="check", termDeps=[key], intDeps=[ie_var(key)], rangeDeps=[key])
    return dict(declaration(f"check{width}"), formula=dict(core=[
        pin(key, width), dict(kind="rangeLenEq", range=key, len=ie_const(width))
    ], opaques=[hook]))


class BindingTest(unittest.TestCase):
    kernel = EssenceKernel()

    def derive(self, body):
        result = self.kernel.derive(body)
        self.assertTrue(result["wellFormed"], result["wfDiagnostics"])
        self.assertFalse(result["unsat"])
        return result["schema"]

    def test_occurrence_and_sorts(self):
        left, right = checked("b.t", 8), checked("t", 16)
        for owner in ("a", "a.~$", ""):
            first = node(owner, left, "x", "v")
            second = node(owner + ".b", right, "v", "y")
            schema = self.derive(graph("chain", [first, second], ["x"], ["y"]))
            for _ in range(2):
                a, b = schema["formula"]["opaques"]
                for key in ("termDeps", "intDeps", "rangeDeps"):
                    self.assertNotEqual(a[key], b[key])
                schema = self.derive(graph("wrap", [node("n", schema, "x", "y")], ["x"], ["y"]))

    def test_public_names_and_independent_witnesses(self):
        op = checked("t", 16)
        body = graph("inner", [node("a", op, "x", "y")], ["x"], ["y"])
        boundary = body["boundary"]
        boundary["operands"][0]["slot"].update(elemVar="a.t", rangeVar="a.t")
        boundary["inputTypes"] = [["x", term_int(8)]]
        schema = self.derive(body)
        slot, = schema["operands"]
        self.assertEqual((slot["name"], slot["elemVar"], slot["rangeVar"]), ("a0", "a.t", "a.t"))
        hook, = schema["formula"]["opaques"]
        private, = hook["termDeps"]
        self.assertNotEqual("a.t", private)
        self.assertNotIn("a.t", hook["rangeDeps"])
        self.assertIn(pin(private, 16), schema["formula"]["core"])
        self.assertIn(pin("a.t", 8), schema["formula"]["core"])

        primitives = [dict(schema=op)]
        contract = self.kernel.observe(primitives, body, [0])["contract"]
        self.assertEqual(contract["schema"], schema)
        caller = graph("caller", [dict(id="outer", use=["sym", "inner"],
                                       operandVals=[["x"]], resultVals=[["y"]])], ["x"], ["y"])
        fresh = self.kernel.observe(primitives, caller, [0], contracts=[contract])
        local = self.kernel.observe(primitives, caller, [0], definitions=[body])
        self.assertEqual(fresh["contract"], local["contract"])

    def test_public_property_reads(self):
        op = checked("local", 16)
        op["properties"] = [dict(name="value", termVar="p", typeVar="ty")]
        op["formula"]["core"].append(dict(kind="termEq", lhs="o", rhs="ty"))
        g = graph("expose", [node("x", op, "x", "y")], ["x"], ["y"])
        slot = dict(name="field", termVar="x.local", typeVar="x.i")
        g["boundary"]["properties"] = [dict(slot=slot, binding=dict(nodeId="x", propName="value"))]
        s = self.derive(g)
        field, = s["properties"]
        self.assertEqual({k: field[k] for k in slot}, slot)
        actual = node("outer", s, "x", "y")
        actual.update(propTerms=[dict(name="field", term=term_int(32))],
                      propTypes=[["field", term_int(64)]])
        caller = graph("bind", [actual], ["x"], ["y"])
        caller["boundary"]["inputTypes"] = [["x", term_int(8)]]
        schema = self.derive(caller)
        self.assertIn(pin("b0", 64), schema["formula"]["core"])

    def test_owner_is_an_identity_within_one_definition(self):
        op = declaration("repeat")
        a, b = node("x", op, "x", "v"), node("y", op, "v", "y")
        g = graph("twice", [a, b], ["x"], ["y"])
        schema = self.derive(g)
        self.derive(graph("next", [node("x", schema, "x", "y")], ["x"], ["y"]))
        b["id"] = a["id"]
        nested = nested_yield("x", "y", "x")
        self.derive(graph("outer", [nested], ["x"], ["y"]))
        nested["regions"][0]["blocks"][0]["nodes"][0]["id"] = nested["id"]
        for invalid in (g, graph("nested", [nested], ["x"], ["y"])):
            d = self.kernel.derive(invalid)
            self.assertEqual(d["wfVerdict"], "reject")
            self.assertTrue(any("duplicate node ID" in m["message"] for m in d["wfDiagnostics"]))

    def test_explicit_sharing(self):
        g = graph("shared", [], ["x", "y"], ["x"])
        g["boundary"]["inputTypes"] = [["x", term_int(8)], ["y", term_int(16)]]
        a, b = g["boundary"]["operands"]
        a["slot"]["elemVar"] = "$val.y"
        self.derive(g)
        b["slot"]["elemVar"] = "$val.y"
        self.assertTrue(self.kernel.derive(g)["unsat"])

    def test_deferred_integer_read(self):
        width = ie_var("width")
        op = declaration("coupled")
        ref = dict(propVar="ref", symName=["f"], expectedSig=tc_int_val(width))
        op["mechanisms"]["symbol"] = dict(symbolUses=[ref])
        op["formula"] = dict(core=[dict(kind="intRel", cmp="eq", lhs=width, rhs=ie_const(9))],
                             opaques=[dict(id="flag", intDeps=[width])])
        body = graph("delayed", [node("m", op, "x", "y")], ["x"], ["y"])
        s = self.kernel.observe([dict(schema=op)], body, [0])["contract"]["schema"]
        s = self.derive(graph("wrap", [node("g", s, "x", "y")], ["x"], ["y"]))
        use, = s["mechanisms"]["symbol"]["symbolUses"]
        hook, = s["formula"]["opaques"]
        self.assertEqual(hook["intDeps"], [use["expectedSig"]["expr"]])
        for value in (9, 10):
            target = dict(dialect="decl", name="Def", mechanisms=dict(symbol=dict(symbolDef="pub")))
            item = dict(id="provider", schema=target, propTerms=[
                dict(name="sym_name", term=term_atom("str", value="f")),
                dict(name="function_type", term=term_atom("int", value=value))])
            site = graph("resolve", [item, node("q", s, "a", "b")], ["a"], ["b"])
            site["boundary"]["isSymbolTable"] = True
            self.assertEqual(self.kernel.derive(site)["unsat"], value != 9)

    def test_symbol_and_public_type(self):
        op = checked("t", 16)
        ref = dict(propVar="ref", symName=["f"], expectedSig=tc_var("t"))
        op["mechanisms"]["symbol"] = dict(symbolUses=[ref])
        g = graph("scoped", [node("$val", op, "t", "out")], ["t"], ["out"])
        g["boundary"]["operands"][0]["slot"]["elemVar"] = "$sym.f"
        g["boundary"]["inputTypes"] = [["t", term_int(8)]]
        s = self.derive(g)
        use, = s["mechanisms"]["symbol"]["symbolUses"]
        self.assertNotEqual(use["sigVar"], "$sym.f")
        hook, = s["formula"]["opaques"]
        self.assertEqual(use["expectedSig"], tc_var(hook["termDeps"][0]))
        self.derive(graph("reuse", [node("q", s, "x", "y")], ["x"], ["y"]))
