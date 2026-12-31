"""Declare once, then derive and reuse observations entirely through the Lean CLI."""

import unittest

from ods_to_essence import EssenceKernel, tc_eq_const, term_int


def slot(name):
    return dict(name=name, elemVar=name, rangeVar="range_" + name, variadicity="single")


def declaration(name, actions=()):
    schema = dict(dialect="trial", name=name, operands=[slot("a"), slot("b")],
                  results=[slot("z")], formula=dict(core=[], opaques=[]))
    return dict(schema=schema, actions=actions)


def use(name, args, outputs):
    return dict(id="make_" + outputs, use=["trial", name],
                operandVals=[[v] for v in args], resultVals=[[v] for v in outputs])


def graph(name, nodes, outputs="z"):
    def ports(values):
        return [dict(slot=slot(x), vals=[x]) for x in values]

    return dict(dialect="trial", name=name,
                boundary=dict(operands=ports("xy"), results=ports(outputs), regionKind="graphRegion"),
                body=dict(id="body", kind="graphRegion", blocks=[dict(id="block", nodes=nodes)]))


class ObservationTest(unittest.TestCase):
    kernel = EssenceKernel()
    pair = [use("f", "xy", "u"), use("f", "yx", "v")]
    direct = graph("direct", pair + [use("s", "uv", "z")])
    definitions = [graph("pair", pair, "uv"),
                   graph("wrap", [use("pair", "xy", "uv"), use("s", "uv", "z")])]
    nested = graph("nested", [use("wrap", "xy", "z")])
    swap = dict(inputs=[1, 1], outputs=[1], arguments=[1, 0], results=[0])

    def compare(self, actions):
        declarations = [declaration("f"), declaration("s", actions)]
        flat = self.kernel.observe(declarations, self.direct, [1, 0])
        nested = self.kernel.observe(declarations, self.nested, [1, 0], definitions=self.definitions)
        self.assertEqual(flat["correspondence"], nested["correspondence"])
        return nested["correspondence"][0][0]

    def test_composition(self):
        self.assertEqual(self.compare([]), "unknown")
        self.assertEqual(self.compare([self.swap]), "proved")
        guarded = dict(self.swap, conditions=[["allowed", [0]]])
        routes = self.compare([guarded])["any"]
        self.assertEqual({r["predicate"] for r in routes}, {"allowed"})
        self.assertCountEqual([r["args"][0]["args"] for r in routes], [[1, 0], [0, 1]])

    def test_transport(self):
        declarations = [declaration("f"), declaration("s", [self.swap])]
        for action, verdict in ((self.swap, "accept"), (dict(self.swap, conditions=[["P", [0]]]), "unknown")):
            declarations[1]["actions"] = [action]
            answer = self.kernel.observe(declarations, self.direct, [1, 0],
                                         definitions=self.definitions, replacement=self.nested)
            self.assertEqual(answer["transport"]["types"], "accept")
            self.assertEqual(answer["transport"]["verdict"], verdict)

    def test_equation_cannot_authorize_ill_typed_wiring(self):
        op = declaration("s", [self.swap])
        target = graph("wrapper", [use("s", "xy", "z")])
        for widths, verdict in (((8, 16), "reject"), ((8, 8), "accept")):
            op["schema"]["formula"]["core"] = [
                dict(kind="termSat", var=v, constraint=tc_eq_const(term_int(w)))
                for v, w in zip("ab", widths)]
            answer = self.kernel.observe([op], target, [1, 0])
            self.assertEqual(answer["transport"], dict(equations="proved", types=verdict, verdict=verdict))

    def test_joint_output_wiring(self):
        # Each port alone is unrestricted. Only the joint relation fixes the result order.
        op = declaration("pair", [dict(self.swap, outputs=[1, 1], results=[1, 0])])
        op["schema"]["results"] = [slot("u"), slot("v")]
        op["schema"]["formula"]["core"] = [
            dict(kind="termEq", lhs=x, rhs=y) for x, y in zip("ab", "uv")]
        target = graph("wrapper", [use("pair", "xy", "uv")], "uv")
        good = self.kernel.observe([op], target, [1, 0], results=[1, 0])
        self.assertEqual(good["transport"]["verdict"], "accept")
        bad = self.kernel.observe([op], target, [1, 0], results=[0, 1])
        self.assertNotEqual(bad["transport"]["types"], "accept")
        with self.assertRaisesRegex(RuntimeError, "Invalid result wiring"):
            self.kernel.observe([op], target, [1, 0], results=[1])

    def test_body_free_composition(self):
        # Each call starts a fresh kernel. Only the public contract crosses the cut.
        guarded = dict(self.swap, conditions=[["allowed", [0]]])
        primitives = [declaration("f"), declaration("s", [guarded])]
        pair = self.kernel.observe(primitives, self.definitions[0], [1, 0])["contract"]
        wrap = self.kernel.observe(primitives, self.definitions[1], [1, 0],
                                   contracts=[pair])["contract"]
        self.assertEqual({s["name"] for s in wrap["requires"]}, {"f", "s"})
        for actions, expected in (([guarded], None), ([], "unknown"), ([self.swap], "proved")):
            env = [declaration("f"), declaration("s", actions)]
            direct = self.kernel.observe(env, self.nested, [1, 0], definitions=self.definitions)
            reused = self.kernel.observe(env, self.nested, [1, 0], contracts=[wrap])
            for key in ("contract", "transport", "correspondence"):
                self.assertEqual(reused[key], direct[key])
            eq = reused["transport"]["equations"]
            if expected is None:
                self.assertEqual({p["predicate"] for p in eq["any"]}, {"allowed"})
            else:
                self.assertEqual(eq, expected)

    def test_hidden_requirements(self):
        # The unused result contributes no term, but the input still has a type restriction.
        check = declaration("check")
        check["schema"]["formula"]["core"] = [
            dict(kind="termSat", var="a", constraint=tc_eq_const(term_int(8)))]
        body = graph("restricted", [use("check", "xy", "u")], "y")
        result = self.kernel.observe([check], body, [1, 0])
        contract = result["contract"]
        self.assertEqual(contract["terms"], [1])
        caller = graph("caller", [use("restricted", "xy", "z")])
        bound = self.kernel.observe([check], caller, [1, 0], contracts=[contract])
        self.assertEqual(bound["transport"]["types"], "reject")
        for env in ([], [declaration("check")]):
            with self.assertRaisesRegex(RuntimeError, "dependency trial.check"):
                self.kernel.observe(env, caller, [1, 0], contracts=[contract])

    def test_contract_binding(self):
        env = [declaration("f")]
        pair = self.kernel.observe(env, self.definitions[0], [1, 0])["contract"]
        caller = graph("read", [use("pair", "xy", "uv")], "uv")
        invalid = (dict(pair, outputs=[2]), dict(pair, terms=[2, 0]),
                   dict(pair, terms=[0]), dict(pair, requires=[]))
        for bad in invalid:
            with self.assertRaisesRegex(RuntimeError, "Invalid groups|Unbound|tuple length|Undeclared"):
                self.kernel.observe(env, caller, [1, 0], contracts=[bad])
        with self.assertRaisesRegex(RuntimeError, "duplicate"):
            self.kernel.observe(env, caller, [1, 0], contracts=[pair, pair])

    def test_bindings(self):
        declarations = [declaration("f"), declaration("s")]
        with self.assertRaisesRegex(RuntimeError, "duplicate"):
            self.kernel.observe(declarations, self.nested, [1, 0],
                                definitions=self.definitions + self.definitions[:1])
        with self.assertRaisesRegex(RuntimeError, "Unknown declaration"):
            self.kernel.observe(declarations, self.nested, [1, 0])
        with self.assertRaisesRegex(RuntimeError, "Invalid action"):
            self.compare([dict(self.swap, arguments=[1, 2])])

    def test_group_specialization(self):
        action = dict(inputs=[2], outputs=[1, 1], arguments=[1, 0], results=[1, 0])
        decl = declaration("many", [action])
        schema = decl["schema"]
        schema["operands"] = [dict(name="items", rangeVar="items", variadicity="variadic")]
        schema["results"] = [slot("u"), slot("v")]
        schema["formula"]["opaques"] = [dict(id="external", rangeDeps=["items"])]
        node = dict(id="read", use=["trial", "many"], operandVals=[["x", "y"]],
                    resultVals=[["u"], ["v"]])
        target = graph("export", [node], "uv")
        result = self.kernel.observe([decl], target, [1, 0])
        self.assertEqual(result["correspondence"], [["unknown", "proved"], ["proved", "unknown"]])
        self.assertEqual(result["wellFormedness"][-1][1]["verdict"], "unknown")
        node["operandVals"] = [["x", "y", "x"]]
        other = self.kernel.observe([decl], target, [1, 0])
        self.assertEqual(other["correspondence"], [["unknown", "unknown"]] * 2)
