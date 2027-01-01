"""Compare graph formation with the information available after publication."""

import unittest

from ods_to_essence import EssenceKernel, tc_eq_const, tc_var, term_int
from test_boundary import cfg, declaration, graph, node, transfer
from test_scope import chain, scoped


def loop(results):
    def jump(key):
        return dict(id=key, schema=transfer("branch", 1), operandVals=[[]],
                    successors=[dict(blockId="loop", args=[])])

    make = node("make", scoped("seed", hasParent=["container"]), "x", "v")
    body = cfg("cycle", [make, jump("enter")], ["x"], results)
    body["body"]["blocks"].append(dict(id="loop", nodes=[jump("repeat")]))
    return body


class FormationTest(unittest.TestCase):
    kernel = EssenceKernel()

    def test_move_then_hide(self):
        for results, pending in [(["x"], []), (["v", "x", "v"], [0, 2])]:
            g = loop(results)
            schema = self.kernel.derive(g)["schema"]
            for env, expected in [({}, "unknown"), (dict(owners=["wrong"]), "reject"),
                                  (dict(owners=["container"]), "unknown" if pending else "accept")]:
                g["boundary"]["environment"] = env
                self.assertEqual(self.kernel.diagnose_wf(g)["verdict"], expected)
                self.assertEqual(self.kernel.formation(schema, environment=env)["verdict"], expected)
            # No use has access to the inner CFG. Keep or discard all results.
            for layer, keep in enumerate((True, True, False)):
                xs = [f"x{i}" for i in range(len(results))]
                call = dict(id="invoke", schema=schema, operandVals=[["a"]], resultVals=[[x] for x in xs])
                user = graph(f"layer{layer}", [call], ["a"], xs if keep else [])
                user["boundary"].update(enclosingOp="container", bindsOwner=True)
                d = self.kernel.derive(user, rounds=layer)
                self.assertEqual(d["wfVerdict"], "unknown" if pending else "accept")
                schema = d["schema"]
                check = self.kernel.formation(schema)
                self.assertEqual(check["verdict"], d["wfVerdict"])
                self.assertEqual(check["environmentChecks"], [])
                if pending:
                    hook, = check["opaques"]
                    self.assertEqual([i["value"] for i in hook["intDeps"]], pending)
                    self.assertEqual(hook["termDeps"][0], hook["termDeps"][1])
                    self.assertEqual(len(hook["rangeDeps"]), len(results))
                else:
                    self.assertEqual(check["opaques"], [])

    def test_shared_call_has_typed_arguments(self):
        # The second argument must share the declared input's type.
        n = node("p", declaration("partial"), "x", "y")
        n["signatureDomains"] = [[tc_eq_const(term_int(8))], [tc_var("i")]]
        schema = self.kernel.derive(graph("partial", [n], ["x"], ["y"]))["schema"]
        for layer in ("next", "last"):
            check = self.kernel.formation(schema)
            self.assertEqual(check["verdict"], "unknown")
            hook, = check["opaques"]
            v, w = hook["termDeps"]
            self.assertNotEqual(v, w)
            self.assertEqual(w, schema["operands"][0]["elemVar"])
            core = schema["formula"]["core"]
            self.assertIn(dict(kind="termSat", var=v, constraint=tc_eq_const(term_int(8))), core)
            schema = self.kernel.derive(chain(layer, schema))["schema"]

    def test_orphaned_edges(self):
        # Ownership of the edge follows from its position even without a trait.
        s = transfer("jump", 1)
        s["mechanisms"]["placement"] = {}
        edge = dict(blockId="nowhere", mode="unresolved")
        jump = dict(id="jump", schema=s, operandVals=[["x"]], successors=[edge])
        tail = dict(id="tail", schema=transfer("exit"), operandVals=[["x"]])
        for make in (cfg, graph):
            for nodes in ([jump, tail], [jump]):
                d = self.kernel.derive(make("edge", nodes, ["x"], ["x"]))
                self.assertEqual(d["wfVerdict"], "reject")
                self.assertIn("L4", [item["law"] for item in d["wfDiagnostics"]])

    def test_actual_branch_calls(self):
        edge = dict(blockId="end", mode="compatible", produced=1, args=[])
        branch = dict(id="go", schema=transfer("jump", 1), operandVals=[["x"]], successors=[edge])
        body = cfg("edge", [branch], ["x"], ["a"])
        ret = dict(id="ret", schema=transfer("exit"), operandVals=[["a"]])
        body["body"]["blocks"].append(dict(id="end", args=["a"], nodes=[ret]))
        for produced, args, expected in [(1, [], "accept"), (0, ["x"], "unknown"), (0, [], "reject")]:
            edge.update(produced=produced, args=args)
            d = self.kernel.derive(body)
            self.assertEqual(d["wfVerdict"], expected)
            if d["wellFormed"]:
                self.assertEqual(self.kernel.formation(d["schema"])["verdict"], expected)
