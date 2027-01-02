"""Formation requirements must follow the same bindings through each use."""

import unittest

from ods_to_essence import EssenceKernel
from test_boundary import cfg, declaration, graph, node, transfer


def scoped(name, **conditions):
    s = declaration(name)
    s["mechanisms"]["placement"] = conditions
    return s


def chain(name, *schemas, **boundary):
    values = [f"v{i}" for i in range(len(schemas) + 1)]
    nodes = [node(f"n{i}", s, values[i], values[i + 1]) for i, s in enumerate(schemas)]
    g = graph(name, nodes, values[:1], values[-1:])
    g["boundary"].update(boundary)
    return g


class ScopeTest(unittest.TestCase):
    kernel = EssenceKernel()

    def test_free_and_bound(self):
        origin = scoped("origin", hasParent=["p"], hasAncestor=["q"])
        bound = self.kernel.derive(chain("bound", origin, enclosingOp="p", bindsOwner=True))
        self.assertEqual(bound["wfVerdict"], "unknown")
        self.assertEqual([d["inside"] for d in bound["schema"]["dependencies"]], [["p"]])
        client = chain("outer", bound["schema"], enclosingOp="q", bindsOwner=True)
        outer = self.kernel.derive(client)
        self.assertEqual(outer["wfVerdict"], "accept")
        self.assertEqual(outer["schema"]["dependencies"], [])

        s = origin
        for layer in ("first", "second", "third"):
            d = self.kernel.derive(chain(layer, s, enclosingOp="p", environment=dict(owners=["q"])))
            self.assertEqual(d["wfVerdict"], "accept")
            self.assertEqual(len(d["schema"]["dependencies"]), 2)
            s = d["schema"]
        self.assertFalse(self.kernel.refine(declaration("plain"), s)["refines"])
        for owners, closed, verdict in [
            ([], False, "unknown"), ([], True, "reject"), (["p"], False, "unknown"),
            (["p"], True, "reject"), (["p", "q"], True, "accept"), (["q", "p"], True, "reject"),
        ]:
            env = dict(owners=owners, ownersComplete=closed)
            for op in (origin, s):
                client = chain("caller", op, environment=env)
                self.assertEqual(self.kernel.diagnose_wf(client)["verdict"], verdict)
                r = self.kernel.connectable(op, 0, declaration("read"), 0, environment=env)
                self.assertEqual(r["verdict"], verdict)

    def test_joint_choice(self):
        # Every pair overlaps. No common choice works for all three positions.
        domains = (["a", "b"], ["b", "c"], ["a", "c"])
        for key, expected in [("hasParent", "reject"), ("hasAncestor", "unknown")]:
            ops = [scoped(str(i), **{key: d}) for i, d in enumerate(domains)]
            pair = self.kernel.derive(chain("pair", *ops[:2]))
            self.assertEqual(pair["wfVerdict"], "unknown")
            checks = [chain("flat", *ops), chain("nested", pair["schema"], ops[2])]
            for g in checks:
                self.assertEqual(self.kernel.derive(g)["wfVerdict"], expected)
                g["boundary"]["environment"] = dict(owners=["a", "b"], ownersComplete=True)
                self.assertEqual(self.kernel.derive(g)["wfVerdict"],
                                 "accept" if key == "hasAncestor" else "reject")
            self.assertEqual(self.kernel.connectable(pair["schema"], 0, ops[2], 0)["verdict"], expected)

    def run_candidates(self, owner, *replacements):
        src = declaration("plain")
        left = chain("before", src)
        host = chain("host", src, enclosingOp=owner, bindsOwner=True)
        rules = [dict(name=s["name"], lhs=left, rhs=chain("after", s)) for s in replacements]
        target = dict(mode="full", illegalOps=["decl.plain"],
                      legalOps=["decl." + s["name"] for s in replacements])
        morphs = [dict(r, boundary=dict(operandArities=[1], resultArities=[1])) for r in rules]
        rewrite = self.kernel.greedy_rewrite(host, rules, enable_dce=False)
        conv = self.kernel.dialect_convert(host, target, morphs, declaration("cast"))
        self.assertEqual(rewrite["rejectedRules"], [])
        self.assertEqual(conv["rejectedMorphisms"], [])
        return rewrite, conv

    def test_conditional_replacement(self):
        dst = scoped("placed", hasParent=["here"])
        right = chain("after", dst)
        report = self.kernel.check_rewrite(chain("before", declaration("plain")), right)
        self.assertFalse(report["valid"])
        self.assertEqual(report["sitePremises"], self.kernel.derive(right)["schema"]["dependencies"])
        rewrite, conv = self.run_candidates("here", dst)
        self.assertEqual(rewrite["appliedRules"], ["placed"])
        self.assertEqual(conv["appliedMorphisms"], ["placed"])
        for result in (rewrite, conv):
            self.assertEqual(result["pathVerdict"], "unknown")

    def test_site_backtracking(self):
        dst = scoped("placed", hasParent=["here"])
        rewrite, conv = self.run_candidates("other", dst)
        self.assertEqual(rewrite["status"], "blocked")
        self.assertEqual(rewrite["stepsApplied"], 0)
        self.assertFalse(rewrite["converged"])
        self.assertEqual(conv["appliedMorphisms"], [])
        self.assertFalse(conv["fullyLegal"])
        rewrite, conv = self.run_candidates("other", dst, declaration("alternative"))
        self.assertEqual(rewrite["appliedRules"], ["alternative"])
        self.assertEqual(conv["appliedMorphisms"], ["alternative"])
        self.assertTrue(rewrite["converged"] and conv["fullyLegal"])

    def test_template_requires_a_justified_exit(self):
        def fragment(s, end):
            return cfg("template", [node("call", s, "a", "x"),
                       dict(id="returned", schema=end, operandVals=[["x"]])], ["a"], ["x"])

        end = transfer("end")
        before = declaration("before")
        source = fragment(before, end)
        target = scoped("after", hasParent=["kept"])
        # The owner premise alone cannot restore an erased result constraint.
        self.assertEqual(self.kernel.check_rewrite(source, fragment(target, end))["sitePremises"], [])
        for op in (before, target):
            op["valueAccess"] = [dict(head=["builtin", "token"], produces=False, consumes=False)]
        check = self.kernel.check_rewrite(source, fragment(target, end))
        self.assertTrue(check["rhsWF"])
        self.assertEqual([p["allowed"] for p in check["sitePremises"]], [["kept"]])
        guarded = dict(end, formula=dict(core=[], opaques=[dict(id="external", termDeps=["i"])]))
        uncertain = transfer("uncertain")
        uncertain["mechanisms"]["effect"]["effects"] = dict(kind="unknown")
        for bad in (guarded, uncertain):
            rep = self.kernel.check_rewrite(source, fragment(target, bad))
            self.assertEqual(rep["sitePremises"], [])

    def test_source_owner_chain(self):
        from mlir_ir_bridge import parse_mlir_func

        g, _ = parse_mlir_func("module { func.func @f() { return } }", {})
        b = g["boundary"]
        self.assertEqual((b["enclosingOp"], b["bindsOwner"]), ("func.func", True))
        self.assertEqual(b["environment"], dict(owners=["builtin.module"], ownersComplete=True))
