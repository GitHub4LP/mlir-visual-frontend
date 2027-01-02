"""Production and use permissions do not authorize a change of producer."""

from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from mlir import ir

from mlir_ir_bridge import composite_to_mlir_generic, mlir_type_to_term, parse_mlir_func, term_to_mlir_type_str
from ods_to_essence import (EssenceKernel, audit_schema_import, load_dialect_schemas, load_upstream_dialects,
                            term_ctor, term_int)
from test_boundary import graph

DECLARATIONS = """include "mlir/IR/OpBase.td"
include "mlir/Interfaces/SideEffectInterfaces.td"
def D : Dialect { let name = "origins"; let cppNamespace = "::origins"; }
def Generic : Type<CPred<"true">, "unrestricted type">;
def New : Op<D, "new", [Pure]> { let results = (outs Token:$key); }
def Open : Op<D, "open", [Pure]> { let results = (outs Generic:$value); }
def Permit : Op<D, "permit", [Pure, TokenProducerTrait]> { let results = (outs Generic:$value); }
def Read : Op<D, "read", [Pure]> { let arguments = (ins Token:$key); }
def Use : Op<D, "use", [Pure]> { let arguments = (ins Generic:$value); }
def Take : Op<D, "take", [Pure, TokenConsumerTrait]> { let arguments = (ins Variadic<Generic>:$value); }
def Nest : Op<D, "nest"> {let regions = (region AnyRegion:$body);}
def Scope : Op<D, "scope",[TokenProducerTrait]> {let regions = (region AnyRegion:$body);}
"""

class TestOrigin(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.kernel = EssenceKernel()
        with TemporaryDirectory() as tmp:
            path = Path(tmp) / "origin.td"
            path.write_text(DECLARATIONS)
            cls.schemas = load_dialect_schemas(str(path))

    def test_nominal_type_identity(self):
        with ir.Context() as ctx:
            ctx.allow_unregistered_dialects = True
            for spelling in ("token", "!other.token", "!async.token"):
                t = mlir_type_to_term(ir.Type.parse(spelling))
                self.assertEqual(term_to_mlir_type_str(t), spelling)
                self.assertEqual(t == term_ctor("builtin", "token", []), spelling == "token")

    def test_permission_and_domain_are_independent(self):
        def link(a, b):
            return self.kernel.connectable(self.schemas["origins." + a], 0,
                                           self.schemas["origins." + b], 0)["verdict"]

        self.assertEqual(link("new", "read"), "accept")
        self.assertEqual(link("open", "read"), "reject")
        self.assertEqual(link("new", "use"), "reject")
        self.assertEqual(link("permit", "read"), "unknown")
        self.assertEqual(link("new", "take"), "unknown")
        for name, expected in (("scope", "accept"), ("nest", "reject")):
            s = self.schemas["origins." + name]
            args = s["regions"][0]["entryArgRange"]
            r = self.kernel.instantiate(s, ranges={args: [term_int(16), term_ctor("builtin", "token", [])]})
            self.assertEqual(r["verdict"], expected)
        modified = deepcopy(self.schemas["origins.permit"])
        modified["valueAccess"][0]["produces"] = False
        self.assertGreater(audit_schema_import(modified)["silentDrops"], 0)

    def test_unreachable_continuation_is_still_a_transfer(self):
        schemas = load_upstream_dialects(["builtin", "func"])
        g, types = parse_mlir_func("module { func.func @f() { return ^other(%x:i32): return }}", schemas)
        arg, = g["body"]["blocks"][1]["args"]
        with ir.Context():
            types[arg] = mlir_type_to_term(ir.Type.parse("!async.token"))
            self.assertIn("host", self.kernel.inline(g, [], None, types))
            self.assertTrue(ir.Module.parse(composite_to_mlir_generic(g, types)).operation.verify())
            types[arg] = term_ctor("builtin", "token", [])
            self.assertEqual(self.kernel.inline(g, [], None, types)["pathVerdict"], "reject")
            with self.assertRaisesRegex(ir.MLIRError, "only allowed in a region entry block"):
                ir.Module.parse(composite_to_mlir_generic(g, types))

    def test_context_can_supply_the_removed_requirement(self):
        from test_boundary import cfg, transfer

        def end(x):
            return dict(id="return", schema=transfer("pass"), operandVals=[[x]])

        body = cfg("wrap", [end("x")], ["x"], ["x"])
        call = dict(id="use", schema=self.kernel.derive(body)["schema"],
                    operandVals=[["x"]], resultVals=[["y"]])
        for host, retained in [(graph("open", [call], ["x"], ["y"]), False),
                               (cfg("closed", [call, end("y")], ["x"], ["y"]), True)]:
            report = self.kernel.inline(host, [(body, [])], None)
            self.assertEqual("host" in report, retained)
            if retained:
                self.assertEqual(report["pathVerdict"], "accept")

    def test_reused_permissions_are_formula_requirements(self):
        producer = self.schemas["origins.new"]
        body = graph("new", [dict(id="p", schema=producer, resultVals=[["x"]])], [], ["x"])
        for _ in range(2):
            public = self.kernel.derive(body)["schema"]
            self.assertEqual(public.get("valueAccess", []), [])
            self.assertEqual(self.kernel.connectable(public, 0, self.schemas["origins.use"], 0)["verdict"], "reject")
            self.assertEqual(self.kernel.connectable(public, 0, self.schemas["origins.read"], 0)["verdict"], "accept")
            body = graph("wrap", [dict(id="p", schema=public, resultVals=[["x"]])], [], ["x"])

    def test_erasure_needs_dead_results(self):
        for name in ("new", "permit"):
            producer = dict(id="p", schema=self.schemas["origins." + name], resultVals=[["x"]])
            for outputs in ([], ["x"]):
                body = graph("test", [producer], [], outputs)
                report = self.kernel.greedy_rewrite(body, [], enable_dce=True)
                self.assertEqual(report["appliedRules"], [] if outputs else ["dce"])

    def check_replacement(self, source, target, reader, watched):
        left = dict(id="p", schema=source, resultVals=[["x"]])
        right = dict(id="q", schema=target, resultVals=[["x"]])
        lhs = graph("before", [left], [], ["x"])
        rhs = graph("after", [right], [], ["x"])
        rule = dict(lhs=lhs, rhs=rhs, name="replace")
        checked = self.kernel.check_rewrite(lhs, rhs)
        self.assertTrue(checked["valid"])
        self.assertEqual(bool(checked["protectedTypes"]), watched)
        use = dict(id="reader", schema=reader, operandVals=[["x"]])
        for host in (graph("host", [left, use], [], []), lhs):
            rep = self.kernel.apply_rewrite(host, lhs, rhs, block_idx=0, start_idx=0, end_idx=1,
                                            operand_vals=[], result_vals=["x"])
            self.assertEqual(rep["applied"], not watched)
            greedy = self.kernel.greedy_rewrite(host, [rule], enable_dce=False)
            self.assertEqual(greedy["appliedRules"], [] if watched else ["replace"])
            if watched:
                change, = rep["pendingOrigins"]
                self.assertEqual(change["source"]["result"]["owner"], "p")
                self.assertEqual(change["target"]["result"]["op"], target["dialect"] + "." + target["name"])
                self.assertEqual(greedy["pendingOrigins"][0][0], "replace")
                self.assertEqual(greedy["status"], "blocked")
        dead = graph("unused", [left], [], [])
        self.assertEqual(self.kernel.greedy_rewrite(dead, [rule], enable_dce=False)["appliedRules"], ["replace"])

    def test_guard_only_the_retained_uses(self):
        producer = self.schemas["origins.new"]
        self.check_replacement(producer, dict(producer, name="other"), self.schemas["origins.read"], True)

    def test_unseen_identity_class_and_unrelated_dialect_token(self):
        for typ in (("trial", "ticket"), ("trial", "token")):
            source, read = (deepcopy(self.schemas["origins." + k]) for k in ("new", "read"))
            for schema in (source, read):
                schema["valueAccess"][0]["head"] = ["trial", "ticket"]
                c = schema["formula"]["core"][0]["constraint"]
                c["dialect"], c["name"] = typ
            self.check_replacement(source, dict(source, name="other"), read, typ[1] == "ticket")
