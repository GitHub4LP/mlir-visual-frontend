"""Check ordered SSA providers on every exit after signature conversion."""

import unittest

from mlir import ir

from essence_session import EssenceSession
from mlir_ir_bridge import composite_to_mlir_generic, parse_mlir_module
from ods_to_essence import EssenceKernel, load_upstream_dialects, tc_eq_const, term_int
from test_boundary import returned_tuples, transfer


class TestSignatureExits(unittest.TestCase):
    rule = dict(sourceDomain=tc_eq_const(term_int(8)),
                targetDomains=[tc_eq_const(term_int(w)) for w in (16, 32)])
    target = dict(convertSignature=True, atomic=True, typeConversions=[rule])

    @classmethod
    def setUpClass(cls):
        cls.kernel = EssenceKernel()
        cls.schemas = load_upstream_dialects(("builtin", "func"))
        cls.cast = cls.schemas["builtin.unrealized_conversion_cast"]

    def test_split_returns_in_either_block_order(self):
        session = EssenceSession(dialects=("builtin", "func", "cf"))
        target = dict(self.target, mode="full", legalDialects=["func", "cf"])
        left = "^left: return %x, %u, %x : i8, index, i8"
        right = "^right: return %y, %v, %x : i8, index, i8"
        for first, second in ((left, right), (right, left)):
            with self.subTest(first=first), ir.Context():
                src = f"""
                module {{
                  func.func @choose(%c: i1, %x: i8, %y: i8, %u: index, %v: index)
                      -> (i8, index, i8) {{
                    cf.cond_br %c, ^left, ^right
                  {first}
                  {second}
                  }}
                }}
                """
                out, report = session.convert(src, target, [], verify_cpp=False)
                self.assertTrue(report["converted"])
                self.assertEqual(report["signatureVerdict"], "accept")
                self.assertTrue(report["castFree"])
                self.assertGreater(report["castsCancelled"], 0)

                self.assertIsNotNone(out)
                module = ir.Module.parse(out)
                self.assertTrue(module.operation.verify())
                entry = module.body.operations[0].regions[0].blocks[0]
                _, x0, x1, y0, y1, u, v = entry.arguments
                self.assertEqual([str(a.type) for a in (x0, x1, y0, y1)], ["i16", "i32"] * 2)
                # Follow branch edges so block order cannot change the expected tuple.
                yes, no = entry.operations[0].operation.successors
                self.assertEqual(list(yes.operations[0].operation.operands), [x0, x1, u, x0, x1])
                self.assertEqual(list(no.operations[0].operation.operands), [y0, y1, v, x0, x1])

    def test_groups_and_distinct_representatives(self):
        def groups(prefix, *vs):
            return [dict(slot=dict(name=f"{prefix}{i}", variadicity="variadic", rangeVar=f"{prefix}{i}"),
                         vals=values) for i, values in enumerate(vs)]

        g = returned_tuples(["%x", "%x", "%x"], ["%y", "%y", "%y"])
        g["boundary"].update(operands=groups("in", [], ["%x"], ["%y"]),
                             results=groups("out", ["%y"], [], ["%x", "%y"]),
                             inputTypes=[[v, term_int(8)] for v in ("%x", "%y")])
        for steps in (0, 1, 6):
            rep = self.kernel.dialect_convert(g, self.target, [], self.cast, max_steps=steps)
            self.assertTrue(rep["converted"])
            self.assertEqual(rep["signatureVerdict"], "accept")
            self.assertEqual(rep["castsCancelled"], steps)
            result = rep["host"]
            entry, left, right = result["body"]["blocks"]
            a, b = [block["nodes"][-1]["operandVals"][0] for block in (left, right)]
            self.assertEqual([x["vals"] for x in result["boundary"]["operands"]],
                             [[], entry["args"][:2], entry["args"][2:]])
            self.assertEqual([x["vals"] for x in result["boundary"]["results"]],
                             [b[:2], [], a[2:4] + b[4:]])
            self.assertEqual([x["finalVal"] for x in rep["convertedValues"]], entry["args"] + a + b)

        # y still occurs on the right, but no longer at the third position.
        g["body"]["blocks"][-1]["nodes"][0]["operandVals"][0][-1] = "%x"
        self.rejected(g)

    def rejected(self, g):
        rep = self.kernel.dialect_convert(g, self.target, [], self.cast)
        self.assertEqual(rep["signatureVerdict"], "reject")
        self.assertFalse(rep["converted"])
        self.assertTrue(rep["rolledBack"])
        self.assertEqual(rep["convertedValues"], [])

    def test_later_exit_cannot_receive_a_split(self):
        g = returned_tuples(["%x"], ["%y"])
        g["boundary"]["results"][0]["slot"].update(variadicity="variadic", elemVar=None)
        g["boundary"]["inputTypes"] = [[v, term_int(8)] for v in ("%x", "%y")]
        g["body"]["blocks"][-1]["nodes"][0]["schema"] = transfer("fixed")
        self.rejected(g)

    def test_external_signature_and_use(self):
        for caller in ("", """func.func @caller(%x: i8) -> i8 {
                  %v = func.call @outside(%x) : (i8) -> i8
                  return %v : i8
                }"""):
            body, types = parse_mlir_module(
                "module { func.func private @outside(i8) -> i8 " + caller + " }", self.schemas)
            rep = self.kernel.dialect_convert(body, self.target, [], self.cast)
            self.assertTrue(rep["converted"])
            self.assertEqual(rep["signatureVerdict"], "accept")
            if not caller:
                self.assertEqual(rep["convertedValues"], [])
            types.update(rep["generatedTypes"])
            with ir.Context():
                text = composite_to_mlir_generic(rep["host"], types)
                module = ir.Module.parse(text)
                self.assertTrue(module.operation.verify())
                self.assertIn("@outside(i16, i32) -> (i16, i32)", str(module))
