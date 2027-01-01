"""Call bindings depend on the forwarded positions selected by a declaration."""

import unittest
from copy import deepcopy
from unittest.mock import patch

from mlir import ir

from mlir_ir_bridge import parse_mlir_module, parse_mlir_with_status
from ods_to_essence import EssenceKernel, load_upstream_dialects
from term_json import tc_eq_const, term_atom, term_ctor, term_int
from test_boundary import graph


def definition(count=1):
    slot = dict(name="body", entryArgRange="params", yieldedRange="returns", kind="ssaCFG")
    table = dict(symbolDef="pub", callable=dict(regionIdx=0))
    schema = dict(dialect="unseen", name="definition", regions=[slot], mechanisms=dict(symbol=table))
    sig = term_ctor("builtin", "fn", [
        dict(kind="list", elems=[term_int(8)] * count), dict(kind="list", elems=[term_int(8)])])
    return dict(id="target", schema=schema, regions=[dict(id="def", kind="ssaCFG", blocks=[])],
                propTerms=[dict(name="sym_name", term=term_atom("str", value="f")),
                           dict(name="function_type", term=sig)])


def invocation():
    row = dict(start=1, count=1)
    group = dict(name="members", rangeVar="in", variadicity="variadic")
    role = dict(direct=dict(field="entry", ports=dict(args=row, results=row)))
    symbol = dict(symbolUses=[dict(propVar="entry")], invocation=role, sameCallTypes=True)
    schema = dict(dialect="unseen", name="send", operands=[group], results=[dict(group, rangeVar="out")],
                  properties=[dict(name="entry", termVar="field")], mechanisms=dict(symbol=symbol))
    return dict(id="site", schema=schema, operandVals=[["c", "x", "d"]], resultVals=[["a", "y", "b"]],
                propTerms=[dict(name="entry", term=term_atom("symRef", path=["f"]))])


def host(nodes):
    g = graph("host", nodes, ["c", "x", "d"], ["a", "y", "b"])
    g["boundary"].update(isSymbolTable=True, inputTypes=[
        ["c", term_int(1)], ["x", term_int(8)], ["d", term_int(4)]])
    return g


def split(width=8):
    return dict(convertSignature=True, atomic=True, typeConversions=[
        dict(sourceDomain=tc_eq_const(term_int(width)),
             targetDomains=[tc_eq_const(term_int(w)) for w in (16, 32)])])


def wrap(call, depth):
    ins, outs = (["x", "d", "c"], ["b", "a", "y"]) if depth == 0 else (["d", "c", "x"], ["y", "b", "a"])
    body = graph(f"wrapper{depth}", [call], ins, outs)
    schema = EssenceKernel().derive(body)["schema"]
    return dict(id="use", schema=schema, operandVals=[[v] for v in ins], resultVals=[[v] for v in outs])


class TestInvocation(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.kernel = EssenceKernel()
        cls.schemas = load_upstream_dialects(("builtin", "func"))
        cls.cast = cls.schemas["builtin.unrealized_conversion_cast"]

    def test_reference_and_indirect_use(self):
        text = """module {
          func.func private @h(i32) -> i32
          func.func @use(%x: i32) -> i32 {
            %f = func.constant @h : (i32) -> i32
            %y = func.call_indirect %f(%x) : (i32) -> i32
            return %y : i32
          }
        }"""
        with ir.Context():
            self.assertTrue(ir.Module.parse(text).operation.verify())
        g, _, status = parse_mlir_with_status(text, self.schemas, is_module=True)
        self.assertEqual(status["status"], "opaque_boundary")
        use = g["body"]["blocks"][0]["nodes"][1]
        ref, call, _ = use["regions"][0]["blocks"][0]["nodes"]
        symbol = ref["schema"]["mechanisms"]["symbol"]
        self.assertTrue(symbol["symbolUses"])
        self.assertNotIn("invocation", symbol)
        indirect = call["schema"]["mechanisms"]["symbol"]["invocation"]["indirect"]
        self.assertEqual(indirect["operand"], 0)
        self.assertEqual(indirect["ports"]["args"], dict(start=1, count=1))
        self.assertTrue(self.kernel.derive(g)["wellFormed"])
        report = self.kernel.dialect_convert(g, {}, [], self.cast)
        self.assertEqual(report["coConversion"]["callSiteVerdict"], "unknown")
        r = self.kernel.dialect_convert(g, split(32), [], self.cast)
        self.assertEqual((r["converted"], r["rolledBack"], r["signatureVerdict"]), (False, True, "unknown"))
        self.assertEqual(r["pendingSignatureUses"], [
            dict(user=ref["id"], field="value", target=g["body"]["blocks"][0]["nodes"][0]["id"])])
        self.assertEqual(r["convertedValues"], [])

    def test_bind_before_publication(self):
        for exact in (True, False):
            call = invocation()
            call["schema"]["mechanisms"]["symbol"]["sameCallTypes"] = exact
            for depth in range(3):
                good = host([definition(), call])
                out = self.kernel.derive(good)
                self.assertTrue(out["wellFormed"])
                self.assertFalse(out["unsat"])
                self.assertEqual(out["resultTypeSources"][1], {"term": term_int(8)} if exact else None)
                self.assertEqual(out["wfVerdict"], "accept" if exact else "unknown")
                good["boundary"]["inputTypes"][1][1] = term_int(16)
                self.assertEqual(self.kernel.derive(good)["unsat"], exact)
                self.assertFalse(self.kernel.derive(host([definition(3), call]))["wellFormed"])
                if depth < 2:
                    call = wrap(call, depth)
                    symbol = call["schema"]["mechanisms"]["symbol"]
                    self.assertIsNone(symbol.get("invocation"))
                    self.assertEqual(symbol["symbolUses"][0]["expectedArity"], [1, 1])

            blocked = self.kernel.dialect_convert(host([definition(), call]), split(), [], self.cast)
            self.assertEqual(blocked["pendingSignatureUses"], [dict(user="use", field="entry", target="target")])
            self.assertFalse(blocked["converted"])

    def test_ssa_signature_and_type_law_are_independent(self):
        call = invocation()
        m = call["schema"]["mechanisms"]["symbol"]
        m["invocation"] = dict(indirect=dict(operand=0, ports=m["invocation"]["direct"]["ports"]))
        m["symbolUses"] = []
        g = host([call])
        types = g["boundary"]["inputTypes"]
        for carrier, same in [(True, True), (True, False), (False, True)]:
            m.update(calleeTypeIsSignature=carrier, sameCallTypes=same)
            for count, width in [(1, 8), (1, 16), (2, 8)]:
                types[0][1] = definition(count)["propTerms"][1]["term"]
                types[1][1] = term_int(width)
                d = self.kernel.derive(g)
                self.assertEqual(d["unsat"], carrier and (count != 1 or (same and width != 8)))
                if count == 1 and width == 8:
                    verdict = self.kernel.dialect_convert(g, {}, [], self.cast)["coConversion"]["callSiteVerdict"]
                    self.assertEqual(verdict, "accept" if carrier and same else "unknown")

    def test_missing_or_ambiguous_method_answers(self):
        from roles import observe_call

        class Op:
            _CAPIPtr = None
            name = "trial.send"

        for answer in [None, ([0, 1], (2, 1), (1, 1))]:
            events = []
            with patch("roles.read_call", return_value=answer):
                s = observe_call(Op(), invocation()["schema"], events, "user")
            self.assertTrue(events and all(not e["instanceMapping"] for e in events))
            self.assertEqual(s["mechanisms"]["symbol"]["invocation"], "pending")
            call = dict(invocation(), schema=s)
            d = self.kernel.derive(host([definition(), call]))
            hook, = d["schema"]["formula"]["opaques"]
            self.assertIn("call.roles:", hook["id"])
            self.assertTrue(hook["termDeps"] and hook["rangeDeps"])

    def test_infer_intermediate_types_from_shared_signature(self):
        g, types = parse_mlir_module("""module {
          func.func private @step(i16) -> i16
          func.func @chain(%x: i16) -> i16 {
            %y = func.call @step(%x) : (i16) -> i16
            %z = func.call @step(%y) : (i16) -> i16
            return %z : i16
          }
        }""", deepcopy(self.schemas))
        _, fn = g["body"]["blocks"][0]["nodes"]
        fn["schema"]["mechanisms"]["symbol"]["callable"]["exactBody"] = True
        first, second, _ = fn["regions"][0]["blocks"][0]["nodes"]
        pending = self.kernel.inline(g, [], None, {})
        self.assertEqual(pending["pathVerdict"], "unknown")
        self.assertIn("no type evidence", pending["error"])
        for call in (first, second):
            call["schema"]["mechanisms"]["symbol"]["sameCallTypes"] = True
        inferred = self.kernel.inline(g, [], None, {})
        self.assertEqual(dict(inferred["valueTypes"]), types)
        middle = first["resultVals"][0][0]
        self.assertEqual(self.kernel.inline(g, [], None, {middle: term_int(8)})["pathVerdict"], "reject")

    def test_reject_invalid_selection_and_defer_changed_binding(self):
        n = invocation()
        bad = deepcopy(n["schema"])
        bad["mechanisms"]["symbol"]["invocation"]["direct"]["ports"]["args"]["start"] = 3
        g = host([definition(), dict(n, schema=bad)])
        self.assertFalse(self.kernel.derive(g)["wellFormed"])
        self.assertFalse(self.kernel.refine(n["schema"], bad)["refines"])

    def test_late_read_follows_delegation_not_spelling(self):
        inner = invocation()
        inner.pop("propTerms")

        def wrap_field(nodes, owner, key, public):
            body = graph("partial", nodes, ["c", "x", "d"], ["a", "y", "b"])
            body["boundary"]["properties"] = [dict(
                slot=dict(name=public, termVar="site.field"),
                binding=dict(nodeId=owner, propName=key))]
            schema = self.kernel.derive(body)["schema"]
            return dict(id="use", schema=schema, operandVals=[["c"], ["x"], ["d"]],
                        resultVals=[["a"], ["y"], ["b"]])

        first = wrap_field([inner], "site", "entry", "renamed")
        second = wrap_field([first], "use", "renamed", "public")
        value = term_atom("symRef", path=["f"])
        second["propTerms"] = [dict(name="public", term=value)]
        for arity, expected in [(1, "accept"), (2, "reject")]:
            self.assertEqual(self.kernel.derive(host([definition(arity), second]))["wfVerdict"], expected)

        unrelated = dict(id="other", schema=dict(dialect="trial", name="other",
                         properties=[dict(name="entry", termVar="field")]))
        hidden = wrap_field([inner, unrelated], "other", "entry", "entry")
        hidden["propTerms"] = [dict(name="entry", term=value)]
        d = self.kernel.derive(host([definition(2), hidden]))
        self.assertEqual(d["wfVerdict"], "unknown")
        self.assertTrue(d["schema"]["mechanisms"]["symbol"]["symbolUses"])

    def test_qualified_reference_and_visibility(self):
        slot = dict(name="body", kind="graphRegion", entryArgRange="params", yieldedRange="results")
        schema = dict(dialect="new", name="box", regions=[slot],
                      mechanisms=dict(symbol=dict(symbolDef="pub", isSymbolTable=True)))
        inner = dict(definition(), id="inner")
        box = dict(id="box", schema=schema, regions=[graph("sub", [inner], [], [])["body"]])
        # A different arity in the enclosing table detects accidental capture.
        outer, call = definition(2), invocation()
        call["propTerms"][0]["term"] = term_atom("symRef", path=["box", "f"])
        self.assertEqual(self.kernel.derive(host([outer, box, call]))["wfVerdict"], "unknown")
        box["propTerms"] = [dict(name="sym_name", term=term_atom("str", value="box"))]
        for vis in ("public", "private"):
            inner["propTerms"] = definition()["propTerms"] + [
                dict(name="sym_visibility", term=term_atom("str", value=vis))]
            g = host([outer, box, call])
            d = self.kernel.derive(g)
            self.assertEqual(d["wfVerdict"], "accept" if vis == "public" else "unknown")
            r = self.kernel.dialect_convert(g, split(), [], self.cast, max_steps=0)
            self.assertEqual(r["signatureVerdict"], d["wfVerdict"])
            site, = [n for n in r["host"]["body"]["blocks"][0]["nodes"] if n["id"] == "site"]
            self.assertEqual(len(site["operandVals"][0]), 4 if vis == "public" else 3)

    def test_convert_only_forwarded_slices(self):
        call = invocation()
        g = host([definition(), call])
        report = self.kernel.dialect_convert(g, split(), [], self.cast, max_steps=0)
        self.assertTrue(report["converted"])
        self.assertEqual(report["signatureVerdict"], "accept")
        nodes = report["host"]["body"]["blocks"][0]["nodes"]
        changed, = [n for n in nodes if n["id"] == "site"]
        ins, = changed["operandVals"]
        outs, = changed["resultVals"]
        self.assertEqual((ins[0], ins[-1], outs[0], outs[-1]), ("c", "d", "a", "b"))
        self.assertEqual((len(ins), len(outs)), (4, 4))
        ports = changed["schema"]["mechanisms"]["symbol"]["invocation"]["direct"]["ports"]
        self.assertEqual(ports["args"], dict(start=1, count=2))
        self.assertEqual(ports["results"], ports["args"])
        self.assertEqual([v["origVal"] for v in report["convertedValues"]], ["x", "x", "y", "y"])
