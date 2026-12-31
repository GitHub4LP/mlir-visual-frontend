"""Quantification follows actual values, independently of slot partitioning."""

import tempfile
import unittest
from pathlib import Path

from mlir import ir
from element_layout import ElementLayout
from mlir_ir_bridge import mlir_type_to_term, term_to_mlir_type_str
from ods_to_essence import (EssenceKernel, audit_schema_import, load_dialect_schemas,
                            load_upstream_dialects, term_ctor, term_int)
from test_boundary import graph

DECL = """
include "mlir/IR/OpBase.td"
include "mlir/Interfaces/InferTypeOpInterface.td"
def D : Dialect { let name = "trial"; let cppNamespace = "::trial"; }
class Check<string name, list<Trait> ts> : Op<D, name, ts> {
  let arguments = (ins Variadic<AnyType>:$values);
}
def A : Check<"a", [SameOperandsShape]>;
def B : Check<"b", [SameOperandsAndResultRank]>;
def C : Check<"c", [SameOperandsAndResultType]> {
  let results = (outs Variadic<AnyType>:$out);
}
def Fixed : Op<D, "fixed", [SameOperandsAndResultType]> {
  let arguments = (ins AnyType:$a, AnyType:$b);
  let results = (outs AnyType:$out);
}
def Flat : Op<D, "flat", [SameOperandsAndResultType]> {
  let arguments = (ins Variadic<AnyType>:$prefix, AnyType:$tail);
  let results = (outs AnyType:$out);
}
"""


def relation_graph(schema, groups, results=()):
    args = [f"%arg{i}" for i in range(sum(map(len, groups)))]
    out = [f"%res{i}" for i in range(len(results))]
    ids = iter(args)
    use = dict(id="v", schema=schema, operandVals=[[next(ids) for _ in xs] for xs in groups],
               resultVals=[out] if schema.get("results") else [])
    g = graph("wrapper", [use], args, out)
    g["boundary"]["inputTypes"] = [(v, t) for v, t in zip(args, sum(groups, [])) if t is not None]
    if any(t is not None for t in results):
        pins = [dict(kind="termSat", var=f"t{i}", constraint=dict(kind="eqConst", term=t))
                for i, t in enumerate(results) if t is not None]
        sink = dict(dialect="trial", name="pins", formula=dict(core=pins, opaques=[]),
                    operands=[dict(name=v, rangeVar="r" + v, elemVar=f"t{i}") for i, v in enumerate(out)])
        g["body"]["blocks"][0]["nodes"].append(
            dict(id="pins", schema=sink, operandVals=[[v] for v in out], resultVals=[]))
    return g


class TestRelations(unittest.TestCase):
    kernel = EssenceKernel()

    @classmethod
    def setUpClass(cls):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "trial.td"
            path.write_text(DECL, encoding="utf8")
            layout = ElementLayout("trial", "Tile", ("element", "dims"))
            cls.schemas = load_dialect_schemas(str(path), element_layouts=(layout,))

    def check(self, schema, inputs, results=(), *, conflict):
        with ir.Context():
            def term(t):
                return mlir_type_to_term(ir.Type.parse(t)) if isinstance(t, str) else t
            g = relation_graph(schema, [[term(t) for t in xs] for xs in inputs], list(map(term, results)))
        r = self.kernel.derive(g)
        self.assertTrue(r["wellFormed"], r["wfDiagnostics"])
        self.assertEqual(r["unsat"], conflict)

    def test_flat_wire_format(self):
        # Before position-indexed comparisons, every relation was flat.
        atom = dict(kind="relation", test=dict(scope="first", aspects=["exact"], layouts=[]),
                    refs=[dict(range=dict(r="xs"))])
        schema = dict(dialect="fresh", name="flat", results=[],
                      operands=[dict(name="items", rangeVar="xs", variadicity="variadic")],
                      formula=dict(core=[atom], opaques=[]))
        self.check(schema, [["i8", "i8"]], conflict=False)
        self.check(schema, [["i8", "i16"]], conflict=True)

    def test_aligned_columns(self):
        def slot(i):
            return dict(name=str(i), rangeVar=str(i), variadicity="variadic")

        a, b = [dict(slot=["operand", i]) for i in range(2)]
        r = dict(slot=["result", 0])
        relation = dict(kind="relate", columns=[[a, b], [r]], scope="first", aspects=["exact"])
        schema = dict(dialect="fresh", name="linked", operands=[slot(0), slot(1)],
                      results=[slot(2)], formula=dict(core=[relation], opaques=[]))
        for groups in ([[], ["i8", "i16"]], [["i8"], ["i16"]], [["i8", "i16"], []]):
            self.check(schema, groups, ["i8", "i16"], conflict=False)
            self.check(schema, groups, ["i16", "i8"], conflict=True)
            self.check(schema, groups, ["i8"], conflict=True)
        self.check(schema, [[], []], [], conflict=False)
        self.check(schema, [[None], ["i16"]], [None, "i8"], conflict=True)

        # Align different numbers of groups and repeat a selection in a new column.
        relation.update(columns=[[b, a], [r], [b, a]], scope="pairs")
        self.check(schema, [["i8"], ["i16"]], ["i16", "i8"], conflict=False)
        self.check(schema, [["i8"], ["i16"]], ["i8", "i16"], conflict=True)
        relation["aspects"] = [dict(fieldOrSelf=dict(field="element"))]
        self.check(schema, [["vector<3xi8>"], ["tensor<4xi16>"]], ["i16", "i8"], conflict=False)
        self.check(schema, [["vector<3xi8>"], ["tensor<4xi16>"]], ["i8", "i16"], conflict=True)

    def test_aligned_reuse_without_pins(self):
        def group(name):
            return dict(name=name, rangeVar=name, variadicity="variadic")

        columns = [[dict(slot=[side, 0])] for side in ("operand", "result")]
        relation = dict(kind="relate", scope="first", aspects=["exact"], columns=columns)
        schema = dict(dialect="fresh", name="pair", operands=[group("inputs")], results=[group("results")],
                      formula=dict(core=[relation], opaques=[]))
        env = [dict(schema=schema, actions=[])]
        g = relation_graph(schema, [[None, None]], [None, None])
        rep = self.kernel.observe(env, g, [1, 0])
        for name in ("reversed", "restored"):
            c = rep["contract"]
            facts = c["schema"]["mechanisms"]["algebraic"]
            self.assertEqual(facts["inferableResultSlots"], [0, 1])
            self.assertFalse(facts["sameOperandsAndResultType"])
            n = dict(id="call", use=["sym", g["name"]], operandVals=[["y"], ["x"]],
                     resultVals=[["u"], ["v"]])
            g = graph(name, [n], ["x", "y"], ["u", "v"])
            rep = self.kernel.observe(env, g, [1, 0], contracts=[c])
            self.assertNotEqual(rep["transport"]["types"], "accept")
            preserved = self.kernel.observe(env, g, [1, 0], results=[1, 0], contracts=[c])
            self.assertEqual(preserved["transport"]["types"], "accept")

    def test_partial_group_evidence(self):
        a, b = "tensor<4xi32>", "tensor<8xi32>"
        self.check(self.schemas["trial.a"], [[a, None, b]], conflict=True)
        self.check(self.schemas["trial.c"], [[None, b]], [a], conflict=True)
        self.check(self.schemas["trial.c"], [[a, b]], [None], conflict=False)

    def test_inference_evidence_survives_abstraction(self):
        flat = self.schemas["trial.flat"]
        hook, = flat["formula"]["opaques"]
        self.assertIn("InferTypeOpInterface", hook["id"])
        self.assertIn(flat["operands"][0]["rangeVar"], hook["rangeDeps"])
        self.assertEqual(flat["mechanisms"]["algebraic"]["inferableResultSlots"], [])

        raw = current = self.schemas["trial.fixed"]
        models = raw["mechanisms"]["interfaces"]["models"]
        self.assertIn("mlir::InferTypeOpInterface", [m["id"] for m in models])
        for _ in range(2):
            g = relation_graph(current, [[None], [None]], [None])
            current = self.kernel.derive(g)["schema"]
            facts = current["mechanisms"]["algebraic"]
            self.assertEqual(facts["declaredRelations"], [])
            self.assertEqual(current["mechanisms"]["interfaces"]["models"], [])
            self.assertFalse(facts["sameOperandsAndResultType"])
            self.assertEqual(facts["inferableResultSlots"], [0])
            self.assertEqual(self.kernel.refine(raw, current)["verdict"], "accept")

    def test_open_declaration_and_repartition(self):
        s = self.schemas["trial.a"]
        self.assertTrue(audit_schema_import(s)["declarationExact"])
        mixed = ["tensor<?xi32>", "memref<4xf64>", "vector<8xi8>"]
        self.check(s, [mixed], conflict=True)
        self.check(s, [[]], conflict=True)
        self.check(s, [["tensor<*xf32>", "memref<4xi8>", "vector<4xf64>"]], conflict=False)
        self.check(s, [["vector<[4]x8xi32>", "vector<4x[8]xi32>"]], conflict=False)
        self.check(s, [["vector<[4]xi32>", "tensor<4xi32>"]], conflict=True)
        # The same relation on an empty prefix, one scalar and a trailing group.
        pred = next(c for c in s["formula"]["core"] if c["kind"] == "relate")
        split = dict(dialect="other", name="novel", operands=[
            dict(name=str(i), rangeVar=str(i), variadicity=v)
            for i, v in enumerate(["variadic", "single", "variadic"])],
            formula=dict(core=[dict(pred, select=[dict(slot=["operand", i]) for i in range(3)])], opaques=[]))
        self.check(split, [[], mixed[:1], mixed[1:]], conflict=True)
        changed = dict(s, formula=dict(core=[dict(pred, scope="first")], opaques=[]))
        self.assertFalse(audit_schema_import(changed)["declarationExact"])

    def test_projections_and_first_actual_result(self):
        tile = term_ctor("trial", "Tile", [term_int(8), dict(kind="list", elems=[])])
        self.check(self.schemas["trial.b"], [["i32", "tensor<*xf32>", tile, "vector<4xi8>"]], conflict=True)
        s = self.schemas["trial.c"]
        self.assertEqual(s["mechanisms"]["algebraic"]["inferableResultSlots"], [])
        self.check(s, [["tensor<4xi32>", "tensor<8xi32>"]], ["tensor<?xi32>"], conflict=False)
        self.check(s, [["tensor<?xi32>", "tensor<8xi32>"]], ["tensor<4xi32>"], conflict=True)
        self.check(s, [["tensor<4xi32>"]], ["tensor<4xi32, unit>"], conflict=True)
        self.check(s, [["tensor<4xi32, unit>"]], ["tensor<4xi32>"], conflict=False)
        with ir.Context():
            for text in ["tensor<4xi32, unit>", "tensor<4xi32, 1 : i16>"]:
                self.assertEqual(term_to_mlir_type_str(mlir_type_to_term(ir.Type.parse(text))), text)

    def test_generated_copy_and_native_compatibility_are_independent(self):
        schemas = load_upstream_dialects(("arith", "func"))
        for x, y, z, expected in [("?", "4", "?", True), ("4", "?", "?", False),
                                  ("4", "?", "4", True), ("?", "4", "4", False), ("4", "8", "4", False)]:
            a, b, r = [f"tensor<{d}xi32>" for d in (x, y, z)]
            text = f'''module {{ func.func @f(%a:{a}, %b:{b}) -> {r} {{
              %v = "arith.addi"(%a,%b) : ({a},{b}) -> {r}
              return %v : {r} }} }}'''
            with ir.Context():
                try:
                    valid = ir.Module.parse(text).operation.verify()
                except ir.MLIRError:
                    valid = False
            self.assertEqual(valid, expected)
            self.check(schemas["arith.addi"], [[a], [b]], [r], conflict=not valid)
