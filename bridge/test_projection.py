"""An unfamiliar constructor must work through both type and relation declarations."""

import unittest
from pathlib import Path
from tempfile import TemporaryDirectory

from ods_to_essence import (
    ElementLayout, EssenceKernel, audit_schema_import, load_dialect_schemas, tc_eq_const,
    term_atom, term_ctor, term_float, term_int,
)


DECLARATION = """include "mlir/IR/OpBase.td"
include "mlir/Interfaces/InferTypeOpInterface.td"
def Example : Dialect { let name = "example"; let cppNamespace = "::example"; }
def Family : TypeOrValueSemanticsContainer<AnyFloat, "example family">;
def Probe : Op<Example, "probe", [SameOperandsAndResultElementType]> {
  let arguments = (ins Family:$x, Family:$y);
  let results = (outs Family:$z);
}
def Group : Op<Example, "group", [SameOperandsElementType]> {
  let arguments = (ins Variadic<AnyType>:$items);
}
def Whole : Op<Example, "whole", [SameTypeOperands]> {
  let arguments = (ins Variadic<AnyType>:$items);
}
def Different : Op<Example, "different",
    [AllMatchSameOperatorTrait<["x", "z"], "$_self.getType().getTypeID()", "element type">]> {
  let arguments = (ins AnyType:$x, AnyType:$y);
  let results = (outs AnyType:$z);
}
"""


def slot(v):
    return dict(name=v, elemVar=v, rangeVar="r_" + v, variadicity="single")


def fragment(name, binding, pins=()):
    def port(v):
        return dict(slot=slot(v), vals=[v])

    boundary = dict(operands=[port("x"), port("y")], results=[port("z")],
                    regionKind="graphRegion", inputTypes=list(zip(("x", "y"), pins)))
    node = dict(id="use", operandVals=[["x"], ["y"]], resultVals=[["z"]], **binding)
    body = dict(id="body", kind="graphRegion", blocks=[dict(id="entry", nodes=[node])])
    return dict(dialect="example", name=name, boundary=boundary, body=body)


def wrap(kernel, schema, pins=()):
    return kernel.derive(fragment("wrapped", dict(schema=schema), pins))


def sink(term):
    core = [dict(kind="termSat", var="v", constraint=tc_eq_const(term))]
    return dict(dialect="example", name="sink", operands=[slot("v")], results=[],
                formula=dict(core=core, opaques=[]))


class ProjectionTest(unittest.TestCase):
    def test_group_quantification(self):
        layout = ElementLayout("trial", "box", ("element",))
        with TemporaryDirectory() as tmp:
            td = Path(tmp) / "groups.td"
            td.write_text(DECLARATION)
            schemas = load_dialect_schemas(str(td), element_layouts=(layout,))

        kernel = EssenceKernel()

        def pack(schema, terms, pin):
            vs = [f"v{i}" for i in range(len(terms))]
            items = dict(name="items", variadicity="variadic", rangeVar="items")
            boundary = dict(operands=[dict(slot=items, vals=vs)], regionKind="graphRegion",
                            inputTypes=list(zip(vs, terms)) if pin else [])
            node = dict(id="call", schema=schema, operandVals=[vs])
            body = dict(id="body", kind="graphRegion", blocks=[dict(id="block", nodes=[node])])
            return kernel.derive(dict(name="packed", dialect="trial", boundary=boundary, body=body))

        def box(t):
            return term_ctor("trial", "box", [t])

        t = term_ctor("trial", "new", [])
        for terms, element_conflict, type_conflict in (
            ([], True, False),
            ([t, t], False, False),
            ([t, box(t)], False, True),
            ([box(t), box(box(t))], True, True),
            ([t, t, term_int(32)], True, True),
        ):
            for name, conflict in (("group", element_conflict), ("whole", type_conflict)):
                schema = schemas["example." + name]
                for current in (schema, pack(schema, terms, False)["schema"]):
                    self.assertEqual(pack(current, terms, True)["unsat"], conflict, (name, terms))

        # A matching description supplies no evidence of a projection.
        f = schemas["example.different"]["formula"]
        self.assertTrue(any(p["id"].startswith("ods.pred:") for p in f["opaques"]))
        self.assertFalse(any(c["kind"] == "share" for c in f["core"]))

        probe = schemas["example.probe"]
        self.assertTrue(audit_schema_import(probe, kernel)["declarationExact"])
        share = next(c for c in probe["formula"]["core"] if c["kind"] == "share")
        share["select"].pop()
        self.assertFalse(audit_schema_import(probe, kernel)["declarationExact"])

    def test_reuse(self):
        layout = ElementLayout("other", "tile", ("encoding", "metadata", "shape", "element"),
                               value_semantics=True)
        with TemporaryDirectory() as tmp:
            td = Path(tmp) / "family.td"
            td.write_text(DECLARATION)
            schema = load_dialect_schemas(str(td), element_layouts=(layout,))["example.probe"]

        def tile(elem):
            params = [term_atom("unit"), term_int(8), term_ctor("builtin", "unranked", []), elem]
            return term_ctor("other", "tile", params)

        kernel = EssenceKernel()
        f32, f64 = term_float("f32", 32), term_float("f64", 64)
        # The conditional law is a separate premise, independent of the ODS type tests.
        action = dict(inputs=[1, 1], outputs=[1], arguments=[1, 0], results=[0],
                      conditions=[["ready", [1]]])
        env = [dict(schema=schema, actions=[action])]
        first = kernel.observe(env, fragment("inner", dict(use=["example", "probe"])), [1, 0])
        second = kernel.observe(env, fragment("outer", dict(use=["example", "inner"])), [1, 0],
                                contracts=[first["contract"]])
        self.assertEqual(second["transport"]["verdict"], "unknown")
        self.assertEqual({p["source"] for p in second["transport"]["equations"]["any"]},
                         {"example.probe.ready"})
        for current in (schema, wrap(kernel, schema)["schema"], second["schema"]):
            self.assertTrue(wrap(kernel, current, [tile(term_int(8)), term_int(8)])["unsat"])
            self.assertTrue(wrap(kernel, current, [tile(f32), f64])["unsat"])
            derived = wrap(kernel, current, [tile(f32), f32])
            self.assertEqual(derived["wfVerdict"], "accept")
            for elem, verdict in ((f32, "accept"), (f64, "reject")):
                answer = kernel.connectable(derived["schema"], 0, sink(tile(elem)), 0)
                self.assertEqual(answer["verdict"], verdict)
