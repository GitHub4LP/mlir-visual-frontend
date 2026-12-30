"""An unfamiliar constructor must work through both type and relation declarations."""

import unittest
from pathlib import Path
from tempfile import TemporaryDirectory

from ods_to_essence import (
    ElementLayout, EssenceKernel, load_dialect_schemas, tc_eq_const,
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
"""


def slot(v):
    return dict(name=v, elemVar=v, rangeVar="r_" + v, variadicity="single")


def wrap(kernel, schema, pins=()):
    def port(v):
        return dict(slot=slot(v), vals=[v])

    boundary = dict(operands=[port("x"), port("y")], results=[port("z")],
                    regionKind="graphRegion", inputTypes=list(zip(("x", "y"), pins)))
    node = dict(id="use", schema=schema, operandVals=[["x"], ["y"]], resultVals=[["z"]])
    body = dict(id="body", kind="graphRegion", blocks=[dict(id="entry", nodes=[node])])
    return kernel.derive(dict(dialect="example", name="wrapped", boundary=boundary, body=body))


def sink(term):
    core = [dict(kind="termSat", var="v", constraint=tc_eq_const(term))]
    return dict(dialect="example", name="sink", operands=[slot("v")], results=[],
                formula=dict(core=core, opaques=[]))


class ProjectionTest(unittest.TestCase):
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
        for current in (schema, wrap(kernel, schema)["schema"]):
            self.assertTrue(wrap(kernel, current, [tile(term_int(8)), term_int(8)])["unsat"])
            self.assertTrue(wrap(kernel, current, [tile(f32), f64])["unsat"])
            derived = wrap(kernel, current, [tile(f32), f32])
            self.assertEqual(derived["wfVerdict"], "accept")
            for elem, verdict in ((f32, "accept"), (f64, "reject")):
                answer = kernel.connectable(derived["schema"], 0, sink(tile(elem)), 0)
                self.assertEqual(answer["verdict"], verdict)
