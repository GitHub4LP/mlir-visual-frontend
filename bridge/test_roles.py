"""An interface declaration, an observed binding and a storage claim are distinct."""

import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from mlir_ir_bridge import parse_mlir_with_status
from ods_to_essence import EssenceKernel, load_dialect_schemas, load_upstream_dialects, term_int
from test_relations import relation_graph

DECL = """
include "mlir/IR/OpBase.td"
include "mlir/Interfaces/LoopLikeInterface.td"
include "mlir/Interfaces/DestinationStyleOpInterface.td"
def D : Dialect { let name = "roles"; let cppNamespace = "::roles"; }
def L : Op<D, "l", [LoopLikeOpInterface]> {
  let arguments = (ins Variadic<AnyType>:$GROUP);
  let results = (outs Variadic<AnyType>:$values);
}
def T : Op<D, "t", [DestinationStyleOpInterface]> {
  let arguments = (ins AnyTensor:$FIRST, AnyTensor:$last);
  let results = (outs AnyTensor:$value);
}
"""

VIEW = """module {
  func.func @view(%c: memref<4xf32>, %i: index) -> memref<2xf32, strided<[1], offset: ?>> {
    %s = memref.subview %c[%i][2][1] : memref<4xf32> to memref<2xf32, strided<[1], offset: ?>>
    return %s : memref<2xf32, strided<[1], offset: ?>>
  }
}"""


def observed(widths, columns, *, storage=False):
    def slot(i):
        return dict(name=str(i), rangeVar=str(i), variadicity="variadic")

    claim = dict(provider="fresh::Pairing", methods=["select"], scope="pairs",
                 aspects=[] if storage else ["exact"], columns=columns, storage=storage)
    return dict(dialect="fresh", name="sample", operands=[slot(i) for i in range(len(widths))],
                results=[slot("out")],
                positionBindings=dict(operands=widths, results=[len(columns[-1])], claims=[claim]))


class RoleTest(unittest.TestCase):
    kernel = EssenceKernel()

    def test_spelling_has_no_semantics(self):
        with tempfile.TemporaryDirectory() as d:
            p = Path(d) / "roles.td"
            for first, group in [("outs", "inits"), ("other", "unknown")]:
                p.write_text(DECL.replace("FIRST", first).replace("GROUP", group))
                schemas = load_dialect_schemas(str(p))
                self.assertNotIn("rangeEq", [c["kind"] for c in schemas["roles.l"]["formula"]["core"]])
                aliases = schemas["roles.t"]["mechanisms"]["effect"]["aliasing"]
                self.assertEqual({a["operandSlot"] for a in aliases}, {0, 1})

    def test_source_requires_evidence(self):
        schemas = load_upstream_dialects(["func", "memref"])
        g, _, status = parse_mlir_with_status(VIEW, schemas)
        self.assertTrue(any(e.get("hook", "").endswith(".getViewSource") and
                            e["instanceMapping"] for e in status["events"]))
        exact = self.kernel.derive(g)["schema"]
        self.assertEqual(exact["mechanisms"]["effect"]["aliasing"], [dict(resultSlot=0, operandSlot=0)])
        self.assertFalse(exact["mechanisms"]["effect"]["forwarding"])
        with patch("roles.read_positions", None):
            g, _, _ = parse_mlir_with_status(VIEW, schemas)
        wider = self.kernel.derive(g)
        self.assertEqual(wider["wfVerdict"], "unknown")
        self.assertEqual({a["operandSlot"] for a in wider["schema"]["mechanisms"]["effect"]["aliasing"]},
                         {0, 1})

    def test_partial_selection(self):
        a, b = term_int(8), term_int(16)
        s = observed([2], [[1], [2]])
        for result, bad in [(a, True), (b, False)]:
            d = self.kernel.derive(relation_graph(s, [[a, b]], [result]))
            self.assertEqual(d["unsat"], bad)
            self.assertTrue(d["wellFormed"])
            self.assertEqual(d["schema"]["mechanisms"]["effect"]["aliasing"], [])
        moved = self.kernel.derive(relation_graph(s, [[a, b, b]], [b]))
        self.assertFalse(moved["wellFormed"])

    def test_whole_groups_and_storage(self):
        t = term_int(8)
        s = observed([1, 1], [[1], [2]])
        d = self.kernel.derive(relation_graph(s, [[None], [None, None]], [None, None]))
        self.assertTrue(d["wellFormed"])
        self.assertEqual(d["schema"]["mechanisms"]["algebraic"]["inferableResultSlots"], [0, 1])
        self.assertTrue(any(q["id"].startswith("role:") for q in d["schema"]["formula"]["opaques"]))
        view = observed([1, 1], [[1], [2]], storage=True)
        d = self.kernel.derive(relation_graph(view, [[t], [t]], [term_int(16)]))
        self.assertFalse(d["unsat"])
        self.assertEqual(d["schema"]["mechanisms"]["effect"]["aliasing"], [dict(resultSlot=0, operandSlot=1)])
        for invalid in ([[2], [1]], [[1], [3]], [[1], [2, 3]]):
            with self.assertRaisesRegex(RuntimeError, "position|alignment"):
                self.kernel.derive(relation_graph(observed([1, 1], invalid, storage=True), [[t], [t]], [t]))
