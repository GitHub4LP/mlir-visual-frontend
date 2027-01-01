"""The same width relation governs IR grouping, binding and connection."""

import unittest
from pathlib import Path
from tempfile import TemporaryDirectory

from mlir_ir_bridge import parse_mlir_with_status
from ods_to_essence import EssenceKernel, ie_const, load_dialect_schemas, load_upstream_dialects
from test_boundary import declaration, graph


DECLARATION = """include "mlir/IR/OpBase.td"
def Sample : Dialect { let name = "batch"; let cppNamespace = "::batch"; }
def Bands : Op<Sample, "bands", [SameVariadicOperandSize, SameVariadicResultSize]> {
  let arguments = (ins Variadic<AnyType>:$a, AnyType:$key, Variadic<AnyType>:$b, Variadic<AnyType>:$c);
  let results = (outs Variadic<AnyType>:$u, Variadic<AnyType>:$v, Variadic<AnyType>:$w);
}
"""

IR = """module { func.func @f(%x: i8, %y: i16, %n: index) {
  %r:6 = "batch.bands"(%x, %y, %n, %y, %x, %x, %x) : (i8, i16, index, i16, i8, i8, i8) -> (i8, i16, i8, i8, i16, i8)
  return
}}"""


class TestPartitions(unittest.TestCase):
    kernel = EssenceKernel()

    def test_recover_and_withhold_evidence(self):
        with TemporaryDirectory() as tmp:
            td = Path(tmp) / "bands.td"
            td.write_text(DECLARATION)
            schemas = load_dialect_schemas(str(td))
        schemas.update(load_upstream_dialects(["func"]))
        body, _, status = parse_mlir_with_status(IR, schemas)
        block = body["body"]["blocks"][0]
        x, y, n = block["args"]
        first = block["nodes"][0]
        self.assertEqual(first["operandVals"], [[x, y], [n], [y, x], [x, x]])
        self.assertEqual(list(map(len, first["resultVals"])), [2, 2, 2])
        self.assertNotEqual(status["status"], "fallback")
        self.assertTrue(self.kernel.derive(body)["wellFormed"])

        schemas["batch.bands"]["mechanisms"]["segment"]["sameVariadicOperandSize"] = False
        body, _, status = parse_mlir_with_status(IR, schemas)
        self.assertEqual(status["status"], "fallback")
        event, = [e for e in status["events"] if e["kind"] == "inventory.partition"]
        self.assertEqual((event["detail"], event["verdict"]), ("operand", "unknown"))
        fallback = body["body"]["blocks"][0]["nodes"][0]
        self.assertEqual(sum(fallback["operandVals"], []), [x, y, n, y, x, x, x])
        self.assertTrue(fallback["schema"]["formula"]["opaques"])

    def test_lengths_are_evidence(self):
        layout = dict(kinds=["optional", "single", "variadic"], equal=False, total=3, explicit=True)
        results = self.kernel.partitions([dict(layout, sizes=ns) for ns in
                                          ([0, 1, 2], [1, 1, 1], [2, 1, 0], [0, 1], [-1, 1, 3], None)])
        self.assertEqual([r["verdict"] for r in results],
                         ["accept", "accept", "reject", "reject", "reject", "unknown"])
        self.assertEqual([r["sizes"] for r in results[:2]], [[0, 1, 2], [1, 1, 1]])

    def test_optional_participates_in_equal_width(self):
        operands = [dict(name="opt", rangeVar="a", variadicity="optional"),
                    dict(name="tail", rangeVar="b", variadicity="variadic")]
        sink = dict(dialect="new", name="sink", operands=operands,
                    mechanisms=dict(segment=dict(sameVariadicOperandSize=True)))
        src = declaration("src")
        self.assertEqual(self.kernel.connectable(src, 0, sink, 0)["verdict"], "accept")
        for size in (0, 1, 2):
            sink["formula"] = dict(core=[dict(kind="rangeLenEq", range="b", len=ie_const(size))])
            expected = "accept" if size == 1 else "reject"
            self.assertEqual(self.kernel.connectable(src, 0, sink, 0)["verdict"], expected)
            use = dict(id="n", schema=sink, operandVals=[["v"], ["v"] * size])
            self.assertEqual(self.kernel.diagnose_wf(graph("app", [use], ["v"], []))["verdict"], expected)
