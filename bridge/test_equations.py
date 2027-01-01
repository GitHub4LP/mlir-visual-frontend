"""A single term matcher handles declared and user-provided equations."""

import tempfile
import unittest
from copy import deepcopy
from pathlib import Path

from composite_lib import CompositeLibrary
from ods_to_essence import audit_schema_import, load_dialect_schemas, term_int
from test_observation import declaration, graph, use


SOURCE = """
include "mlir/IR/OpBase.td"
include "mlir/Interfaces/InferTypeOpInterface.td"
def D : Dialect { let name = "trial"; let cppNamespace = "::trial"; }
def Foreign : NativeOpTrait<"IsCommutative"> { let cppNamespace = "::other"; }
class Binary<string name, list<Trait> ts> : Op<D, name, ts> {
  let arguments = (ins AnyType:$x, AnyType:$y);
  let results = (outs AnyType:$a);
}
def A : Binary<"join", [SameOperandsAndResultType, Commutative, Idempotent]>;
def B : Binary<"other", [Foreign]>;
def C : Op<D, "flip", [SameOperandsAndResultType, Involution]> {
  let arguments = (ins AnyType:$a);
  let results = (outs AnyType:$b);
}
def E : Op<D, "many", [Commutative]> {
  let arguments = (ins Variadic<AnyType>:$list);
  let results = (outs AnyType:$out);
}
"""


class EquationTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        with tempfile.TemporaryDirectory() as d:
            path = Path(d) / "laws.td"
            path.write_text(SOURCE, encoding="utf8")
            cls.schemas = load_dialect_schemas(str(path))

    def test_native_declarations(self):
        lib = CompositeLibrary(self.schemas)
        for key in ("join", "flip", "other"):
            lib.declare_observation("trial." + key)
        for key in ("join", "other"):
            lib.define_composite(graph("wrap_" + key, [use(key, "xy", "z")]))
        self.assertEqual(lib.observe("trial.wrap_join", [1, 0])["transport"]["equations"], "proved")
        self.assertEqual(lib.observe("trial.wrap_other", [1, 0])["transport"]["equations"], "unknown")
        lib.define_composite(graph("left", [], "x"))
        for name, nodes in [
            ("twice", [use("flip", "x", "u"), use("flip", "u", "z")]),
            ("repeat", [use("join", "xx", "z")]),
        ]:
            lib.define_composite(graph(name, nodes))
            report = lib.observe("trial." + name, [0, 1], replacement="trial.left")
            self.assertEqual(report["transport"]["equations"], "proved")
        self.assertEqual(lib.observe("trial.wrap_join", [0, 1],
                                    replacement="trial.left")["transport"]["equations"], "unknown")
        self.assertTrue(audit_schema_import(self.schemas["trial.join"])["declarationExact"])
        for law in ("equations", "commutative"):
            changed = deepcopy(self.schemas["trial.join"])
            changed["mechanisms"]["algebraic"][law] = [] if law == "equations" else False
            self.assertFalse(audit_schema_import(changed)["declarationExact"])

    def test_dynamic_groups(self):
        lib = CompositeLibrary(self.schemas)
        lib.declare_observation("trial.many")
        for items in ("xy", "xyx", "xyxy"):
            n = dict(use("many", "", "z"), operandVals=[list(items)])
            name = "group_" + items
            lib.define_composite(graph(name, [n]))
            report = lib.observe("trial." + name, [1, 0], depth=3)
            self.assertEqual(report["transport"]["equations"], "unknown" if items == "xyx" else "proved")

    def test_open_equations_share_parameters(self):
        s = declaration("m")["schema"]
        s["properties"] = [dict(name="p", termVar="key")]
        lib = CompositeLibrary({"trial.m": s})
        law = dict(inputs=[1, 1], outputs=[1], count=2, calls=[[0, 1], [0, 2]], lhs=3, rhs=2)
        lib.declare_observation("trial.m")

        def app(args, result, width=8):
            return dict(use("m", args, result), propTerms=[dict(name="p", term=term_int(width))])

        lib.define_composite(graph("flat", [app("xy", "u")], "u"))
        for name, q in [("nested", app("xu", "z")), ("distinct", app("yu", "z")),
                        ("different", app("xu", "z", 16))]:
            lib.define_composite(graph(name, [app("xy", "u"), q]))

        def proof(other):
            return lib.observe("trial.flat", [0, 1], replacement="trial." + other)["transport"]["equations"]

        self.assertEqual(proof("nested"), "unknown")
        lib.declare_observation("trial.m", equations=[law])
        self.assertEqual(proof("nested"), "proved")
        self.assertEqual(proof("distinct"), "unknown")
        self.assertEqual(proof("different"), "unknown")
        lib.declare_observation("trial.m", equations=[dict(law, conditions=[["allowed", [1, 2]]])])
        self.assertEqual(proof("nested")["args"], [1, dict(parameter=dict(term=term_int(8)))])
        for bad in (dict(law, count=3), dict(law, lhs=0), dict(law, calls=[[0, 2]]),
                    dict(law, conditions=[["bad", [3]]])):
            lib.declare_observation("trial.m", equations=[bad])
            with self.assertRaisesRegex(RuntimeError, "Invalid equation"):
                proof("nested")
