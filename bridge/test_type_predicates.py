"""Record identity, local tests, and user-supplied projection evidence."""

import unittest
from pathlib import Path
from tempfile import TemporaryDirectory

from ods_to_essence import (
    ElementLayout, EssenceKernel, load_dialect_schemas, term_atom, term_ctor, term_int,
    tc_base, tc_eq_const,
)


DECL = """include "mlir/IR/OpBase.td"
def Example : Dialect { let name = "example"; let cppNamespace = "::example"; }
def Domain : TensorOf<[I32], [HasAnyRankOfPred<[1, 3, 5]>, HasRankGreaterOrEqualPred<2>]>;
def Other : HasRankGreaterOrEqualPred<2> {
  let children = [HasRankPred, CPred<"extra($_self)">];
}
def Inputs : Op<Example, "inputs"> { let arguments = (ins Variadic<Domain>:$xs); }
def Changed : Op<Example, "changed"> { let arguments = (ins TensorOf<[I32], [Other]>:$x); }
def IsBundle : CPred<"isBundle($_self)">;
class Bundle<Type T> : ContainerType<T, IsBundle, "getPayload($_self)", "bundle">;
def Custom : Type<CPred<"audit($_self)">, "ranked tensor">;
def Choice : Type<CombinedPred<PredCombinerOr, [Custom.predicate,
    AnyNonZeroBitwidthSignlessInteger.predicate]>, "family">;
def Bundles : Op<Example, "bundles"> { let arguments = (ins Variadic<Bundle<Choice>>:$xs); }
def Input : Op<Example, "choose"> { let arguments = (ins Variadic<Choice>:$xs); }
def Always : Type<And<[]>, "empty conjunction">;
def Never : Type<Or<[]>, "empty disjunction">;
def Empty : Op<Example, "empty"> { let arguments = (ins Always:$x, Never:$y); }
def Tricky : TypeDef<Example, "Tricky"> {
  let mnemonic = "tricky";
  let predicate = Custom.predicate;
}
def Indirect : Op<Example, "indirect"> { let arguments = (ins Tricky:$x); }
"""


def tensor(rank):
    dims = dict(kind="list", elems=[term_atom("int", value=4)] * rank)
    shape = term_ctor("builtin", "shape", [dims])
    return term_ctor("builtin", "tensor", [shape, term_int(32), term_atom("unit")])


def load(bindings=None, projections=None):
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "types.td"
        path.write_text(DECL)
        return load_dialect_schemas(str(path), type_bindings=bindings, projections=projections)


def pack(schema, types, *, pin=True):
    names = [f"x{i}" for i in range(len(types))]
    node = dict(id="use", schema=schema, operandVals=[names])
    body = dict(id="body", kind="graphRegion", blocks=[dict(id="entry", nodes=[node])])
    slot = dict(name="xs", variadicity="variadic", rangeVar="args")
    boundary = dict(regionKind="graphRegion", operands=[dict(slot=slot, vals=names)],
                    inputTypes=list(zip(names, types)) if pin else [])
    return EssenceKernel().derive(dict(dialect="test", name="group", body=body, boundary=boundary))


class TypePredicateTest(unittest.TestCase):
    def test_local_rank(self):
        schemas = load()
        self.assertTrue(schemas["example.changed"]["formula"]["opaques"])
        schema = schemas["example.inputs"]
        self.assertFalse(schema["formula"]["opaques"])
        for rank, conflict in [(5, False), (1, True), (4, True)]:
            self.assertEqual(pack(schema, [tensor(3), tensor(rank)])["unsat"], conflict, rank)

    def test_local_binding_and_reuse(self):
        raw = load()
        for key in ("example.indirect", "example.choose"):
            self.assertTrue(raw[key]["formula"]["opaques"])
        self.assertEqual(raw["example.indirect"]["formula"]["core"], [])
        other = term_ctor("ext", "marker", [])
        declared = load({"Custom": tc_eq_const(other)})
        self.assertFalse(declared["example.indirect"]["formula"]["opaques"])
        s = declared["example.choose"]
        self.assertFalse(s["formula"]["opaques"])
        good = [term_int(8), term_int(32), other]
        for schema in (s, pack(s, good, pin=False)["schema"]):
            self.assertFalse(pack(schema, good)["unsat"])
            self.assertTrue(pack(schema, [*good[:2], term_int(0)])["unsat"])
        self.assertTrue(pack(raw["example.choose"], good)["schema"]["formula"]["opaques"])

    def test_declared_projection(self):
        layout = ElementLayout("example", "bundle", ("tag", "element"))
        bindings = {"IsBundle": tc_base("example", "bundle"), "Custom": tc_base("ext", "marker")}
        self.assertTrue(load(bindings)["example.bundles"]["formula"]["opaques"])
        s = load(bindings, {"Bundle": (layout,)})["example.bundles"]
        self.assertFalse(s["formula"]["opaques"])

        def bundle(t):
            return term_ctor("example", "bundle", [term_atom("unit"), t])

        types = [bundle(term_int(16)), bundle(term_ctor("ext", "marker", []))]
        for current in (s, pack(s, types, pin=False)["schema"]):
            self.assertFalse(pack(current, types)["unsat"])
            self.assertTrue(pack(current, [types[0], bundle(term_int(0))])["unsat"])

    def test_empty_boolean_children(self):
        f = load()["example.empty"]["formula"]
        self.assertFalse(f["opaques"])
        self.assertEqual([c["constraint"]["kind"] for c in f["core"]], ["allOf", "anyOf"])
        self.assertTrue(all(c["constraint"]["constraints"] == [] for c in f["core"]))
