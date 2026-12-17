"""Tests for the unified 6-dimensional metamodel (model/meta/).

Run remotely on cnb-mlir:
  PYTHONPATH=model .venv/bin/python -m unittest discover -s model/meta -v
"""
from __future__ import annotations

import json
import unittest

from meta import (
    AttrDomain,
    AttrSpec,
    AttrVal,
    AttrVar,
    Bitwidth,
    Block,
    Effect,
    EffectsSpec,
    ElemEq,
    ElemKindIn,
    Eq,
    FnT,
    GraphImpl,
    IntT,
    KindIn,
    Node,
    Op,
    Opaque,
    PortGroup,
    PrimitiveImpl,
    Region,
    Registry,
    Schema,
    ShapeCompat,
    ShapeEq,
    Signless,
    TVar,
    TraitsSpec,
    UnsatError,
    WidthOrder,
    check_instance,
    derive_composite,
    inline_graph,
    parse_type,
)
from meta.builtins import standard_registry


def _single_block(nodes, args=(), kind="SSACFG"):
    return Region((Block("entry", tuple(args), tuple(nodes)),), kind)


class TestUnifiedMetamodel(unittest.TestCase):
    def setUp(self) -> None:
        self.reg = standard_registry()

    def test_addmul_and_derived_traits(self) -> None:
        """addmul(a, b, c) = addi(muli(a, b), c) -> all ports equal, Pure, Speculatable, InferType, 0 existentials."""
        g = GraphImpl(
            inputs=("a", "b", "c"),
            outputs=("y",),
            body=_single_block([
                Node("n0", "arith.muli", ("a", "b"), ("t",)),
                Node("n1", "arith.addi", ("t", "c"), ("y",)),
            ]),
        )
        op = derive_composite("my.addmul", g, self.reg)
        s = op.schema
        self.assertEqual(s.existentials, ())
        self.assertEqual(s.traits.opaque, ())
        for tr in ("Pure", "Speculatable", "IsolatedFromAbove", "SameOperandsAndResultType", "InferTypeOpInterface", "OneResult"):
            self.assertIn(tr, s.traits.derived)

        # Uniform check_instance (accept / reject)
        self.assertEqual(check_instance(s, {"a": "i32", "b": "i32", "c": "i32"}, {"y": "i32"}).status, "accept")
        self.assertEqual(check_instance(s, {"a": "tensor<2x?xi64>", "b": "tensor<2x?xi64>", "c": "tensor<2x?xi64>"}, {"y": "tensor<2x?xi64>"}).status, "accept")
        self.assertEqual(check_instance(s, {"a": "i32", "b": "i64", "c": "i32"}, {"y": "i32"}).status, "reject")
        self.assertEqual(check_instance(s, {"a": "f32", "b": "f32", "c": "f32"}, {"y": "f32"}).status, "reject")

        # JSON serialization for AI
        blob = json.dumps(s.to_dict())
        self.assertIn("SameOperandsAndResultType", blob)

    def test_divsi_pure_but_not_speculatable(self) -> None:
        """divsi has no memory effect (Pure) but may UB -> NOT Speculatable."""
        g = GraphImpl(
            inputs=("a", "b"),
            outputs=("y",),
            body=_single_block([Node("n0", "arith.divsi", ("a", "b"), ("y",))]),
        )
        s = derive_composite("my.div", g, self.reg).schema
        self.assertIn("Pure", s.traits.derived)
        self.assertNotIn("Speculatable", s.traits.derived)
        self.assertTrue(s.effects.may_ub)

    def test_castadd_existentials_and_alpha_renaming(self) -> None:
        """Two tensor.cast intermediates keep distinct existential vars when composed twice."""
        g = GraphImpl(
            inputs=("x", "y"),
            outputs=("z",),
            body=_single_block([
                Node("c", "tensor.cast", ("x",), ("cx",)),
                Node("a", "arith.addi", ("cx", "y"), ("z",)),
            ]),
        )
        ca = derive_composite("my.castadd", g, self.reg)
        # cx == y == z, so cx IS eliminated here!
        self.assertEqual(ca.schema.existentials, ())
        self.assertEqual(
            check_instance(ca.schema, {"x": "tensor<?xi32>", "y": "tensor<4xi32>"}, {"z": "tensor<4xi32>"}).status,
            "accept",
        )
        self.assertEqual(
            check_instance(ca.schema, {"x": "tensor<3xi32>", "y": "tensor<4xi32>"}, {"z": "tensor<4xi32>"}).status,
            "reject",
        )

        # Double cast: x -> m -> y. m cannot be eliminated by Eq -> stays existential!
        g2 = GraphImpl(
            inputs=("x",),
            outputs=("y",),
            body=_single_block([
                Node("c1", "tensor.cast", ("x",), ("m",)),
                Node("c2", "tensor.cast", ("m",), ("y",)),
            ]),
        )
        dc = derive_composite("my.dcast", g2, self.reg)
        self.assertEqual(dc.schema.existentials, ("m",))
        self.reg.register(dc)

        # Parallel double casts must NOT merge their existential vars
        gp = GraphImpl(
            inputs=("x1", "x2"),
            outputs=("y1", "y2"),
            body=_single_block([
                Node("d1", "my.dcast", ("x1",), ("y1",)),
                Node("d2", "my.dcast", ("x2",), ("y2",)),
            ]),
        )
        dp = derive_composite("my.dcast2", gp, self.reg)
        self.assertEqual(len(dp.schema.existentials), 2)
        self.assertNotEqual(dp.schema.existentials[0], dp.schema.existentials[1])

    def test_nested_equals_inlined(self) -> None:
        """Composing a composite op inside a larger graph yields identical semantics to inlining."""
        g_inner = GraphImpl(
            inputs=("u", "v", "w"),
            outputs=("r",),
            body=_single_block([
                Node("m", "arith.muli", ("u", "v"), ("uv",)),
                Node("a", "arith.addi", ("uv", "w"), ("r",)),
            ]),
        )
        inner = derive_composite("my.fma_i", g_inner, self.reg)
        self.reg.register(inner)

        g_outer = GraphImpl(
            inputs=("a", "b", "c", "d"),
            outputs=("out",),
            body=_single_block([
                Node("f1", "my.fma_i", ("a", "b", "c"), ("t1",)),
                Node("f2", "my.fma_i", ("t1", "d", "a"), ("out",)),
            ]),
        )
        nested = derive_composite("my.outer_nested", g_outer, self.reg)
        inlined_g, inlined_lift = inline_graph(g_outer, self.reg)
        inlined = derive_composite("my.outer_inlined", inlined_g, self.reg, lift_attrs=inlined_lift)

        self.assertEqual(nested.schema.constraints, inlined.schema.constraints)
        self.assertEqual(nested.schema.traits.derived, inlined.schema.traits.derived)
        self.assertEqual(nested.schema.effects, inlined.schema.effects)
        self.assertEqual(nested.schema.existentials, inlined.schema.existentials)

    def test_attribute_lifting_and_domain_intersection(self) -> None:
        """Lifting two internal properties to the same public attr intersects their domains; Metadata is ignored."""
        self.reg.register(Op(
            Schema(
                name="t.op_a",
                inputs=(PortGroup("x"),),
                outputs=(PortGroup("y"),),
                attrs=(AttrSpec("k", domain=("enum", ("eq", "ne", "slt"))),),
                constraints=(Eq(TVar("x"), TVar("y")),),
            ),
            PrimitiveImpl("t", "op_a"),
        ))
        self.reg.register(Op(
            Schema(
                name="t.op_b",
                inputs=(PortGroup("x"),),
                outputs=(PortGroup("y"),),
                attrs=(AttrSpec("k", domain=("enum", ("ne", "slt", "sgt"))),),
                constraints=(Eq(TVar("x"), TVar("y")),),
            ),
            PrimitiveImpl("t", "op_b"),
        ))

        g1 = GraphImpl(
            inputs=("a",),
            outputs=("b",),
            body=_single_block([
                Node("n1", "t.op_a", ("a",), ("m",), metadata={"ui.color": "red", "doc": "hi"}),
                Node("n2", "t.op_b", ("m",), ("b",), metadata={"ui.pos": (10, 20)}),
            ]),
        )
        op1 = derive_composite("my.shared_attr", g1, self.reg, lift_attrs={("n1", "k"): "pred", ("n2", "k"): "pred"})
        self.assertEqual(len(op1.schema.attrs), 1)
        self.assertEqual(op1.schema.attrs[0].name, "pred")
        self.assertEqual(op1.schema.attrs[0].domain, ("enum", frozenset({"ne", "slt"})))

        # Metadata must not affect Schema at all
        g2 = GraphImpl(
            inputs=("a",),
            outputs=("b",),
            body=_single_block([
                Node("n1", "t.op_a", ("a",), ("m",)),
                Node("n2", "t.op_b", ("m",), ("b",)),
            ]),
        )
        op2 = derive_composite("my.shared_attr", g2, self.reg, lift_attrs={("n1", "k"): "pred", ("n2", "k"): "pred"})
        self.assertEqual(op1.schema, op2.schema)

        # check_instance honors intersected domain
        self.assertEqual(check_instance(op1.schema, {"a": "i32"}, {"b": "i32"}, {"pred": "ne"}).status, "accept")
        self.assertEqual(check_instance(op1.schema, {"a": "i32"}, {"b": "i32"}, {"pred": "eq"}).status, "reject")

        # Disjoint lifted domains -> UnsatError
        self.reg.register(Op(
            Schema(name="t.op_c", inputs=(PortGroup("x"),), outputs=(PortGroup("y"),),
                   attrs=(AttrSpec("k", domain=("enum", ("only_c",))),)),
            PrimitiveImpl("t", "op_c"),
        ))
        g_bad = GraphImpl(
            inputs=("a",), outputs=("b",),
            body=_single_block([
                Node("n1", "t.op_a", ("a",), ("m",)),
                Node("n2", "t.op_c", ("m",), ("b",)),
            ]),
        )
        with self.assertRaises(UnsatError):
            derive_composite("my.disjoint", g_bad, self.reg, lift_attrs={("n1", "k"): "k", ("n2", "k"): "k"})

    def test_region_flow_scf_if_and_for(self) -> None:
        """Unified RegionFlow propagates types across scf.if branches without special-casing."""
        g = GraphImpl(
            inputs=("cond", "a", "b"),
            outputs=("y",),
            body=_single_block([
                Node(
                    "if0",
                    "scf.if",
                    ("cond",),
                    ("y",),
                    regions=(
                        _single_block([Node("y0", "scf.yield", ("a",))]),
                        _single_block([Node("y1", "scf.yield", ("b",))]),
                    ),
                ),
            ]),
        )
        s = derive_composite("my.select_if", g, self.reg).schema
        self.assertIn("InferTypeOpInterface", s.traits.derived)
        self.assertEqual(check_instance(s, {"cond": "i1", "a": "i32", "b": "i32"}, {"y": "i32"}).status, "accept")
        self.assertEqual(check_instance(s, {"cond": "i32", "a": "i32", "b": "i32"}, {"y": "i32"}).status, "reject")
        self.assertEqual(check_instance(s, {"cond": "i1", "a": "i32", "b": "f32"}, {"y": "i32"}).status, "reject")

        # scf.for: lb/ub/step match iv, init matches iter_arg/yield/result
        gf = GraphImpl(
            inputs=("lb", "ub", "step", "init"),
            outputs=("res",),
            body=_single_block([
                Node(
                    "for0",
                    "scf.for",
                    ("lb", "ub", "step", "init"),
                    ("res",),
                    regions=(
                        _single_block(
                            [
                                Node("add", "arith.addi", ("acc", "iv"), ("nxt",)),
                                Node("yld", "scf.yield", ("nxt",)),
                            ],
                            args=("iv", "acc"),
                        ),
                    ),
                ),
            ]),
        )
        sf = derive_composite("my.sum_loop", gf, self.reg).schema
        self.assertIn("SameOperandsAndResultType", sf.traits.derived)
        self.assertEqual(
            check_instance(sf, {"lb": "index", "ub": "index", "step": "index", "init": "index"}, {"res": "index"}).status,
            "accept",
        )
        self.assertEqual(
            check_instance(sf, {"lb": "index", "ub": "index", "step": "index", "init": "i32"}, {"res": "i32"}).status,
            "reject",
        )

    def test_symbol_coupling_and_free_syms(self) -> None:
        """Attr <-> Symbol -> Type: func.call propagates free_syms and constrains port types via sym_table."""
        g = GraphImpl(
            inputs=("x",),
            outputs=("y",),
            body=_single_block([
                Node("c", "func.call1", ("x",), ("y",), props={"callee": "helper"}),
            ]),
        )
        s = derive_composite("my.wrap_call", g, self.reg).schema
        self.assertEqual(len(s.free_syms), 1)
        self.assertEqual(s.free_syms[0][0], "helper")
        self.assertTrue(s.effects.unknown_effects)
        self.assertNotIn("Pure", s.traits.derived)

        # Without sym_table -> unknown (SymSig residual)
        self.assertEqual(check_instance(s, {"x": "i32"}, {"y": "f32"}).status, "unknown")
        # With matching sym_table -> accept
        self.assertEqual(check_instance(s, {"x": "i32"}, {"y": "f32"}, sym_table={"helper": "(i32) -> (f32)"}).status, "accept")
        # With mismatched sym_table -> reject
        self.assertEqual(check_instance(s, {"x": "i32"}, {"y": "f64"}, sym_table={"helper": "(i32) -> (f32)"}).status, "reject")
        # Missing symbol -> reject
        self.assertEqual(check_instance(s, {"x": "i32"}, {"y": "f32"}, sym_table={}).status, "reject")

    def test_local_effect_elimination_and_escape(self) -> None:
        """Non-escaping alloca + store + load is eliminated -> Pure; escaping alloca keeps Alloc."""
        g_local = GraphImpl(
            inputs=("v",),
            outputs=("out",),
            body=_single_block([
                Node("a", "memref.alloca", (), ("buf",)),
                Node("st", "memref.store", ("v", "buf"), ()),
                Node("ld", "memref.load", ("buf",), ("out",)),
            ]),
        )
        sl = derive_composite("my.scratch_id", g_local, self.reg).schema
        self.assertEqual(sl.effects.effects, ())
        self.assertIn("Pure", sl.traits.derived)
        self.assertTrue(sl.structure.alloc_scope)
        self.assertEqual(sl.structure.escaping_allocs, ())

        # Escaping alloca directly returned
        g_esc = GraphImpl(
            inputs=(),
            outputs=("buf",),
            body=_single_block([Node("a", "memref.alloca", (), ("buf",))]),
        )
        se = derive_composite("my.alloc_ret", g_esc, self.reg).schema
        self.assertNotIn("Pure", se.traits.derived)
        self.assertEqual(se.structure.escaping_allocs, ("buf",))
        self.assertTrue(any(e.kind == "Alloc" and e.target == "buf" for e in se.effects.effects))

        # Conservative escape via pure view/alias (memref.cast) -> must NOT eliminate Alloc!
        g_alias = GraphImpl(
            inputs=(),
            outputs=("view",),
            body=_single_block([
                Node("a", "memref.alloca", (), ("buf",)),
                Node("c", "memref.cast", ("buf",), ("view",)),
            ]),
        )
        sa = derive_composite("my.alloc_alias", g_alias, self.reg).schema
        self.assertNotIn("Pure", sa.traits.derived)

    def test_captures_and_isolation(self) -> None:
        """Reading an undefined SSA value records a capture and clears IsolatedFromAbove."""
        g = GraphImpl(
            inputs=("a",),
            outputs=("y",),
            body=_single_block([Node("n", "arith.addi", ("a", "outer_val"), ("y",))]),
        )
        s = derive_composite("my.closure", g, self.reg).schema
        self.assertEqual(s.structure.captures, ("outer_val",))
        self.assertNotIn("IsolatedFromAbove", s.traits.derived)

    def test_opaque_propagation(self) -> None:
        """Opaque constraints propagate dependency remapping onto external ports & lifted attrs."""
        g = GraphImpl(
            inputs=("a", "b", "c"),
            outputs=("r",),
            body=_single_block([
                Node("m", "arith.muli", ("a", "b"), ("t",)),
                Node("o", "custom.opaque_op", ("t", "c"), ("r",)),
            ]),
        )
        op = derive_composite("my.with_opaque", g, self.reg, lift_attrs={("o", "mode"): "hw_mode"})
        self.assertEqual(len(op.schema.traits.opaque), 1)
        oq = op.schema.traits.opaque[0]
        self.assertEqual(oq.id, "custom.hw_check")
        self.assertIn("a", oq.dep_ports())
        self.assertEqual(oq.dep_attrs(), ("hw_mode",))

        # Concrete check rejects wrong mode/type, returns unknown when algebraically ok (opaque remains)
        self.assertEqual(check_instance(op.schema, {"a": "i32", "b": "i32", "c": "f32"}, {"r": "i32"}, {"hw_mode": "bad"}).status, "reject")
        self.assertEqual(check_instance(op.schema, {"a": "i32", "b": "i32", "c": "f32"}, {"r": "i32"}, {"hw_mode": "fast"}).status, "unknown")

    def test_segment_sizes(self) -> None:
        """Attr -> Ports: operandSegmentSizes splits multiple variadic port groups."""
        g = GraphImpl(
            inputs=("x0", "x1", "y0"),
            outputs=("out",),
            body=_single_block([
                Node("s", "custom.segmented", ("x0", "x1", "y0"), ("out",), props={"operandSegmentSizes": (2, 1)}),
            ]),
        )
        s = derive_composite("my.seg", g, self.reg).schema
        self.assertEqual(check_instance(s, {"x0": "i32", "x1": "f32", "y0": "i64"}, {"out": "i32"}).status, "accept")
        self.assertEqual(check_instance(s, {"x0": "i32", "x1": "f32", "y0": "i64"}, {"out": "f32"}).status, "reject")

    def test_contradiction_detected(self) -> None:
        """Connecting arith.addi (int/index) to arith.addf (float) raises UnsatError."""
        g = GraphImpl(
            inputs=("a", "b", "c"),
            outputs=("y",),
            body=_single_block([
                Node("i", "arith.addi", ("a", "b"), ("t",)),
                Node("f", "arith.addf", ("t", "c"), ("y",)),
            ]),
        )
        with self.assertRaises(UnsatError):
            derive_composite("my.bad", g, self.reg)


class TestSMTBridge(unittest.TestCase):
    def test_sat_and_narrowing(self) -> None:
        try:
            import z3  # noqa: F401
        except ImportError:
            self.skipTest("z3 not installed")
        from meta.smt import check_narrowing, check_sat

        reg = standard_registry()
        g = GraphImpl(
            inputs=("a", "b"),
            outputs=("y",),
            body=_single_block([Node("n", "arith.addi", ("a", "b"), ("y",))]),
        )
        derived = derive_composite("my.add", g, reg).schema
        self.assertEqual(check_sat(derived), "sat")

        # Valid narrowing: i32 + i32 -> i32
        st, ce = check_narrowing([Eq(TVar("a"), IntT(32)), Eq(TVar("b"), IntT(32)), Eq(TVar("y"), IntT(32))], derived)
        self.assertEqual(st, "valid", f"unexpected counterexample: {ce}")

        # Invalid narrowing: allow float
        st2, ce2 = check_narrowing([KindIn(TVar("a"), frozenset({"float"})), Eq(TVar("a"), TVar("b")), Eq(TVar("a"), TVar("y"))], derived)
        self.assertEqual(st2, "invalid")
        self.assertIsNotNone(ce2)

        # Invalid narrowing: a != b
        st3, _ = check_narrowing([Eq(TVar("a"), IntT(32)), Eq(TVar("b"), IntT(64)), Eq(TVar("y"), IntT(32))], derived)
        self.assertEqual(st3, "invalid")

        # Opaque -> unknown
        g_oq = GraphImpl(
            inputs=("x", "y"),
            outputs=("z",),
            body=_single_block([Node("o", "custom.opaque_op", ("x", "y"), ("z",), props={"mode": "fast"})]),
        )
        derived_oq = derive_composite("my.oq", g_oq, reg).schema
        self.assertEqual(check_sat(derived_oq), "unknown")
        self.assertEqual(check_narrowing([], derived_oq)[0], "unknown")


class TestODSAdapter(unittest.TestCase):
    def test_import_real_mlir_ods(self) -> None:
        try:
            import mlir.ir as ir  # noqa: F401
        except ImportError:
            self.skipTest("mlir.ir not installed")
        from meta.ods_adapter import import_dialect

        reg = Registry()
        ledgers = {}
        for dia in ("arith", "tensor", "scf", "func"):
            ledgers[dia] = import_dialect(dia, reg)
            self.assertGreater(ledgers[dia]["total"], 0)

        # Verify arith.addi was imported declaratively with SameOperandsAndResultType & Pure
        addi = reg.get("arith.addi").schema
        self.assertIn("Pure", addi.traits.derived)
        self.assertIn("SameOperandsAndResultType", addi.traits.derived)

        # Compose real imported arith.muli + arith.addi into a composite op
        g = GraphImpl(
            inputs=("a", "b", "c"),
            outputs=("y",),
            body=_single_block([
                Node("m", "arith.muli", ("a", "b"), ("t",), props={"overflowFlags": "none"}),
                Node("a", "arith.addi", ("t", "c"), ("y",), props={"overflowFlags": "none"}),
            ]),
        )
        comp = derive_composite("ods.fma", g, reg).schema
        self.assertIn("Pure", comp.traits.derived)
        self.assertIn("SameOperandsAndResultType", comp.traits.derived)

        # Differential check against real MLIR verifier
        cases = [
            ("i32", "i32", "i32", True),
            ("tensor<4xi64>", "tensor<4xi64>", "tensor<4xi64>", True),
            ("i32", "i64", "i32", False),
            ("f32", "f32", "f32", False),
        ]
        for ta, tb, tc, expected in cases:
            v = check_instance(comp, {"a": ta, "b": tb, "c": tc}, {"y": ta})
            mlir_ok = True
            src = f'func.func @f(%a: {ta}, %b: {tb}, %c: {tc}) -> {ta} {{\n  %t = "arith.muli"(%a, %b) : ({ta}, {tb}) -> ({ta})\n  %y = "arith.addi"(%t, %c) : ({ta}, {tc}) -> ({ta})\n  return %y : {ta}\n}}'
            with ir.Context() as ctx:
                try:
                    mod = ir.Module.parse(src, ctx)
                    mod.operation.verify()
                except Exception:
                    mlir_ok = False
            self.assertEqual(mlir_ok, expected, f"MLIR mismatch on {(ta, tb, tc)}")
            if expected:
                self.assertIn(v.status, ("accept", "unknown"), f"False reject on {(ta, tb, tc)}: {v}")
            else:
                self.assertEqual(v.status, "reject", f"False accept on {(ta, tb, tc)}: {v}")

        # Verify func.func symbol role & isolation
        ff = reg.get("func.func").schema
        self.assertTrue(ff.structure.isolated_from_above)
        self.assertTrue(any(r.kind == "definer" for r in ff.symbols))

        # Verify func.call symbol user role
        fc = reg.get("func.call").schema
        self.assertTrue(any(r.kind == "user" for r in fc.symbols))

        # Import memref, vector, linalg, affine as well
        for dia in ("memref", "vector", "linalg", "affine"):
            ledgers[dia] = import_dialect(dia, reg)
            self.assertGreater(ledgers[dia]["total"], 0)

        # Verify interface verify opaque names are real interface names (not "Trait")
        for nm in reg.names():
            for o in reg.get(nm).schema.traits.opaque:
                self.assertNotEqual(o.id, "iface.verify:Trait", f"Bad iface name on {nm}")

        # Verify real ODS MemoryEffects decorators on memref.alloca / load / store
        alloca_s = reg.get("memref.alloca").schema
        load_s = reg.get("memref.load").schema
        store_s = reg.get("memref.store").schema
        self.assertTrue(any(e.kind == "Alloc" and e.resource == "AutomaticAllocationScope" and e.target == "memref" for e in alloca_s.effects.effects))
        self.assertTrue(any(e.kind == "Read" and e.target == "memref" for e in load_s.effects.effects))
        self.assertTrue(any(e.kind == "Write" and e.target == "memref" for e in store_s.effects.effects))

        # Compose real ODS memref.alloca + store + load (0-D) -> local effect elimination derives Pure!
        g_mem = GraphImpl(
            inputs=("v",),
            outputs=("out",),
            body=_single_block([
                Node("a", "memref.alloca", (), ("buf",), props={"operandSegmentSizes": (0, 0)}),
                Node("st", "memref.store", ("v", "buf"), ()),
                Node("ld", "memref.load", ("buf",), ("out",)),
            ]),
        )
        comp_mem = derive_composite("ods.scratch_id", g_mem, reg).schema
        self.assertEqual(comp_mem.effects.effects, ())
        self.assertIn("Pure", comp_mem.traits.derived)
        self.assertTrue(comp_mem.structure.alloc_scope)
        self.assertEqual(comp_mem.structure.escaping_allocs, ())

        # Batch differential check on all fully-declarative arith binary/unary ops vs real MLIR verifier
        sample_types = ("i1", "i32", "i64", "f32", "f64", "index", "tensor<4xi32>", "tensor<4xf32>", "vector<4xi32>")
        checked = 0
        for nm in sorted(n for n in reg.names() if n.startswith("arith.")):
            s = reg.get(nm).schema
            if s.traits.opaque or s.structure.regions or any(a.required for a in s.attrs):
                continue
            if not all(p.arity == "one" for p in s.inputs + s.outputs) or len(s.outputs) != 1 or len(s.inputs) not in (1, 2):
                continue
            for t in sample_types:
                ins_map = {p.name: t for p in s.inputs}
                outs_map = {s.outputs[0].name: t}
                v = check_instance(s, ins_map, outs_map)
                arg_str = ", ".join(f"%a{i}: {t}" for i in range(len(s.inputs)))
                use_str = ", ".join(f"%a{i}" for i in range(len(s.inputs)))
                in_ty_str = ", ".join(t for _ in s.inputs)
                src = f'func.func @f({arg_str}) -> {t} {{\n  %r = "{nm}"({use_str}) : ({in_ty_str}) -> ({t})\n  return %r : {t}\n}}'
                mlir_ok = True
                with ir.Context() as ctx:
                    try:
                        mod = ir.Module.parse(src, ctx)
                        mod.operation.verify()
                    except Exception:
                        mlir_ok = False
                checked += 1
                if v.status == "accept":
                    self.assertTrue(mlir_ok, f"False accept on {nm}({t})")
                elif v.status == "reject":
                    self.assertFalse(mlir_ok, f"False reject on {nm}({t}): {v}")
        self.assertGreater(checked, 200)

        # Batch differential check on all 12 declarative arith cast ops (src != dst pairs!)
        cast_ops = (
            "arith.extsi", "arith.extui", "arith.trunci",
            "arith.extf", "arith.truncf",
            "arith.sitofp", "arith.uitofp", "arith.fptosi", "arith.fptoui",
            "arith.index_cast", "arith.index_castui", "arith.bitcast",
        )
        cast_pairs = (
            ("i8", "i32"), ("i32", "i8"), ("i32", "i32"), ("i1", "i32"),
            ("f16", "f32"), ("f32", "f16"), ("f32", "f32"), ("f16", "bf16"),
            ("i32", "f32"), ("f32", "i32"), ("i1", "f32"), ("i32", "f64"),
            ("index", "i32"), ("i32", "index"), ("index", "index"), ("index", "f32"),
            ("tensor<4xi8>", "tensor<4xi32>"), ("tensor<4xi32>", "tensor<4xf32>"),
            ("tensor<4xi8>", "vector<4xi32>"), ("tensor<4xi8>", "tensor<8xi32>"),
            ("vector<4xf16>", "vector<4xf32>"), ("vector<4xi32>", "vector<4xf32>"),
            ("tensor<4xindex>", "tensor<4xi64>"),
        )
        cast_checked = 0
        for nm in cast_ops:
            s = reg.get(nm).schema
            self.assertEqual(s.traits.opaque, (), f"{nm} should be fully declarative")
            in_p, out_p = s.inputs[0].name, s.outputs[0].name
            for ti, to in cast_pairs:
                v = check_instance(s, {in_p: ti}, {out_p: to})
                src = f'func.func @f(%a: {ti}) -> {to} {{\n  %r = "{nm}"(%a) : ({ti}) -> ({to})\n  return %r : {to}\n}}'
                mlir_ok = True
                with ir.Context() as ctx:
                    try:
                        mod = ir.Module.parse(src, ctx)
                        mod.operation.verify()
                    except Exception:
                        mlir_ok = False
                cast_checked += 1
                if v.status == "accept":
                    self.assertTrue(mlir_ok, f"False accept on {nm}({ti} -> {to})")
                elif v.status == "reject":
                    self.assertFalse(mlir_ok, f"False reject on {nm}({ti} -> {to}): {v}")
        self.assertEqual(cast_checked, len(cast_ops) * len(cast_pairs))

        # Real ODS scf.if RegionFlow composition
        scf_if = reg.get("scf.if").schema
        self.assertEqual(len(scf_if.structure.flows), 2)
        g_if = GraphImpl(
            inputs=("cond", "x", "y"),
            outputs=("res",),
            body=_single_block([
                Node(
                    "if0", "scf.if", ("cond",), ("res",),
                    regions=(
                        Region((Block("then", (), (Node("t0", "scf.yield", ("x",), ()),)),)),
                        Region((Block("else", (), (Node("e0", "scf.yield", ("y",), ()),)),)),
                    ),
                ),
            ]),
        )
        comp_if = derive_composite("ods.select_like", g_if, reg).schema
        self.assertEqual(check_instance(comp_if, {"cond": "i1", "x": "i32", "y": "i32"}, {"res": "i32"}).status, "unknown")
        self.assertEqual(check_instance(comp_if, {"cond": "i1", "x": "i32", "y": "f32"}, {"res": "i32"}).status, "reject")

        # Query layer: port_summary, connectable, suggest_ops (native + composite isomorphically), ai_spec
        from meta.query import ai_spec, connectable, port_summary, suggest_ops, type_connectable
        reg.register(derive_composite("ods.fma_reg", g, reg))
        ps = port_summary(reg.get("arith.extsi").schema, "in")
        self.assertIn("width<out", ps.relations)
        self.assertIn("container_eq:out", ps.relations)
        self.assertEqual(connectable(reg.get("arith.addi").schema, "result", reg.get("arith.addf").schema, "lhs").status, "reject")
        self.assertEqual(connectable(reg.get("arith.addi").schema, "result", reg.get("ods.fma_reg").schema, "a").status, "accept")
        self.assertEqual(type_connectable(parse_type("f32"), reg.get("arith.addf").schema, "lhs").status, "accept")
        self.assertEqual(type_connectable(parse_type("i32"), reg.get("arith.addf").schema, "lhs").status, "reject")
        hits = suggest_ops(reg, parse_type("i32"), pure_only=True, include_unknown=False)
        hit_ops = {op for op, _, _ in hits}
        self.assertIn("arith.addi", hit_ops)
        self.assertIn("ods.fma_reg", hit_ops)
        self.assertNotIn("arith.addf", hit_ops)
        spec = ai_spec(reg.get("ods.fma_reg").schema)
        self.assertEqual(spec["op"], "ods.fma_reg")
        self.assertIn("Pure", spec["traits"])

        print(f"\nODS Differential checked: {checked} arith + {cast_checked} cast = {checked + cast_checked} cases (0 false accept, 0 false reject)")
        print("ODS Import Ledgers:")
        for dia, info in ledgers.items():
            print(" ", info)


if __name__ == "__main__":
    unittest.main()
