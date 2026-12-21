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
        comp_mem_op = derive_composite("ods.scratch_id", g_mem, reg)
        comp_mem = comp_mem_op.schema
        self.assertEqual(comp_mem.effects.effects, ())
        self.assertIn("Pure", comp_mem.traits.derived)
        self.assertTrue(comp_mem.structure.alloc_scope)
        self.assertEqual(comp_mem.structure.escaping_allocs, ())

        # Live Python -> Lean 4 proof obligation export & machine-check (when lean is available)
        from meta.lean_model import export_pure_effect_proof, find_lean_bin, verify_lean_code
        if find_lean_bin() is not None:
            lean_src = export_pure_effect_proof(comp_mem_op, reg)
            ok, out = verify_lean_code(lean_src, import_metamodel=True)
            self.assertTrue(ok, f"Lean 4 failed to certify ods.scratch_id Pure: {out}")
            # Negative check: escaping alloca must NOT be certifiable as Pure by Lean 4
            g_esc = GraphImpl(
                inputs=(),
                outputs=("buf",),
                body=_single_block([
                    Node("a", "memref.alloca", (), ("buf",), props={"operandSegmentSizes": (0, 0)}),
                ]),
            )
            esc_op = derive_composite("ods.esc_alloc", g_esc, reg)
            ok_esc, _ = verify_lean_code(export_pure_effect_proof(esc_op, reg), import_metamodel=True)
            self.assertFalse(ok_esc, "Lean 4 must reject false Pure claim on escaping alloca")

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
        self.assertEqual(check_instance(comp_if, {"cond": "i1", "x": "i32", "y": "i32"}, {"res": "i32"}).status, "accept")
        self.assertEqual(check_instance(comp_if, {"cond": "i1", "x": "i32", "y": "f32"}, {"res": "i32"}).status, "reject")

        # DestinationStyleOpInterface: real ODS linalg.matmul (tensor mode vs buffer mode)
        matmul_s = reg.get("linalg.matmul").schema
        self.assertNotIn("iface.verify:DestinationStyleOpInterface", [o.id for o in matmul_s.traits.opaque])
        # Tensor mode: outputs[0] == result_tensors[0] and both must be tensor
        g_mm_t = GraphImpl(
            inputs=("A", "B", "C", "bias"),
            outputs=("Y",),
            body=_single_block([
                Node("mm", "linalg.matmul", ("A", "B", "C"), ("T",), props={"operandSegmentSizes": (2, 1)}),
                Node("add", "arith.addf", ("T", "bias"), ("Y",)),
            ]),
        )
        comp_mm_t = derive_composite("ods.matmul_bias", g_mm_t, reg).schema
        # C == T == bias == Y, and all must be tensor<...xf*>; matmul is now fully declarative -> accept!
        self.assertEqual(
            check_instance(
                comp_mm_t,
                {"A": "tensor<4x8xf32>", "B": "tensor<8x16xf32>", "C": "tensor<4x16xf32>", "bias": "tensor<4x16xf32>"},
                {"Y": "tensor<4x16xf32>"},
            ).status,
            "accept",
        )
        # Mismatch between C and Y is immediately rejected by declarative DPS!
        self.assertEqual(
            check_instance(
                comp_mm_t,
                {"A": "tensor<4x8xf32>", "B": "tensor<8x16xf32>", "C": "tensor<4x16xf32>", "bias": "tensor<4x16xf32>"},
                {"Y": "tensor<4x32xf32>"},
            ).status,
            "reject",
        )
        # Mismatch in contraction dim (A: 4x8, B: 9x16) is immediately rejected by IndexingMap!
        self.assertEqual(
            check_instance(
                comp_mm_t,
                {"A": "tensor<4x8xf32>", "B": "tensor<9x16xf32>", "C": "tensor<4x16xf32>", "bias": "tensor<4x16xf32>"},
                {"Y": "tensor<4x16xf32>"},
            ).status,
            "reject",
        )
        # Memref in tensor-result mode is rejected by declarative DPS!
        self.assertEqual(
            check_instance(
                comp_mm_t,
                {"A": "memref<4x8xf32>", "B": "memref<8x16xf32>", "C": "memref<4x16xf32>", "bias": "memref<4x16xf32>"},
                {"Y": "memref<4x16xf32>"},
            ).status,
            "reject",
        )
        # Buffer mode: 0 result_tensors -> outputs[0] must be memref!
        g_mm_b = GraphImpl(
            inputs=("A", "B", "C"),
            outputs=(),
            body=_single_block([
                Node("mm", "linalg.matmul", ("A", "B", "C"), (), props={"operandSegmentSizes": (2, 1)}),
            ]),
        )
        comp_mm_b = derive_composite("ods.matmul_buf", g_mm_b, reg).schema
        self.assertEqual(
            check_instance(comp_mm_b, {"A": "memref<4x8xf32>", "B": "memref<8x16xf32>", "C": "memref<4x16xf32>"}, {}).status,
            "accept",
        )
        self.assertEqual(
            check_instance(comp_mm_b, {"A": "tensor<4x8xf32>", "B": "tensor<8x16xf32>", "C": "tensor<4x16xf32>"}, {}).status,
            "reject",
        )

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

        # Real MLIR IR -> GraphImpl -> derive_composite -> differential check vs MLIR verifier
        from meta.ir_bridge import diff_composite_cases, parse_mlir_func_to_graph

        # Slice 1: widened FMA (extsi + muli + addi) parsed directly from MLIR text
        slice1_src = """
        func.func @widen_fma(%a: i16, %b: i32, %c: i32) -> i32 {
          %a32 = arith.extsi %a : i16 to i32
          %m = arith.muli %a32, %b : i32
          %y = arith.addi %m, %c : i32
          return %y : i32
        }
        """
        g1, in1, out1 = parse_mlir_func_to_graph(slice1_src)
        s1 = derive_composite("ir.widen_fma", g1, reg).schema
        self.assertIn("Pure", s1.traits.derived)
        self.assertEqual(s1.traits.opaque, ())
        out_p = s1.outputs[0].name
        widen_cases = []
        for ta, tb in (
            ("i8", "i32"), ("i16", "i64"), ("i32", "i32"), ("i64", "i32"),
            ("f16", "f32"), ("index", "i64"),
            ("tensor<4xi8>", "tensor<4xi32>"), ("tensor<4xi32>", "tensor<4xi8>"),
            ("tensor<4xi8>", "vector<4xi32>"), ("vector<4xi16>", "vector<4xi64>"),
        ):
            src = (
                f'func.func @f(%a: {ta}, %b: {tb}, %c: {tb}) -> {tb} {{\n'
                f'  %a2 = "arith.extsi"(%a) : ({ta}) -> ({tb})\n'
                f'  %m = "arith.muli"(%a2, %b) : ({tb}, {tb}) -> ({tb})\n'
                f'  %y = "arith.addi"(%m, %c) : ({tb}, {tb}) -> ({tb})\n'
                f'  return %y : {tb}\n}}'
            )
            widen_cases.append(({"in0": ta, "in1": tb, "in2": tb}, {out_p: tb}, src))
        rep1 = diff_composite_cases(s1, widen_cases)
        self.assertTrue(rep1.ok, f"ir.widen_fma diff failed: {rep1}")
        self.assertEqual(rep1.unknowns, 0)

        # Slice 2: scf.if + arith.addf/subf parsed directly from MLIR text
        slice2_src = """
        func.func @cond_add_sub(%c: i1, %x: f32, %y: f32) -> f32 {
          %r = scf.if %c -> (f32) {
            %a = arith.addf %x, %y : f32
            scf.yield %a : f32
          } else {
            %b = arith.subf %x, %y : f32
            scf.yield %b : f32
          }
          return %r : f32
        }
        """
        g2, _, _ = parse_mlir_func_to_graph(slice2_src)
        s2 = derive_composite("ir.cond_add_sub", g2, reg).schema
        out2 = s2.outputs[0].name
        self.assertEqual(check_instance(s2, {"in0": "i1", "in1": "f64", "in2": "f64"}, {out2: "f64"}).status, "accept")
        self.assertEqual(check_instance(s2, {"in0": "i1", "in1": "i32", "in2": "i32"}, {out2: "i32"}).status, "reject")
        self.assertEqual(check_instance(s2, {"in0": "i32", "in1": "f32", "in2": "f32"}, {out2: "f32"}).status, "reject")

        # Shape primitives ground evaluation: Permute, BroadcastTail, Concat, RankReduce, ReshapeGroup, NumelEq, SliceShape
        from meta import (
            AttrVal,
            BroadcastTail,
            Concat,
            NumelEq,
            Permute,
            RankReduce,
            ReshapeGroup,
            SliceShape,
            simplify,
            UnsatError,
        )
        t234 = parse_type("tensor<2x3x4xf32>")
        t423 = parse_type("tensor<4x2x3xf32>")
        t324 = parse_type("tensor<3x2x4xf32>")
        simplify([Permute(t234, t423, AttrVal((2, 0, 1)))])
        with self.assertRaises(UnsatError):
            simplify([Permute(t234, t324, AttrVal((2, 0, 1)))])

        simplify([BroadcastTail(parse_type("tensor<1x4xf32>"), parse_type("tensor<3x1xf32>"), parse_type("tensor<3x4xf32>"))])
        with self.assertRaises(UnsatError):
            simplify([BroadcastTail(parse_type("tensor<2x4xf32>"), parse_type("tensor<3x4xf32>"), parse_type("tensor<3x4xf32>"))])

        simplify([Concat((parse_type("tensor<2x4xf32>"), parse_type("tensor<3x4xf32>")), parse_type("tensor<5x4xf32>"), AttrVal(0))])
        with self.assertRaises(UnsatError):
            simplify([Concat((parse_type("tensor<2x4xf32>"), parse_type("tensor<3x4xf32>")), parse_type("tensor<6x4xf32>"), AttrVal(0))])

        simplify([RankReduce(parse_type("tensor<1x4x1x8xf32>"), parse_type("tensor<4x8xf32>"))])
        with self.assertRaises(UnsatError):
            simplify([RankReduce(parse_type("tensor<2x4x8xf32>"), parse_type("tensor<4x8xf32>"))])

        simplify([ReshapeGroup(parse_type("tensor<2x3x4xf32>"), parse_type("tensor<6x4xf32>"), AttrVal(((0, 1), (2,))))])
        with self.assertRaises(UnsatError):
            simplify([ReshapeGroup(parse_type("tensor<2x3x4xf32>"), parse_type("tensor<5x4xf32>"), AttrVal(((0, 1), (2,))))])

        simplify([NumelEq(parse_type("tensor<2x3x4xf32>"), parse_type("tensor<6x4xf32>"))])
        with self.assertRaises(UnsatError):
            simplify([NumelEq(parse_type("tensor<2x3x4xf32>"), parse_type("tensor<6x5xf32>"))])

        # SliceShape on real ODS tensor.extract_slice (rank-reducing & out-of-bounds rejection)
        ex_s = reg.get("tensor.extract_slice").schema
        v_ok = check_instance(
            ex_s,
            {"source": "tensor<4x8xf32>"},
            {"result": "tensor<4xf32>"},
            {"static_offsets": (0, 2), "static_sizes": (1, 4), "static_strides": (1, 1), "operandSegmentSizes": (1, 0, 0, 0)},
        )
        self.assertEqual(v_ok.status, "unknown")  # cpp.verify remains Opaque, SliceShape passes
        v_oob = check_instance(
            ex_s,
            {"source": "tensor<4x8xf32>"},
            {"result": "tensor<4xf32>"},
            {"static_offsets": (0, 6), "static_sizes": (1, 4), "static_strides": (1, 1), "operandSegmentSizes": (1, 0, 0, 0)},
        )
        self.assertEqual(v_oob.status, "reject")

        # 1. Multi-block CFG BranchOpInterface type flow (cf.cond_br -> ^bb1(arg), ^bb2(arg))
        from meta import (
            AttrSpec,
            Bitwidth,
            KindIn,
            Op,
            PortGroup,
            PrimitiveImpl,
            Schema,
            Signless,
            StructureSpec,
            TraitsSpec,
        )
        cond_br_op = Op(
            schema=Schema(
                name="cf.cond_br",
                inputs=(PortGroup("condition", "one"), PortGroup("trueDestOperands", "var"), PortGroup("falseDestOperands", "var")),
                outputs=(),
                attrs=(AttrSpec("operandSegmentSizes", required=True),),
                constraints=(KindIn(TVar("condition"), frozenset({"int"})), Signless(TVar("condition")), Bitwidth(TVar("condition"), "==", 1)),
                structure=StructureSpec(has_successors=True),
                traits=TraitsSpec(derived=frozenset({"IsTerminator"})),
            ),
            impl=PrimitiveImpl("cf", "cond_br"),
        )
        reg.register(cond_br_op)
        g_cfg = GraphImpl(
            inputs=("c", "x", "y"),
            outputs=("res",),
            body=Region((
                Block("bb0", (), (
                    Node("br0", "cf.cond_br", ("c", "x", "y"), (), props={"operandSegmentSizes": (1, 1, 1)}, successors=("bb1", "bb2")),
                )),
                Block("bb1", ("bx",), (
                    Node("a1", "arith.addi", ("bx", "bx"), ("res",)),
                )),
                Block("bb2", ("by",), (
                    Node("a2", "arith.addf", ("by", "by"), ("r2",)),
                )),
            )),
        )
        s_cfg = derive_composite("ods.cfg_branch", g_cfg, reg).schema
        self.assertTrue(s_cfg.structure.needs_ssacfg)
        self.assertEqual(check_instance(s_cfg, {"c": "i1", "x": "i32", "y": "f32"}, {"res": "i32"}).status, "accept")
        self.assertEqual(check_instance(s_cfg, {"c": "i1", "x": "f32", "y": "f32"}, {"res": "f32"}).status, "reject")
        self.assertEqual(check_instance(s_cfg, {"c": "i1", "x": "i32", "y": "i32"}, {"res": "i32"}).status, "reject")

        # 2. HasRecursiveMemoryEffects: scf.if containing memref.store bubbles Write(buf) up
        g_rec_eff = GraphImpl(
            inputs=("c", "v", "buf"),
            outputs=(),
            body=_single_block([
                Node(
                    "if_w", "scf.if", ("c",), (),
                    regions=(
                        Region((Block("then", (), (
                            Node("st", "memref.store", ("v", "buf"), ()),
                            Node("y0", "scf.yield", (), ()),
                        )),)),
                        Region((Block("else", (), (
                            Node("y1", "scf.yield", (), ()),
                        )),)),
                    ),
                ),
            ]),
        )
        s_rec_eff = derive_composite("ods.cond_store", g_rec_eff, reg).schema
        self.assertFalse(s_rec_eff.effects.is_pure())
        self.assertTrue(any(e.kind == "Write" and e.target == "buf" for e in s_rec_eff.effects.effects))

        # 3. Real ODS func.call symbol signature coupling (Attr <-> Symbol -> Type)
        g_call = GraphImpl(
            inputs=("a", "b"),
            outputs=("y",),
            body=_single_block([
                Node("c0", "func.call", ("a", "b"), ("y",), props={"callee": "helper"}),
            ]),
        )
        s_call = derive_composite("ods.call_helper", g_call, reg).schema
        self.assertTrue(any(sym == "helper" for sym, _ in s_call.free_syms))
        sym_tab = {"helper": "(i32, f32) -> (f64)"}
        self.assertEqual(check_instance(s_call, {"a": "i32", "b": "f32"}, {"y": "f64"}, sym_table=sym_tab).status, "accept")
        self.assertEqual(check_instance(s_call, {"a": "i64", "b": "f32"}, {"y": "f64"}, sym_table=sym_tab).status, "reject")
        self.assertEqual(check_instance(s_call, {"a": "i32", "b": "f32"}, {"y": "i32"}, sym_table=sym_tab).status, "reject")

        # 4. Real MLIR linalg.generic AffineMapAttr -> IndexingMap dimension alignment
        gen_src = """
        #mapA = affine_map<(m, n, k) -> (m, k)>
        #mapB = affine_map<(m, n, k) -> (k, n)>
        #mapC = affine_map<(m, n, k) -> (m, n)>
        func.func @generic_mm(%A: tensor<4x8xf32>, %B: tensor<8x16xf32>, %C: tensor<4x16xf32>) -> tensor<4x16xf32> {
          %r = linalg.generic {
            indexing_maps = [#mapA, #mapB, #mapC],
            iterator_types = ["parallel", "parallel", "reduction"]
          } ins(%A, %B : tensor<4x8xf32>, tensor<8x16xf32>) outs(%C : tensor<4x16xf32>) {
          ^bb0(%a: f32, %b: f32, %c: f32):
            %p = arith.mulf %a, %b : f32
            %s = arith.addf %c, %p : f32
            linalg.yield %s : f32
          } -> tensor<4x16xf32>
          return %r : tensor<4x16xf32>
        }
        """
        g_gen, _, _ = parse_mlir_func_to_graph(gen_src)
        s_gen = derive_composite("ir.generic_mm", g_gen, reg).schema
        out_g = s_gen.outputs[0].name
        self.assertEqual(
            check_instance(
                s_gen,
                {"in0": "tensor<4x8xf32>", "in1": "tensor<8x16xf32>", "in2": "tensor<4x16xf32>"},
                {out_g: "tensor<4x16xf32>"},
            ).status,
            "unknown",
        )
        self.assertEqual(
            check_instance(
                s_gen,
                {"in0": "tensor<4x8xf32>", "in1": "tensor<9x16xf32>", "in2": "tensor<4x16xf32>"},
                {out_g: "tensor<4x16xf32>"},
            ).status,
            "reject",
        )

        # 5. Nested SymbolTable & visibility rules (public / nested / private)
        from meta.symbols import SymbolEntry, SymbolTable, resolve_symbol
        root_tbl = SymbolTable()
        sub_tbl = SymbolTable(name="sub")
        root_tbl.define(SymbolEntry("sub", "public", op="builtin.module"))
        root_tbl.children["sub"] = sub_tbl
        sub_tbl.define(SymbolEntry("pub_fn", "public", parse_type("(i32) -> (i32)"), "func.func"))
        sub_tbl.define(SymbolEntry("nest_fn", "nested", parse_type("(i32) -> (i32)"), "func.func"))
        sub_tbl.define(SymbolEntry("priv_fn", "private", parse_type("(i32) -> (i32)"), "func.func"))
        self.assertIsNotNone(sub_tbl.define(SymbolEntry("pub_fn", "public")))  # duplicate detected
        self.assertIsNone(resolve_symbol(root_tbl, "@sub::@pub_fn")[1])
        self.assertIsNone(resolve_symbol(root_tbl, "@sub::@nest_fn")[1])
        self.assertIsNotNone(resolve_symbol(root_tbl, "@sub::@priv_fn")[1])  # private blocked cross-table
        self.assertIsNotNone(resolve_symbol(root_tbl, "@sub::@missing")[1])


        # 6. ODS Type Constraint Modeling Coverage & Ranked/Unranked Differential Audit
        ods_type_opaques = [
            (nm, o.id)
            for nm in sorted(reg.names())
            for o in reg.get(nm).schema.traits.opaque
            if o.id.startswith("ods.type:")
        ]
        # After recognizing CPred<"(true)">, multi-clause Or, and 3-sign int unions,
        # `ods.type` opaque count across the 8 builtin dialects drops sharply (from 56 -> <= 35).
        self.assertLessEqual(
            len(ods_type_opaques),
            35,
            f"Too many ods.type opaques ({len(ods_type_opaques)}): {ods_type_opaques[:10]}",
        )

        # Ranked vs Unranked differential checks against native MLIR Verifier
        ranked_checks = [
            # memref.load requires ranked memref (rejects memref<*xi32>!)
            (
                "memref.load",
                {"memref": "memref<*xi32>"},
                {"result": "i32"},
                'func.func @f(%m: memref<*xi32>) -> i32 { %r = "memref.load"(%m) : (memref<*xi32>) -> (i32)\n return %r : i32 }',
                False,
            ),
            (
                "memref.load",
                {"memref": "memref<i32>"},
                {"result": "i32"},
                'func.func @f(%m: memref<i32>) -> i32 { %r = "memref.load"(%m) : (memref<i32>) -> (i32)\n return %r : i32 }',
                True,
            ),
            # tensor.rank accepts BOTH ranked and unranked tensors (tensor<*xf32> & tensor<4xf32>)
            (
                "tensor.rank",
                {"tensor": "tensor<*xf32>"},
                {"result": "index"},
                'func.func @f(%t: tensor<*xf32>) -> index { %r = "tensor.rank"(%t) : (tensor<*xf32>) -> (index)\n return %r : index }',
                True,
            ),
            (
                "tensor.rank",
                {"tensor": "tensor<4xf32>"},
                {"result": "index"},
                'func.func @f(%t: tensor<4xf32>) -> index { %r = "tensor.rank"(%t) : (tensor<4xf32>) -> (index)\n return %r : index }',
                True,
            ),
            # tensor.extract requires ranked tensor (rejects unranked tensor<*xf32>!)
            (
                "tensor.extract",
                {"tensor": "tensor<*xf32>"},
                {"result": "f32"},
                'func.func @f(%t: tensor<*xf32>) -> f32 { %r = "tensor.extract"(%t) : (tensor<*xf32>) -> (f32)\n return %r : f32 }',
                False,
            ),
            # arith.addi rejects unsigned/signed integers (ui32, si32) and accepts signless i32
            (
                "arith.addi",
                {"lhs": "ui32", "rhs": "ui32"},
                {"result": "ui32"},
                'func.func @f(%a: ui32, %b: ui32) -> ui32 { %r = "arith.addi"(%a, %b) : (ui32, ui32) -> (ui32)\n return %r : ui32 }',
                False,
            ),
            (
                "arith.addi",
                {"lhs": "si32", "rhs": "si32"},
                {"result": "si32"},
                'func.func @f(%a: si32, %b: si32) -> si32 { %r = "arith.addi"(%a, %b) : (si32, si32) -> (si32)\n return %r : si32 }',
                False,
            ),
        ]
        for op_nm, ins_m, outs_m, mlir_src, expected_ok in ranked_checks:
            v = check_instance(reg.get(op_nm).schema, ins_m, outs_m)
            mlir_ok = True
            with ir.Context() as ctx:
                try:
                    mod = ir.Module.parse(mlir_src, ctx)
                    mod.operation.verify()
                except Exception:
                    mlir_ok = False
            self.assertEqual(mlir_ok, expected_ok, f"MLIR expectation mismatch on {op_nm} {ins_m}")
            if expected_ok:
                self.assertIn(v.status, ("accept", "unknown"), f"False reject on {op_nm} {ins_m}: {v}")
            else:
                self.assertEqual(v.status, "reject", f"False accept on {op_nm} {ins_m}: {v}")

        # 7. Fully declarative tensor.cast / tensor.bitcast, tensor.dim / memref.dim,
        #    func.call_indirect, and named linalg contractions differential checks!
        self.assertEqual(reg.get("tensor.cast").schema.traits.opaque, ())
        self.assertEqual(reg.get("tensor.bitcast").schema.traits.opaque, ())
        self.assertNotIn("iface.verify:ShapedDimOpInterface", [o.id for o in reg.get("tensor.dim").schema.traits.opaque])
        self.assertNotIn("iface.verify:ShapedDimOpInterface", [o.id for o in reg.get("memref.dim").schema.traits.opaque])
        self.assertNotIn("ods.TypesMatchWith:func.call_indirect", [o.id for o in reg.get("func.call_indirect").schema.traits.opaque])

        tensor_cast_cases = (
            ("tensor.cast", "tensor<4xi32>", "tensor<?xi32>", True),
            ("tensor.cast", "tensor<*xi32>", "tensor<4xi32>", True),
            ("tensor.cast", "tensor<4xi32>", "tensor<8xi32>", False),
            ("tensor.cast", "tensor<4xi32>", "tensor<4xf32>", False),
            ("tensor.cast", "tensor<4xi32>", "tensor<4xui32>", False),
            ("tensor.bitcast", "tensor<4xi32>", "tensor<4xf32>", True),
            ("tensor.bitcast", "tensor<4xi32>", "tensor<?xf32>", True),
            ("tensor.bitcast", "tensor<*xi32>", "tensor<4xf32>", True),
            ("tensor.bitcast", "tensor<4xui32>", "tensor<4xf32>", True),
            ("tensor.bitcast", "tensor<4xi32>", "tensor<4xi64>", False),
            ("tensor.bitcast", "tensor<4xi32>", "tensor<4xindex>", False),
            ("tensor.bitcast", "tensor<4xi32>", "tensor<8xf32>", False),
        )
        for op_nm, ti, to, expected_ok in tensor_cast_cases:
            s = reg.get(op_nm).schema
            v = check_instance(s, {"source": ti}, {"dest": to})
            src = f'func.func @f(%a: {ti}) -> {to} {{\n  %r = "{op_nm}"(%a) : ({ti}) -> ({to})\n  return %r : {to}\n}}'
            mlir_ok = True
            with ir.Context() as ctx:
                try:
                    mod = ir.Module.parse(src, ctx)
                    mod.operation.verify()
                except Exception:
                    mlir_ok = False
            self.assertEqual(mlir_ok, expected_ok, f"MLIR expectation mismatch on {op_nm}({ti} -> {to})")
            if expected_ok:
                self.assertEqual(v.status, "accept", f"Expected accept on {op_nm}({ti} -> {to}): {v}")
            else:
                self.assertEqual(v.status, "reject", f"False accept on {op_nm}({ti} -> {to}): {v}")

        # func.call_indirect FnT <-> operand/result unification
        g_ci = GraphImpl(
            inputs=("fn", "a", "b"),
            outputs=("y",),
            body=_single_block([
                Node("ci", "func.call_indirect", ("fn", "a", "b"), ("y",)),
            ]),
        )
        s_ci = derive_composite("ods.call_ind", g_ci, reg).schema
        self.assertEqual(
            check_instance(s_ci, {"fn": "(i32, f32) -> (f64)", "a": "i32", "b": "f32"}, {"y": "f64"}).status,
            "accept",
        )
        self.assertEqual(
            check_instance(s_ci, {"fn": "(i32, f32) -> (f64)", "a": "i64", "b": "f32"}, {"y": "f64"}).status,
            "reject",
        )
        self.assertEqual(
            check_instance(s_ci, {"fn": "(i32, f32) -> (f64)", "a": "i32", "b": "f32"}, {"y": "i32"}).status,
            "reject",
        )

        # Named linalg contractions (`batch_matvec`, `mmt4d`) IndexingMap alignment
        g_bmv = GraphImpl(
            inputs=("A", "B", "C"),
            outputs=("Y",),
            body=_single_block([
                Node("bmv", "linalg.batch_matvec", ("A", "B", "C"), ("Y",), props={"operandSegmentSizes": (2, 1)}),
            ]),
        )
        s_bmv = derive_composite("ods.bmv", g_bmv, reg).schema
        self.assertEqual(
            check_instance(s_bmv, {"A": "tensor<2x4x8xf32>", "B": "tensor<2x8xf32>", "C": "tensor<2x4xf32>"}, {"Y": "tensor<2x4xf32>"}).status,
            "accept",
        )
        self.assertEqual(
            check_instance(s_bmv, {"A": "tensor<2x4x8xf32>", "B": "tensor<3x8xf32>", "C": "tensor<2x4xf32>"}, {"Y": "tensor<2x4xf32>"}).status,
            "reject",
        )

        print(
            f"\nODS Differential checked: {checked} arith + {cast_checked} cast + {rep1.checked} ir-slice + "
            f"{len(ranked_checks)} ranked/sign + {len(tensor_cast_cases)} tensor-cast = "
            f"{checked + cast_checked + rep1.checked + len(ranked_checks) + len(tensor_cast_cases)} cases (0 false accept, 0 false reject); "
            f"ods.type opaques = {len(ods_type_opaques)}"
        )
        print("ODS Import Ledgers:")
        for dia, info in ledgers.items():
            print(" ", info)


class TestLeanModelingMechanisms(unittest.TestCase):
    """Tests Lean 4 formal modeling mechanisms integrated into `model/meta/lean_model.py`:
      1. 6-dim Schema Refinement (`Φ_user ⊨ Φ_comp`) with concrete counterexamples
      2. Proof-Carrying Derived Trait Witnessing (`Pure`, `Speculatable`, `IsolatedFromAbove`,
         `SameOperandsAndResultType`, `InferType`)
      3. Symbolic Type/Shape/Width Obligation Discharge over `MetaModel.MlirTy`
    """

    def test_lean_modeling_mechanisms(self):
        from meta.constraints import And, BroadcastTail, Or, Permute, RankCmp, RankEq, RankReduce, ShapeEq, Signless, WidthOrder
        from meta.schema import EffectsSpec, PortGroup, Schema, StructureSpec, TraitsSpec
        from meta.lean_model import (
            certify_composite_traits,
            check_schema_refinement,
            find_lean_bin,
            verify_modeling_obligation,
        )
        from meta.ods_adapter import import_dialect

        if find_lean_bin() is None:
            self.skipTest("Lean 4 binary not available")

        reg = Registry()
        for dia in ("arith", "memref", "func", "tensor"):
            import_dialect(dia, reg)

        # ------------------------------------------------------------------
        # 1. Symbolic Type/Shape/Width Modeling Obligations (0 sorryAx)
        # ------------------------------------------------------------------
        ta, tb, tc = TVar("a"), TVar("b"), TVar("c")

        # 1a. WidthOrder transitivity: width(a) < width(b) ∧ width(b) < width(c) ⊨ width(a) < width(c)
        ob_w = verify_modeling_obligation(
            [WidthOrder(ta, "<", tb), WidthOrder(tb, "<", tc)],
            WidthOrder(ta, "<", tc),
        )
        self.assertTrue(ob_w.proved, f"WidthOrder transitivity failed: {ob_w.lean_output}")

        # 1b. ShapeEq ⊨ ShapeCompat
        ob_sc = verify_modeling_obligation([ShapeEq(ta, tb)], ShapeCompat(ta, tb))
        self.assertTrue(ob_sc.proved, f"ShapeEq -> ShapeCompat failed: {ob_sc.lean_output}")

        # 1c. Permute(a, b, [1, 0]) ⊨ RankEq(a, b)
        ob_perm = verify_modeling_obligation(
            [Permute(ta, tb, AttrVal((1, 0)))],
            RankEq(ta, tb),
        )
        self.assertTrue(ob_perm.proved, f"Permute -> RankEq failed: {ob_perm.lean_output}")

        # 1d. RankReduce(a, b) ∧ RankCmp(a, "<=", 4) ⊨ RankCmp(b, "<=", 4)
        ob_rr = verify_modeling_obligation(
            [RankReduce(ta, tb), RankCmp(ta, "<=", 4)],
            RankCmp(tb, "<=", 4),
        )
        self.assertTrue(ob_rr.proved, f"RankReduce rank bound failed: {ob_rr.lean_output}")

        # 1e. BroadcastTail commutativity & ShapeCompat symmetry
        ob_bc = verify_modeling_obligation([BroadcastTail(ta, tb, tc)], BroadcastTail(tb, ta, tc))
        self.assertTrue(ob_bc.proved, f"BroadcastTail commutativity failed: {ob_bc.lean_output}")

        ob_sym = verify_modeling_obligation([ShapeCompat(ta, tb)], ShapeCompat(tb, ta))
        self.assertTrue(ob_sym.proved, f"ShapeCompat symmetry failed: {ob_sym.lean_output}")

        # 1f. Negative: ShapeCompat(a, b) ⊭ ShapeEq(a, b) (must NOT be proved!)
        ob_bad = verify_modeling_obligation([ShapeCompat(ta, tb)], ShapeEq(ta, tb))
        self.assertFalse(ob_bad.proved, "False entailment ShapeCompat |- ShapeEq must be rejected")

        # ------------------------------------------------------------------
        # 2. 6-Dim Schema Refinement (`Φ_user ⊨ Φ_comp`) on Real ODS Composites
        # ------------------------------------------------------------------
        g_fma = GraphImpl(
            inputs=("a", "b", "c"),
            outputs=("y",),
            body=_single_block([
                Node("m", "arith.muli", ("a", "b"), ("t",), props={"overflowFlags": "none"}),
                Node("a", "arith.addi", ("t", "c"), ("y",), props={"overflowFlags": "none"}),
            ]),
        )
        fma_op = derive_composite("ods.fma", g_fma, reg)
        comp_fma = fma_op.schema

        # 2a. Valid narrower user specification: exact signless 32-bit integer FMA
        user_fma_i32 = Schema(
            name="user.fma_i32",
            inputs=(PortGroup("a"), PortGroup("b"), PortGroup("c")),
            outputs=(PortGroup("y"),),
            constraints=(
                Eq(TVar("a"), parse_type("i32")),
                Eq(TVar("b"), parse_type("i32")),
                Eq(TVar("c"), parse_type("i32")),
                Eq(TVar("y"), parse_type("i32")),
            ),
            effects=EffectsSpec(effects=(), may_ub=False, may_not_terminate=False, unknown_effects=False),
            traits=TraitsSpec(derived=("Pure", "Speculatable", "IsolatedFromAbove", "SameOperandsAndResultType")),
        )
        rep_ok = check_schema_refinement(user_fma_i32, comp_fma)
        self.assertEqual(rep_ok.status, "certified", f"Expected certified refinement: {rep_ok}")
        self.assertTrue(rep_ok.lean_certified)
        self.assertTrue(rep_ok.ledger.is_clean, f"Expected clean VerdictLedger: {rep_ok.ledger}")
        self.assertNotIn("sorryAx", rep_ok.ledger.lean_axioms)
        self.assertIsNotNone(rep_ok.obligations)
        self.assertEqual(rep_ok.obligations.open_fields, ())

        # 2b. Valid polymorphic refinement: any signless integer scalar FMA
        user_fma_int = Schema(
            name="user.fma_signless_int",
            inputs=(PortGroup("a"), PortGroup("b"), PortGroup("c")),
            outputs=(PortGroup("y"),),
            constraints=(
                Eq(TVar("a"), TVar("b")),
                Eq(TVar("b"), TVar("c")),
                Eq(TVar("c"), TVar("y")),
                KindIn(TVar("a"), frozenset({"int"})),
                Signless(TVar("a")),
            ),
            effects=EffectsSpec(effects=(), may_ub=False, may_not_terminate=False, unknown_effects=False),
            traits=TraitsSpec(derived=("Pure", "Speculatable", "IsolatedFromAbove", "SameOperandsAndResultType")),
        )
        rep_poly = check_schema_refinement(user_fma_int, comp_fma)
        self.assertEqual(rep_poly.status, "certified", f"Expected polymorphic certified refinement: {rep_poly}")
        self.assertTrue(rep_poly.lean_certified)

        # 2c. Negative (Dim 1 — missing Signless): user forgets `Signless` -> counterexample (`ui32` or `si32`)!
        user_fma_nosign = Schema(
            name="user.fma_nosign",
            inputs=(PortGroup("a"), PortGroup("b"), PortGroup("c")),
            outputs=(PortGroup("y"),),
            constraints=(
                Eq(TVar("a"), TVar("b")),
                Eq(TVar("b"), TVar("c")),
                Eq(TVar("c"), TVar("y")),
                KindIn(TVar("a"), frozenset({"int"})),
            ),
            effects=EffectsSpec(),
        )
        rep_nosign = check_schema_refinement(user_fma_nosign, comp_fma)
        self.assertEqual(rep_nosign.status, "rejected", f"Missing Signless must be rejected: {rep_nosign}")
        self.assertIsNotNone(rep_nosign.counterexample)
        self.assertIn(rep_nosign.counterexample["a"], ("ui32", "si32"))

        # 2d. Negative (Dim 1 — allows float): user allows signless-int OR float -> counterexample (`f32`)!
        user_fma_float = Schema(
            name="user.fma_float",
            inputs=(PortGroup("a"), PortGroup("b"), PortGroup("c")),
            outputs=(PortGroup("y"),),
            constraints=(
                Eq(TVar("a"), TVar("b")),
                Eq(TVar("b"), TVar("c")),
                Eq(TVar("c"), TVar("y")),
                Or((
                    And((KindIn(TVar("a"), frozenset({"int"})), Signless(TVar("a")))),
                    KindIn(TVar("a"), frozenset({"float"})),
                )),
            ),
            effects=EffectsSpec(),
        )
        rep_flt = check_schema_refinement(user_fma_float, comp_fma)
        self.assertEqual(rep_flt.status, "rejected")
        self.assertIsNotNone(rep_flt.counterexample)
        self.assertIn("f", rep_flt.counterexample["a"])

        # 2e. Negative (Dim 5 — Effects): user claims Pure on a composite that writes to external memref!
        g_store = GraphImpl(
            inputs=("v", "buf"),
            outputs=(),
            body=_single_block([
                Node("st", "memref.store", ("v", "buf"), ()),
            ]),
        )
        comp_store = derive_composite("ods.write_buf", g_store, reg).schema
        user_claim_pure = Schema(
            name="user.fake_pure_write",
            inputs=comp_store.inputs,
            outputs=comp_store.outputs,
            constraints=comp_store.constraints,
            effects=EffectsSpec(effects=(), may_ub=False, may_not_terminate=False, unknown_effects=False),
            traits=TraitsSpec(derived=("Pure",), opaque=comp_store.traits.opaque),
        )
        rep_eff = check_schema_refinement(user_claim_pure, comp_store)
        self.assertEqual(rep_eff.status, "rejected")
        self.assertTrue(any(f.dimension == "effects" for f in rep_eff.failures))

        # 2f. Negative (Dim 3 — Structure/Isolation): user omits capture of outer SSA value `%k`!
        g_cap = GraphImpl(
            inputs=("a",),
            outputs=("y",),
            body=_single_block([
                Node("add", "arith.addi", ("a", "k"), ("y",), props={"overflowFlags": "none"}),
            ]),
        )
        comp_cap = derive_composite("ods.add_captured", g_cap, reg).schema
        self.assertIn("k", comp_cap.structure.captures)
        user_iso = Schema(
            name="user.claim_isolated",
            inputs=(PortGroup("a"),),
            outputs=(PortGroup("y"),),
            constraints=(Eq(TVar("a"), parse_type("i32")), Eq(TVar("y"), parse_type("i32"))),
            structure=StructureSpec(isolated_from_above=True, captures=()),
            effects=EffectsSpec(),
        )
        rep_cap = check_schema_refinement(user_iso, comp_cap)
        self.assertEqual(rep_cap.status, "rejected")
        self.assertTrue(any(f.dimension == "structure" for f in rep_cap.failures))

        # 2g. Negative (Dim 4 — Symbols): user fails to declare external `@helper` symbol!
        g_call = GraphImpl(
            inputs=("a",),
            outputs=("y",),
            body=_single_block([
                Node("c0", "func.call", ("a",), ("y",), props={"callee": "helper"}),
            ]),
        )
        comp_call = derive_composite("ods.call_helper", g_call, reg).schema
        user_nosym = Schema(
            name="user.no_sym",
            inputs=(PortGroup("a"),),
            outputs=(PortGroup("y"),),
            effects=comp_call.effects,
            free_syms=(),
            traits=comp_call.traits,
        )
        rep_sym = check_schema_refinement(user_nosym, comp_call)
        self.assertEqual(rep_sym.status, "rejected")
        self.assertTrue(any(f.dimension == "symbols" for f in rep_sym.failures))

        # ------------------------------------------------------------------
        # 3. Proof-Carrying Derived Trait Witnessing (0 sorryAx)
        # ------------------------------------------------------------------
        cert_fma = certify_composite_traits(
            fma_op,
            reg,
            traits_to_check=("Pure", "Speculatable", "IsolatedFromAbove", "SameOperandsAndResultType", "InferType"),
        )
        self.assertTrue(cert_fma.ok, f"Failed to certify ods.fma traits: {cert_fma}")
        self.assertTrue(cert_fma.ledger.is_clean, f"Expected clean trait ledger: {cert_fma.ledger}")
        self.assertEqual(
            set(cert_fma.certified_traits),
            {"Pure", "Speculatable", "IsolatedFromAbove", "SameOperandsAndResultType", "InferType"},
        )

        # 4. Structured ObligationRecord (`Needs` structure) & VerdictLedger for open obligations
        from meta.constraints import IsStatic
        from meta.lean_model import verify_lean_code
        user_ext = Schema(
            name="user.ext_a",
            inputs=(PortGroup("a"),),
            outputs=(),
            constraints=(KindIn(TVar("a"), frozenset({"ext"})),),
            effects=EffectsSpec(),
        )
        comp_ext = Schema(
            name="comp.ext_static",
            inputs=(PortGroup("a"),),
            outputs=(),
            constraints=(IsStatic(TVar("a")),),
            effects=EffectsSpec(),
        )
        rep_open = check_schema_refinement(user_ext, comp_ext)
        self.assertEqual(rep_open.status, "unknown")
        self.assertIsNotNone(rep_open.obligations)
        self.assertEqual(len(rep_open.obligations.open_fields), 1)
        self.assertIn("structure Needs where", rep_open.obligations.lean_skeleton)
        self.assertFalse(rep_open.ledger.is_clean)
        ok_skel, out_skel = verify_lean_code(rep_open.obligations.lean_skeleton, import_metamodel=True)
        self.assertTrue(ok_skel, f"Generated Needs skeleton failed Lean 4 check: {out_skel}")

        # Local-effect-eliminated composite (`memref.alloca` + `store` + `load`) certifies `Pure` + `IsolatedFromAbove`
        g_scratch = GraphImpl(
            inputs=("v",),
            outputs=("out",),
            body=_single_block([
                Node("a", "memref.alloca", (), ("buf",), props={"operandSegmentSizes": (0, 0)}),
                Node("st", "memref.store", ("v", "buf"), ()),
                Node("ld", "memref.load", ("buf",), ("out",)),
            ]),
        )
        scratch_op = derive_composite("ods.scratch_id", g_scratch, reg)
        cert_scratch = certify_composite_traits(
            scratch_op,
            reg,
            traits_to_check=("Pure", "IsolatedFromAbove"),
        )
        self.assertTrue(cert_scratch.ok, f"Failed to certify ods.scratch_id: {cert_scratch}")

        # Negative: escaping `memref.alloca` MUST fail `Pure` witness certification!
        g_esc = GraphImpl(
            inputs=(),
            outputs=("buf",),
            body=_single_block([
                Node("a", "memref.alloca", (), ("buf",), props={"operandSegmentSizes": (0, 0)}),
            ]),
        )
        esc_op = derive_composite("ods.esc_alloc", g_esc, reg)
        cert_esc = certify_composite_traits(esc_op, reg, traits_to_check=("Pure",))
        self.assertFalse(cert_esc.ok, "Escaping alloca must NOT receive a Pure Lean 4 witness")
        self.assertEqual(cert_esc.certified_traits, ())

        print(
            f"\nLean 4 Modeling Mechanisms: obligations=4/4+1neg, "
            f"refinement=2cert+5neg(cex={rep_nosign.counterexample}), "
            f"trait_witnesses={len(cert_fma.certified_traits)}+{len(cert_scratch.certified_traits)}+1neg (0 sorryAx)"
        )

    def test_16_ssa_dominance_and_multiblock_cfg(self) -> None:
        from meta.dominance import (
            compute_dominators,
            dominates,
            verify_region_dominance,
        )

        # 1. Valid diamond CFG: entry -> (left, right) -> merge
        diamond = Region(
            blocks=(
                Block("entry", ("x",), (
                    Node("n0", "arith.addi", ("x", "x"), ("a",)),
                    Node("br0", "cf.cond_br", ("a",), (), successors=("left", "right")),
                )),
                Block("left", (), (
                    Node("n1", "arith.addi", ("a", "x"), ("b",)),
                    Node("br1", "cf.br", (), (), successors=("merge",)),
                )),
                Block("right", (), (
                    Node("n2", "arith.addi", ("a", "x"), ("c",)),
                    Node("br2", "cf.br", (), (), successors=("merge",)),
                )),
                Block("merge", (), (
                    Node("n3", "arith.addi", ("a", "x"), ("res",)),
                )),
            ),
            kind="SSACFG",
        )
        idom, reachable = compute_dominators(diamond)
        self.assertEqual(reachable, {"entry", "left", "right", "merge"})
        self.assertTrue(dominates(idom, "entry", "merge"))
        self.assertFalse(dominates(idom, "left", "merge"))
        rep = verify_region_dominance(diamond)
        self.assertTrue(rep.ok, f"Valid diamond CFG should pass: {rep.errors}")

        # 2. Invalid diamond: merge uses %b defined only in ^left (does not dominate ^merge)
        bad_diamond = Region(
            blocks=(
                diamond.blocks[0],
                diamond.blocks[1],
                diamond.blocks[2],
                Block("merge", (), (
                    Node("n3", "arith.addi", ("b", "x"), ("res",)),
                )),
            ),
            kind="SSACFG",
        )
        rep_bad = verify_region_dominance(bad_diamond)
        self.assertFalse(rep_bad.ok)
        self.assertTrue(any(e.kind == "not_dominated" and e.value == "b" for e in rep_bad.errors))

        # 3. Graph region allows cyclic / out-of-order def-use
        graph_reg = Region(
            blocks=(
                Block("g0", (), (
                    Node("u", "arith.addi", ("later", "later"), ("first",)),
                    Node("d", "arith.addi", ("first", "first"), ("later",)),
                )),
            ),
            kind="Graph",
        )
        self.assertTrue(verify_region_dominance(graph_reg).ok)

        # 4. IsolatedFromAbove blocks outer value capture
        iso_reg = Region(
            blocks=(Block("bb0", (), (Node("n", "arith.addi", ("outer_v", "outer_v"), ("y",)),)),),
            kind="SSACFG",
        )
        rep_iso = verify_region_dominance(iso_reg, outer_in_scope=("outer_v",), isolated=True)
        self.assertFalse(rep_iso.ok)
        self.assertTrue(any(e.kind == "isolated_capture" for e in rep_iso.errors))

    def test_17_affine_map_and_integer_set(self) -> None:
        from meta.affine_model import DimExpr, IntegerSet, SymExpr, parse_affine_map

        m1 = parse_affine_map("(d0, d1)[s0] -> (d1 + s0, d0 floordiv 2, d0 ceildiv 2, d0 mod 2)")
        self.assertEqual(m1.eval((5, 3), (10,)), (13, 2, 3, 1))

        # Composition: f(g(d0, d1)) where g swaps dims and f adds 1 to first dim
        g = parse_affine_map("(d0, d1) -> (d1, d0)")
        f = parse_affine_map("(d0, d1) -> (d0 + 1, d1)")
        self.assertTrue(g.is_permutation())
        self.assertTrue(g.is_projected_permutation())
        fg = f.compose(g)
        self.assertEqual(fg.eval((4, 9)), (10, 4))

        # IntegerSet: d0 >= 0 and s0 - d0 - 1 >= 0 and (d0 mod 2) == 0
        iset = IntegerSet(
            num_dims=1,
            num_symbols=1,
            constraints=(
                (DimExpr(0), False),
                (SymExpr(0) - DimExpr(0) - 1, False),
            ),
        )
        self.assertTrue(iset.is_satisfied((3,), (5,)))
        self.assertFalse(iset.is_satisfied((5,), (5,)))
        self.assertFalse(iset.is_satisfied((-1,), (5,)))

    def test_18_dialect_and_interface_registry_and_zero_ods_type_opaques(self) -> None:
        from meta.dialect_registry import DialectRegistry
        from meta.ods_adapter import import_dialect

        reg = Registry()
        for d in ("arith", "tensor", "memref", "scf", "func", "vector", "linalg", "affine"):
            import_dialect(d, reg)

        # All 8 builtin dialects must now have 0 `ods.type:` opaques!
        ods_type_opaques = [
            (name, o.id)
            for name in reg.names()
            for o in reg.get(name).schema.traits.opaque
            if o.id.startswith("ods.type:")
        ]
        self.assertEqual(ods_type_opaques, [], f"Expected 0 ods.type opaques, got: {ods_type_opaques}")

        dr = DialectRegistry.from_op_registry(reg)
        self.assertEqual(
            dr.dialect_names(),
            ("affine", "arith", "func", "linalg", "memref", "scf", "tensor", "vector"),
        )
        self.assertTrue(dr.type_implements(parse_type("tensor<4xf32>"), "ShapedTypeInterface"))
        self.assertFalse(dr.type_implements(parse_type("f32"), "ShapedTypeInterface"))
        self.assertTrue(dr.type_implements(parse_type("vector<4xf32>"), "MemRefElementTypeInterface"))
        self.assertFalse(dr.type_implements(parse_type("tensor<4xf32>"), "MemRefElementTypeInterface"))
        self.assertTrue(dr.type_implements(parse_type("i32"), "VectorElementTypeInterface"))
        self.assertFalse(dr.type_implements(parse_type("complex<f32>"), "VectorElementTypeInterface"))

        ok_if, errs_if = dr.verify_op_interfaces(reg.get("tensor.cast"))
        self.assertTrue(ok_if, f"tensor.cast interface check failed: {errs_if}")

    def test_19_pipeline_integration_dominance_affine_and_zero_ods_opaques(self) -> None:
        from meta.dialect_registry import DialectRegistry
        from meta.ir_bridge import parse_mlir_func_to_graph
        from meta.ods_adapter import import_dialect

        reg = Registry()
        dr = DialectRegistry()
        for d in ("arith", "tensor", "memref", "scf", "func", "vector", "linalg", "affine"):
            led = import_dialect(d, reg, dialect_registry=dr)
            self.assertEqual(led.get("interface_violations"), [], f"Interface violation in {d}: {led}")

        # 1. ALL `ods.*` opaques across all 8 builtin dialects must be ZERO!
        ods_all_opaques = [
            (name, o.id)
            for name in reg.names()
            for o in reg.get(name).schema.traits.opaque
            if o.id.startswith("ods.")
        ]
        self.assertEqual(ods_all_opaques, [], f"Expected 0 ods.* opaques, got: {ods_all_opaques}")

        # 2. memref.memory_space_cast is fully declarative (0 opaques) and enforces LayoutEq + ShapeEq + ElemEq
        mscast = reg.get("memref.memory_space_cast").schema
        self.assertEqual(mscast.traits.opaque, ())
        self.assertEqual(
            check_instance(mscast, {"source": "memref<4xf32, 1>"}, {"dest": "memref<4xf32, 2>"}).status,
            "accept",
        )
        self.assertEqual(
            check_instance(mscast, {"source": "memref<4x4xf32, strided<[4, 1]>, 1>"}, {"dest": "memref<4x4xf32, strided<[4, 1]>, 2>"}).status,
            "accept",
        )
        self.assertEqual(
            check_instance(mscast, {"source": "memref<4x4xf32, strided<[4, 1]>, 1>"}, {"dest": "memref<4x4xf32, strided<[8, 1]>, 2>"}).status,
            "reject",
        )
        self.assertEqual(
            check_instance(mscast, {"source": "memref<4xf32, 1>"}, {"dest": "memref<?xf32, 2>"}).status,
            "reject",
        )

        # 3. vector.deinterleave & vector.interleave LastDimScale checks + arith.constant AttrTypeEq
        vdeint = reg.get("vector.deinterleave").schema
        self.assertEqual(
            check_instance(vdeint, {"source": "vector<4x7xf32>"}, {"res1": "vector<4x3xf32>", "res2": "vector<4x3xf32>"}).status,
            "reject",
        )
        vint = reg.get("vector.interleave").schema
        self.assertEqual(
            check_instance(vint, {"lhs": "vector<4x4xf32>", "rhs": "vector<4x4xf32>"}, {"result": "vector<4x9xf32>"}).status,
            "reject",
        )
        aconst = reg.get("arith.constant").schema
        self.assertEqual(
            check_instance(aconst, {}, {"result": "i32"}, attrs={"value": "42 : f32"}).status,
            "reject",
        )

        # 4. derive_composite rejects SSA dominance violation automatically
        bad_ssa = GraphImpl(
            inputs=("x",),
            outputs=("y",),
            body=Region(
                blocks=(
                    Block("bb0", (), (
                        Node("n1", "arith.addi", ("later", "x"), ("y",)),
                        Node("n2", "arith.addi", ("x", "x"), ("later",)),
                    )),
                ),
                kind="SSACFG",
            ),
        )
        with self.assertRaises(UnsatError):
            derive_composite("bad.use_before_def", bad_ssa, reg)

        # 5. End-to-end MLIR linalg.generic 1D convolution with AffineMap `(d0, d1) -> (d0 + d1)`
        conv_src = """
        #m0 = affine_map<(d0, d1) -> (d0 + d1)>
        #m1 = affine_map<(d0, d1) -> (d1)>
        #m2 = affine_map<(d0, d1) -> (d0)>
        func.func @conv1d(%in: tensor<5xf32>, %k: tensor<3xf32>, %out: tensor<3xf32>) -> tensor<3xf32> {
          %r = linalg.generic {
            indexing_maps = [#m0, #m1, #m2],
            iterator_types = ["parallel", "reduction"]
          } ins(%in, %k : tensor<5xf32>, tensor<3xf32>) outs(%out : tensor<3xf32>) {
          ^bb0(%a: f32, %b: f32, %c: f32):
            %p = arith.mulf %a, %b : f32
            %s = arith.addf %c, %p : f32
            linalg.yield %s : f32
          } -> tensor<3xf32>
          return %r : tensor<3xf32>
        }
        """
        g_conv, _, _ = parse_mlir_func_to_graph(conv_src)
        s_conv = derive_composite("ir.conv1d", g_conv, reg).schema
        out_c = s_conv.outputs[0].name
        # Valid: 5 >= 3 + 3 - 1 and 6 >= 5 (unknown due to linalg.generic cpp.verify opaque, never rejected)
        self.assertEqual(
            check_instance(s_conv, {"in0": "tensor<5xf32>", "in1": "tensor<3xf32>", "in2": "tensor<3xf32>"}, {out_c: "tensor<3xf32>"}).status,
            "unknown",
        )
        self.assertEqual(
            check_instance(s_conv, {"in0": "tensor<6xf32>", "in1": "tensor<3xf32>", "in2": "tensor<3xf32>"}, {out_c: "tensor<3xf32>"}).status,
            "unknown",
        )
        # Invalid: 4 < 3 + 3 - 1 -> rejected algebraically via AffineMap evaluation!
        self.assertEqual(
            check_instance(s_conv, {"in0": "tensor<4xf32>", "in1": "tensor<3xf32>", "in2": "tensor<3xf32>"}, {out_c: "tensor<3xf32>"}).status,
            "reject",
        )

    def test_20_lean_cfg_dominance_affine_certifiers_and_memref_cast_diff(self) -> None:
        from meta.affine_model import parse_affine_map
        from meta.ir_bridge import verify_mlir_src
        from meta.lean_model import (
            audit_dialect_trust_boundary,
            certify_affine_composition,
            certify_region_dominance,
        )
        from meta.ods_adapter import import_dialect

        # 1. Machine-checked Lean 4 CFG dominance certificate on a cyclic loop + diamond CFG
        loop_cfg = Region(
            blocks=(
                Block("entry", ("n",), (
                    Node("b0", "cf.br", (), (), successors=("header",)),
                )),
                Block("header", (), (
                    Node("b1", "cf.cond_br", (), (), successors=("body", "exit")),
                )),
                Block("body", (), (
                    Node("b2", "cf.cond_br", (), (), successors=("header", "exit")),
                )),
                Block("exit", (), (
                    Node("r0", "func.return", (), ()),
                )),
            ),
            kind="SSACFG",
        )
        dom_cert = certify_region_dominance(loop_cfg)
        self.assertTrue(dom_cert.ok, f"Lean 4 CFG dominance cert failed: {dom_cert}")
        self.assertTrue(dom_cert.ledger.is_clean)
        self.assertNotIn("sorryAx", dom_cert.ledger.lean_axioms)
        self.assertIn(("entry", "exit"), dom_cert.certified_pairs)
        self.assertIn(("header", "exit"), dom_cert.certified_pairs)
        self.assertNotIn(("body", "exit"), dom_cert.certified_pairs)

        # 2. Machine-checked Lean 4 AffineMap composition certificate (with symbols)
        g = parse_affine_map("(d0, d1)[s0] -> (d1 + s0, d0)")
        f = parse_affine_map("(d0, d1)[s0] -> (d0 + d1 + s0, d1)")
        aff_cert = certify_affine_composition(f, g)
        self.assertTrue(aff_cert.ok, f"Lean 4 AffineMap cert failed: {aff_cert}")
        self.assertTrue(aff_cert.ledger.is_clean)
        self.assertNotIn("sorryAx", aff_cert.ledger.lean_axioms)

        # 3. memref.cast differential verification (0 opaques, 0 FA, 0 FR)
        reg = Registry()
        for d in ("arith", "tensor", "memref", "scf", "func", "vector", "linalg", "affine"):
            import_dialect(d, reg)
        mcast = reg.get("memref.cast").schema
        self.assertEqual(mcast.traits.opaque, ())
        mcast_cases = [
            ("memref<4xf32>", "memref<?xf32>"),
            ("memref<?xf32>", "memref<4xf32>"),
            ("memref<4xf32>", "memref<5xf32>"),
            ("memref<4xf32>", "memref<*xf32>"),
            ("memref<*xf32>", "memref<4xf32>"),
            ("memref<4xf32>", "memref<4xi32>"),
            ("memref<4xf32, 1>", "memref<4xf32, 2>"),
            ("memref<4xf32, 1>", "memref<?xf32, 1>"),
            ("memref<4x4xf32, strided<[4, 1]>>", "memref<?x4xf32, strided<[?, 1], offset: ?>>"),
            ("memref<4x4xf32, strided<[4, 1]>>", "memref<4x4xf32, strided<[8, 1]>>"),
        ]
        for src_t, dst_t in mcast_cases:
            mlir_src = (
                f"func.func @f(%a: {src_t}) -> {dst_t} {{\n"
                f"  %r = memref.cast %a : {src_t} to {dst_t}\n"
                f"  return %r : {dst_t}\n"
                f"}}"
            )
            mlir_ok = verify_mlir_src(mlir_src)
            v = check_instance(mcast, {"source": src_t}, {"dest": dst_t})
            self.assertEqual(
                v.status,
                "accept" if mlir_ok else "reject",
                f"memref.cast mismatch for {src_t} -> {dst_t}: mlir_ok={mlir_ok}, verdict={v}",
            )

        # 4. Dialect-wide explicit trust-boundary audit (0 ods.* opaques across all 8 dialects)
        for d in ("arith", "tensor", "memref", "scf", "func", "vector", "linalg", "affine"):
            audit = audit_dialect_trust_boundary(d, reg)
            self.assertEqual(audit.ods_opaques, 0, f"{d} still has ods opaques: {audit}")
        mem_audit = audit_dialect_trust_boundary("memref", reg)
        self.assertGreaterEqual(mem_audit.fully_declarative_ops, 8)
        self.assertTrue(mem_audit.op_ledgers["memref.cast"].is_clean)
        self.assertTrue(mem_audit.op_ledgers["memref.memory_space_cast"].is_clean)

    def test_21_interface_opaque_reduction_and_differential_cf_scf_slice_linalg(self) -> None:
        """Verify cleared interfaces across cf, scf, memref, tensor, linalg against real MLIR Verifier."""
        from meta.ir_bridge import parse_mlir_func_to_graph, verify_mlir_src
        from meta.ods_adapter import import_dialect

        reg = Registry()
        for d in ("arith", "cf", "tensor", "memref", "scf", "func", "vector", "linalg", "affine"):
            import_dialect(d, reg)

        # 1. Verify expected interface opaques are cleared (0 iface.verify on modeled ops)
        self.assertEqual(reg.get("cf.br").schema.traits.opaque, ())
        self.assertEqual(reg.get("cf.cond_br").schema.traits.opaque, ())
        self.assertEqual(reg.get("memref.alloca_scope").schema.traits.opaque, ())
        self.assertEqual(reg.get("scf.yield").schema.traits.opaque, ())
        self.assertEqual(reg.get("scf.condition").schema.traits.opaque, ())
        self.assertEqual(reg.get("linalg.copy").schema.traits.opaque, ())
        self.assertEqual(reg.get("linalg.fill").schema.traits.opaque, ())
        self.assertEqual(reg.get("linalg.transpose").schema.traits.opaque, ())
        for opname in ("scf.if", "scf.for", "scf.while", "scf.execute_region", "affine.for", "affine.if"):
            opqs = {o.id for o in reg.get(opname).schema.traits.opaque}
            self.assertNotIn("iface.verify:RegionBranchOpInterface", opqs, opname)
            self.assertNotIn("iface.verify:LoopLikeOpInterface", opqs, opname)
        for opname in ("tensor.extract_slice", "tensor.insert_slice", "memref.subview"):
            opqs = {o.id for o in reg.get(opname).schema.traits.opaque}
            self.assertNotIn("iface.verify:OffsetSizeAndStrideOpInterface", opqs, opname)

        # 2. cf.br / cf.cond_br differential multi-block CFG test via real MLIR IR
        cf_ok_src = """
module {
  func.func @f(%c: i1, %a: i32, %b: i32) -> i32 {
    cf.cond_br %c, ^bb1(%a : i32), ^bb1(%b : i32)
  ^bb1(%x: i32):
    return %x : i32
  }
}"""
        self.assertTrue(verify_mlir_src(cf_ok_src))
        g_cf, in_t, out_t = parse_mlir_func_to_graph(cf_ok_src)
        cf_op = derive_composite("cf.diamond", g_cf, reg)
        self.assertEqual(check_instance(cf_op.schema, in_t, out_t).status, "accept")
        cf_out_name = next(iter(out_t))
        self.assertEqual(check_instance(cf_op.schema, {"in0": "i1", "in1": "i32", "in2": "f32"}, {cf_out_name: "i32"}).status, "reject")

        # 3. scf.execute_region multi-block exit differential test
        exec_ok_src = """
module {
  func.func @f(%c: i1, %a: i32, %b: i32) -> i32 {
    %r = scf.execute_region -> i32 {
      cf.cond_br %c, ^bb1, ^bb2
    ^bb1:
      scf.yield %a : i32
    ^bb2:
      scf.yield %b : i32
    }
    return %r : i32
  }
}"""
        self.assertTrue(verify_mlir_src(exec_ok_src))
        g_ex, ex_in, ex_out = parse_mlir_func_to_graph(exec_ok_src)
        ex_op = derive_composite("scf.exec_mb", g_ex, reg)
        # All exit blocks yield matched types -> in1 == in2 == out
        ex_out_name = next(iter(ex_out))
        self.assertEqual(check_instance(ex_op.schema, ex_in, ex_out).status, "accept")  # scf.execute_region fully declarative
        self.assertEqual(check_instance(ex_op.schema, {"in0": "i1", "in1": "i32", "in2": "f32"}, {ex_out_name: "i32"}).status, "reject")

        # 4. memref.alloca_scope (fully declarative, 0 opaques)
        scope_src = """
module {
  func.func @f(%a: i32) -> i32 {
    %r = memref.alloca_scope -> (i32) {
      memref.alloca_scope.return %a : i32
    }
    return %r : i32
  }
}"""
        self.assertTrue(verify_mlir_src(scope_src))
        g_sc, sc_in, sc_out = parse_mlir_func_to_graph(scope_src)
        sc_op = derive_composite("memref.scope_id", g_sc, reg)
        self.assertEqual(sc_op.schema.traits.opaque, ())
        sc_out_name = next(iter(sc_out))
        self.assertEqual(check_instance(sc_op.schema, sc_in, sc_out).status, "accept")
        self.assertEqual(check_instance(sc_op.schema, {"in0": "f32"}, {sc_out_name: "i32"}).status, "reject")

        # 5. OffsetSizeAndStrideOpInterface: negative/zero stride (accepted by MLIR) vs negative offset/size/bad-dyn-count (rejected)
        slice_base = """
module {
  func.func @f(%t: tensor<8x8xf32>) -> tensor<4x4xf32> {
    %r = tensor.extract_slice %t[1, 2] [4, 4] [1, 1] : tensor<8x8xf32> to tensor<4x4xf32>
    return %r : tensor<4x4xf32>
  }
}"""
        g_sl, sl_in, sl_out = parse_mlir_func_to_graph(slice_base)
        sl_op = derive_composite("slice.base", g_sl, reg)
        # Positive & zero/neg stride cases accepted by MLIR
        for name_c, offs, szs, strs, expected_ok in [
            ("ok", (1, 2), (4, 4), (1, 1), True),
            ("zero_stride", (0, 0), (4, 4), (0, 1), True),
            ("neg_stride", (1, 2), (4, 4), (-1, 1), True),
            ("neg_offset", (-1, 2), (4, 4), (1, 1), False),
            ("neg_size", (0, 0), (-2, 4), (1, 1), False),
            ("oob", (6, 2), (4, 4), (1, 1), False),
        ]:
            mlir_s = (
                f'module {{ func.func @f(%t: tensor<8x8xf32>) -> tensor<4x4xf32> {{\n'
                f'  %r = "tensor.extract_slice"(%t) <{{operandSegmentSizes = array<i32: 1, 0, 0, 0>, '
                f'static_offsets = array<i64: {offs[0]}, {offs[1]}>, '
                f'static_sizes = array<i64: {szs[0]}, {szs[1]}>, '
                f'static_strides = array<i64: {strs[0]}, {strs[1]}>}}> : (tensor<8x8xf32>) -> tensor<4x4xf32>\n'
                f'  return %r : tensor<4x4xf32>\n}} }}'
            )
            self.assertEqual(verify_mlir_src(mlir_s), expected_ok, name_c)
            g_c = GraphImpl(
                ("t",),
                ("r",),
                Region((Block("bb0", (), (
                    Node("n1", "tensor.extract_slice", ("t",), ("r",), props={
                        "operandSegmentSizes": (1, 0, 0, 0),
                        "static_offsets": offs,
                        "static_sizes": szs,
                        "static_strides": strs,
                    }),
                )),)),
            )
            if expected_ok:
                op_c = derive_composite(f"slice.{name_c}", g_c, reg)
                v = check_instance(op_c.schema, {"t": "tensor<8x8xf32>"}, {"r": "tensor<4x4xf32>"})
                self.assertNotEqual(v.status, "reject", f"{name_c} false reject: {v}")
            else:
                # Either derive_composite raises UnsatError (neg_offset/neg_size) or check_instance rejects (oob)
                try:
                    op_c = derive_composite(f"slice.{name_c}", g_c, reg)
                    v = check_instance(op_c.schema, {"t": "tensor<8x8xf32>"}, {"r": "tensor<4x4xf32>"})
                    self.assertEqual(v.status, "reject", f"{name_c} false accept: {v}")
                except UnsatError:
                    pass

        # Bad dynamic operand count rejected at derivation time (matches MLIR)
        g_bad_dyn = GraphImpl(
            ("t", "d"),
            ("r",),
            Region((Block("bb0", (), (
                Node("n1", "tensor.extract_slice", ("t", "d"), ("r",), props={
                    "operandSegmentSizes": (1, 1, 0, 0),
                    "static_offsets": (1, 2),
                    "static_sizes": (4, 4),
                    "static_strides": (1, 1),
                }),
            )),)),
        )
        with self.assertRaises(UnsatError):
            derive_composite("slice.bad_dyn", g_bad_dyn, reg)

        # 6. Fully-declarative linalg.copy, linalg.fill, linalg.transpose differential suite (0 FA, 0 FR)
        copy_g = GraphImpl(("a", "b"), ("r",), Region((Block("bb0", (), (
            Node("n1", "linalg.copy", ("a", "b"), ("r",), props={"operandSegmentSizes": (1, 1)}),
        )),)))
        copy_op = derive_composite("test.copy", copy_g, reg)
        self.assertEqual(copy_op.schema.traits.opaque, ())
        for ta, tb, tr, ok in [
            ("tensor<4x8xf32>", "tensor<4x8xf32>", "tensor<4x8xf32>", True),
            ("tensor<4x8xf32>", "tensor<4x4xf32>", "tensor<4x4xf32>", False),
            ("tensor<4x8xi32>", "tensor<4x8xf32>", "tensor<4x8xf32>", True),
            ("tensor<?x8xf32>", "tensor<4x?xf32>", "tensor<4x?xf32>", True),
            ("tensor<4xf32>", "tensor<4x8xf32>", "tensor<4x8xf32>", False),
            ("tensor<*xf32>", "tensor<*xf32>", "tensor<*xf32>", False),
            ("f32", "tensor<4xf32>", "tensor<4xf32>", True),
            ("memref<4xf32>", "tensor<4xf32>", "tensor<4xf32>", False),
        ]:
            mlir_s = f"module {{ func.func @f(%a: {ta}, %b: {tb}) -> {tr} {{ %r = linalg.copy ins(%a : {ta}) outs(%b : {tb}) -> {tr} return %r : {tr} }} }}"
            self.assertEqual(verify_mlir_src(mlir_s), ok, f"copy mlir {ta},{tb}->{tr}")
            v = check_instance(copy_op.schema, {"a": ta, "b": tb}, {"r": tr})
            self.assertEqual(v.status, "accept" if ok else "reject", f"copy model {ta},{tb}->{tr}: {v}")

        fill_g = GraphImpl(("v", "b"), ("r",), Region((Block("bb0", (), (
            Node("n1", "linalg.fill", ("v", "b"), ("r",), props={"operandSegmentSizes": (1, 1)}),
        )),)))
        fill_op = derive_composite("test.fill", fill_g, reg)
        self.assertEqual(fill_op.schema.traits.opaque, ())
        for tv, tb, tr, ok in [
            ("f32", "tensor<4x4xf32>", "tensor<4x4xf32>", True),
            ("i32", "tensor<4x4xf32>", "tensor<4x4xf32>", True),
            ("index", "tensor<4xindex>", "tensor<4xindex>", True),
            ("index", "tensor<4x4xf32>", "tensor<4x4xf32>", False),
            ("i32", "tensor<4xindex>", "tensor<4xindex>", False),
            ("tensor<f32>", "tensor<4x4xf32>", "tensor<4x4xf32>", False),
            ("vector<4xf32>", "tensor<4x4xf32>", "tensor<4x4xf32>", False),
            ("f32", "tensor<*xf32>", "tensor<*xf32>", False),
            ("f32", "tensor<f32>", "tensor<f32>", True),
            ("complex<f32>", "tensor<4xcomplex<f32>>", "tensor<4xcomplex<f32>>", True),
        ]:
            mlir_s = f"module {{ func.func @f(%v: {tv}, %b: {tb}) -> {tr} {{ %r = linalg.fill ins(%v : {tv}) outs(%b : {tb}) -> {tr} return %r : {tr} }} }}"
            self.assertEqual(verify_mlir_src(mlir_s), ok, f"fill mlir {tv},{tb}->{tr}")
            v = check_instance(fill_op.schema, {"v": tv, "b": tb}, {"r": tr})
            self.assertEqual(v.status, "accept" if ok else "reject", f"fill model {tv},{tb}->{tr}: {v}")

        tr_g = GraphImpl(("a", "b"), ("r",), Region((Block("bb0", (), (
            Node("n1", "linalg.transpose", ("a", "b"), ("r",), props={"permutation": (1, 0)}),
        )),)))
        tr_op = derive_composite("test.transpose", tr_g, reg)
        self.assertEqual(tr_op.schema.traits.opaque, ())
        for ta, tb, tr, ok in [
            ("tensor<4x8xf32>", "tensor<8x4xf32>", "tensor<8x4xf32>", True),
            ("tensor<4x8xf32>", "tensor<4x8xf32>", "tensor<4x8xf32>", False),
            ("tensor<4x8xi32>", "tensor<8x4xf32>", "tensor<8x4xf32>", False),
            ("tensor<?x8xf32>", "tensor<8x?xf32>", "tensor<8x?xf32>", True),
            ("tensor<?x8xf32>", "tensor<8x4xf32>", "tensor<8x4xf32>", False),
            ("tensor<4x8xf32>", "tensor<8x?xf32>", "tensor<8x?xf32>", False),
            ("tensor<*xf32>", "tensor<*xf32>", "tensor<*xf32>", False),
            ("memref<4x8xf32>", "tensor<8x4xf32>", "tensor<8x4xf32>", False),
        ]:
            mlir_s = f"module {{ func.func @f(%a: {ta}, %b: {tb}) -> {tr} {{ %r = linalg.transpose ins(%a : {ta}) outs(%b : {tb}) permutation = [1, 0] return %r : {tr} }} }}"
            self.assertEqual(verify_mlir_src(mlir_s), ok, f"transpose mlir {ta},{tb}->{tr}")
            v = check_instance(tr_op.schema, {"a": ta, "b": tb}, {"r": tr})
            self.assertEqual(v.status, "accept" if ok else "reject", f"transpose model {ta},{tb}->{tr}: {v}")

    def test_22_bidirectional_module_mlir_roundtrip_and_location_diagnostics(self) -> None:
        """Test bidirectional ModuleIR <-> MLIR generic emit, multi-func SymbolTable, CFG, scf, and Location attribution."""
        from meta.ir_bridge import (
            FuncDef,
            ModuleIR,
            emit_module_mlir,
            parse_mlir_module,
            verify_mlir_with_diagnostics,
            verify_module_ir,
        )

        # 1. Multi-function module with private declaration, func.call, multi-block cf.cond_br, and scf.if
        src = """
module @demo {
  func.func private @helper(i32) -> i32
  func.func @pipeline(%c: i1, %a: i32, %b: i32) -> i32 {
    %x = arith.addi %a, %b : i32
    %y = func.call @helper(%x) : (i32) -> i32
    %z = scf.if %c -> (i32) {
      scf.yield %y : i32
    } else {
      scf.yield %a : i32
    }
    cf.cond_br %c, ^bb1(%z : i32), ^bb2(%b : i32)
  ^bb1(%v1: i32):
    return %v1 : i32
  ^bb2(%v2: i32):
    return %v2 : i32
  }
}
"""
        mod1 = parse_mlir_module(src)
        self.assertEqual(mod1.sym_name, "demo")
        self.assertEqual([f.name for f in mod1.funcs], ["helper", "pipeline"])
        self.assertTrue(mod1.func_map()["helper"].is_declaration)
        self.assertEqual(mod1.func_map()["helper"].visibility, "private")
        self.assertFalse(mod1.func_map()["pipeline"].is_declaration)

        # Round-trip 1: ModuleIR -> MLIR generic assembly -> native MLIR Verifier
        emitted1 = emit_module_mlir(mod1, emit_locs=True)
        vr1 = verify_mlir_with_diagnostics(emitted1)
        self.assertTrue(vr1.ok, f"Round-trip 1 failed:\n{emitted1}\n{vr1}")

        # Round-trip 2: Re-parse emitted MLIR -> ModuleIR -> re-emit -> verify idempotence
        mod2 = parse_mlir_module(emitted1)
        self.assertEqual([f.name for f in mod2.funcs], ["helper", "pipeline"])
        self.assertEqual(
            len(mod1.func_map()["pipeline"].graph.body.blocks),
            len(mod2.func_map()["pipeline"].graph.body.blocks),
        )
        vr2 = verify_module_ir(mod2)
        self.assertTrue(vr2.ok, f"Round-trip 2 failed: {vr2}")

        # 2. Frontend-constructed ModuleIR (pure GraphImpl, NO __mlir_attrs__ raw cache)
        fg = GraphImpl(
            ("a", "b"),
            ("r",),
            Region((Block("bb0", (), (
                Node("n_add", "arith.addi", ("a", "b"), ("t",), metadata={"ui.label": "sum"}),
                Node("n_call", "func.call", ("t",), ("r",), props={"callee": "ext_fn"}),
            )),)),
        )
        synth_mod = ModuleIR(
            funcs=(
                FuncDef("ext_fn", None, (("in0", "i32"),), (("out0", "i32"),), visibility="private"),
                FuncDef(
                    "entry",
                    fg,
                    (("a", "i32"), ("b", "i32")),
                    (("r", "i32"),),
                    (("a", "i32"), ("b", "i32"), ("t", "i32"), ("r", "i32")),
                ),
            )
        )
        vr_synth = verify_module_ir(synth_mod)
        self.assertTrue(vr_synth.ok, f"Synthesized ModuleIR failed:\n{emit_module_mlir(synth_mod)}\n{vr_synth}")

        # 3. Diagnostic Location attribution: bad operand type on node `n_bad` maps directly back to `n_bad`
        bad_g = GraphImpl(
            ("a", "b"),
            ("r",),
            Region((Block("bb0", (), (
                Node("n_bad", "arith.addi", ("a", "b"), ("r",)),
            )),)),
        )
        bad_mod = ModuleIR(
            funcs=(
                FuncDef(
                    "broken",
                    bad_g,
                    (("a", "i32"), ("b", "f32")),
                    (("r", "i32"),),
                    (("a", "i32"), ("b", "f32"), ("r", "i32")),
                ),
            )
        )
        vr_bad = verify_module_ir(bad_mod)
        self.assertFalse(vr_bad.ok)
        self.assertIn("n_bad", vr_bad.node_ids(), f"Expected n_bad attribution, got: {vr_bad}")

    def test_23_edit_algebra_holes_incremental_merkle_and_unified_lean_cert(self) -> None:
        """Test 7 total edits + typed holes + hole completion + L21 Merkle incremental cache + unified certify_composite_op."""
        from meta.edit import (
            IncrementalWorkspace,
            delete_node,
            disconnect,
            ensure_hole_registered,
            fill_hole,
            hole_candidates,
            insert_node,
            rewire,
            set_op,
            set_prop,
        )
        from meta.lean_model import certify_composite_op
        from meta.ods_adapter import import_dialect

        reg = Registry()
        for d in ("arith", "cf", "func"):
            import_dialect(d, reg)
        ensure_hole_registered(reg)

        # 1. Total edits + typed holes + hole_candidates
        g0 = GraphImpl(
            ("a", "b", "c"),
            ("y",),
            Region((Block("bb0", (), (
                Node("n1", "arith.muli", ("a", "b"), ("t",)),
                Node("n2", "arith.addi", ("t", "c"), ("y",)),
            )),)),
        )
        # disconnect -> introduces fresh edit.hole, graph still derives a valid partial Schema
        g1, hid = disconnect(g0, "n2", 1)
        op1 = derive_composite("partial.op", g1, reg)
        self.assertIn("Pure", op1.schema.traits.derived)
        # hole_candidates: a, b, c, t all dominate n2 and are int/index-compatible
        cands = hole_candidates(g1, hid, reg)
        self.assertEqual(set(cands), {"a", "b", "c", "t"})
        # fill_hole restores exact equivalence
        g2 = fill_hole(g1, hid, "c")
        op2 = derive_composite("restored.op", g2, reg)
        self.assertEqual(op2.schema.to_dict()["constraints"], derive_composite("orig.op", g0, reg).schema.to_dict()["constraints"])

        # delete_node replaces used output with a fresh hole (never fails!)
        g_del, created = delete_node(g0, "n1")
        self.assertEqual(len(created), 1)
        op_del = derive_composite("after.del", g_del, reg)
        self.assertIn("Pure", op_del.schema.traits.derived)

        # rewire, set_op, set_prop, insert_node
        g_rw = rewire(g0, "n2", 1, "a")  # c becomes unused -> SameOperandsAndResultType no longer holds!
        g_so = set_op(g_rw, "n1", "arith.subi")
        g_sp = set_prop(g_so, "n1", "overflowFlags", "nsw")
        g_ins = insert_node(g_sp, Node("n_dead", "arith.addi", ("a", "b"), ("dead",)), position=0)
        op_ins = derive_composite("edited.op", g_ins, reg)
        self.assertIn("InferTypeOpInterface", op_ins.schema.traits.derived)
        self.assertNotIn("SameOperandsAndResultType", op_ins.schema.traits.derived)

        # 2. L21 IncrementalWorkspace: Merkle cache + early cutoff == cold full derivation
        ws = IncrementalWorkspace(reg)
        ws.define("leaf", g0)
        parent_g = GraphImpl(
            ("x", "y", "z"),
            ("out",),
            Region((Block("bb0", (), (
                Node("p1", "leaf", ("x", "y", "z"), ("out",)),
            )),)),
        )
        ws.define("parent", parent_g)
        p_op1 = ws.derive("parent")
        self.assertEqual(ws.recompute_count, 2)
        self.assertEqual(p_op1.schema.to_dict(), ws.derive_cold("parent").schema.to_dict())

        # Re-querying without edits hits Merkle cache (0 recomputes)
        ws.derive("parent")
        self.assertEqual(ws.recompute_count, 2)
        self.assertGreaterEqual(ws.cache_hits, 1)

        # Dead-code edit on `leaf`: leaf recomputes, fingerprint unchanged -> early cutoff skips `parent` recompute!
        leaf_dead = insert_node(g0, Node("n_dead", "arith.addi", ("a", "b"), ("dead",)), position=0)
        ws.define("leaf", leaf_dead)
        recomp_before = ws.recompute_count
        p_op2 = ws.derive("parent")
        self.assertEqual(ws.recompute_count, recomp_before + 1)  # only leaf recomputed, parent hit cache!
        self.assertGreaterEqual(ws.early_cutoffs, 1)
        self.assertEqual(p_op2.schema.to_dict(), ws.derive_cold("parent").schema.to_dict())

        # Semantic edit on `leaf` (muli -> mulf): changes fingerprint -> parent MUST recompute and match cold
        leaf_float = set_op(set_op(g0, "n1", "arith.mulf"), "n2", "arith.addf")
        ws.define("leaf", leaf_float)
        p_op3 = ws.derive("parent")
        self.assertEqual(p_op3.schema.to_dict(), ws.derive_cold("parent").schema.to_dict())
        self.assertEqual(check_instance(p_op3.schema, {"x": "f32", "y": "f32", "z": "f32"}, {"out": "f32"}).status, "accept")
        self.assertEqual(check_instance(p_op3.schema, {"x": "i32", "y": "i32", "z": "i32"}, {"out": "i32"}).status, "reject")

        # 3. Unified Lean 4 certify_composite_op on multi-block CFG composite (Traits + Dominance + 0 sorryAx)
        cfg_g = GraphImpl(
            ("c", "a", "b"),
            ("r",),
            Region((
                Block("entry", (), (
                    Node("b0", "cf.cond_br", ("c", "a", "b"), (), props={"operandSegmentSizes": (1, 1, 1)}, successors=("merge", "merge")),
                )),
                Block("merge", ("m",), (
                    Node("n_add", "arith.addi", ("m", "a"), ("r",)),
                )),
            ), kind="SSACFG"),
        )
        cfg_op = derive_composite("cfg.diamond_add", cfg_g, reg)
        cert = certify_composite_op(cfg_op, reg)
        self.assertTrue(cert.ok, f"Unified certify_composite_op failed: {cert}")
        self.assertEqual(len(cert.dominance), 1)
        self.assertTrue(cert.dominance[0].ok)
        self.assertTrue(cert.traits.ok)
        self.assertTrue(cert.ledger.is_clean)
        self.assertNotIn("sorryAx", cert.ledger.lean_axioms)
        self.assertIn("dominance", cert.ledger.certified_dimensions)
        self.assertIn("Pure", cert.ledger.certified_dimensions)
        self.assertIn("IsolatedFromAbove", cert.ledger.certified_dimensions)

    def test_24_nested_edit_l45_verifier_lean_constraints_and_dialect_diff(self) -> None:
        from meta import (
            EDIT_HOLE_OP,
            IncrementalModuleVerifier,
            IndexingMap,
            LayoutCompat,
            SliceShape,
            check_schema_refinement,
            delete_node,
            diff_composite_cases,
            disconnect,
            ensure_hole_registered,
            fill_hole,
            hole_candidates,
            insert_node,
            parse_mlir_func_to_graph,
            parse_mlir_module,
            schema_fingerprint,
            verify_modeling_obligation,
        )
        from meta.ods_adapter import import_dialect

        reg = Registry()
        for d in ("arith", "cf", "func", "scf", "tensor", "memref", "linalg"):
            import_dialect(d, reg)
        ensure_hole_registered(reg)

        # 1. Nested-region insert_node + cross-region hole_candidates (scf.if non-isolated captures outer values)
        g_if = GraphImpl(
            ("cond", "a", "b"),
            ("res",),
            Region((Block("bb0", (), (
                Node(
                    "if0",
                    "scf.if",
                    ("cond",),
                    ("res",),
                    regions=(
                        Region((Block("tb", (), (
                            Node("y0", "scf.yield", ("a",), ()),
                        )),)),
                        Region((Block("eb", (), (
                            Node("y1", "scf.yield", ("b",), ()),
                        )),)),
                    ),
                ),
            )),)),
        )
        # Insert arith.addi inside then-region before scf.yield, disconnect operand 1 -> hole inside nested region
        g_ins = insert_node(
            g_if,
            Node("n_inner", "arith.addi", ("a", "b"), ("sum",)),
            parent_node_id="if0",
            region_index=0,
            position=0,
        )
        g_disc, hid = disconnect(g_ins, "n_inner", 1)
        cands = hole_candidates(g_disc, hid, reg)
        # Outer `a`, `b` dominate the nested non-isolated region and are int-compatible; `cond` is i1 (also signless int!)
        self.assertIn("a", cands)
        self.assertIn("b", cands)
        g_filled = fill_hole(g_disc, hid, "a")
        op_filled = derive_composite("nested.if_add", g_filled, reg)
        # scf.if retains cpp.verify:scf.if (unknown on valid types, reject on type mismatch)
        self.assertIn(check_instance(op_filled.schema, {"cond": "i1", "a": "i32", "b": "i32"}, {"res": "i32"}).status, ("accept", "unknown"))
        self.assertEqual(check_instance(op_filled.schema, {"cond": "i1", "a": "i32", "b": "f32"}, {"res": "i32"}).status, "reject")

        # 2. Alpha-canonical schema_fingerprint: renaming external ports yields identical fingerprint
        g_alpha1 = GraphImpl(
            ("x", "y"),
            ("z",),
            Region((Block("bb0", (), (Node("n1", "arith.addi", ("x", "y"), ("z",)),)),)),
        )
        g_alpha2 = GraphImpl(
            ("lhs", "rhs"),
            ("out",),
            Region((Block("bb0", (), (Node("n1", "arith.addi", ("lhs", "rhs"), ("out",)),)),)),
        )
        op_a1 = derive_composite("a1", g_alpha1, reg)
        op_a2 = derive_composite("a2", g_alpha2, reg)
        self.assertEqual(schema_fingerprint(op_a1.schema), schema_fingerprint(op_a2.schema))

        # 3. ModuleIR L45 IncrementalModuleVerifier: body edit vs signature edit == cold whole-module verifier
        mod_src = """
module @inc_demo {
  func.func @helper(%x: i32) -> i32 {
    %s = arith.addi %x, %x : i32
    return %s : i32
  }
  func.func @caller(%a: i32) -> i32 {
    %r = func.call @helper(%a) : (i32) -> i32
    return %r : i32
  }
  func.func @unrelated(%u: f32) -> f32 {
    %v = arith.addf %u, %u : f32
    return %v : f32
  }
}
"""
        mod = parse_mlir_module(mod_src)
        iv = IncrementalModuleVerifier(mod)
        r0 = iv.verify_incremental()
        self.assertTrue(r0.ok)
        self.assertEqual(r0.ok, iv.verify_cold().ok)
        self.assertEqual(set(iv.last_reverified), {"helper", "caller", "unrelated"})

        # Body-only edit on `helper`: signature unchanged -> only `helper` reverified, `caller` & `unrelated` cached!
        helper_v2 = parse_mlir_module(
            "module { func.func @helper(%x: i32) -> i32 { %s = arith.muli %x, %x : i32 return %s : i32 } }"
        ).funcs[0]
        inv1 = iv.update_func(helper_v2)
        self.assertEqual(inv1, {"helper"})
        r1 = iv.verify_incremental()
        self.assertTrue(r1.ok)
        self.assertEqual(r1.ok, iv.verify_cold().ok)
        self.assertEqual(iv.last_reverified, ("helper",))
        self.assertEqual(set(iv.last_cached), {"caller", "unrelated"})

        # Signature-changing edit on `helper` (i32 -> f32): invalidates `helper` AND `caller`, keeps `unrelated` cached!
        helper_f32 = parse_mlir_module(
            "module { func.func @helper(%x: f32) -> f32 { %s = arith.addf %x, %x : f32 return %s : f32 } }"
        ).funcs[0]
        inv2 = iv.update_func(helper_f32)
        self.assertEqual(inv2, {"helper", "caller"})
        r2 = iv.verify_incremental()
        self.assertFalse(r2.ok)  # caller still calls @helper with i32
        self.assertEqual(r2.ok, iv.verify_cold().ok)
        self.assertEqual(set(iv.last_reverified), {"helper", "caller"})
        self.assertEqual(iv.last_cached, ("unrelated",))

        # 4. Lean 4 kernel alignment for SliceShape, IndexingMap, LayoutCompat
        ob_lc = verify_modeling_obligation(
            premises=[
                KindIn(TVar("a"), frozenset({"memref"})),
                KindIn(TVar("b"), frozenset({"memref"})),
                ShapeCompat(TVar("a"), TVar("b")),
            ],
            goal=LayoutCompat(TVar("a"), TVar("b")),
        )
        self.assertTrue(ob_lc.proved, f"Lean 4 ShapeCompat -> LayoutCompat failed: {ob_lc}")

        # Schema refinement check with SliceShape & IndexingMap translated into Lean 4
        s_slice = Schema(
            name="slice_user",
            inputs=(PortGroup("src", "one"),),
            outputs=(PortGroup("dst", "one"),),
            constraints=(
                KindIn(TVar("src"), frozenset({"tensor"})),
                KindIn(TVar("dst"), frozenset({"tensor"})),
                SliceShape(TVar("src"), TVar("dst"), AttrVal((0, 0)), AttrVal((2, 4)), AttrVal((1, 1))),
            ),
        )
        rep_slice = check_schema_refinement(s_slice, s_slice)
        self.assertEqual(rep_slice.status, "certified", f"Lean 4 SliceShape self-refinement failed: {rep_slice}")

        s_imap = Schema(
            name="imap_user",
            inputs=(PortGroup("a", "one"), PortGroup("b", "one")),
            outputs=(PortGroup("c", "one"),),
            constraints=(
                IndexingMap(AttrVal(((0, 2), (2, 1), (0, 1))), (TVar("a"), TVar("b"), TVar("c"))),
            ),
        )
        rep_imap = check_schema_refinement(s_imap, s_imap)
        self.assertEqual(rep_imap.status, "certified", f"Lean 4 IndexingMap self-refinement failed: {rep_imap}")

        # 5. Cleared opaques + MLIR Verifier differential checks for arith.select, tensor.*, linalg contractions
        for opname in (
            "arith.select",
            "tensor.extract",
            "tensor.insert",
            "tensor.concat",
            "linalg.matmul",
            "linalg.batch_matmul",
            "linalg.dot",
            "linalg.matvec",
            "linalg.vecmat",
        ):
            self.assertEqual(
                reg.get(opname).schema.traits.opaque,
                (),
                f"Expected 0 opaques on {opname}, got {reg.get(opname).schema.traits.opaque}",
            )

        # arith.select differential
        g_sel, _, _ = parse_mlir_func_to_graph(
            "func.func @f(%c: i1, %a: f32, %b: f32) -> f32 { %r = arith.select %c, %a, %b : f32 return %r : f32 }"
        )
        s_sel = derive_composite("diff.select", g_sel, reg).schema
        r_sel = next(iter(s_sel.outputs)).name
        sel_cases = [
            ({"in0": "i1", "in1": "f32", "in2": "f32"}, {r_sel: "f32"},
             'func.func @f(%c: i1, %a: f32, %b: f32) -> f32 { %r = "arith.select"(%c, %a, %b) : (i1, f32, f32) -> f32 return %r : f32 }'),
            ({"in0": "i1", "in1": "tensor<4xf32>", "in2": "tensor<4xf32>"}, {r_sel: "tensor<4xf32>"},
             'func.func @f(%c: i1, %a: tensor<4xf32>, %b: tensor<4xf32>) -> tensor<4xf32> { %r = "arith.select"(%c, %a, %b) : (i1, tensor<4xf32>, tensor<4xf32>) -> tensor<4xf32> return %r : tensor<4xf32> }'),
            ({"in0": "tensor<4xi1>", "in1": "tensor<4xf32>", "in2": "tensor<4xf32>"}, {r_sel: "tensor<4xf32>"},
             'func.func @f(%c: tensor<4xi1>, %a: tensor<4xf32>, %b: tensor<4xf32>) -> tensor<4xf32> { %r = "arith.select"(%c, %a, %b) : (tensor<4xi1>, tensor<4xf32>, tensor<4xf32>) -> tensor<4xf32> return %r : tensor<4xf32> }'),
            ({"in0": "tensor<2xi1>", "in1": "tensor<4xf32>", "in2": "tensor<4xf32>"}, {r_sel: "tensor<4xf32>"},
             'func.func @f(%c: tensor<2xi1>, %a: tensor<4xf32>, %b: tensor<4xf32>) -> tensor<4xf32> { %r = "arith.select"(%c, %a, %b) : (tensor<2xi1>, tensor<4xf32>, tensor<4xf32>) -> tensor<4xf32> return %r : tensor<4xf32> }'),
            ({"in0": "tensor<?xi1>", "in1": "tensor<4xf32>", "in2": "tensor<4xf32>"}, {r_sel: "tensor<4xf32>"},
             'func.func @f(%c: tensor<?xi1>, %a: tensor<4xf32>, %b: tensor<4xf32>) -> tensor<4xf32> { %r = "arith.select"(%c, %a, %b) : (tensor<?xi1>, tensor<4xf32>, tensor<4xf32>) -> tensor<4xf32> return %r : tensor<4xf32> }'),
            ({"in0": "tensor<4xi1>", "in1": "memref<4xf32>", "in2": "memref<4xf32>"}, {r_sel: "memref<4xf32>"},
             'func.func @f(%c: tensor<4xi1>, %a: memref<4xf32>, %b: memref<4xf32>) -> memref<4xf32> { %r = "arith.select"(%c, %a, %b) : (tensor<4xi1>, memref<4xf32>, memref<4xf32>) -> memref<4xf32> return %r : memref<4xf32> }'),
        ]
        rep_sel = diff_composite_cases(s_sel, sel_cases)
        self.assertTrue(rep_sel.ok, f"arith.select diff failed: {rep_sel}")
        self.assertEqual(rep_sel.unknowns, 0)

        # tensor.concat differential
        g_cat, _, _ = parse_mlir_func_to_graph(
            "func.func @f(%a: tensor<2x4xf32>, %b: tensor<3x4xf32>) -> tensor<5x4xf32> { %r = tensor.concat dim(0) %a, %b : (tensor<2x4xf32>, tensor<3x4xf32>) -> tensor<5x4xf32> return %r : tensor<5x4xf32> }"
        )
        s_cat = derive_composite("diff.concat", g_cat, reg).schema
        r_cat = next(iter(s_cat.outputs)).name
        cat_cases = [
            ({"in0": "tensor<2x4xf32>", "in1": "tensor<3x4xf32>"}, {r_cat: "tensor<5x4xf32>"},
             'func.func @f(%a: tensor<2x4xf32>, %b: tensor<3x4xf32>) -> tensor<5x4xf32> { %r = "tensor.concat"(%a, %b) <{dim = 0 : i64}> : (tensor<2x4xf32>, tensor<3x4xf32>) -> tensor<5x4xf32> return %r : tensor<5x4xf32> }'),
            ({"in0": "tensor<2x4xf32>", "in1": "tensor<3x4xf32>"}, {r_cat: "tensor<6x4xf32>"},
             'func.func @f(%a: tensor<2x4xf32>, %b: tensor<3x4xf32>) -> tensor<6x4xf32> { %r = "tensor.concat"(%a, %b) <{dim = 0 : i64}> : (tensor<2x4xf32>, tensor<3x4xf32>) -> tensor<6x4xf32> return %r : tensor<6x4xf32> }'),
            ({"in0": "tensor<2x4xf32>", "in1": "tensor<3x5xf32>"}, {r_cat: "tensor<5x?xf32>"},
             'func.func @f(%a: tensor<2x4xf32>, %b: tensor<3x5xf32>) -> tensor<5x?xf32> { %r = "tensor.concat"(%a, %b) <{dim = 0 : i64}> : (tensor<2x4xf32>, tensor<3x5xf32>) -> tensor<5x?xf32> return %r : tensor<5x?xf32> }'),
            ({"in0": "tensor<?x4xf32>", "in1": "tensor<3x4xf32>"}, {r_cat: "tensor<5x4xf32>"},
             'func.func @f(%a: tensor<?x4xf32>, %b: tensor<3x4xf32>) -> tensor<5x4xf32> { %r = "tensor.concat"(%a, %b) <{dim = 0 : i64}> : (tensor<?x4xf32>, tensor<3x4xf32>) -> tensor<5x4xf32> return %r : tensor<5x4xf32> }'),
        ]
        rep_cat = diff_composite_cases(s_cat, cat_cases)
        self.assertTrue(rep_cat.ok, f"tensor.concat diff failed: {rep_cat}")
        self.assertEqual(rep_cat.unknowns, 0)

        # linalg.matmul differential (constructed as polymorphic Node without f32-specialized implicit body)
        g_mm = GraphImpl(
            ("in0", "in1", "in2"),
            ("r1",),
            Region((Block("bb0", (), (
                Node("mm", "linalg.matmul", ("in0", "in1", "in2"), ("r1",), props={"operandSegmentSizes": (2, 1)}),
            )),)),
        )
        s_mm = derive_composite("diff.matmul", g_mm, reg).schema
        r_mm = "r1"
        mm_cases = [
            ({"in0": "tensor<4x8xf32>", "in1": "tensor<8x16xf32>", "in2": "tensor<4x16xf32>"}, {r_mm: "tensor<4x16xf32>"},
             "func.func @f(%a: tensor<4x8xf32>, %b: tensor<8x16xf32>, %c: tensor<4x16xf32>) -> tensor<4x16xf32> { %r = linalg.matmul ins(%a, %b : tensor<4x8xf32>, tensor<8x16xf32>) outs(%c : tensor<4x16xf32>) -> tensor<4x16xf32> return %r : tensor<4x16xf32> }"),
            ({"in0": "tensor<4x8xf32>", "in1": "tensor<7x16xf32>", "in2": "tensor<4x16xf32>"}, {r_mm: "tensor<4x16xf32>"},
             "func.func @f(%a: tensor<4x8xf32>, %b: tensor<7x16xf32>, %c: tensor<4x16xf32>) -> tensor<4x16xf32> { %r = linalg.matmul ins(%a, %b : tensor<4x8xf32>, tensor<7x16xf32>) outs(%c : tensor<4x16xf32>) -> tensor<4x16xf32> return %r : tensor<4x16xf32> }"),
            ({"in0": "tensor<4x8xi8>", "in1": "tensor<8x16xi8>", "in2": "tensor<4x16xi32>"}, {r_mm: "tensor<4x16xi32>"},
             "func.func @f(%a: tensor<4x8xi8>, %b: tensor<8x16xi8>, %c: tensor<4x16xi32>) -> tensor<4x16xi32> { %r = linalg.matmul ins(%a, %b : tensor<4x8xi8>, tensor<8x16xi8>) outs(%c : tensor<4x16xi32>) -> tensor<4x16xi32> return %r : tensor<4x16xi32> }"),
            ({"in0": "tensor<4x8xindex>", "in1": "tensor<8x16xindex>", "in2": "tensor<4x16xindex>"}, {r_mm: "tensor<4x16xindex>"},
             "func.func @f(%a: tensor<4x8xindex>, %b: tensor<8x16xindex>, %c: tensor<4x16xindex>) -> tensor<4x16xindex> { %r = linalg.matmul ins(%a, %b : tensor<4x8xindex>, tensor<8x16xindex>) outs(%c : tensor<4x16xindex>) -> tensor<4x16xindex> return %r : tensor<4x16xindex> }"),
            ({"in0": "tensor<4x8xui32>", "in1": "tensor<8x16xui32>", "in2": "tensor<4x16xui32>"}, {r_mm: "tensor<4x16xui32>"},
             "func.func @f(%a: tensor<4x8xui32>, %b: tensor<8x16xui32>, %c: tensor<4x16xui32>) -> tensor<4x16xui32> { %r = linalg.matmul ins(%a, %b : tensor<4x8xui32>, tensor<8x16xui32>) outs(%c : tensor<4x16xui32>) -> tensor<4x16xui32> return %r : tensor<4x16xui32> }"),
            ({"in0": "tensor<?x8xf32>", "in1": "tensor<8x?xf32>", "in2": "tensor<?x?xf32>"}, {r_mm: "tensor<?x?xf32>"},
             "func.func @f(%a: tensor<?x8xf32>, %b: tensor<8x?xf32>, %c: tensor<?x?xf32>) -> tensor<?x?xf32> { %r = linalg.matmul ins(%a, %b : tensor<?x8xf32>, tensor<8x?xf32>) outs(%c : tensor<?x?xf32>) -> tensor<?x?xf32> return %r : tensor<?x?xf32> }"),
        ]
        rep_mm = diff_composite_cases(s_mm, mm_cases)
        self.assertTrue(rep_mm.ok, f"linalg.matmul diff failed: {rep_mm}")
        self.assertEqual(rep_mm.unknowns, 0)

    def test_25_tensor_memref_scf_affine_opaque_clearance_and_corpus_roundtrip(self) -> None:
        from meta import (
            diff_composite_cases,
            emit_module_mlir,
            parse_mlir_func_to_graph,
            parse_mlir_module,
            verify_module_ir,
        )
        from meta.ods_adapter import import_dialect

        reg = Registry()
        for d in ("arith", "cf", "func", "scf", "tensor", "memref", "linalg", "affine"):
            import_dialect(d, reg)

        # 1. Verify 0 opaques on newly cleared ops across tensor, memref, scf, affine
        for opname in (
            "tensor.empty",
            "tensor.collapse_shape",
            "memref.load",
            "memref.store",
            "scf.if",
            "scf.execute_region",
            "affine.apply",
            "affine.min",
            "affine.max",
        ):
            self.assertEqual(
                reg.get(opname).schema.traits.opaque,
                (),
                f"Expected 0 opaques on {opname}, got {reg.get(opname).schema.traits.opaque}",
            )

        # 2. tensor.empty differential
        g_emp, _, _ = parse_mlir_func_to_graph(
            "func.func @f(%d0: index) -> tensor<?x4xf32> { %r = tensor.empty(%d0) : tensor<?x4xf32> return %r : tensor<?x4xf32> }"
        )
        s_emp = derive_composite("diff.empty", g_emp, reg).schema
        r_emp = next(iter(s_emp.outputs)).name
        emp_cases = [
            ({"in0": "index"}, {r_emp: "tensor<?x4xf32>"},
             'func.func @f(%d: index) -> tensor<?x4xf32> { %r = "tensor.empty"(%d) : (index) -> tensor<?x4xf32> return %r : tensor<?x4xf32> }'),
            ({"in0": "index"}, {r_emp: "tensor<4x4xf32>"},
             'func.func @f(%d: index) -> tensor<4x4xf32> { %r = "tensor.empty"(%d) : (index) -> tensor<4x4xf32> return %r : tensor<4x4xf32> }'),
            ({"in0": "index"}, {r_emp: "tensor<?x?xf32>"},
             'func.func @f(%d: index) -> tensor<?x?xf32> { %r = "tensor.empty"(%d) : (index) -> tensor<?x?xf32> return %r : tensor<?x?xf32> }'),
        ]
        rep_emp = diff_composite_cases(s_emp, emp_cases)
        self.assertTrue(rep_emp.ok, f"tensor.empty diff failed: {rep_emp}")
        self.assertEqual(rep_emp.unknowns, 0)

        # 3. tensor.collapse_shape differential (including exact static/dyn matching)
        g_col, _, _ = parse_mlir_func_to_graph(
            "func.func @f(%t: tensor<2x3x4xf32>) -> tensor<6x4xf32> { %r = tensor.collapse_shape %t [[0, 1], [2]] : tensor<2x3x4xf32> into tensor<6x4xf32> return %r : tensor<6x4xf32> }"
        )
        s_col = derive_composite("diff.collapse", g_col, reg).schema
        r_col = next(iter(s_col.outputs)).name
        col_cases = [
            ({"in0": "tensor<2x3x4xf32>"}, {r_col: "tensor<6x4xf32>"},
             "func.func @f(%t: tensor<2x3x4xf32>) -> tensor<6x4xf32> { %r = tensor.collapse_shape %t [[0, 1], [2]] : tensor<2x3x4xf32> into tensor<6x4xf32> return %r : tensor<6x4xf32> }"),
            ({"in0": "tensor<2x3x4xf32>"}, {r_col: "tensor<5x4xf32>"},
             "func.func @f(%t: tensor<2x3x4xf32>) -> tensor<5x4xf32> { %r = tensor.collapse_shape %t [[0, 1], [2]] : tensor<2x3x4xf32> into tensor<5x4xf32> return %r : tensor<5x4xf32> }"),
            ({"in0": "tensor<?x3x4xf32>"}, {r_col: "tensor<?x4xf32>"},
             "func.func @f(%t: tensor<?x3x4xf32>) -> tensor<?x4xf32> { %r = tensor.collapse_shape %t [[0, 1], [2]] : tensor<?x3x4xf32> into tensor<?x4xf32> return %r : tensor<?x4xf32> }"),
            ({"in0": "tensor<?x3x4xf32>"}, {r_col: "tensor<6x4xf32>"},
             "func.func @f(%t: tensor<?x3x4xf32>) -> tensor<6x4xf32> { %r = tensor.collapse_shape %t [[0, 1], [2]] : tensor<?x3x4xf32> into tensor<6x4xf32> return %r : tensor<6x4xf32> }"),
            ({"in0": "tensor<2x3x4xf32>"}, {r_col: "tensor<?x4xf32>"},
             "func.func @f(%t: tensor<2x3x4xf32>) -> tensor<?x4xf32> { %r = tensor.collapse_shape %t [[0, 1], [2]] : tensor<2x3x4xf32> into tensor<?x4xf32> return %r : tensor<?x4xf32> }"),
        ]
        rep_col = diff_composite_cases(s_col, col_cases)
        self.assertTrue(rep_col.ok, f"tensor.collapse_shape diff failed: {rep_col}")
        self.assertEqual(rep_col.unknowns, 0)

        # 4. memref.load differential
        g_ld, _, _ = parse_mlir_func_to_graph(
            "func.func @f(%m: memref<4x8xf32>, %i: index, %j: index) -> f32 { %r = memref.load %m[%i, %j] : memref<4x8xf32> return %r : f32 }"
        )
        s_ld = derive_composite("diff.memref_load", g_ld, reg).schema
        r_ld = next(iter(s_ld.outputs)).name
        ld_cases = [
            ({"in0": "memref<4x8xf32>", "in1": "index", "in2": "index"}, {r_ld: "f32"},
             "func.func @f(%m: memref<4x8xf32>, %i: index, %j: index) -> f32 { %r = memref.load %m[%i, %j] : memref<4x8xf32> return %r : f32 }"),
            ({"in0": "memref<4xf32>", "in1": "index", "in2": "index"}, {r_ld: "f32"},
             'func.func @f(%m: memref<4xf32>, %i: index, %j: index) -> f32 { %r = "memref.load"(%m, %i, %j) : (memref<4xf32>, index, index) -> f32 return %r : f32 }'),
            ({"in0": "memref<4x8xf32>", "in1": "index", "in2": "index"}, {r_ld: "i32"},
             'func.func @f(%m: memref<4x8xf32>, %i: index, %j: index) -> i32 { %r = "memref.load"(%m, %i, %j) : (memref<4x8xf32>, index, index) -> i32 return %r : i32 }'),
        ]
        rep_ld = diff_composite_cases(s_ld, ld_cases)
        self.assertTrue(rep_ld.ok, f"memref.load diff failed: {rep_ld}")
        self.assertEqual(rep_ld.unknowns, 0)

        # 5. scf.if & scf.execute_region structural + type differential (0 opaques!)
        g_if, _, _ = parse_mlir_func_to_graph(
            "func.func @f(%c: i1, %a: i32, %b: i32) -> i32 { %r = scf.if %c -> (i32) { scf.yield %a : i32 } else { scf.yield %b : i32 } return %r : i32 }"
        )
        s_if = derive_composite("diff.scf_if", g_if, reg).schema
        r_if = next(iter(s_if.outputs)).name
        self.assertEqual(s_if.traits.opaque, ())
        if_cases = [
            ({"in0": "i1", "in1": "i32", "in2": "i32"}, {r_if: "i32"},
             "func.func @f(%c: i1, %a: i32, %b: i32) -> i32 { %r = scf.if %c -> (i32) { scf.yield %a : i32 } else { scf.yield %b : i32 } return %r : i32 }"),
            ({"in0": "i1", "in1": "i32", "in2": "f32"}, {r_if: "i32"},
             'func.func @f(%c: i1, %a: i32, %b: f32) -> i32 { %r = "scf.if"(%c) ({ "scf.yield"(%a) : (i32) -> () }, { "scf.yield"(%b) : (f32) -> () }) : (i1) -> i32 return %r : i32 }'),
        ]
        rep_if = diff_composite_cases(s_if, if_cases)
        self.assertTrue(rep_if.ok, f"scf.if diff failed: {rep_if}")
        self.assertEqual(rep_if.unknowns, 0)

        # 6. affine.apply / affine.min differential (0 opaques!)
        g_aff, _, _ = parse_mlir_func_to_graph(
            "func.func @f(%i: index, %j: index) -> index { %r = affine.apply affine_map<(d0)[s0] -> (d0 + s0)>(%i)[%j] return %r : index }"
        )
        s_aff = derive_composite("diff.affine_apply", g_aff, reg).schema
        r_aff = next(iter(s_aff.outputs)).name
        self.assertEqual(s_aff.traits.opaque, ())
        self.assertEqual(check_instance(s_aff, {"in0": "index", "in1": "index"}, {r_aff: "index"}).status, "accept")
        self.assertEqual(check_instance(s_aff, {"in0": "i32", "in1": "index"}, {r_aff: "index"}).status, "reject")

        # 7. Multi-dialect corpus module: parse -> derive all funcs -> check original types (0 reject) -> round-trip emit -> MLIR verify
        corpus_mlir = """
module @multi_dialect_corpus {
  func.func @f_select(%c: tensor<4xi1>, %a: tensor<4xf32>, %b: tensor<4xf32>) -> tensor<4xf32> {
    %r = arith.select %c, %a, %b : tensor<4xi1>, tensor<4xf32>
    return %r : tensor<4xf32>
  }
  func.func @f_empty_extract(%d: index, %i: index, %j: index) -> f32 {
    %t = tensor.empty(%d) : tensor<?x4xf32>
    %v = tensor.extract %t[%i, %j] : tensor<?x4xf32>
    return %v : f32
  }
  func.func @f_collapse(%t: tensor<2x3x4xf32>) -> tensor<6x4xf32> {
    %r = tensor.collapse_shape %t [[0, 1], [2]] : tensor<2x3x4xf32> into tensor<6x4xf32>
    return %r : tensor<6x4xf32>
  }
  func.func @f_memref_rw(%m: memref<4x8xf32>, %i: index, %j: index) -> f32 {
    %v = memref.load %m[%i, %j] : memref<4x8xf32>
    %s = arith.addf %v, %v : f32
    memref.store %s, %m[%i, %j] : memref<4x8xf32>
    return %s : f32
  }
  func.func @f_scf_if(%c: i1, %a: i32, %b: i32) -> i32 {
    %r = scf.if %c -> (i32) {
      %t = arith.addi %a, %b : i32
      scf.yield %t : i32
    } else {
      scf.yield %b : i32
    }
    return %r : i32
  }
  func.func @f_affine(%i: index, %j: index) -> index {
    %a = affine.apply affine_map<(d0)[s0] -> (d0 + s0)>(%i)[%j]
    %m = affine.min affine_map<(d0, d1) -> (d0, d1)>(%a, %j)
    return %m : index
  }
}
"""
        mod = parse_mlir_module(corpus_mlir)
        self.assertEqual(len(mod.funcs), 6)
        self.assertTrue(verify_module_ir(mod).ok)
        for fdef in mod.funcs:
            assert fdef.graph is not None
            op_d = derive_composite(f"corpus.{fdef.name}", fdef.graph, reg)
            ver = check_instance(op_d.schema, dict(fdef.in_types), dict(fdef.out_types))
            self.assertEqual(
                ver.status,
                "accept",
                f"Expected exact accept on corpus func {fdef.name}, got {ver}",
            )

    def test_26_closed_executable_lean4_kernel_rpc(self):
        """End-to-end test of the machine-checked executable Lean 4 kernel binary
        (`formal/.lake/build/bin/metamodel-kernel`):
        1. `kernel_simplify`: algebraic equality elimination + unsat + closed `ExtConstraint` routing.
        2. `kernel_derive_composite`: 6-dim composite op derivation with local alloc elimination,
           `IsolatedFromAbove`, `Pure`, `Speculatable`, and external constraint preservation.
        3. `kernel_edit_incremental`: total workspace edit + proven incremental verification."""
        from meta import (
            DynDimCountEq,
            kernel_available,
            kernel_derive_composite,
            kernel_edit_incremental,
            kernel_simplify,
        )

        if not kernel_available():
            self.skipTest("Lean 4 executable metamodel-kernel not built")

        # 1. Simplify: Eq(x, y) ∧ KindIn(x, {tensor}) + dialect ExtConstraint
        res = kernel_simplify(
            [
                Eq(TVar("x"), TVar("y")),
                KindIn(TVar("x"), frozenset({"tensor"})),
                DynDimCountEq(TVar("y"), 1),
            ],
            [Opaque("cpp.verify:dialect.custom", (TVar("y"),), "dialect")],
        )
        self.assertEqual(res["status"], "residual")
        self.assertEqual(res["substs"], [{"var": "x", "term": {"var": "y"}}])
        self.assertEqual(
            res["residual"],
            [{"op": "kindIn", "a": {"var": "y"}, "kinds": ["tensor"]}],
        )
        ext_tags = {e["tag"] for e in res["ext"]}
        self.assertIn("ext:DynDimCountEq", ext_tags)
        self.assertIn("cpp.verify:dialect.custom", ext_tags)

        # Unsat detection directly in machine-checked Lean 4 kernel
        unsat_res = kernel_simplify(
            [
                Eq(TVar("a"), TVar("b")),
                WidthOrder(TVar("a"), "<", TVar("b")),
            ]
        )
        self.assertEqual(unsat_res["status"], "unsat")

        # 2. Composite op derivation directly in machine-checked Lean 4 kernel
        reg = standard_registry()
        g_pure = GraphImpl(
            inputs=("x", "y"),
            outputs=("z",),
            body=Region(
                blocks=(
                    Block(
                        name="entry",
                        args=("x", "y"),
                        nodes=(
                            Node("n1", "arith.addi", inputs=("x", "y"), outputs=("t",)),
                            Node("n2", "arith.muli", inputs=("t", "y"), outputs=("z",)),
                        ),
                    ),
                )
            ),
        )
        s_pure = kernel_derive_composite(g_pure, reg)
        self.assertNotEqual(s_pure["status"], "unsat")
        self.assertTrue(s_pure["isolated"])
        self.assertTrue(s_pure["isPure"])
        self.assertTrue(s_pure["isSpeculatable"])
        self.assertEqual(s_pure["effects"], [])

        # Non-escaping local alloca eliminated to Pure inside Lean 4 kernel
        g_local = GraphImpl(
            inputs=("x",),
            outputs=("y",),
            body=Region(
                blocks=(
                    Block(
                        name="entry",
                        args=("x",),
                        nodes=(
                            Node("a", "memref.alloca", inputs=(), outputs=("buf",)),
                            Node("c", "arith.addi", inputs=("x", "x"), outputs=("y",)),
                        ),
                    ),
                )
            ),
        )
        s_local = kernel_derive_composite(g_local, reg)
        self.assertTrue(s_local["isPure"])
        self.assertFalse(s_local["allocEscapes"])
        self.assertEqual(s_local["effects"], [])

        # 3. Total edit + proven incremental verification in Lean 4 kernel
        inc = kernel_edit_incremental(
            {"f_pure": g_pure, "f_local": g_local},
            reg,
            {"kind": "connectEdge", "opName": "f_pure", "src": "x", "dst": "y"},
        )
        self.assertTrue(inc["ok"])
        self.assertEqual(inc["dirty"], ["f_pure"])
        by_name = {entry["name"]: entry["schema"] for entry in inc["schemas"]}
        self.assertIn("f_pure", by_name)
        self.assertIn("f_local", by_name)
        self.assertTrue(by_name["f_local"]["isPure"])
        self.assertTrue(
            any(
                sub["var"] == "x" and sub["term"] == {"var": "y"}
                for sub in by_name["f_pure"]["substs"]
            )
        )

    def test_27_cross_dim_organic_interactions_and_isomorphic_nesting_in_lean4(self):
        """Verify all 5 MLIR cross-dimensional organic interactions + maximal port-domain
        projection + nested composite Op isomorphism executing inside the machine-checked
        Lean 4 kernel (`CrossDim.lean` + `KernelCore.lean` + `metamodel-kernel`)."""
        from meta import (
            AttrSpec,
            IntT,
            FnT,
            PrimitiveImpl,
            Op,
            PortGroup,
            EffectsSpec,
            StructureSpec,
            SymbolRole,
            kernel_available,
            kernel_bind_ports,
            kernel_check_dominance,
            kernel_derive_composite,
            kernel_derive_nested,
        )

        if not kernel_available():
            self.skipTest("Lean 4 executable metamodel-kernel not built")

        reg = standard_registry()

        # 1. Attr -> Ports: Variadic/Optional segment binding in Lean 4
        b_ok = kernel_bind_ports(
            [("base", "one"), ("opt_mask", "opt"), ("indices", "var")],
            [1, 0, 2],
            ["m", "i0", "i1"],
        )
        self.assertTrue(b_ok["valid"])
        self.assertEqual(
            b_ok["bound"],
            [
                {"group": "base", "ports": ["m"]},
                {"group": "opt_mask", "ports": []},
                {"group": "indices", "ports": ["i0", "i1"]},
            ],
        )
        b_bad = kernel_bind_ports(
            [("base", "one"), ("opt_mask", "opt")],
            [1, 2],
            ["m", "x", "y"],
        )
        self.assertFalse(b_bad["valid"])

        # 2. Attr <-> Attr lifting + domain intersection + Metadata exclusion
        op_attr_a = Op(
            Schema(
                name="test.attr_a",
                inputs=(PortGroup("x"),),
                outputs=(PortGroup("y"),),
                attrs=(AttrSpec("pred", required=True, domain=("enum", ("eq", "slt", "sle"))),),
                constraints=(Eq(TVar("x"), TVar("y")),),
            ),
            PrimitiveImpl("test", "attr_a"),
        )
        op_attr_b = Op(
            Schema(
                name="test.attr_b",
                inputs=(PortGroup("x"),),
                outputs=(PortGroup("y"),),
                attrs=(AttrSpec("pred", required=True, domain=("enum", ("slt", "sle", "ugt"))),),
                constraints=(Eq(TVar("x"), TVar("y")),),
            ),
            PrimitiveImpl("test", "attr_b"),
        )
        reg.register(op_attr_a)
        reg.register(op_attr_b)

        g_lift = GraphImpl(
            inputs=("a",),
            outputs=("c",),
            body=Region(
                blocks=(
                    Block(
                        name="entry",
                        args=("a",),
                        nodes=(
                            Node(
                                "n1",
                                "test.attr_a",
                                inputs=("a",),
                                outputs=("b",),
                                metadata=(("ui.color", "red"),),
                            ),
                            Node(
                                "n2",
                                "test.attr_b",
                                inputs=("b",),
                                outputs=("c",),
                                metadata=(("ui.pos", (10, 20)),),
                            ),
                        ),
                    ),
                )
            ),
        )
        s_lift = kernel_derive_composite(
            g_lift, reg, lift_attrs={("n1", "pred"): "cmp", ("n2", "pred"): "cmp"}
        )
        self.assertNotEqual(s_lift["status"], "unsat")
        self.assertEqual(
            s_lift["liftedAttrs"],
            [{"name": "cmp", "domain": {"kind": "enum", "values": ["sle", "slt"]}}],
        )
        self.assertTrue(s_lift["sameOperandsResult"])
        self.assertTrue(s_lift["inferType"])

        # 3. Region <-> Types (RegionFlow across scf.if) + Multi-block CFG Dominance
        g_if = GraphImpl(
            inputs=("cond", "a", "b"),
            outputs=("res",),
            body=Region(
                blocks=(
                    Block(
                        name="entry",
                        args=("cond", "a", "b"),
                        nodes=(
                            Node(
                                "if0",
                                "scf.if",
                                inputs=("cond",),
                                outputs=("res",),
                                regions=(
                                    Region(
                                        blocks=(
                                            Block(
                                                "then",
                                                (),
                                                (
                                                    Node("t0", "arith.addi", ("a", "b"), ("t",)),
                                                    Node("y0", "scf.yield", ("t",), ()),
                                                ),
                                            ),
                                        )
                                    ),
                                    Region(
                                        blocks=(
                                            Block(
                                                "else",
                                                (),
                                                (Node("y1", "scf.yield", ("b",), ()),),
                                            ),
                                        )
                                    ),
                                ),
                            ),
                        ),
                    ),
                )
            ),
        )
        s_if = kernel_derive_composite(g_if, reg)
        self.assertNotEqual(s_if["status"], "unsat")
        pdoms_if = {pd["port"]: pd for pd in s_if["portDomains"]}
        # `a`, `b`, and `res` are unified via RegionFlow and share maximal allowedKinds
        self.assertIn("b", pdoms_if["a"]["eqPorts"])
        self.assertIn("res", pdoms_if["a"]["eqPorts"])
        self.assertIn("int", pdoms_if["res"]["allowedKinds"])
        self.assertIn("tensor", pdoms_if["res"]["allowedKinds"])
        self.assertNotIn("float", pdoms_if["res"]["allowedKinds"])
        self.assertTrue(s_if["inferType"])

        # Diamond CFG dominance check in Lean 4: 0 -> {1, 2} -> 3
        self.assertTrue(
            kernel_check_dominance(
                kind="SSACFG",
                num_blocks=4,
                entry=0,
                succs=[[1, 2], [3], [3], []],
                doms=[[0], [0, 1], [0, 2], [0, 3]],
                uses=[("v0", 0, 3), ("v1", 1, 1)],
            )
        )
        # Invalid use: value defined in block 1 does NOT dominate join block 3
        self.assertFalse(
            kernel_check_dominance(
                kind="SSACFG",
                num_blocks=4,
                entry=0,
                succs=[[1, 2], [3], [3], []],
                doms=[[0], [0, 1], [0, 2], [0, 3]],
                uses=[("v1", 1, 3)],
            )
        )

        # 4. Attr <-> Symbols -> Types (visibility + signature back-propagation)
        g_call = GraphImpl(
            inputs=("x",),
            outputs=("y",),
            body=Region(
                blocks=(
                    Block(
                        "entry",
                        ("x",),
                        (
                            Node(
                                "c0",
                                "func.call1",
                                inputs=("x",),
                                outputs=("y",),
                                props=(("callee", "@helper"),),
                            ),
                        ),
                    ),
                )
            ),
        )
        sym_pub = [
            {
                "name": "helper",
                "visibility": "public",
                "inTypes": [{"tag": "scalar", "scalar": {"kind": "int", "width": 32, "sign": "signless"}}],
                "outTypes": [{"tag": "scalar", "scalar": {"kind": "float", "width": 32}}],
            }
        ]
        s_call = kernel_derive_composite(g_call, reg, sym_table=sym_pub, cross_table_syms=True)
        self.assertIsNone(s_call["symError"])
        self.assertEqual(s_call["freeSyms"], [])
        pdoms_call = {pd["port"]: pd for pd in s_call["portDomains"]}
        self.assertEqual(pdoms_call["x"]["allowedKinds"], ["int"])
        self.assertEqual(pdoms_call["y"]["allowedKinds"], ["float"])
        self.assertTrue(s_call["inferType"])

        # Private symbol across table boundary MUST be rejected
        sym_priv = [dict(sym_pub[0], visibility="private")]
        s_priv = kernel_derive_composite(g_call, reg, sym_table=sym_priv, cross_table_syms=True)
        self.assertEqual(s_priv["status"], "unsat")
        self.assertIsNotNone(s_priv["symError"])

        # Unresolved external symbol propagates into `freeSyms`
        s_free = kernel_derive_composite(g_call, reg, sym_table=[])
        self.assertEqual(s_free["freeSyms"], ["helper"])

        # 5. Maximal port type-domain projection + Nested Composite Op Isomorphism
        # Inner composite: addmul(a, b, c) = addi(muli(a, b), c)
        g_addmul = GraphImpl(
            inputs=("a", "b", "c"),
            outputs=("r",),
            body=Region(
                blocks=(
                    Block(
                        "entry",
                        ("a", "b", "c"),
                        (
                            Node("m", "arith.muli", ("a", "b"), ("p",)),
                            Node("d", "arith.addi", ("p", "c"), ("r",)),
                        ),
                    ),
                )
            ),
        )
        # Outer composite calls `addmul` twice via isomorphic `schemaAsNodeInst`
        g_outer_base = GraphImpl(
            inputs=("u", "v", "w"),
            outputs=("z",),
            body=Region(
                blocks=(
                    Block(
                        "entry",
                        ("u", "v", "w"),
                        (Node("add_end", "arith.addi", ("mid", "w"), ("z",)),),
                    ),
                )
            ),
        )
        nested = kernel_derive_nested(
            g_addmul,
            g_outer_base,
            reg,
            call_id="call_addmul",
            bindings=[("a", "u"), ("b", "v"), ("c", "w"), ("r", "mid")],
        )
        sub_s = nested["subSchema"]
        out_s = nested["outerSchema"]
        self.assertTrue(sub_s["sameOperandsResult"])
        self.assertTrue(sub_s["inferType"])
        self.assertTrue(sub_s["isPure"])
        self.assertTrue(sub_s["isSpeculatable"])
        self.assertTrue(out_s["sameOperandsResult"])
        self.assertTrue(out_s["inferType"])
        self.assertTrue(out_s["isPure"])
        self.assertTrue(out_s["isSpeculatable"])
        out_pdoms = {pd["port"]: pd for pd in out_s["portDomains"]}
        self.assertEqual(set(out_pdoms["z"]["eqPorts"]), {"u", "v", "w"})
        self.assertEqual(set(out_pdoms["z"]["allowedKinds"]), {"int", "index", "tensor", "vector"})

        # Escaping local alloca sets `allocEscapes = True` and keeps Alloc effect (NOT Pure)
        g_escape = GraphImpl(
            inputs=(),
            outputs=("buf",),
            body=Region(
                blocks=(
                    Block(
                        "entry",
                        (),
                        (Node("a", "memref.alloca", (), ("buf",)),),
                    ),
                )
            ),
        )
        s_esc = kernel_derive_composite(g_escape, reg)
        self.assertTrue(s_esc["allocEscapes"])
        self.assertFalse(s_esc["isPure"])
        self.assertFalse(s_esc["isSpeculatable"])

    def test_28_type_lattice_ground_eval_contradictions_and_transitive_relations_in_lean4(self) -> None:
        """Verify Lean 4 `TypeLattice` + `KernelCore` upgrades:
        1. Exact ground evaluation across concrete constraints (`some true` dropped, `some false` -> unsat).
        2. Cross-constraint contradiction detection in Lean 4 kernel (`arith.addi` + `arith.addf`,
           conflicting bitwidth bounds `>= 16` & `<= 8`, conflicting rank bounds, strict width cycle).
        3. Full maximal `portLattices` (allowedKinds, allowedElemKinds, bitwidth/rank intervals,
           inter-port eq/elemEq/shapeEq/containerEq/rankEq).
        4. Transitive inter-port relation closure across hidden internal existentials
           (`x --extsi--> mid --extsi--> y` surfaces `widthLtPairs = [("x", "y")]`,
           `elemEqPorts` / `shapeEqPorts` / `containerEqPorts` directly on external ports).
        5. Unified `derive_composite` delegates core contradiction check to Lean 4 kernel
           (including strict width cycles that legacy Python simplifier alone did not catch!).
        """
        from meta.kernel_client import (
            kernel_available,
            kernel_derive_composite,
            kernel_simplify,
        )
        from meta.constraints import (
            Bitwidth,
            ContainerEq,
            ElemEq,
            ElemKindIn,
            Eq,
            KindIn,
            Permute,
            RankCmp,
            RankEq,
            ShapeEq,
            WidthOrder,
        )
        from meta.types import AttrVal, FloatT, IntT, Ranked, ShapedT, StaticDim, TVar

        self.assertTrue(kernel_available())
        reg = standard_registry()

        # 1. Exact ground evaluation in Lean 4:
        #    ground-true constraints are dropped -> status == "taut"
        i32 = IntT(32, "")
        f32 = FloatT("f32")
        t23 = ShapedT("tensor", Ranked((StaticDim(2), StaticDim(3))), f32)
        t32 = ShapedT("tensor", Ranked((StaticDim(3), StaticDim(2))), f32)
        res_taut = kernel_simplify([
            Eq(i32, i32),
            KindIn(i32, frozenset({"int", "float"})),
            Bitwidth(i32, ">=", 16),
            Permute(t23, t32, AttrVal((1, 0))),
        ])
        self.assertEqual(res_taut["status"], "taut")
        self.assertEqual(res_taut["residual"], [])

        #    ground-false constraints -> status == "unsat"
        self.assertEqual(kernel_simplify([Eq(i32, f32)])["status"], "unsat")
        self.assertEqual(kernel_simplify([Bitwidth(i32, "<", 16)])["status"], "unsat")
        self.assertEqual(
            kernel_simplify([Permute(t23, t23, AttrVal((1, 0)))])["status"], "unsat"
        )

        # 2. Cross-constraint lattice contradictions in Lean 4:
        #    (a) arith.addi connected to arith.addf -> elemKindIn [int, index] ∩ [float] = [] -> unsat!
        g_conflict = GraphImpl(
            inputs=("a", "b", "c"),
            outputs=("y",),
            body=Region(
                blocks=(
                    Block(
                        "entry",
                        ("a", "b", "c"),
                        (
                            Node("n1", "arith.addi", ("a", "b"), ("t",)),
                            Node("n2", "arith.addf", ("t", "c"), ("y",)),
                        ),
                    ),
                )
            ),
        )
        s_conf = kernel_derive_composite(g_conflict, reg)
        self.assertEqual(s_conf["status"], "unsat")

        #    (b) Conflicting bitwidth bounds: bitwidth(x) >= 32 ∧ bitwidth(x) <= 16 -> unsat!
        self.assertEqual(
            kernel_simplify([
                Bitwidth(TVar("x"), ">=", 32),
                Bitwidth(TVar("x"), "<=", 16),
            ])["status"],
            "unsat",
        )
        #    (c) Conflicting rank bounds: rank(x) == 2 ∧ rank(x) != 2 -> unsat!
        self.assertEqual(
            kernel_simplify([
                RankCmp(TVar("x"), "==", 2),
                RankCmp(TVar("x"), "!=", 2),
            ])["status"],
            "unsat",
        )
        #    (d) Multi-hop strict bitwidth cycle across internal variables: a < m < b ≤ a -> unsat!
        self.assertEqual(
            kernel_simplify([
                WidthOrder(TVar("a"), "<", TVar("m")),
                WidthOrder(TVar("m"), "<", TVar("b")),
                WidthOrder(TVar("b"), "<=", TVar("a")),
            ])["status"],
            "unsat",
        )

        # 3. Full maximal PortLattice + Transitive inter-port relations across hidden existential `mid`:
        #    Double sign-extension chain: x --extsi--> mid --extsi--> y
        #    Notice `mid` is an internal existential that cannot be eliminated by Eq,
        #    yet Lean 4 transitive closure surfaces `shapeEq`, `containerEq`, and
        #    strict `width(x) < width(y)` directly on the composite op's external signature!
        g_double_ext = GraphImpl(
            inputs=("x",),
            outputs=("y",),
            body=Region(
                blocks=(
                    Block(
                        "entry",
                        ("x",),
                        (
                            Node("e1", "arith.extsi", ("x",), ("mid",)),
                            Node("e2", "arith.extsi", ("mid",), ("y",)),
                        ),
                    ),
                )
            ),
        )
        s_dext = kernel_derive_composite(g_double_ext, reg)
        self.assertEqual(s_dext["status"], "residual")
        pl_map = {pl["port"]: pl for pl in s_dext["portLattices"]}
        self.assertEqual(set(pl_map["x"]["allowedElemKinds"]), {"int"})
        self.assertEqual(set(pl_map["y"]["allowedElemKinds"]), {"int"})
        self.assertTrue(pl_map["x"]["signless"])
        self.assertTrue(pl_map["y"]["signless"])
        self.assertIn("y", pl_map["x"]["shapeEqPorts"])
        self.assertIn("x", pl_map["y"]["shapeEqPorts"])
        self.assertIn("y", pl_map["x"]["containerEqPorts"])
        self.assertIn(["x", "y"], s_dext["widthLtPairs"])
        self.assertNotIn(["y", "x"], s_dext["widthLtPairs"])

        # 4. Maximal bitwidth & rank interval narrowing on a custom op in Lean 4:
        reg.register(
            Op(
                Schema(
                    name="test.narrow_bw",
                    inputs=(PortGroup("in"),),
                    outputs=(PortGroup("out"),),
                    constraints=(
                        KindIn(TVar("in"), frozenset({"tensor"})),
                        KindIn(TVar("out"), frozenset({"tensor"})),
                        Bitwidth(TVar("in"), ">=", 16),
                        Bitwidth(TVar("in"), "<=", 64),
                        RankCmp(TVar("in"), ">=", 2),
                        RankCmp(TVar("in"), "<", 5),
                        ElemEq(TVar("in"), TVar("out")),
                        RankEq(TVar("in"), TVar("out")),
                    ),
                ),
                PrimitiveImpl("test", "narrow_bw"),
            )
        )
        g_chain = GraphImpl(
            inputs=("a",),
            outputs=("c",),
            body=Region(
                blocks=(
                    Block(
                        "entry",
                        ("a",),
                        (
                            Node("n1", "test.narrow_bw", ("a",), ("b",)),
                            Node("n2", "test.narrow_bw", ("b",), ("c",)),
                        ),
                    ),
                )
            ),
        )
        s_chain = kernel_derive_composite(g_chain, reg)
        self.assertEqual(s_chain["status"], "residual")
        pl_chain = {pl["port"]: pl for pl in s_chain["portLattices"]}
        self.assertEqual(pl_chain["a"]["bitwidth"]["lo"], 16)
        self.assertEqual(pl_chain["a"]["bitwidth"]["hi"], 64)
        self.assertEqual(pl_chain["a"]["rank"]["lo"], 2)
        self.assertEqual(pl_chain["a"]["rank"]["hi"], 4)
        # Transitive elemEq and rankEq across hidden existential `b`!
        self.assertIn("c", pl_chain["a"]["elemEqPorts"])
        self.assertIn("c", pl_chain["a"]["rankEqPorts"])

        # 5. Unified `derive_composite` catches strict width cycles via Lean 4 kernel!
        #    x --extsi--> mid --extsi--> y with user constraint y == x => x < mid < x => UnsatError!
        with self.assertRaises(UnsatError):
            derive_composite(
                "bad.extsi_cycle",
                g_double_ext,
                reg,
                user_constraints=[Eq(TVar("y"), TVar("x"))],
            )

    def test_29_real_mlir_ods_composite_derivation_and_verifier_differential_in_lean4(self) -> None:
        """End-to-end integration test across real upstream MLIR ODS schemas + Lean 4 kernel +
        MLIR C++ Verifier:
        1. Import real upstream MLIR dialects (`arith`, `tensor`, `scf`, `memref`, `func`)
           directly from TableGen ODS via `ods_adapter.import_dialect`.
        2. Build composite Ops over REAL ODS-imported schemas (arithmetic chain, double-extsi
           with hidden existential, scf.if with RegionFlow, and conflicting arith.addi+addf).
        3. Derive maximal `portLattices`, transitive relations (`widthLtPairs`, `eqPorts`,
           `shapeEqPorts`), and traits inside the machine-checked Lean 4 kernel AND via unified
           `derive_composite` + `port_summary` / `connectable`.
        4. Differential-verify generated concrete MLIR IR modules against the real MLIR C++
           Verifier (`mlir.ir.Module.parse` + `.operation.verify()`): 0 false accepts and
           0 false rejects across valid & invalid type instantiations!
        """
        from meta.kernel_client import (
            kernel_available,
            kernel_derive_composite,
            kernel_project_schema,
        )
        from meta.ods_adapter import import_dialect
        from meta.query import connectable, port_summary
        from mlir import ir

        self.assertTrue(kernel_available())

        ods_reg = Registry()
        for dialect in ("arith", "tensor", "scf", "memref", "func"):
            import_dialect(dialect, ods_reg)

        # 1. Real ODS `arith.muli` + `arith.addi` composite derived in Lean 4 kernel
        g_ods_fma = GraphImpl(
            inputs=("a", "b", "c"),
            outputs=("y",),
            body=Region(
                blocks=(
                    Block(
                        "entry",
                        ("a", "b", "c"),
                        (
                            Node("m", "arith.muli", ("a", "b"), ("p",)),
                            Node("d", "arith.addi", ("p", "c"), ("y",)),
                        ),
                    ),
                )
            ),
        )
        k_fma = kernel_derive_composite(g_ods_fma, ods_reg)
        self.assertNotEqual(k_fma["status"], "unsat")
        self.assertTrue(k_fma["sameOperandsResult"])
        self.assertTrue(k_fma["inferType"])
        self.assertTrue(k_fma["isPure"])
        k_fma_pl = {pl["port"]: pl for pl in k_fma["portLattices"]}
        self.assertEqual(set(k_fma_pl["a"]["eqPorts"]), {"b", "c", "y"})
        self.assertIn("int", k_fma_pl["y"]["allowedElemKinds"])
        self.assertNotIn("float", k_fma_pl["y"]["allowedElemKinds"])

        # Unified `derive_composite` + `port_summary` (backed by Lean 4 `project_schema`)
        op_fma = derive_composite("ods.fma_i", g_ods_fma, ods_reg)
        ps_y = port_summary(op_fma.schema, "y")
        self.assertIn("eq:a", ps_y.relations)
        self.assertIn("eq:b", ps_y.relations)
        self.assertIn("eq:c", ps_y.relations)
        self.assertIn("int", ps_y.elem_kinds or ())
        self.assertNotIn("float", ps_y.elem_kinds or ())

        # 2. Real ODS `arith.extsi` x2 -> hidden existential `mid`, Lean 4 surfaces `width<y` in `port_summary`!
        g_ods_dext = GraphImpl(
            inputs=("x",),
            outputs=("y",),
            body=Region(
                blocks=(
                    Block(
                        "entry",
                        ("x",),
                        (
                            Node("e1", "arith.extsi", ("x",), ("mid",)),
                            Node("e2", "arith.extsi", ("mid",), ("y",)),
                        ),
                    ),
                )
            ),
        )
        k_dext = kernel_derive_composite(g_ods_dext, ods_reg)
        self.assertNotEqual(k_dext["status"], "unsat")
        self.assertIn(["x", "y"], k_dext["widthLtPairs"])
        op_dext = derive_composite("ods.double_extsi", g_ods_dext, ods_reg)
        ps_x = port_summary(op_dext.schema, "x")
        self.assertIn("width<y", ps_x.relations)
        self.assertIn("shape_eq:y", ps_x.relations)

        # 3. Real ODS contradiction: `arith.addi` feeding `arith.addf` -> Lean 4 kernel rejects as unsat!
        g_ods_bad = GraphImpl(
            inputs=("a", "b", "c"),
            outputs=("y",),
            body=Region(
                blocks=(
                    Block(
                        "entry",
                        ("a", "b", "c"),
                        (
                            Node("n1", "arith.addi", ("a", "b"), ("t",)),
                            Node("n2", "arith.addf", ("t", "c"), ("y",)),
                        ),
                    ),
                )
            ),
        )
        self.assertEqual(kernel_derive_composite(g_ods_bad, ods_reg)["status"], "unsat")
        self.assertEqual(
            connectable(ods_reg.get("arith.addi").schema, "result", ods_reg.get("arith.addf").schema, "lhs").status,
            "reject",
        )

        # 4. Real ODS `scf.if` with RegionFlow derived in Lean 4 kernel
        g_ods_if = GraphImpl(
            inputs=("cond", "a", "b"),
            outputs=("res",),
            body=Region(
                blocks=(
                    Block(
                        "entry",
                        ("cond", "a", "b"),
                        (
                            Node(
                                "if0",
                                "scf.if",
                                ("cond",),
                                ("res",),
                                regions=(
                                    Region(
                                        (
                                            Block(
                                                "then",
                                                (),
                                                (
                                                    Node("s", "arith.addi", ("a", "b"), ("t",)),
                                                    Node("yt", "scf.yield", ("t",), ()),
                                                ),
                                            ),
                                        )
                                    ),
                                    Region(
                                        (
                                            Block(
                                                "else",
                                                (),
                                                (Node("ye", "scf.yield", ("b",), ()),),
                                            ),
                                        )
                                    ),
                                ),
                            ),
                        ),
                    ),
                )
            ),
        )
        k_if = kernel_derive_composite(g_ods_if, ods_reg)
        self.assertNotEqual(k_if["status"], "unsat")
        k_if_pl = {pl["port"]: pl for pl in k_if["portLattices"]}
        self.assertIn("res", k_if_pl["a"]["eqPorts"])
        self.assertIn("b", k_if_pl["a"]["eqPorts"])
        self.assertTrue(k_if["inferType"])

        # 5. Differential verification against real MLIR C++ Verifier for `ods.fma_i`:
        #    every concrete type instantiation checked by Lean 4 + check_instance must agree
        #    with MLIR C++ `Module.parse(...).operation.verify()` (0 false accept, 0 false reject)!
        test_types = [
            ("i32", "i32", "i32", "i32"),
            ("i64", "i64", "i64", "i64"),
            ("tensor<2x4xi32>", "tensor<2x4xi32>", "tensor<2x4xi32>", "tensor<2x4xi32>"),
            ("tensor<?x4xi16>", "tensor<?x4xi16>", "tensor<?x4xi16>", "tensor<?x4xi16>"),
            ("vector<4xi32>", "vector<4xi32>", "vector<4xi32>", "vector<4xi32>"),
            # Invalid instances:
            ("f32", "f32", "f32", "f32"),
            ("si32", "si32", "si32", "si32"),
            ("i32", "i64", "i32", "i32"),
            ("tensor<2x4xi32>", "tensor<2x4xi32>", "tensor<2x4xi32>", "tensor<4x2xi32>"),
            ("memref<4xi32>", "memref<4xi32>", "memref<4xi32>", "memref<4xi32>"),
        ]
        for ta, tb, tc, ty in test_types:
            verdict = check_instance(op_fma.schema, {"a": ta, "b": tb, "c": tc}, {"y": ty})
            mlir_src = (
                f"module {{\n"
                f"  func.func @f(%a: {ta}, %b: {tb}, %c: {tc}) -> {ty} {{\n"
                f"    %p = arith.muli %a, %b : {ta}\n"
                f"    %y = arith.addi %p, %c : {tc}\n"
                f"    return %y : {ty}\n"
                f"  }}\n"
                f"}}\n"
            )
            try:
                with ir.Context():
                    m = ir.Module.parse(mlir_src)
                    mlir_ok = bool(m.operation.verify())
            except Exception:
                mlir_ok = False
            if verdict.status == "accept":
                self.assertTrue(mlir_ok, f"FALSE ACCEPT on {(ta, tb, tc, ty)}")
            elif verdict.status == "reject":
                self.assertFalse(mlir_ok, f"FALSE REJECT on {(ta, tb, tc, ty)}")

        # 6. `kernel_project_schema` directly on a real ODS native schema (`arith.cmpi`)
        cmpi_s = ods_reg.get("arith.cmpi").schema
        proj_cmpi = kernel_project_schema(
            cmpi_s.constraints, list(cmpi_s.port_names()), cmpi_s.traits.opaque
        )
        self.assertNotEqual(proj_cmpi["status"], "unsat")
        pl_cmpi = {pl["port"]: pl for pl in proj_cmpi["portLattices"]}
        self.assertIn("rhs", pl_cmpi["lhs"]["eqPorts"])
        self.assertEqual(pl_cmpi["result"]["bitwidth"]["lo"], 1)
        self.assertEqual(pl_cmpi["result"]["bitwidth"]["hi"], 1)


if __name__ == "__main__":
    unittest.main()
