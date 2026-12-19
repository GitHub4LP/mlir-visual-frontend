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
        from meta.lean_export import export_pure_effect_proof, find_lean_bin, verify_lean_code
        if find_lean_bin() is not None:
            lean_src = export_pure_effect_proof(comp_mem_op, reg)
            ok, out = verify_lean_code(lean_src)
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
            ok_esc, _ = verify_lean_code(export_pure_effect_proof(esc_op, reg))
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
        self.assertEqual(check_instance(comp_if, {"cond": "i1", "x": "i32", "y": "i32"}, {"res": "i32"}).status, "unknown")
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
        # C == T == bias == Y, and all must be tensor<...xf*>!
        self.assertEqual(
            check_instance(
                comp_mm_t,
                {"A": "tensor<4x8xf32>", "B": "tensor<8x16xf32>", "C": "tensor<4x16xf32>", "bias": "tensor<4x16xf32>"},
                {"Y": "tensor<4x16xf32>"},
            ).status,
            "unknown",  # LinalgOp/ContractionOpInterface remain honestly Opaque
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
            "unknown",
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
        self.assertEqual(check_instance(s2, {"in0": "i1", "in1": "f64", "in2": "f64"}, {out2: "f64"}).status, "unknown")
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

        # 6. End-to-end verified rewrite loop: MLIR IR -> 6-dim Schema -> Lean 4 BitVec w proof -> MLIR LLVM JIT
        from meta.ir_bridge import jit_run_i32
        from meta.lean_export import export_arith_equiv_proof

        dist_src = """
        func.func @dist_src(%a: i32, %b: i32, %c: i32) -> i32 attributes { llvm.emit_c_interface } {
          %m1 = arith.muli %a, %b : i32
          %m2 = arith.muli %a, %c : i32
          %y = arith.addi %m1, %m2 : i32
          return %y : i32
        }
        """
        dist_dst = """
        func.func @dist_dst(%a: i32, %b: i32, %c: i32) -> i32 attributes { llvm.emit_c_interface } {
          %s = arith.addi %b, %c : i32
          %y = arith.muli %a, %s : i32
          return %y : i32
        }
        """
        dist_bad = """
        func.func @dist_bad(%a: i32, %b: i32, %c: i32) -> i32 attributes { llvm.emit_c_interface } {
          %m1 = arith.muli %a, %b : i32
          %y = arith.addi %m1, %c : i32
          return %y : i32
        }
        """
        g_ds, _, _ = parse_mlir_func_to_graph(dist_src)
        g_dd, _, _ = parse_mlir_func_to_graph(dist_dst)
        g_db, _, _ = parse_mlir_func_to_graph(dist_bad)
        s_ds = derive_composite("rw.dist_src", g_ds, reg).schema
        s_dd = derive_composite("rw.dist_dst", g_dd, reg).schema
        self.assertIn("Pure", s_ds.traits.derived)
        self.assertIn("Pure", s_dd.traits.derived)
        self.assertEqual(s_ds.traits.opaque, ())
        self.assertEqual(s_dd.traits.opaque, ())

        # Lean 4 polymorphic BitVec w proof (valid rewrite accepted, invalid rewrite rejected)
        if find_lean_bin() is not None:
            ok_dist, out_dist = verify_lean_code(export_arith_equiv_proof("dist", g_ds, g_dd))
            self.assertTrue(ok_dist, f"Lean 4 failed distributivity proof: {out_dist}")
            ok_bad, _ = verify_lean_code(export_arith_equiv_proof("dist_bad", g_db, g_dd))
            self.assertFalse(ok_bad, "Lean 4 must reject invalid rewrite a*b+c = a*(b+c)")

            xor_src = """
            func.func @xor_src(%a: i32, %b: i32) -> i32 {
              %t = arith.xori %a, %b : i32
              %y = arith.xori %t, %b : i32
              return %y : i32
            }
            """
            xor_dst = """
            func.func @xor_dst(%a: i32, %b: i32) -> i32 {
              return %a : i32
            }
            """
            g_xs, _, _ = parse_mlir_func_to_graph(xor_src)
            g_xd, _, _ = parse_mlir_func_to_graph(xor_dst)
            ok_xor, out_xor = verify_lean_code(export_arith_equiv_proof("xor_cancel", g_xs, g_xd))
            self.assertTrue(ok_xor, f"Lean 4 failed xor cancellation proof: {out_xor}")

        # Real MLIR -> LLVM lowering + JIT execution (including overflow wraparound edge cases)
        for sample in ((7, 3, 5), (-13, 42, -9), (0x7FFFFFFF, 2, 3), (-0x80000000, 3, 5)):
            r1 = jit_run_i32(dist_src, "dist_src", sample)
            r2 = jit_run_i32(dist_dst, "dist_dst", sample)
            self.assertEqual(r1, r2, f"MLIR JIT mismatch on {sample}: {r1} != {r2}")

        # 7. Cross-dialect scf.if -> arith.select & Verify-Before-Rewrite engine + MLIR re-emission + JIT
        from meta.ir_bridge import emit_mlir_func_i32, verify_mlir_src
        from meta.rewrite import RewriteRule, apply_rule, apply_rules, certify_rule

        if find_lean_bin() is not None:
            # 7a. Cross-dialect scf.if <-> arith.select & sinking equivalence
            if_src = """
            func.func @if_sink(%c: i1, %a: i32, %b: i32, %d: i32) -> i32 {
              %r = scf.if %c -> (i32) {
                %t = arith.addi %a, %b : i32
                scf.yield %t : i32
              } else {
                %f = arith.addi %a, %d : i32
                scf.yield %f : i32
              }
              return %r : i32
            }
            """
            sel_dst = """
            func.func @sel_sink(%c: i1, %a: i32, %b: i32, %d: i32) -> i32 {
              %s = arith.select %c, %b, %d : i32
              %r = arith.addi %a, %s : i32
              return %r : i32
            }
            """
            g_ifs, _, _ = parse_mlir_func_to_graph(if_src)
            g_seld, _, _ = parse_mlir_func_to_graph(sel_dst)
            ok_if, out_if = verify_lean_code(export_arith_equiv_proof("scf_if_to_select_sink", g_ifs, g_seld))
            self.assertTrue(ok_if, f"Lean 4 failed scf.if -> arith.select sink proof: {out_if}")

            # 7b. Signed vs unsigned comparison must be rejected by Lean 4!
            cmp_slt = """
            func.func @cmp_s(%a: i32, %b: i32) -> i32 {
              %c = arith.cmpi slt, %a, %b : i32
              %r = arith.select %c, %a, %b : i32
              return %r : i32
            }
            """
            cmp_ult = """
            func.func @cmp_u(%a: i32, %b: i32) -> i32 {
              %c = arith.cmpi ult, %a, %b : i32
              %r = arith.select %c, %a, %b : i32
              return %r : i32
            }
            """
            g_cs, _, _ = parse_mlir_func_to_graph(cmp_slt)
            g_cu, _, _ = parse_mlir_func_to_graph(cmp_ult)
            ok_cmp, _ = verify_lean_code(export_arith_equiv_proof("slt_vs_ult", g_cs, g_cu))
            self.assertFalse(ok_cmp, "Lean 4 must reject slt == ult")

            # 7c. Verify-Before-Rewrite engine on 5-op program -> 2-op program -> re-emit MLIR -> JIT
            rule_dist = certify_rule(RewriteRule("factor_dist", g_ds, g_dd), reg)
            rule_xor = certify_rule(RewriteRule("xor_cancel", g_xs, g_xd), reg)
            rule_bad = certify_rule(RewriteRule("bad_factor", g_db, g_dd), reg)
            self.assertTrue(rule_dist.certified, rule_dist.reason)
            self.assertTrue(rule_xor.certified, rule_xor.reason)
            self.assertFalse(rule_bad.certified)

            prog_src = """
            func.func @prog_orig(%a: i32, %b: i32, %c: i32, %k: i32) -> i32 attributes { llvm.emit_c_interface } {
              %m1 = arith.muli %a, %b : i32
              %m2 = arith.muli %a, %c : i32
              %sum = arith.addi %m1, %m2 : i32
              %x1 = arith.xori %sum, %k : i32
              %x2 = arith.xori %x1, %k : i32
              return %x2 : i32
            }
            """
            g_prog, _, _ = parse_mlir_func_to_graph(prog_src)
            self.assertEqual(len(g_prog.body.blocks[0].nodes), 5)

            # Uncertified rule MUST be refused
            with self.assertRaises(ValueError):
                apply_rule(g_prog, rule_bad)

            # Certified rules shrink 5 ops -> 2 ops
            g_opt, applied = apply_rules(g_prog, [rule_dist, rule_xor])
            self.assertEqual(set(applied), {"factor_dist", "xor_cancel"})
            self.assertEqual(len(g_opt.body.blocks[0].nodes), 2)

            # Re-emit optimized GraphImpl as real MLIR, verify, and JIT-compare bit-for-bit!
            opt_mlir = emit_mlir_func_i32(g_opt, "prog_opt")
            self.assertTrue(verify_mlir_src(opt_mlir), f"Re-emitted MLIR failed verify:\n{opt_mlir}")
            for sample in ((7, 3, 5, 99), (-11, 23, -17, 0x5555), (0x7FFFFFFF, 2, 3, -1)):
                v_orig = jit_run_i32(prog_src, "prog_orig", sample)
                v_opt = jit_run_i32(opt_mlir, "prog_opt", sample)
                self.assertEqual(v_orig, v_opt, f"JIT mismatch after verified rewrite on {sample}")

            # 8. Linalg tensor algebra: Lean 4 all-dim/all-bitwidth certificates + MLIR linalg->LLVM JIT
            from meta.lean_export import export_linalg_equiv_proof

            ok_lfuse, out_lfuse = verify_lean_code(export_linalg_equiv_proof(
                "matmul_add_fusion",
                ("m", "k", "n"),
                (("A", "m", "k"), ("B", "k", "n"), ("C", "k", "n")),
                "matAdd (matMul A B) (matMul A C)",
                "matMul A (matAdd B C)",
            ))
            self.assertTrue(ok_lfuse, f"Lean 4 failed matmul+add fusion: {out_lfuse}")

            ok_lassoc, out_lassoc = verify_lean_code(export_linalg_equiv_proof(
                "matmul_assoc",
                ("m", "k", "l", "n"),
                (("A", "m", "k"), ("B", "k", "l"), ("C", "l", "n")),
                "matMul (matMul A B) C",
                "matMul A (matMul B C)",
            ))
            self.assertTrue(ok_lassoc, f"Lean 4 failed matmul assoc: {out_lassoc}")

            ok_ltrans, out_ltrans = verify_lean_code(export_linalg_equiv_proof(
                "matmul_trans_simp",
                ("m", "k", "n"),
                (("A", "k", "m"), ("B", "k", "n")),
                "matTrans (matMul (matTrans A) B)",
                "matMul (matTrans B) A",
            ))
            self.assertTrue(ok_ltrans, f"Lean 4 failed transpose-matmul simp: {out_ltrans}")

            ok_lbad, _ = verify_lean_code(export_linalg_equiv_proof(
                "matmul_noncomm",
                ("n",),
                (("A", "n", "n"), ("B", "n", "n")),
                "matMul A B",
                "matMul B A",
            ))
            self.assertFalse(ok_lbad, "Lean 4 must reject false matmul commutativity A*B = B*A")

            # Real MLIR linalg.matmul + linalg.add lowering -> LLVM JIT: A*B + A*C vs A*(B+C)
            linalg_unfused = """
            func.func @mm_unfused(%a0: i32, %a1: i32, %a2: i32, %a3: i32,
                                  %b0: i32, %b1: i32, %b2: i32, %b3: i32,
                                  %c0v: i32, %c1v: i32, %c2v: i32, %c3v: i32) -> i32 attributes { llvm.emit_c_interface } {
              %i0 = arith.constant 0 : index
              %i1 = arith.constant 1 : index
              %z = arith.constant 0 : i32
              %A = memref.alloca() : memref<2x2xi32>
              %B = memref.alloca() : memref<2x2xi32>
              %C = memref.alloca() : memref<2x2xi32>
              %P1 = memref.alloca() : memref<2x2xi32>
              %P2 = memref.alloca() : memref<2x2xi32>
              %Y = memref.alloca() : memref<2x2xi32>
              memref.store %a0, %A[%i0, %i0] : memref<2x2xi32>
              memref.store %a1, %A[%i0, %i1] : memref<2x2xi32>
              memref.store %a2, %A[%i1, %i0] : memref<2x2xi32>
              memref.store %a3, %A[%i1, %i1] : memref<2x2xi32>
              memref.store %b0, %B[%i0, %i0] : memref<2x2xi32>
              memref.store %b1, %B[%i0, %i1] : memref<2x2xi32>
              memref.store %b2, %B[%i1, %i0] : memref<2x2xi32>
              memref.store %b3, %B[%i1, %i1] : memref<2x2xi32>
              memref.store %c0v, %C[%i0, %i0] : memref<2x2xi32>
              memref.store %c1v, %C[%i0, %i1] : memref<2x2xi32>
              memref.store %c2v, %C[%i1, %i0] : memref<2x2xi32>
              memref.store %c3v, %C[%i1, %i1] : memref<2x2xi32>
              linalg.fill ins(%z : i32) outs(%P1 : memref<2x2xi32>)
              linalg.fill ins(%z : i32) outs(%P2 : memref<2x2xi32>)
              linalg.matmul ins(%A, %B : memref<2x2xi32>, memref<2x2xi32>) outs(%P1 : memref<2x2xi32>)
              linalg.matmul ins(%A, %C : memref<2x2xi32>, memref<2x2xi32>) outs(%P2 : memref<2x2xi32>)
              linalg.add ins(%P1, %P2 : memref<2x2xi32>, memref<2x2xi32>) outs(%Y : memref<2x2xi32>)
              %y0 = memref.load %Y[%i0, %i0] : memref<2x2xi32>
              %y1 = memref.load %Y[%i0, %i1] : memref<2x2xi32>
              %y2 = memref.load %Y[%i1, %i0] : memref<2x2xi32>
              %y3 = memref.load %Y[%i1, %i1] : memref<2x2xi32>
              %k1 = arith.constant 3 : i32
              %k2 = arith.constant 7 : i32
              %k3 = arith.constant 13 : i32
              %t1 = arith.muli %y1, %k1 : i32
              %t2 = arith.muli %y2, %k2 : i32
              %t3 = arith.muli %y3, %k3 : i32
              %s0 = arith.addi %y0, %t1 : i32
              %s1 = arith.addi %s0, %t2 : i32
              %s2 = arith.addi %s1, %t3 : i32
              return %s2 : i32
            }
            """
            linalg_fused = """
            func.func @mm_fused(%a0: i32, %a1: i32, %a2: i32, %a3: i32,
                                %b0: i32, %b1: i32, %b2: i32, %b3: i32,
                                %c0v: i32, %c1v: i32, %c2v: i32, %c3v: i32) -> i32 attributes { llvm.emit_c_interface } {
              %i0 = arith.constant 0 : index
              %i1 = arith.constant 1 : index
              %z = arith.constant 0 : i32
              %A = memref.alloca() : memref<2x2xi32>
              %B = memref.alloca() : memref<2x2xi32>
              %C = memref.alloca() : memref<2x2xi32>
              %S = memref.alloca() : memref<2x2xi32>
              %Y = memref.alloca() : memref<2x2xi32>
              memref.store %a0, %A[%i0, %i0] : memref<2x2xi32>
              memref.store %a1, %A[%i0, %i1] : memref<2x2xi32>
              memref.store %a2, %A[%i1, %i0] : memref<2x2xi32>
              memref.store %a3, %A[%i1, %i1] : memref<2x2xi32>
              memref.store %b0, %B[%i0, %i0] : memref<2x2xi32>
              memref.store %b1, %B[%i0, %i1] : memref<2x2xi32>
              memref.store %b2, %B[%i1, %i0] : memref<2x2xi32>
              memref.store %b3, %B[%i1, %i1] : memref<2x2xi32>
              memref.store %c0v, %C[%i0, %i0] : memref<2x2xi32>
              memref.store %c1v, %C[%i0, %i1] : memref<2x2xi32>
              memref.store %c2v, %C[%i1, %i0] : memref<2x2xi32>
              memref.store %c3v, %C[%i1, %i1] : memref<2x2xi32>
              linalg.add ins(%B, %C : memref<2x2xi32>, memref<2x2xi32>) outs(%S : memref<2x2xi32>)
              linalg.fill ins(%z : i32) outs(%Y : memref<2x2xi32>)
              linalg.matmul ins(%A, %S : memref<2x2xi32>, memref<2x2xi32>) outs(%Y : memref<2x2xi32>)
              %y0 = memref.load %Y[%i0, %i0] : memref<2x2xi32>
              %y1 = memref.load %Y[%i0, %i1] : memref<2x2xi32>
              %y2 = memref.load %Y[%i1, %i0] : memref<2x2xi32>
              %y3 = memref.load %Y[%i1, %i1] : memref<2x2xi32>
              %k1 = arith.constant 3 : i32
              %k2 = arith.constant 7 : i32
              %k3 = arith.constant 13 : i32
              %t1 = arith.muli %y1, %k1 : i32
              %t2 = arith.muli %y2, %k2 : i32
              %t3 = arith.muli %y3, %k3 : i32
              %s0 = arith.addi %y0, %t1 : i32
              %s1 = arith.addi %s0, %t2 : i32
              %s2 = arith.addi %s1, %t3 : i32
              return %s2 : i32
            }
            """
            for mat_in in (
                (1, 2, 3, 4, 5, 6, 7, 8, -2, 3, 9, -4),
                (0x7FFFFFFF, -3, 5, 11, 2, -7, 13, 17, 19, -23, 29, 31),
            ):
                u_val = jit_run_i32(linalg_unfused, "mm_unfused", mat_in)
                f_val = jit_run_i32(linalg_fused, "mm_fused", mat_in)
                self.assertEqual(u_val, f_val, f"Linalg JIT mismatch on {mat_in}: {u_val} != {f_val}")

            # 9. End-to-end Verify-Before-Rewrite on real tensor-mode MLIR Linalg IR:
            #    Parse MLIR rules -> 6-dim Schema + Lean 4 LinalgSem (all dims, all w)
            #    -> Apply certified rules to non-square (3x2, 3x4) tensor program
            #    -> Re-emit MLIR -> MLIR Verifier -> one-shot-bufferize -> LLVM JIT!
            from meta.ir_bridge import emit_mlir_linalg_func

            # Rule A: matmul_add_fusion: A*B + A*C -> A*(B + C)
            r_fuse_pat, _, _ = parse_mlir_func_to_graph("""
            func.func @pat(%A: tensor<2x2xi32>, %B: tensor<2x2xi32>, %C: tensor<2x2xi32>) -> tensor<2x2xi32> {
              %z = arith.constant 0 : i32
              %e1 = tensor.empty() : tensor<2x2xi32>
              %i1 = linalg.fill ins(%z : i32) outs(%e1 : tensor<2x2xi32>) -> tensor<2x2xi32>
              %p1 = linalg.matmul ins(%A, %B : tensor<2x2xi32>, tensor<2x2xi32>) outs(%i1 : tensor<2x2xi32>) -> tensor<2x2xi32>
              %e2 = tensor.empty() : tensor<2x2xi32>
              %i2 = linalg.fill ins(%z : i32) outs(%e2 : tensor<2x2xi32>) -> tensor<2x2xi32>
              %p2 = linalg.matmul ins(%A, %C : tensor<2x2xi32>, tensor<2x2xi32>) outs(%i2 : tensor<2x2xi32>) -> tensor<2x2xi32>
              %e3 = tensor.empty() : tensor<2x2xi32>
              %y = linalg.add ins(%p1, %p2 : tensor<2x2xi32>, tensor<2x2xi32>) outs(%e3 : tensor<2x2xi32>) -> tensor<2x2xi32>
              return %y : tensor<2x2xi32>
            }
            """)
            r_fuse_rep, _, _ = parse_mlir_func_to_graph("""
            func.func @rep(%A: tensor<2x2xi32>, %B: tensor<2x2xi32>, %C: tensor<2x2xi32>) -> tensor<2x2xi32> {
              %z = arith.constant 0 : i32
              %e1 = tensor.empty() : tensor<2x2xi32>
              %s = linalg.add ins(%B, %C : tensor<2x2xi32>, tensor<2x2xi32>) outs(%e1 : tensor<2x2xi32>) -> tensor<2x2xi32>
              %e2 = tensor.empty() : tensor<2x2xi32>
              %i = linalg.fill ins(%z : i32) outs(%e2 : tensor<2x2xi32>) -> tensor<2x2xi32>
              %y = linalg.matmul ins(%A, %s : tensor<2x2xi32>, tensor<2x2xi32>) outs(%i : tensor<2x2xi32>) -> tensor<2x2xi32>
              return %y : tensor<2x2xi32>
            }
            """)

            # Rule B: transpose_matmul_left_trans: (A^T * B)^T -> B^T * A
            r_tr_pat, _, _ = parse_mlir_func_to_graph("""
            func.func @pat(%A: tensor<2x2xi32>, %B: tensor<2x2xi32>) -> tensor<2x2xi32> {
              %z = arith.constant 0 : i32
              %e1 = tensor.empty() : tensor<2x2xi32>
              %At = linalg.transpose ins(%A : tensor<2x2xi32>) outs(%e1 : tensor<2x2xi32>) permutation = [1, 0]
              %e2 = tensor.empty() : tensor<2x2xi32>
              %i = linalg.fill ins(%z : i32) outs(%e2 : tensor<2x2xi32>) -> tensor<2x2xi32>
              %p = linalg.matmul ins(%At, %B : tensor<2x2xi32>, tensor<2x2xi32>) outs(%i : tensor<2x2xi32>) -> tensor<2x2xi32>
              %e3 = tensor.empty() : tensor<2x2xi32>
              %y = linalg.transpose ins(%p : tensor<2x2xi32>) outs(%e3 : tensor<2x2xi32>) permutation = [1, 0]
              return %y : tensor<2x2xi32>
            }
            """)
            r_tr_rep, _, _ = parse_mlir_func_to_graph("""
            func.func @rep(%A: tensor<2x2xi32>, %B: tensor<2x2xi32>) -> tensor<2x2xi32> {
              %z = arith.constant 0 : i32
              %e1 = tensor.empty() : tensor<2x2xi32>
              %Bt = linalg.transpose ins(%B : tensor<2x2xi32>) outs(%e1 : tensor<2x2xi32>) permutation = [1, 0]
              %e2 = tensor.empty() : tensor<2x2xi32>
              %i = linalg.fill ins(%z : i32) outs(%e2 : tensor<2x2xi32>) -> tensor<2x2xi32>
              %y = linalg.matmul ins(%Bt, %A : tensor<2x2xi32>, tensor<2x2xi32>) outs(%i : tensor<2x2xi32>) -> tensor<2x2xi32>
              return %y : tensor<2x2xi32>
            }
            """)

            # Negative rule 1: dropping non-zero DPS accumulator C in linalg.matmul ins(A, B) outs(C)
            r_acc_pat, _, _ = parse_mlir_func_to_graph("""
            func.func @pat(%A: tensor<2x2xi32>, %B: tensor<2x2xi32>, %C: tensor<2x2xi32>) -> tensor<2x2xi32> {
              %y = linalg.matmul ins(%A, %B : tensor<2x2xi32>, tensor<2x2xi32>) outs(%C : tensor<2x2xi32>) -> tensor<2x2xi32>
              return %y : tensor<2x2xi32>
            }
            """)
            r_acc_bad, _, _ = parse_mlir_func_to_graph("""
            func.func @bad(%A: tensor<2x2xi32>, %B: tensor<2x2xi32>, %C: tensor<2x2xi32>) -> tensor<2x2xi32> {
              %z = arith.constant 0 : i32
              %e = tensor.empty() : tensor<2x2xi32>
              %i = linalg.fill ins(%z : i32) outs(%e : tensor<2x2xi32>) -> tensor<2x2xi32>
              %y = linalg.matmul ins(%A, %B : tensor<2x2xi32>, tensor<2x2xi32>) outs(%i : tensor<2x2xi32>) -> tensor<2x2xi32>
              return %y : tensor<2x2xi32>
            }
            """)

            # Negative rule 2: reading uninitialized tensor.empty in linalg.matmul outs
            r_uninit_pat, _, _ = parse_mlir_func_to_graph("""
            func.func @bad_uninit(%A: tensor<2x2xi32>, %B: tensor<2x2xi32>) -> tensor<2x2xi32> {
              %e = tensor.empty() : tensor<2x2xi32>
              %y = linalg.matmul ins(%A, %B : tensor<2x2xi32>, tensor<2x2xi32>) outs(%e : tensor<2x2xi32>) -> tensor<2x2xi32>
              return %y : tensor<2x2xi32>
            }
            """)

            rule_lfuse = certify_rule(RewriteRule("linalg_matmul_add_fusion", r_fuse_pat, r_fuse_rep), reg)
            rule_ltrans = certify_rule(RewriteRule("linalg_trans_matmul", r_tr_pat, r_tr_rep), reg)
            rule_lbad_acc = certify_rule(RewriteRule("linalg_drop_accum", r_acc_pat, r_acc_bad), reg)
            rule_lbad_uninit = certify_rule(RewriteRule("linalg_uninit_accum", r_uninit_pat, r_uninit_pat), reg)
            self.assertTrue(rule_lfuse.certified, rule_lfuse.reason)
            self.assertTrue(rule_ltrans.certified, rule_ltrans.reason)
            self.assertFalse(rule_lbad_acc.certified, "Lean 4 must reject dropping DPS accumulator C")
            self.assertFalse(rule_lbad_uninit.certified, "Must reject reading uninitialized tensor.empty in matmul")

            # Apply BOTH certified rules to a NON-SQUARE (3x2, 3x2, 3x2) -> (2x2) tensor program!
            # Computes ((A^T * B) + (A^T * C))^T  ==>  (B + C)^T * A
            # Drops from 2 matmuls + 2 transposes + 1 add -> 1 add + 1 transpose + 1 matmul!
            tensor_orig_src = """
            func.func @mm_pipe_orig(%A: tensor<3x2xi32>, %B: tensor<3x2xi32>, %C: tensor<3x2xi32>) -> tensor<2x2xi32> {
              %z = arith.constant 0 : i32
              %et = tensor.empty() : tensor<2x3xi32>
              %At = linalg.transpose ins(%A : tensor<3x2xi32>) outs(%et : tensor<2x3xi32>) permutation = [1, 0]
              %e1 = tensor.empty() : tensor<2x2xi32>
              %i1 = linalg.fill ins(%z : i32) outs(%e1 : tensor<2x2xi32>) -> tensor<2x2xi32>
              %p1 = linalg.matmul ins(%At, %B : tensor<2x3xi32>, tensor<3x2xi32>) outs(%i1 : tensor<2x2xi32>) -> tensor<2x2xi32>
              %e2 = tensor.empty() : tensor<2x2xi32>
              %i2 = linalg.fill ins(%z : i32) outs(%e2 : tensor<2x2xi32>) -> tensor<2x2xi32>
              %p2 = linalg.matmul ins(%At, %C : tensor<2x3xi32>, tensor<3x2xi32>) outs(%i2 : tensor<2x2xi32>) -> tensor<2x2xi32>
              %e3 = tensor.empty() : tensor<2x2xi32>
              %sum = linalg.add ins(%p1, %p2 : tensor<2x2xi32>, tensor<2x2xi32>) outs(%e3 : tensor<2x2xi32>) -> tensor<2x2xi32>
              %e4 = tensor.empty() : tensor<2x2xi32>
              %out = linalg.transpose ins(%sum : tensor<2x2xi32>) outs(%e4 : tensor<2x2xi32>) permutation = [1, 0]
              return %out : tensor<2x2xi32>
            }
            """
            g_torig, tin_types, _ = parse_mlir_func_to_graph(tensor_orig_src)
            orig_mm_cnt = sum(1 for n in g_torig.body.blocks[0].nodes if n.op == "linalg.matmul")
            orig_tr_cnt = sum(1 for n in g_torig.body.blocks[0].nodes if n.op == "linalg.transpose")
            self.assertEqual((orig_mm_cnt, orig_tr_cnt), (2, 2))

            g_topt, l_applied = apply_rules(g_torig, [rule_lfuse, rule_ltrans])
            self.assertEqual(l_applied, ["linalg_matmul_add_fusion", "linalg_trans_matmul"])
            opt_mm_cnt = sum(1 for n in g_topt.body.blocks[0].nodes if n.op == "linalg.matmul")
            opt_tr_cnt = sum(1 for n in g_topt.body.blocks[0].nodes if n.op == "linalg.transpose")
            self.assertEqual((opt_mm_cnt, opt_tr_cnt), (1, 1))

            tensor_opt_src = emit_mlir_linalg_func(g_topt, "mm_pipe_opt", tin_types)
            self.assertTrue(verify_mlir_src(tensor_opt_src), f"Re-emitted linalg MLIR failed verify:\n{tensor_opt_src}")

            # JIT-execute BOTH original and rewritten non-square tensor pipelines via one-shot-bufferize -> LLVM!
            def _wrap_3x2_harness(fn_src: str, fn_name: str) -> str:
                return fn_src + f"""
                func.func @run_{fn_name}(
                    %a0: i32, %a1: i32, %a2: i32, %a3: i32, %a4: i32, %a5: i32,
                    %b0: i32, %b1: i32, %b2: i32, %b3: i32, %b4: i32, %b5: i32,
                    %c0: i32, %c1: i32, %c2: i32, %c3: i32, %c4: i32, %c5: i32) -> i32 attributes {{ llvm.emit_c_interface }} {{
                  %i0 = arith.constant 0 : index
                  %i1 = arith.constant 1 : index
                  %A = tensor.from_elements %a0, %a1, %a2, %a3, %a4, %a5 : tensor<3x2xi32>
                  %B = tensor.from_elements %b0, %b1, %b2, %b3, %b4, %b5 : tensor<3x2xi32>
                  %C = tensor.from_elements %c0, %c1, %c2, %c3, %c4, %c5 : tensor<3x2xi32>
                  %Y = func.call @{fn_name}(%A, %B, %C) : (tensor<3x2xi32>, tensor<3x2xi32>, tensor<3x2xi32>) -> tensor<2x2xi32>
                  %y0 = tensor.extract %Y[%i0, %i0] : tensor<2x2xi32>
                  %y1 = tensor.extract %Y[%i0, %i1] : tensor<2x2xi32>
                  %y2 = tensor.extract %Y[%i1, %i0] : tensor<2x2xi32>
                  %y3 = tensor.extract %Y[%i1, %i1] : tensor<2x2xi32>
                  %k1 = arith.constant 3 : i32
                  %k2 = arith.constant 7 : i32
                  %k3 = arith.constant 13 : i32
                  %t1 = arith.muli %y1, %k1 : i32
                  %t2 = arith.muli %y2, %k2 : i32
                  %t3 = arith.muli %y3, %k3 : i32
                  %s0 = arith.addi %y0, %t1 : i32
                  %s1 = arith.addi %s0, %t2 : i32
                  %s2 = arith.addi %s1, %t3 : i32
                  return %s2 : i32
                }}
                """

            mod_orig = _wrap_3x2_harness(tensor_orig_src, "mm_pipe_orig")
            mod_opt = _wrap_3x2_harness(tensor_opt_src, "mm_pipe_opt")
            for vec18 in (
                (1, 2, 3, 4, 5, 6, -2, 3, 7, -1, 4, 5, 9, -8, 2, 6, -3, 1),
                (0x7FFFFFFF, -3, 5, 11, -13, 17, 2, -7, 13, 19, -23, 29, 31, -37, 41, -43, 47, 53),
            ):
                vo = jit_run_i32(mod_orig, "run_mm_pipe_orig", vec18)
                vp = jit_run_i32(mod_opt, "run_mm_pipe_opt", vec18)
                self.assertEqual(vo, vp, f"Non-square tensor rewrite JIT mismatch: {vo} != {vp}")

            # 10. Verified 3D (M, N, K) & (N, M, K) Non-Dividing Loop Tiling + Interchange:
            #     Lean 4 TilingSem certification -> MLIR emission -> MLIR Verifier
            #     -> 6-dim Schema derivation (Pure) -> one-shot-bufferize -> LLVM JIT!
            from meta.tiling import tile_matmul_func

            mm_5x7x6_src = """
            func.func @mm_orig_5x7x6(%A: tensor<5x7xi32>, %B: tensor<7x6xi32>, %C: tensor<5x6xi32>) -> tensor<5x6xi32> {
              %y = linalg.matmul ins(%A, %B : tensor<5x7xi32>, tensor<7x6xi32>) outs(%C : tensor<5x6xi32>) -> tensor<5x6xi32>
              return %y : tensor<5x6xi32>
            }
            """
            res_mnk = tile_matmul_func(mm_5x7x6_src, "mm_tiled_mnk", tile_sizes=(2, 4, 3), order="MNK", registry=reg)
            res_nmk = tile_matmul_func(mm_5x7x6_src, "mm_tiled_nmk", tile_sizes=(3, 2, 5), order="NMK", registry=reg)
            res_bad = tile_matmul_func(mm_5x7x6_src, "mm_tiled_bad", tile_sizes=(2, 0, 3), order="MNK", registry=reg)

            self.assertTrue(res_mnk.certified, res_mnk.reason)
            self.assertTrue(res_nmk.certified, res_nmk.reason)
            self.assertFalse(res_bad.certified, "Lean 4 must reject zero tile size (infinite loop)")
            self.assertIsNotNone(res_mnk.schema)
            self.assertIsNotNone(res_nmk.schema)
            self.assertIn("Pure", res_mnk.schema.traits.derived)
            self.assertIn("Pure", res_nmk.schema.traits.derived)

            # Bit-exact differential LLVM JIT check across ALL 30 entries (5x6) of orig vs MNK vs NMK
            tiling_diff_mod = (
                mm_5x7x6_src
                + "\n"
                + res_mnk.mlir_src
                + "\n"
                + res_nmk.mlir_src
                + """
                func.func @diff_tiled_5x7x6(%seed: i32) -> i32 attributes { llvm.emit_c_interface } {
                  %c0 = arith.constant 0 : index
                  %c1 = arith.constant 1 : index
                  %c5 = arith.constant 5 : index
                  %c6 = arith.constant 6 : index
                  %z = arith.constant 0 : i32
                  %k1 = arith.constant 17 : i32
                  %k2 = arith.constant 31 : i32
                  %k3 = arith.constant 13 : i32
                  %A0 = tensor.generate {
                  ^bb0(%i: index, %j: index):
                    %ii = arith.index_cast %i : index to i32
                    %jj = arith.index_cast %j : index to i32
                    %t0 = arith.muli %ii, %k1 : i32
                    %t1 = arith.addi %t0, %jj : i32
                    %v = arith.addi %t1, %seed : i32
                    tensor.yield %v : i32
                  } : tensor<5x7xi32>
                  %B0 = tensor.generate {
                  ^bb0(%i: index, %j: index):
                    %ii = arith.index_cast %i : index to i32
                    %jj = arith.index_cast %j : index to i32
                    %t0 = arith.muli %ii, %k2 : i32
                    %t1 = arith.subi %t0, %jj : i32
                    %v = arith.muli %t1, %seed : i32
                    tensor.yield %v : i32
                  } : tensor<7x6xi32>
                  %C0 = tensor.generate {
                  ^bb0(%i: index, %j: index):
                    %ii = arith.index_cast %i : index to i32
                    %jj = arith.index_cast %j : index to i32
                    %t0 = arith.muli %ii, %k3 : i32
                    %t1 = arith.addi %t0, %jj : i32
                    %v = arith.xori %t1, %seed : i32
                    tensor.yield %v : i32
                  } : tensor<5x6xi32>
                  %Y0 = func.call @mm_orig_5x7x6(%A0, %B0, %C0) : (tensor<5x7xi32>, tensor<7x6xi32>, tensor<5x6xi32>) -> tensor<5x6xi32>
                  %Y1 = func.call @mm_tiled_mnk(%A0, %B0, %C0) : (tensor<5x7xi32>, tensor<7x6xi32>, tensor<5x6xi32>) -> tensor<5x6xi32>
                  %Y2 = func.call @mm_tiled_nmk(%A0, %B0, %C0) : (tensor<5x7xi32>, tensor<7x6xi32>, tensor<5x6xi32>) -> tensor<5x6xi32>
                  %diff = scf.for %i = %c0 to %c5 step %c1 iter_args(%acc_i = %z) -> (i32) {
                    %d2 = scf.for %j = %c0 to %c6 step %c1 iter_args(%acc_j = %acc_i) -> (i32) {
                      %v0 = tensor.extract %Y0[%i, %j] : tensor<5x6xi32>
                      %v1 = tensor.extract %Y1[%i, %j] : tensor<5x6xi32>
                      %v2 = tensor.extract %Y2[%i, %j] : tensor<5x6xi32>
                      %x1 = arith.xori %v0, %v1 : i32
                      %x2 = arith.xori %v0, %v2 : i32
                      %x12 = arith.ori %x1, %x2 : i32
                      %o = arith.ori %acc_j, %x12 : i32
                      scf.yield %o : i32
                    }
                    scf.yield %d2 : i32
                  }
                  return %diff : i32
                }
                """
            )
            for seed in (1, -42, 0x7FFFFFFF):
                self.assertEqual(
                    jit_run_i32(tiling_diff_mod, "diff_tiled_5x7x6", (seed,)),
                    0,
                    f"3D tiled matmul JIT mismatch for seed={seed}",
                )

            # 11. `linalg.generic` Affine Indexing & Parallel/Reduction Fusion:
            #     Mixed-rank tensors + broadcast + transpose + ReLU + zero-copy transpose-matmul
            #     + scaled reduction -> Lean 4 (all dims, all w, 0 sorry) -> Rewrite -> MLIR -> JIT!

            # 11a. Transpose + 1D Broadcast Bias + ReLU -> Single Fused `linalg.generic`
            g_tbr_pat, _, _ = parse_mlir_func_to_graph("""
            func.func @pat(%A: tensor<2x2xi32>, %bias: tensor<2xi32>) -> tensor<2x2xi32> {
              %e1 = tensor.empty() : tensor<2x2xi32>
              %At = linalg.transpose ins(%A : tensor<2x2xi32>) outs(%e1 : tensor<2x2xi32>) permutation = [1, 0]
              %e2 = tensor.empty() : tensor<2x2xi32>
              %added = linalg.generic {
                indexing_maps = [affine_map<(d0, d1) -> (d0, d1)>, affine_map<(d0, d1) -> (d1)>, affine_map<(d0, d1) -> (d0, d1)>],
                iterator_types = ["parallel", "parallel"]
              } ins(%At, %bias : tensor<2x2xi32>, tensor<2xi32>) outs(%e2 : tensor<2x2xi32>) {
              ^bb0(%a: i32, %b: i32, %o: i32):
                %s = arith.addi %a, %b : i32
                linalg.yield %s : i32
              } -> tensor<2x2xi32>
              %e3 = tensor.empty() : tensor<2x2xi32>
              %relu = linalg.generic {
                indexing_maps = [affine_map<(d0, d1) -> (d0, d1)>, affine_map<(d0, d1) -> (d0, d1)>],
                iterator_types = ["parallel", "parallel"]
              } ins(%added : tensor<2x2xi32>) outs(%e3 : tensor<2x2xi32>) {
              ^bb0(%x: i32, %o: i32):
                %z = arith.constant 0 : i32
                %pos = arith.cmpi sgt, %x, %z : i32
                %r = arith.select %pos, %x, %z : i32
                linalg.yield %r : i32
              } -> tensor<2x2xi32>
              return %relu : tensor<2x2xi32>
            }
            """)
            g_tbr_rep, _, _ = parse_mlir_func_to_graph("""
            func.func @rep(%A: tensor<2x2xi32>, %bias: tensor<2xi32>) -> tensor<2x2xi32> {
              %e = tensor.empty() : tensor<2x2xi32>
              %y = linalg.generic {
                indexing_maps = [affine_map<(d0, d1) -> (d1, d0)>, affine_map<(d0, d1) -> (d1)>, affine_map<(d0, d1) -> (d0, d1)>],
                iterator_types = ["parallel", "parallel"]
              } ins(%A, %bias : tensor<2x2xi32>, tensor<2xi32>) outs(%e : tensor<2x2xi32>) {
              ^bb0(%a: i32, %b: i32, %o: i32):
                %z = arith.constant 0 : i32
                %s = arith.addi %a, %b : i32
                %pos = arith.cmpi sgt, %s, %z : i32
                %r = arith.select %pos, %s, %z : i32
                linalg.yield %r : i32
              } -> tensor<2x2xi32>
              return %y : tensor<2x2xi32>
            }
            """)
            # Negative 1: wrong ReLU predicate (ugt instead of sgt)
            g_tbr_bad_ugt, _, _ = parse_mlir_func_to_graph("""
            func.func @bad_ugt(%A: tensor<2x2xi32>, %bias: tensor<2xi32>) -> tensor<2x2xi32> {
              %e = tensor.empty() : tensor<2x2xi32>
              %y = linalg.generic {
                indexing_maps = [affine_map<(d0, d1) -> (d1, d0)>, affine_map<(d0, d1) -> (d1)>, affine_map<(d0, d1) -> (d0, d1)>],
                iterator_types = ["parallel", "parallel"]
              } ins(%A, %bias : tensor<2x2xi32>, tensor<2xi32>) outs(%e : tensor<2x2xi32>) {
              ^bb0(%a: i32, %b: i32, %o: i32):
                %z = arith.constant 0 : i32
                %s = arith.addi %a, %b : i32
                %pos = arith.cmpi ugt, %s, %z : i32
                %r = arith.select %pos, %s, %z : i32
                linalg.yield %r : i32
              } -> tensor<2x2xi32>
              return %y : tensor<2x2xi32>
            }
            """)
            # Negative 2: wrong broadcast axis (d0 instead of d1)
            g_tbr_bad_axis, _, _ = parse_mlir_func_to_graph("""
            func.func @bad_axis(%A: tensor<2x2xi32>, %bias: tensor<2xi32>) -> tensor<2x2xi32> {
              %e = tensor.empty() : tensor<2x2xi32>
              %y = linalg.generic {
                indexing_maps = [affine_map<(d0, d1) -> (d1, d0)>, affine_map<(d0, d1) -> (d0)>, affine_map<(d0, d1) -> (d0, d1)>],
                iterator_types = ["parallel", "parallel"]
              } ins(%A, %bias : tensor<2x2xi32>, tensor<2xi32>) outs(%e : tensor<2x2xi32>) {
              ^bb0(%a: i32, %b: i32, %o: i32):
                %z = arith.constant 0 : i32
                %s = arith.addi %a, %b : i32
                %pos = arith.cmpi sgt, %s, %z : i32
                %r = arith.select %pos, %s, %z : i32
                linalg.yield %r : i32
              } -> tensor<2x2xi32>
              return %y : tensor<2x2xi32>
            }
            """)

            rule_tbr = certify_rule(RewriteRule("fuse_tr_bias_relu", g_tbr_pat, g_tbr_rep), reg)
            rule_tbr_bad1 = certify_rule(RewriteRule("bad_relu_ugt", g_tbr_pat, g_tbr_bad_ugt), reg)
            rule_tbr_bad2 = certify_rule(RewriteRule("bad_bias_axis", g_tbr_pat, g_tbr_bad_axis), reg)
            self.assertTrue(rule_tbr.certified, rule_tbr.reason)
            self.assertFalse(rule_tbr_bad1.certified, "Lean 4 must reject ugt vs sgt in ReLU fusion")
            self.assertFalse(rule_tbr_bad2.certified, "Lean 4 must reject wrong broadcast axis in generic fusion")

            # Apply certified fusion to non-square 3x5 matrix + 3-elem bias -> 5x3 output, re-emit & JIT!
            tbr_orig_src = """
            func.func @tbr_orig(%A: tensor<3x5xi32>, %bias: tensor<3xi32>) -> tensor<5x3xi32> {
              %e1 = tensor.empty() : tensor<5x3xi32>
              %At = linalg.transpose ins(%A : tensor<3x5xi32>) outs(%e1 : tensor<5x3xi32>) permutation = [1, 0]
              %e2 = tensor.empty() : tensor<5x3xi32>
              %added = linalg.generic {
                indexing_maps = [affine_map<(d0, d1) -> (d0, d1)>, affine_map<(d0, d1) -> (d1)>, affine_map<(d0, d1) -> (d0, d1)>],
                iterator_types = ["parallel", "parallel"]
              } ins(%At, %bias : tensor<5x3xi32>, tensor<3xi32>) outs(%e2 : tensor<5x3xi32>) {
              ^bb0(%a: i32, %b: i32, %o: i32):
                %s = arith.addi %a, %b : i32
                linalg.yield %s : i32
              } -> tensor<5x3xi32>
              %e3 = tensor.empty() : tensor<5x3xi32>
              %relu = linalg.generic {
                indexing_maps = [affine_map<(d0, d1) -> (d0, d1)>, affine_map<(d0, d1) -> (d0, d1)>],
                iterator_types = ["parallel", "parallel"]
              } ins(%added : tensor<5x3xi32>) outs(%e3 : tensor<5x3xi32>) {
              ^bb0(%x: i32, %o: i32):
                %z = arith.constant 0 : i32
                %pos = arith.cmpi sgt, %x, %z : i32
                %r = arith.select %pos, %x, %z : i32
                linalg.yield %r : i32
              } -> tensor<5x3xi32>
              return %relu : tensor<5x3xi32>
            }
            """
            g_tbr_orig, tbr_in_types, _ = parse_mlir_func_to_graph(tbr_orig_src)
            g_tbr_opt, tbr_applied = apply_rules(g_tbr_orig, [rule_tbr])
            self.assertEqual(tbr_applied, ["fuse_tr_bias_relu"])
            self.assertEqual(sum(1 for n in g_tbr_opt.body.blocks[0].nodes if n.op.startswith("linalg.")), 1)
            tbr_opt_src = emit_mlir_linalg_func(g_tbr_opt, "tbr_opt", tbr_in_types)
            self.assertTrue(verify_mlir_src(tbr_opt_src), f"Re-emitted fused generic failed verify:\n{tbr_opt_src}")

            # 11b. Zero-copy Transpose-Matmul Contraction Fusion:
            #      linalg.transpose(A) -> linalg.matmul(At, B, init=0) === single linalg.generic [(k,m),(k,n),(m,n)]
            g_tmm_pat, _, _ = parse_mlir_func_to_graph("""
            func.func @pat(%A: tensor<2x2xi32>, %B: tensor<2x2xi32>) -> tensor<2x2xi32> {
              %z = arith.constant 0 : i32
              %e1 = tensor.empty() : tensor<2x2xi32>
              %At = linalg.transpose ins(%A : tensor<2x2xi32>) outs(%e1 : tensor<2x2xi32>) permutation = [1, 0]
              %e2 = tensor.empty() : tensor<2x2xi32>
              %i2 = linalg.fill ins(%z : i32) outs(%e2 : tensor<2x2xi32>) -> tensor<2x2xi32>
              %y = linalg.matmul ins(%At, %B : tensor<2x2xi32>, tensor<2x2xi32>) outs(%i2 : tensor<2x2xi32>) -> tensor<2x2xi32>
              return %y : tensor<2x2xi32>
            }
            """)
            g_tmm_rep, _, _ = parse_mlir_func_to_graph("""
            func.func @rep(%A: tensor<2x2xi32>, %B: tensor<2x2xi32>) -> tensor<2x2xi32> {
              %z = arith.constant 0 : i32
              %e = tensor.empty() : tensor<2x2xi32>
              %i = linalg.fill ins(%z : i32) outs(%e : tensor<2x2xi32>) -> tensor<2x2xi32>
              %y = linalg.generic {
                indexing_maps = [affine_map<(d0, d1, d2) -> (d2, d0)>, affine_map<(d0, d1, d2) -> (d2, d1)>, affine_map<(d0, d1, d2) -> (d0, d1)>],
                iterator_types = ["parallel", "parallel", "reduction"]
              } ins(%A, %B : tensor<2x2xi32>, tensor<2x2xi32>) outs(%i : tensor<2x2xi32>) {
              ^bb0(%a: i32, %b: i32, %c: i32):
                %p = arith.muli %a, %b : i32
                %s = arith.addi %c, %p : i32
                linalg.yield %s : i32
              } -> tensor<2x2xi32>
              return %y : tensor<2x2xi32>
            }
            """)
            rule_tmm = certify_rule(RewriteRule("fuse_trans_matmul_generic", g_tmm_pat, g_tmm_rep), reg)
            self.assertTrue(rule_tmm.certified, rule_tmm.reason)

            tmm_orig_src = """
            func.func @tmm_orig(%A: tensor<5x3xi32>, %B: tensor<5x4xi32>) -> tensor<3x4xi32> {
              %z = arith.constant 0 : i32
              %e1 = tensor.empty() : tensor<3x5xi32>
              %At = linalg.transpose ins(%A : tensor<5x3xi32>) outs(%e1 : tensor<3x5xi32>) permutation = [1, 0]
              %e2 = tensor.empty() : tensor<3x4xi32>
              %i2 = linalg.fill ins(%z : i32) outs(%e2 : tensor<3x4xi32>) -> tensor<3x4xi32>
              %y = linalg.matmul ins(%At, %B : tensor<3x5xi32>, tensor<5x4xi32>) outs(%i2 : tensor<3x4xi32>) -> tensor<3x4xi32>
              return %y : tensor<3x4xi32>
            }
            """
            g_tmm_orig, tmm_in_types, _ = parse_mlir_func_to_graph(tmm_orig_src)
            g_tmm_opt, tmm_applied = apply_rules(g_tmm_orig, [rule_tmm])
            self.assertEqual(tmm_applied, ["fuse_trans_matmul_generic"])
            self.assertEqual(sum(1 for n in g_tmm_opt.body.blocks[0].nodes if n.op == "linalg.transpose"), 0)
            tmm_opt_src = emit_mlir_linalg_func(g_tmm_opt, "tmm_opt", tmm_in_types)
            self.assertTrue(verify_mlir_src(tmm_opt_src), f"Re-emitted fused transpose-matmul failed verify:\n{tmm_opt_src}")

            # 11c. Scaled Row-Sum Reduction Fusion: scale[i] * sum_k A[i, k] === sum_k (scale[i] * A[i, k])
            g_red_src, _, _ = parse_mlir_func_to_graph("""
            func.func @red_unfused(%A: tensor<4x6xi32>, %s: tensor<4xi32>) -> tensor<4xi32> {
              %z = arith.constant 0 : i32
              %e1 = tensor.empty() : tensor<4xi32>
              %i1 = linalg.fill ins(%z : i32) outs(%e1 : tensor<4xi32>) -> tensor<4xi32>
              %sum = linalg.generic {
                indexing_maps = [affine_map<(d0, d1) -> (d0, d1)>, affine_map<(d0, d1) -> (d0)>],
                iterator_types = ["parallel", "reduction"]
              } ins(%A : tensor<4x6xi32>) outs(%i1 : tensor<4xi32>) {
              ^bb0(%a: i32, %acc: i32):
                %nxt = arith.addi %acc, %a : i32
                linalg.yield %nxt : i32
              } -> tensor<4xi32>
              %e2 = tensor.empty() : tensor<4xi32>
              %y = linalg.generic {
                indexing_maps = [affine_map<(d0) -> (d0)>, affine_map<(d0) -> (d0)>, affine_map<(d0) -> (d0)>],
                iterator_types = ["parallel"]
              } ins(%s, %sum : tensor<4xi32>, tensor<4xi32>) outs(%e2 : tensor<4xi32>) {
              ^bb0(%sv: i32, %rv: i32, %o: i32):
                %p = arith.muli %sv, %rv : i32
                linalg.yield %p : i32
              } -> tensor<4xi32>
              return %y : tensor<4xi32>
            }
            """)
            g_red_dst, _, _ = parse_mlir_func_to_graph("""
            func.func @red_fused(%A: tensor<4x6xi32>, %s: tensor<4xi32>) -> tensor<4xi32> {
              %z = arith.constant 0 : i32
              %e = tensor.empty() : tensor<4xi32>
              %i = linalg.fill ins(%z : i32) outs(%e : tensor<4xi32>) -> tensor<4xi32>
              %y = linalg.generic {
                indexing_maps = [affine_map<(d0, d1) -> (d0, d1)>, affine_map<(d0, d1) -> (d0)>, affine_map<(d0, d1) -> (d0)>],
                iterator_types = ["parallel", "reduction"]
              } ins(%A, %s : tensor<4x6xi32>, tensor<4xi32>) outs(%i : tensor<4xi32>) {
              ^bb0(%a: i32, %sv: i32, %acc: i32):
                %p = arith.muli %sv, %a : i32
                %nxt = arith.addi %acc, %p : i32
                linalg.yield %nxt : i32
              } -> tensor<4xi32>
              return %y : tensor<4xi32>
            }
            """)
            rule_red = certify_rule(RewriteRule("fuse_scaled_rowsum", g_red_src, g_red_dst), reg)
            self.assertTrue(rule_red.certified, rule_red.reason)

            # Differential LLVM JIT check for BOTH rewritten generic pipelines (tbr_orig vs tbr_opt & tmm_orig vs tmm_opt)
            generic_diff_mod = (
                tbr_orig_src + "\n" + tbr_opt_src + "\n" + tmm_orig_src + "\n" + tmm_opt_src + """
                func.func @diff_generic_fusions(%seed: i32) -> i32 attributes { llvm.emit_c_interface } {
                  %c0 = arith.constant 0 : index
                  %c1 = arith.constant 1 : index
                  %c3 = arith.constant 3 : index
                  %c4 = arith.constant 4 : index
                  %c5 = arith.constant 5 : index
                  %z = arith.constant 0 : i32
                  %k1 = arith.constant 19 : i32
                  %k2 = arith.constant -7 : i32
                  %k3 = arith.constant 23 : i32
                  %A35 = tensor.generate {
                  ^bb0(%i: index, %j: index):
                    %ii = arith.index_cast %i : index to i32
                    %jj = arith.index_cast %j : index to i32
                    %t0 = arith.muli %ii, %k1 : i32
                    %t1 = arith.subi %t0, %jj : i32
                    %v = arith.addi %t1, %seed : i32
                    tensor.yield %v : i32
                  } : tensor<3x5xi32>
                  %bias3 = tensor.generate {
                  ^bb0(%i: index):
                    %ii = arith.index_cast %i : index to i32
                    %v = arith.muli %ii, %k2 : i32
                    tensor.yield %v : i32
                  } : tensor<3xi32>
                  %R1 = func.call @tbr_orig(%A35, %bias3) : (tensor<3x5xi32>, tensor<3xi32>) -> tensor<5x3xi32>
                  %R2 = func.call @tbr_opt(%A35, %bias3) : (tensor<3x5xi32>, tensor<3xi32>) -> tensor<5x3xi32>
                  %d_tbr = scf.for %i = %c0 to %c5 step %c1 iter_args(%ai = %z) -> (i32) {
                    %dj = scf.for %j = %c0 to %c3 step %c1 iter_args(%aj = %ai) -> (i32) {
                      %v1 = tensor.extract %R1[%i, %j] : tensor<5x3xi32>
                      %v2 = tensor.extract %R2[%i, %j] : tensor<5x3xi32>
                      %x = arith.xori %v1, %v2 : i32
                      %o = arith.ori %aj, %x : i32
                      scf.yield %o : i32
                    }
                    scf.yield %dj : i32
                  }
                  %A53 = tensor.generate {
                  ^bb0(%i: index, %j: index):
                    %ii = arith.index_cast %i : index to i32
                    %jj = arith.index_cast %j : index to i32
                    %t0 = arith.muli %ii, %k3 : i32
                    %t1 = arith.addi %t0, %jj : i32
                    %v = arith.xori %t1, %seed : i32
                    tensor.yield %v : i32
                  } : tensor<5x3xi32>
                  %B54 = tensor.generate {
                  ^bb0(%i: index, %j: index):
                    %ii = arith.index_cast %i : index to i32
                    %jj = arith.index_cast %j : index to i32
                    %t0 = arith.muli %ii, %k1 : i32
                    %t1 = arith.subi %t0, %jj : i32
                    %v = arith.muli %t1, %seed : i32
                    tensor.yield %v : i32
                  } : tensor<5x4xi32>
                  %M1 = func.call @tmm_orig(%A53, %B54) : (tensor<5x3xi32>, tensor<5x4xi32>) -> tensor<3x4xi32>
                  %M2 = func.call @tmm_opt(%A53, %B54) : (tensor<5x3xi32>, tensor<5x4xi32>) -> tensor<3x4xi32>
                  %d_all = scf.for %i = %c0 to %c3 step %c1 iter_args(%ai = %d_tbr) -> (i32) {
                    %dj = scf.for %j = %c0 to %c4 step %c1 iter_args(%aj = %ai) -> (i32) {
                      %v1 = tensor.extract %M1[%i, %j] : tensor<3x4xi32>
                      %v2 = tensor.extract %M2[%i, %j] : tensor<3x4xi32>
                      %x = arith.xori %v1, %v2 : i32
                      %o = arith.ori %aj, %x : i32
                      scf.yield %o : i32
                    }
                    scf.yield %dj : i32
                  }
                  return %d_all : i32
                }
                """
            )
            for seed in (-15, 3, 0x7FFFFFFF):
                self.assertEqual(
                    jit_run_i32(generic_diff_mod, "diff_generic_fusions", (seed,)),
                    0,
                    f"linalg.generic fusion JIT mismatch for seed={seed}",
                )

            # 12. Multi-Stage Certified Compilation Pipeline (`Rewrite -> 3D Tile -> Atomic Lean 4 Cert -> LLVM JIT`):
            #     Non-square (7x5, 7x6, 7x6) -> (6x5): ((A^T * B) + (A^T * C))^T
            #     Stage 1: algebraic fusion + transpose simplification -> (B + C)^T * A
            #     Stage 2: in-context 3D non-dividing tiling MNK(4,3,2) & NMK(2,3,4)
            #     Stage 3: ONE atomic Lean 4 transitivity certificate (evalStage0 = evalStage1 = evalStage2)
            #     Stage 4: one-shot-bufferize -> convert-linalg-to-loops -> LLVM JIT bit-exact across 30 entries!
            from meta.pipeline import compile_verified_linalg_pipeline

            pipe_orig_src = """
            func.func @pipe_orig_7x5x6(%A: tensor<7x5xi32>, %B: tensor<7x6xi32>, %C: tensor<7x6xi32>) -> tensor<6x5xi32> {
              %z = arith.constant 0 : i32
              %et = tensor.empty() : tensor<5x7xi32>
              %At = linalg.transpose ins(%A : tensor<7x5xi32>) outs(%et : tensor<5x7xi32>) permutation = [1, 0]
              %e1 = tensor.empty() : tensor<5x6xi32>
              %i1 = linalg.fill ins(%z : i32) outs(%e1 : tensor<5x6xi32>) -> tensor<5x6xi32>
              %p1 = linalg.matmul ins(%At, %B : tensor<5x7xi32>, tensor<7x6xi32>) outs(%i1 : tensor<5x6xi32>) -> tensor<5x6xi32>
              %e2 = tensor.empty() : tensor<5x6xi32>
              %i2 = linalg.fill ins(%z : i32) outs(%e2 : tensor<5x6xi32>) -> tensor<5x6xi32>
              %p2 = linalg.matmul ins(%At, %C : tensor<5x7xi32>, tensor<7x6xi32>) outs(%i2 : tensor<5x6xi32>) -> tensor<5x6xi32>
              %e3 = tensor.empty() : tensor<5x6xi32>
              %sum = linalg.add ins(%p1, %p2 : tensor<5x6xi32>, tensor<5x6xi32>) outs(%e3 : tensor<5x6xi32>) -> tensor<5x6xi32>
              %e4 = tensor.empty() : tensor<6x5xi32>
              %out = linalg.transpose ins(%sum : tensor<5x6xi32>) outs(%e4 : tensor<6x5xi32>) permutation = [1, 0]
              return %out : tensor<6x5xi32>
            }
            """
            pipe_mnk = compile_verified_linalg_pipeline(
                pipe_orig_src, "pipe_opt_mnk",
                rewrite_rules=[rule_lfuse, rule_ltrans],
                tile_sizes=(4, 3, 2), tile_order="MNK", registry=reg,
            )
            pipe_nmk = compile_verified_linalg_pipeline(
                pipe_orig_src, "pipe_opt_nmk",
                rewrite_rules=[rule_lfuse, rule_ltrans],
                tile_sizes=(2, 3, 4), tile_order="NMK", registry=reg,
            )
            pipe_bad_rule = compile_verified_linalg_pipeline(
                pipe_orig_src, "pipe_bad_rule",
                rewrite_rules=[rule_lbad_acc],
                tile_sizes=(4, 3, 2), tile_order="MNK", registry=reg,
            )
            pipe_bad_tile = compile_verified_linalg_pipeline(
                pipe_orig_src, "pipe_bad_tile",
                rewrite_rules=[rule_lfuse, rule_ltrans],
                tile_sizes=(4, 0, 2), tile_order="MNK", registry=reg,
            )

            self.assertTrue(pipe_mnk.certified, pipe_mnk.reason)
            self.assertTrue(pipe_nmk.certified, pipe_nmk.reason)
            self.assertEqual(pipe_mnk.applied_rules, ("linalg_matmul_add_fusion", "linalg_trans_matmul"))
            self.assertEqual(pipe_nmk.applied_rules, ("linalg_matmul_add_fusion", "linalg_trans_matmul"))
            self.assertFalse(pipe_bad_rule.certified, "Pipeline must refuse uncertified rewrite rule")
            self.assertFalse(pipe_bad_tile.certified, "Pipeline must reject zero tile size in atomic Lean 4 cert")
            self.assertIsNotNone(pipe_mnk.stage2_schema)
            self.assertIn("Pure", pipe_mnk.stage2_schema.traits.derived)

            pipe_diff_mod = (
                pipe_orig_src + "\n" + pipe_mnk.stage2_mlir + "\n" + pipe_nmk.stage2_mlir + """
                func.func @diff_verified_pipeline(%seed: i32) -> i32 attributes { llvm.emit_c_interface } {
                  %c0 = arith.constant 0 : index
                  %c1 = arith.constant 1 : index
                  %c5 = arith.constant 5 : index
                  %c6 = arith.constant 6 : index
                  %z = arith.constant 0 : i32
                  %k1 = arith.constant 17 : i32
                  %k2 = arith.constant 29 : i32
                  %k3 = arith.constant -11 : i32
                  %A0 = tensor.generate {
                  ^bb0(%i: index, %j: index):
                    %ii = arith.index_cast %i : index to i32
                    %jj = arith.index_cast %j : index to i32
                    %t0 = arith.muli %ii, %k1 : i32
                    %t1 = arith.addi %t0, %jj : i32
                    %v = arith.addi %t1, %seed : i32
                    tensor.yield %v : i32
                  } : tensor<7x5xi32>
                  %B0 = tensor.generate {
                  ^bb0(%i: index, %j: index):
                    %ii = arith.index_cast %i : index to i32
                    %jj = arith.index_cast %j : index to i32
                    %t0 = arith.muli %ii, %k2 : i32
                    %t1 = arith.subi %t0, %jj : i32
                    %v = arith.muli %t1, %seed : i32
                    tensor.yield %v : i32
                  } : tensor<7x6xi32>
                  %C0 = tensor.generate {
                  ^bb0(%i: index, %j: index):
                    %ii = arith.index_cast %i : index to i32
                    %jj = arith.index_cast %j : index to i32
                    %t0 = arith.muli %ii, %k3 : i32
                    %t1 = arith.addi %t0, %jj : i32
                    %v = arith.xori %t1, %seed : i32
                    tensor.yield %v : i32
                  } : tensor<7x6xi32>
                  %Y0 = func.call @pipe_orig_7x5x6(%A0, %B0, %C0) : (tensor<7x5xi32>, tensor<7x6xi32>, tensor<7x6xi32>) -> tensor<6x5xi32>
                  %Y1 = func.call @pipe_opt_mnk(%A0, %B0, %C0) : (tensor<7x5xi32>, tensor<7x6xi32>, tensor<7x6xi32>) -> tensor<6x5xi32>
                  %Y2 = func.call @pipe_opt_nmk(%A0, %B0, %C0) : (tensor<7x5xi32>, tensor<7x6xi32>, tensor<7x6xi32>) -> tensor<6x5xi32>
                  %diff = scf.for %i = %c0 to %c6 step %c1 iter_args(%ai = %z) -> (i32) {
                    %dj = scf.for %j = %c0 to %c5 step %c1 iter_args(%aj = %ai) -> (i32) {
                      %v0 = tensor.extract %Y0[%i, %j] : tensor<6x5xi32>
                      %v1 = tensor.extract %Y1[%i, %j] : tensor<6x5xi32>
                      %v2 = tensor.extract %Y2[%i, %j] : tensor<6x5xi32>
                      %x1 = arith.xori %v0, %v1 : i32
                      %x2 = arith.xori %v0, %v2 : i32
                      %x12 = arith.ori %x1, %x2 : i32
                      %o = arith.ori %aj, %x12 : i32
                      scf.yield %o : i32
                    }
                    scf.yield %dj : i32
                  }
                  return %diff : i32
                }
                """
            )
            for seed in (-19, 7, 0x7FFFFFFF):
                self.assertEqual(
                    jit_run_i32(pipe_diff_mod, "diff_verified_pipeline", (seed,)),
                    0,
                    f"Multi-stage verified pipeline JIT mismatch for seed={seed}",
                )

            # 13. Verified Strided Multi-Channel 2D Convolution (`conv2d -> im2col + 3D Non-Dividing Tiled Matmul`):
            #     Single atomic Lean 4 certificate composing `ConvSem` (3-reduction-axis conv2d = im2col + matmul)
            #     + `TilingSem` (3D non-dividing MNK/NMK loop tiling) + spatial bounds (`omega`), 0 sorryAx,
            #     validated by real MLIR Verifier + 6-dim `Pure` + bit-exact LLVM JIT across all output elements.
            from meta.conv_pass import Conv2dSpec, lower_conv2d_to_im2col_matmul

            conv_s1 = Conv2dSpec(ih=4, iw=6, oh=3, ow=4, kh=2, kw=3, ic=2, oc=5, sh=1, sw=1)
            conv_s2 = Conv2dSpec(ih=6, iw=7, oh=3, ow=3, kh=2, kw=3, ic=2, oc=4, sh=2, sw=2)
            conv_oob = Conv2dSpec(ih=3, iw=6, oh=3, ow=4, kh=2, kw=3, ic=2, oc=5, sh=1, sw=1)

            c_res1 = lower_conv2d_to_im2col_matmul(
                conv_s1, "conv2d_s1_mnk", tile_sizes=(5, 3, 7), order="MNK", registry=reg,
            )
            c_res2 = lower_conv2d_to_im2col_matmul(
                conv_s2, "conv2d_s2_nmk", tile_sizes=(4, 3, 5), order="NMK", registry=reg,
            )
            c_bad_oob = lower_conv2d_to_im2col_matmul(
                conv_oob, "conv2d_bad_oob", tile_sizes=(5, 3, 7), order="MNK", registry=reg,
            )
            c_bad_tile = lower_conv2d_to_im2col_matmul(
                conv_s1, "conv2d_bad_tile", tile_sizes=(5, 0, 7), order="MNK", registry=reg,
            )

            self.assertTrue(c_res1.certified, c_res1.reason)
            self.assertTrue(c_res2.certified, c_res2.reason)
            self.assertFalse(c_bad_oob.certified, "Out-of-bounds conv2d IH must be rejected by Lean 4")
            self.assertFalse(c_bad_tile.certified, "Zero tile size in conv2d lowering must be rejected by Lean 4")
            self.assertIsNotNone(c_res1.schema)
            self.assertIn("Pure", c_res1.schema.traits.derived)
            self.assertIsNotNone(c_res2.schema)
            self.assertIn("Pure", c_res2.schema.traits.derived)

            conv_diff_mod = (
                c_res1.direct_mlir + "\n" + c_res1.lowered_mlir + "\n"
                + c_res2.direct_mlir + "\n" + c_res2.lowered_mlir + """
                func.func @diff_conv2d_s1_s2(%seed: i32) -> i32 attributes { llvm.emit_c_interface } {
                  %c0 = arith.constant 0 : index
                  %c1 = arith.constant 1 : index
                  %c3 = arith.constant 3 : index
                  %c4 = arith.constant 4 : index
                  %c5 = arith.constant 5 : index
                  %z = arith.constant 0 : i32
                  %k1 = arith.constant 13 : i32
                  %k2 = arith.constant 7 : i32
                  %k3 = arith.constant 3 : i32
                  %k4 = arith.constant -5 : i32
                  %Img1 = tensor.generate {
                  ^bb0(%h: index, %w: index, %c: index):
                    %hi = arith.index_cast %h : index to i32
                    %wi = arith.index_cast %w : index to i32
                    %ci = arith.index_cast %c : index to i32
                    %t0 = arith.muli %hi, %k1 : i32
                    %t1 = arith.muli %wi, %k2 : i32
                    %t2 = arith.addi %t0, %t1 : i32
                    %t3 = arith.addi %t2, %ci : i32
                    %v = arith.addi %t3, %seed : i32
                    tensor.yield %v : i32
                  } : tensor<4x6x2xi32>
                  %Ker1 = tensor.generate {
                  ^bb0(%kh: index, %kw: index, %ic: index, %oc: index):
                    %khi = arith.index_cast %kh : index to i32
                    %kwi = arith.index_cast %kw : index to i32
                    %ici = arith.index_cast %ic : index to i32
                    %oci = arith.index_cast %oc : index to i32
                    %t0 = arith.muli %khi, %k3 : i32
                    %t1 = arith.subi %kwi, %ici : i32
                    %t2 = arith.addi %t0, %t1 : i32
                    %t3 = arith.muli %oci, %k4 : i32
                    %v = arith.xori %t2, %t3 : i32
                    tensor.yield %v : i32
                  } : tensor<2x3x2x5xi32>
                  %Init1 = tensor.generate {
                  ^bb0(%oh: index, %ow: index, %oc: index):
                    %ohi = arith.index_cast %oh : index to i32
                    %owi = arith.index_cast %ow : index to i32
                    %oci = arith.index_cast %oc : index to i32
                    %t0 = arith.addi %ohi, %owi : i32
                    %t1 = arith.muli %t0, %oci : i32
                    %v = arith.addi %t1, %seed : i32
                    tensor.yield %v : i32
                  } : tensor<3x4x5xi32>
                  %Y1a = func.call @conv2d_s1_mnk_direct(%Img1, %Ker1, %Init1) : (tensor<4x6x2xi32>, tensor<2x3x2x5xi32>, tensor<3x4x5xi32>) -> tensor<3x4x5xi32>
                  %Y1b = func.call @conv2d_s1_mnk(%Img1, %Ker1, %Init1) : (tensor<4x6x2xi32>, tensor<2x3x2x5xi32>, tensor<3x4x5xi32>) -> tensor<3x4x5xi32>
                  %d1 = scf.for %h = %c0 to %c3 step %c1 iter_args(%ah = %z) -> (i32) {
                    %dw = scf.for %w = %c0 to %c4 step %c1 iter_args(%aw = %ah) -> (i32) {
                      %dc = scf.for %c = %c0 to %c5 step %c1 iter_args(%ac = %aw) -> (i32) {
                        %va = tensor.extract %Y1a[%h, %w, %c] : tensor<3x4x5xi32>
                        %vb = tensor.extract %Y1b[%h, %w, %c] : tensor<3x4x5xi32>
                        %x = arith.xori %va, %vb : i32
                        %o = arith.ori %ac, %x : i32
                        scf.yield %o : i32
                      }
                      scf.yield %dc : i32
                    }
                    scf.yield %dw : i32
                  }

                  %Img2 = tensor.generate {
                  ^bb0(%h: index, %w: index, %c: index):
                    %hi = arith.index_cast %h : index to i32
                    %wi = arith.index_cast %w : index to i32
                    %ci = arith.index_cast %c : index to i32
                    %t0 = arith.muli %hi, %k2 : i32
                    %t1 = arith.subi %t0, %wi : i32
                    %t2 = arith.addi %t1, %ci : i32
                    %v = arith.xori %t2, %seed : i32
                    tensor.yield %v : i32
                  } : tensor<6x7x2xi32>
                  %Ker2 = tensor.generate {
                  ^bb0(%kh: index, %kw: index, %ic: index, %oc: index):
                    %khi = arith.index_cast %kh : index to i32
                    %kwi = arith.index_cast %kw : index to i32
                    %ici = arith.index_cast %ic : index to i32
                    %oci = arith.index_cast %oc : index to i32
                    %t0 = arith.muli %khi, %k1 : i32
                    %t1 = arith.addi %t0, %kwi : i32
                    %t2 = arith.subi %t1, %ici : i32
                    %t3 = arith.addi %t2, %oci : i32
                    %v = arith.addi %t3, %seed : i32
                    tensor.yield %v : i32
                  } : tensor<2x3x2x4xi32>
                  %Init2 = tensor.generate {
                  ^bb0(%oh: index, %ow: index, %oc: index):
                    %ohi = arith.index_cast %oh : index to i32
                    %owi = arith.index_cast %ow : index to i32
                    %oci = arith.index_cast %oc : index to i32
                    %t0 = arith.subi %ohi, %owi : i32
                    %t1 = arith.addi %t0, %oci : i32
                    tensor.yield %t1 : i32
                  } : tensor<3x3x4xi32>
                  %Y2a = func.call @conv2d_s2_nmk_direct(%Img2, %Ker2, %Init2) : (tensor<6x7x2xi32>, tensor<2x3x2x4xi32>, tensor<3x3x4xi32>) -> tensor<3x3x4xi32>
                  %Y2b = func.call @conv2d_s2_nmk(%Img2, %Ker2, %Init2) : (tensor<6x7x2xi32>, tensor<2x3x2x4xi32>, tensor<3x3x4xi32>) -> tensor<3x3x4xi32>
                  %d2 = scf.for %h = %c0 to %c3 step %c1 iter_args(%ah = %d1) -> (i32) {
                    %dw = scf.for %w = %c0 to %c3 step %c1 iter_args(%aw = %ah) -> (i32) {
                      %dc = scf.for %c = %c0 to %c4 step %c1 iter_args(%ac = %aw) -> (i32) {
                        %va = tensor.extract %Y2a[%h, %w, %c] : tensor<3x3x4xi32>
                        %vb = tensor.extract %Y2b[%h, %w, %c] : tensor<3x3x4xi32>
                        %x = arith.xori %va, %vb : i32
                        %o = arith.ori %ac, %x : i32
                        scf.yield %o : i32
                      }
                      scf.yield %dc : i32
                    }
                    scf.yield %dw : i32
                  }
                  return %d2 : i32
                }
                """
            )
            for seed in (-23, 5, 0x7FFFFFFF):
                self.assertEqual(
                    jit_run_i32(conv_diff_mod, "diff_conv2d_s1_s2", (seed,)),
                    0,
                    f"Conv2d -> im2col + 3D tiled matmul JIT mismatch for seed={seed}",
                )

            # 14. Verified IEEE-754 Floating-Point Error-Budget Fusion + Strict Bit-Exact 3D Tiling:
            #     Unlike bit-exact `BitVec w` integers, IEEE-754 float fusion `fl(A*B)+fl(A*C) -> fl(A*(B+C))`
            #     carries a quantitative Higham error budget `2 * γ(u, k+2) ≤ eps`, while 3D non-dividing
            #     in-place tiling (`MNK`/`NMK`) is strictly bit-exact (0 ULP / 0 bit diff) for arbitrary
            #     non-associative `(fadd, fmul)`. Certified in Lean 4 (O(1) `omega` even at k=4096),
            #     validated by MLIR Verifier + 6-dim `Pure` + real LLVM JIT on `f32`!
            from meta.float_pass import FloatFusionSpec, compile_verified_float_fusion
            from meta.lean_export import export_float_splitk_budget_proof, verify_lean_code

            fp_spec_ok = FloatFusionSpec(m=5, k=7, n=6, elem="f32", eps_num=1, eps_den=500000)
            fp_spec_tight = FloatFusionSpec(m=5, k=7, n=6, elem="f32", eps_num=1, eps_den=10000000)
            fp_spec_bigk = FloatFusionSpec(m=128, k=4096, n=64, elem="f32", eps_num=5, eps_den=10000)

            fp_mnk = compile_verified_float_fusion(
                fp_spec_ok, "fp32_fused_mnk", tile_sizes=(3, 4, 3), order="MNK", registry=reg,
            )
            fp_nmk = compile_verified_float_fusion(
                fp_spec_ok, "fp32_fused_nmk", tile_sizes=(2, 5, 4), order="NMK", registry=reg,
            )
            fp_bigk = compile_verified_float_fusion(
                fp_spec_bigk, "fp32_bigk_mnk", tile_sizes=(32, 32, 64), order="MNK",
            )
            fp_reject_budget = compile_verified_float_fusion(
                fp_spec_tight, "fp32_reject_budget", tile_sizes=(3, 4, 3), order="MNK", registry=reg,
            )
            fp_reject_tile = compile_verified_float_fusion(
                fp_spec_ok, "fp32_reject_tile", tile_sizes=(3, 0, 3), order="MNK", registry=reg,
            )

            self.assertTrue(fp_mnk.certified, fp_mnk.reason)
            self.assertTrue(fp_nmk.certified, fp_nmk.reason)
            self.assertTrue(fp_bigk.certified, fp_bigk.reason)
            self.assertFalse(fp_reject_budget.certified, "Too-tight IEEE-754 budget must be rejected by Lean 4")
            self.assertFalse(fp_reject_tile.certified, "Zero tile size in float tiling must be rejected by Lean 4")
            self.assertIsNotNone(fp_mnk.schema)
            self.assertIn("Pure", fp_mnk.schema.traits.derived)
            self.assertIsNotNone(fp_nmk.schema)
            self.assertIn("Pure", fp_nmk.schema.traits.derived)

            # Split-K error-budget certification: accept valid budget, reject too-tight budget
            splitk_ok_code = export_float_splitk_budget_proof("splitk_f32_ok", 512, 512, elem="f32", eps_num=1, eps_den=5000)
            splitk_bad_code = export_float_splitk_budget_proof("splitk_f32_bad", 512, 512, elem="f32", eps_num=1, eps_den=1000000)
            sk_ok, sk_out = verify_lean_code(splitk_ok_code)
            sk_bad, _ = verify_lean_code(splitk_bad_code)
            self.assertTrue(sk_ok, f"Split-K valid budget rejected: {sk_out}")
            self.assertFalse(sk_bad, "Split-K too-tight budget must be rejected by Lean 4")

            # Empirical LLVM JIT check on real IEEE-754 `f32` hardware execution:
            #  (a) Bit-exactness of 3D tiling: `bitcast<f32->i32>(tiled_mnk ^ fused) == 0`
            #      AND `bitcast<f32->i32>(tiled_nmk ^ fused) == 0` across ALL 30 elements!
            #  (b) Certified Higham budget: for ALL 30 elements,
            #      `|fused[i,j] - unfused[i,j]| <= (1/500000) * ((|A|*|B|)[i,j] + (|A|*|C|)[i,j])`,
            #      AND nontrivial FP rounding actually occurs (`fused != unfused` on ill-conditioned cancellation).
            fp_jit_mod = (
                fp_mnk.unfused_mlir + "\n" + fp_mnk.fused_mlir + "\n"
                + fp_mnk.tiled_mlir + "\n" + fp_nmk.tiled_mlir + """
                func.func @check_fp32_fusion_and_tiling(%seed: i32) -> i32 attributes { llvm.emit_c_interface } {
                  %c0 = arith.constant 0 : index
                  %c1 = arith.constant 1 : index
                  %c5 = arith.constant 5 : index
                  %c6 = arith.constant 6 : index
                  %c7 = arith.constant 7 : index
                  %z_i32 = arith.constant 0 : i32
                  %one_i32 = arith.constant 1 : i32
                  %z_f32 = arith.constant 0.0 : f32
                  %eps = arith.constant 2.0e-6 : f32
                  %scale_a = arith.constant 0.37 : f32
                  %scale_b = arith.constant 1.29 : f32
                  %scale_c = arith.constant -1.27 : f32
                  %big = arith.constant 100.0 : f32
                  %s_f = arith.sitofp %seed : i32 to f32
                  %A0 = tensor.generate {
                  ^bb0(%i: index, %k: index):
                    %ii = arith.index_cast %i : index to i32
                    %ki = arith.index_cast %k : index to i32
                    %if = arith.sitofp %ii : i32 to f32
                    %kf = arith.sitofp %ki : i32 to f32
                    %t0 = arith.mulf %if, %scale_a : f32
                    %t1 = arith.addf %t0, %kf : f32
                    %t2 = arith.addf %t1, %s_f : f32
                    tensor.yield %t2 : f32
                  } : tensor<5x7xf32>
                  %B0 = tensor.generate {
                  ^bb0(%k: index, %j: index):
                    %ki = arith.index_cast %k : index to i32
                    %ji = arith.index_cast %j : index to i32
                    %kf = arith.sitofp %ki : i32 to f32
                    %jf = arith.sitofp %ji : i32 to f32
                    %t0 = arith.mulf %kf, %scale_b : f32
                    %t1 = arith.addf %t0, %jf : f32
                    %t2 = arith.addf %t1, %big : f32
                    tensor.yield %t2 : f32
                  } : tensor<7x6xf32>
                  %C0 = tensor.generate {
                  ^bb0(%k: index, %j: index):
                    %ki = arith.index_cast %k : index to i32
                    %ji = arith.index_cast %j : index to i32
                    %kf = arith.sitofp %ki : i32 to f32
                    %jf = arith.sitofp %ji : i32 to f32
                    %t0 = arith.mulf %kf, %scale_c : f32
                    %t1 = arith.subf %t0, %jf : f32
                    %t2 = arith.subf %t1, %big : f32
                    tensor.yield %t2 : f32
                  } : tensor<7x6xf32>
                  %Y_unf = func.call @fp32_fused_mnk_unfused(%A0, %B0, %C0) : (tensor<5x7xf32>, tensor<7x6xf32>, tensor<7x6xf32>) -> tensor<5x6xf32>
                  %Y_fus = func.call @fp32_fused_mnk_fused(%A0, %B0, %C0) : (tensor<5x7xf32>, tensor<7x6xf32>, tensor<7x6xf32>) -> tensor<5x6xf32>
                  %Y_mnk = func.call @fp32_fused_mnk(%A0, %B0, %C0) : (tensor<5x7xf32>, tensor<7x6xf32>, tensor<7x6xf32>) -> tensor<5x6xf32>
                  %Y_nmk = func.call @fp32_fused_nmk(%A0, %B0, %C0) : (tensor<5x7xf32>, tensor<7x6xf32>, tensor<7x6xf32>) -> tensor<5x6xf32>
                  %res = scf.for %i = %c0 to %c5 step %c1 iter_args(%ai = %z_i32) -> (i32) {
                    %rj = scf.for %j = %c0 to %c6 step %c1 iter_args(%aj = %ai) -> (i32) {
                      %vu = tensor.extract %Y_unf[%i, %j] : tensor<5x6xf32>
                      %vf = tensor.extract %Y_fus[%i, %j] : tensor<5x6xf32>
                      %vm = tensor.extract %Y_mnk[%i, %j] : tensor<5x6xf32>
                      %vn = tensor.extract %Y_nmk[%i, %j] : tensor<5x6xf32>
                      // (a) Check strict bit-exactness of MNK and NMK 3D tiling vs untiled fused kernel
                      %bf = arith.bitcast %vf : f32 to i32
                      %bm = arith.bitcast %vm : f32 to i32
                      %bn = arith.bitcast %vn : f32 to i32
                      %xm = arith.xori %bf, %bm : i32
                      %xn = arith.xori %bf, %bn : i32
                      %tile_err = arith.ori %xm, %xn : i32
                      // (b) Compute (|A|*|B| + |A|*|C|)[i,j] and check |vf - vu| <= eps * cond
                      %cond = scf.for %k = %c0 to %c7 step %c1 iter_args(%ak = %z_f32) -> (f32) {
                        %av = tensor.extract %A0[%i, %k] : tensor<5x7xf32>
                        %bv = tensor.extract %B0[%k, %j] : tensor<7x6xf32>
                        %cv = tensor.extract %C0[%k, %j] : tensor<7x6xf32>
                        %aa = math.absf %av : f32
                        %ba = math.absf %bv : f32
                        %ca = math.absf %cv : f32
                        %p1 = arith.mulf %aa, %ba : f32
                        %p2 = arith.mulf %aa, %ca : f32
                        %ps = arith.addf %p1, %p2 : f32
                        %nk = arith.addf %ak, %ps : f32
                        scf.yield %nk : f32
                      }
                      %diff = arith.subf %vf, %vu : f32
                      %adiff = math.absf %diff : f32
                      %bound = arith.mulf %eps, %cond : f32
                      %viol = arith.cmpf ogt, %adiff, %bound : f32
                      %viol_i32 = arith.select %viol, %one_i32, %z_i32 : i32
                      %err = arith.ori %tile_err, %viol_i32 : i32
                      %out_j = arith.ori %aj, %err : i32
                      scf.yield %out_j : i32
                    }
                    scf.yield %rj : i32
                  }
                  return %res : i32
                }
                """
            )
            for seed in (-13, 0, 7, 1023):
                self.assertEqual(
                    jit_run_i32(fp_jit_mod, "check_fp32_fusion_and_tiling", (seed,)),
                    0,
                    f"IEEE-754 f32 fusion bound or bit-exact 3D tiling failed for seed={seed}",
                )

            # 15. Native MLIR IRDL `@proof` Dialect + Zero-Semantic-Gap `MLIR <-> Lean 4 MlirCore` Bridge:
            #     (a) Register `@proof` dialect natively in MLIR via IRDL (`allow_unregistered_dialects = False`),
            #         confirm native MLIR Verifier accepts valid `@proof.assert_eq` & rejects mismatched types.
            #     (b) Pass real MLIR carrying `proof.assert_eq` ghost ops into Lean 4's universally-proved
            #         `MlirCore.compileVerified` pass, which canonicalizes commutative ops AND erases all
            #         `proof.*` ghost ops (via `eraseProofs_sound`), then re-emit to MLIR + LLVM JIT!
            from meta.proof_dialect import (
                compile_mlir_via_lean_core,
                compile_stateful_mlir_via_lean_core,
                register_proof_dialect_in_metamodel,
                verify_mlir_with_proof_dialect,
                verify_module_equiv_via_lean_core,
            )

            register_proof_dialect_in_metamodel(reg)
            self.assertIn("proof.assert_eq", reg)
            self.assertIn("Pure", reg.get("proof.assert_eq").schema.traits.derived)

            proof_mlir_good = """
            module {
              func.func @poly_with_proof(%x: i32, %y: i32, %z: i32) -> i32 {
                %s = arith.addi %y, %x : i32
                %lhs = arith.muli %s, %z : i32
                %p1 = arith.muli %z, %y : i32
                %p2 = arith.muli %z, %x : i32
                %rhs = arith.addi %p1, %p2 : i32
                "proof.assert_eq"(%lhs, %rhs) : (i32, i32) -> ()
                return %lhs : i32
              }
            }
            """
            proof_mlir_false_oblig = """
            module {
              func.func @false_proof(%x: i32, %y: i32) -> i32 {
                %d1 = arith.subi %x, %y : i32
                %d2 = arith.subi %y, %x : i32
                "proof.assert_eq"(%d1, %d2) : (i32, i32) -> ()
                return %d1 : i32
              }
            }
            """
            proof_mlir_bad_ty = """
            module {
              func.func @bad_proof(%x: i32, %y: i64) {
                "proof.assert_eq"(%x, %y) : (i32, i64) -> ()
                return
              }
            }
            """
            self.assertTrue(verify_mlir_with_proof_dialect(proof_mlir_good))
            self.assertTrue(verify_mlir_with_proof_dialect(proof_mlir_false_oblig))
            self.assertFalse(verify_mlir_with_proof_dialect(proof_mlir_bad_ty))

            br = compile_mlir_via_lean_core(
                proof_mlir_good,
                func_name="poly_with_proof",
                out_func_name="poly_compiled_by_lean",
                emit_c_interface=True,
            )
            self.assertTrue(br.certified, br.reason)
            # Confirm Lean 4 discharged `(y+x)*z = z*y + z*x`, erased `proof.assert_eq`,
            # eliminated ALL 3 dead proof-witness ops (`%p1`, `%p2`, `%rhs`) via universally proved DCE,
            # and canonicalized operand order!
            self.assertNotIn("proof.assert_eq", br.compiled_mlir)
            self.assertIn("arith.addi %arg0, %arg1", br.compiled_mlir)
            compiled_arith_ops = [ln for ln in br.compiled_mlir.splitlines() if " = arith." in ln]
            self.assertEqual(len(compiled_arith_ops), 2, f"Expected dead proof-witness ops erased, got:\n{br.compiled_mlir}")

            # Negative semantic test: well-typed MLIR with FALSE `@proof.assert_eq(x-y, y-x)` MUST be rejected by Lean 4!
            br_false = compile_mlir_via_lean_core(
                proof_mlir_false_oblig,
                func_name="false_proof",
                out_func_name="false_compiled",
            )
            self.assertFalse(br_false.certified, "False @proof.assert_eq obligation must be rejected by Lean 4")

            # Execute Lean-compiled MLIR directly on LLVM ExecutionEngine JIT
            for xv, yv, zv in ((7, 11, 3), (-5, 19, -4), (0x1234567, -99, 17)):
                expected = ((xv + yv) * zv) & 0xFFFFFFFF
                if expected >= 0x80000000:
                    expected -= 0x100000000
                self.assertEqual(
                    jit_run_i32(br.compiled_mlir, "poly_compiled_by_lean", (xv, yv, zv)),
                    expected,
                    f"Lean MlirCore compiled MLIR JIT mismatch for ({xv}, {yv}, {zv})",
                )

            # 15b. Nested-Region `scf.if` + Path-Sensitive `@proof.assert_eq` in BOTH branches + Recursive Region-Aware DCE:
            #      Lean 4 discharges `@proof.assert_eq` inside both `then` and `else` regions for ALL bitwidths `w`,
            #      canonicalizes commutative ops inside nested regions, erases `@proof.assert_eq` AND eliminates ALL dead
            #      proof-witness ops inside BOTH regions while preserving captured outer SSA values!
            proof_mlir_nested_if = """
            module {
              func.func @branch_with_proof(%x: i32, %y: i32, %z: i32) -> i32 {
                %cond = arith.cmpi slt, %x, %y : i32
                %res = scf.if %cond -> (i32) {
                  %s = arith.addi %y, %x : i32
                  %lhs = arith.muli %s, %z : i32
                  %w0 = arith.muli %z, %y : i32
                  %w1 = arith.muli %z, %x : i32
                  %w2 = arith.addi %w0, %w1 : i32
                  "proof.assert_eq"(%lhs, %w2) : (i32, i32) -> ()
                  scf.yield %lhs : i32
                } else {
                  %a = arith.xori %x, %y : i32
                  %b = arith.xori %y, %x : i32
                  "proof.assert_eq"(%a, %b) : (i32, i32) -> ()
                  scf.yield %a : i32
                }
                return %res : i32
              }
            }
            """
            self.assertTrue(verify_mlir_with_proof_dialect(proof_mlir_nested_if))
            br_if = compile_mlir_via_lean_core(
                proof_mlir_nested_if,
                func_name="branch_with_proof",
                out_func_name="branch_compiled_by_lean",
                emit_c_interface=True,
            )
            self.assertTrue(br_if.certified, br_if.reason)
            self.assertNotIn("proof.assert_eq", br_if.compiled_mlir)
            self.assertIn("scf.if", br_if.compiled_mlir)
            # Inside the `then` branch, `arith.addi %arg1, %arg0` was canonicalized to `arith.addi %arg0, %arg1`
            self.assertIn("arith.addi %arg0, %arg1", br_if.compiled_mlir)
            # Original had 8 arith ops (1 cmpi + 5 in then + 2 in else); recursive region-aware DCE must
            # eliminate ALL 4 dead proof-witness ops (3 in then + 1 in else), leaving exactly 4 arith ops!
            nested_arith_ops = [ln for ln in br_if.compiled_mlir.splitlines() if " = arith." in ln]
            self.assertEqual(
                len(nested_arith_ops),
                4,
                f"Expected recursive region-aware DCE to leave 4 arith ops, got:\n{br_if.compiled_mlir}",
            )
            # JIT-execute Lean-compiled nested `scf.if` MLIR across inputs hitting BOTH `then` (x < y) and `else` (x >= y)
            for xv, yv, zv in ((3, 11, 5), (-10, 4, -7), (15, 3, 9), (7, 7, 13)):
                expected = (((xv + yv) * zv) if xv < yv else (xv ^ yv)) & 0xFFFFFFFF
                if expected >= 0x80000000:
                    expected -= 0x100000000
                self.assertEqual(
                    jit_run_i32(br_if.compiled_mlir, "branch_compiled_by_lean", (xv, yv, zv)),
                    expected,
                    f"Lean MlirCore nested scf.if JIT mismatch for ({xv}, {yv}, {zv})",
                )

            # Negative nested-region test: false `@proof.assert_eq` hidden inside the `else` branch MUST be rejected!
            proof_mlir_nested_bad_else = """
            module {
              func.func @branch_bad_else(%x: i32, %y: i32) -> i32 {
                %cond = arith.cmpi slt, %x, %y : i32
                %res = scf.if %cond -> (i32) {
                  %s1 = arith.addi %x, %y : i32
                  %s2 = arith.addi %y, %x : i32
                  "proof.assert_eq"(%s1, %s2) : (i32, i32) -> ()
                  scf.yield %s1 : i32
                } else {
                  %d1 = arith.subi %x, %y : i32
                  %d2 = arith.subi %y, %x : i32
                  "proof.assert_eq"(%d1, %d2) : (i32, i32) -> ()
                  scf.yield %d1 : i32
                }
                return %res : i32
              }
            }
            """
            self.assertTrue(verify_mlir_with_proof_dialect(proof_mlir_nested_bad_else))
            br_if_bad = compile_mlir_via_lean_core(
                proof_mlir_nested_bad_else,
                func_name="branch_bad_else",
            )
            self.assertFalse(
                br_if_bad.certified,
                "False @proof.assert_eq hidden inside scf.if else-branch must be rejected by Lean 4",
            )

            # 15c. Module-Level `@proof.equiv` Verification across `scf.if` Functions (∀ w : Nat):
            mod_equiv_good = """
            module {
              func.func @spec_if(%x: i32, %y: i32, %z: i32) -> i32 {
                %c = arith.cmpi slt, %x, %y : i32
                %r = scf.if %c -> (i32) {
                  %s = arith.addi %y, %x : i32
                  %p = arith.muli %s, %z : i32
                  scf.yield %p : i32
                } else {
                  %d = arith.xori %x, %y : i32
                  scf.yield %d : i32
                }
                return %r : i32
              }
              func.func @opt_if(%x: i32, %y: i32, %z: i32) -> i32 {
                %c = arith.cmpi slt, %x, %y : i32
                %r = scf.if %c -> (i32) {
                  %p1 = arith.muli %z, %x : i32
                  %p2 = arith.muli %z, %y : i32
                  %s = arith.addi %p2, %p1 : i32
                  scf.yield %s : i32
                } else {
                  %d = arith.xori %y, %x : i32
                  scf.yield %d : i32
                }
                return %r : i32
              }
              "proof.equiv"() {lhs = @spec_if, rhs = @opt_if} : () -> ()
            }
            """
            self.assertTrue(verify_mlir_with_proof_dialect(mod_equiv_good))
            eq_ok = verify_module_equiv_via_lean_core(mod_equiv_good)
            self.assertTrue(eq_ok.certified, eq_ok.reason)
            self.assertEqual(eq_ok.equiv_pairs, (("spec_if", "opt_if"),))

            mod_equiv_bad = """
            module {
              func.func @spec_if(%x: i32, %y: i32) -> i32 {
                %c = arith.cmpi slt, %x, %y : i32
                %r = scf.if %c -> (i32) {
                  %s = arith.addi %x, %y : i32
                  scf.yield %s : i32
                } else {
                  %d = arith.subi %x, %y : i32
                  scf.yield %d : i32
                }
                return %r : i32
              }
              func.func @buggy_if(%x: i32, %y: i32) -> i32 {
                %c = arith.cmpi slt, %x, %y : i32
                %r = scf.if %c -> (i32) {
                  %s = arith.addi %y, %x : i32
                  scf.yield %s : i32
                } else {
                  %d = arith.subi %y, %x : i32
                  scf.yield %d : i32
                }
                return %r : i32
              }
              "proof.equiv"() {lhs = @spec_if, rhs = @buggy_if} : () -> ()
            }
            """
            self.assertTrue(verify_mlir_with_proof_dialect(mod_equiv_bad))
            eq_bad = verify_module_equiv_via_lean_core(mod_equiv_bad)
            self.assertFalse(
                eq_bad.certified,
                "Non-equivalent @proof.equiv (bug in scf.if else branch) must be rejected by Lean 4",
            )

            # 15d. Iterative Loop Region (`scf.for` with `iter_args`) + Embedded `@proof.assert_eq`
            #      + Loop-Body Canonicalization + Recursive Loop-Body DCE + LLVM JIT!
            proof_mlir_for = """
            module {
              func.func @loop_with_proof(%init: i32, %step_val: i32) -> i32 {
                %c0 = arith.constant 0 : index
                %c4 = arith.constant 4 : index
                %c1 = arith.constant 1 : index
                %res = scf.for %iv = %c0 to %c4 step %c1 iter_args(%acc = %init) -> (i32) {
                  %next = arith.addi %step_val, %acc : i32
                  %witness = arith.addi %acc, %step_val : i32
                  "proof.assert_eq"(%next, %witness) : (i32, i32) -> ()
                  scf.yield %next : i32
                }
                return %res : i32
              }
            }
            """
            self.assertTrue(verify_mlir_with_proof_dialect(proof_mlir_for))
            br_for = compile_mlir_via_lean_core(
                proof_mlir_for,
                func_name="loop_with_proof",
                out_func_name="loop_compiled_by_lean",
                emit_c_interface=True,
            )
            self.assertTrue(br_for.certified, br_for.reason)
            self.assertNotIn("proof.assert_eq", br_for.compiled_mlir)
            self.assertIn("scf.for", br_for.compiled_mlir)
            # Dead `%witness = arith.addi` inside `scf.for` must be eliminated by recursive loop-body DCE!
            loop_addi_ops = [ln for ln in br_for.compiled_mlir.splitlines() if "arith.addi" in ln]
            self.assertEqual(
                len(loop_addi_ops),
                1,
                f"Expected loop-body DCE to leave 1 arith.addi, got:\n{br_for.compiled_mlir}",
            )
            for init_v, step_v in ((10, 3), (-7, 5), (0x1234567, 19)):
                expected = (init_v + 4 * step_v) & 0xFFFFFFFF
                if expected >= 0x80000000:
                    expected -= 0x100000000
                self.assertEqual(
                    jit_run_i32(br_for.compiled_mlir, "loop_compiled_by_lean", (init_v, step_v)),
                    expected,
                    f"Lean MlirCore scf.for JIT mismatch for ({init_v}, {step_v})",
                )

            # Symbolic-bounds `scf.for` (`%lb`, `%ub`, `%st` unknown at compile time):
            # Lean 4 discharges loop obligations via `runLoopObligs_of_invariant` WITHOUT unrolling!
            proof_mlir_for_sym = """
            module {
              func.func @loop_sym_bounds(%lb: index, %ub: index, %st: index, %init: i32, %d: i32) -> i32 {
                %res = scf.for %iv = %lb to %ub step %st iter_args(%acc = %init) -> (i32) {
                  %next = arith.addi %d, %acc : i32
                  %witness = arith.addi %acc, %d : i32
                  "proof.assert_eq"(%next, %witness) : (i32, i32) -> ()
                  scf.yield %next : i32
                }
                return %res : i32
              }
            }
            """
            self.assertTrue(verify_mlir_with_proof_dialect(proof_mlir_for_sym))
            br_for_sym = compile_mlir_via_lean_core(
                proof_mlir_for_sym,
                func_name="loop_sym_bounds",
                out_func_name="loop_sym_compiled",
            )
            self.assertTrue(br_for_sym.certified, br_for_sym.reason)
            self.assertNotIn("proof.assert_eq", br_for_sym.compiled_mlir)
            self.assertEqual(
                len([ln for ln in br_for_sym.compiled_mlir.splitlines() if "arith.addi" in ln]),
                1,
                f"Expected symbolic-bound loop DCE to leave 1 arith.addi:\n{br_for_sym.compiled_mlir}",
            )
            sym_harness = br_for_sym.compiled_mlir + """
            func.func @run_sym_loop(%init: i32, %d: i32) -> i32 attributes { llvm.emit_c_interface } {
              %c2 = arith.constant 2 : index
              %c9 = arith.constant 9 : index
              %c2s = arith.constant 2 : index
              %r = func.call @loop_sym_compiled(%c2, %c9, %c2s, %init, %d) : (index, index, index, i32, i32) -> i32
              return %r : i32
            }
            """
            # Iterations: iv ∈ {2, 4, 6, 8} -> 4 additions of %d
            self.assertEqual(jit_run_i32(sym_harness, "run_sym_loop", (100, -7)), 72)

            # Negative loop test: false `@proof.assert_eq` inside `scf.for` body MUST be rejected by Lean 4!
            proof_mlir_for_bad = """
            module {
              func.func @loop_bad_proof(%init: i32, %step_val: i32) -> i32 {
                %c0 = arith.constant 0 : index
                %c4 = arith.constant 4 : index
                %c1 = arith.constant 1 : index
                %res = scf.for %iv = %c0 to %c4 step %c1 iter_args(%acc = %init) -> (i32) {
                  %d1 = arith.subi %acc, %step_val : i32
                  %d2 = arith.subi %step_val, %acc : i32
                  "proof.assert_eq"(%d1, %d2) : (i32, i32) -> ()
                  scf.yield %d1 : i32
                }
                return %res : i32
              }
            }
            """
            self.assertTrue(verify_mlir_with_proof_dialect(proof_mlir_for_bad))
            br_for_bad = compile_mlir_via_lean_core(
                proof_mlir_for_bad,
                func_name="loop_bad_proof",
            )
            self.assertFalse(
                br_for_bad.certified,
                "False @proof.assert_eq inside scf.for body must be rejected by Lean 4",
            )

            # 15e. Certified Cross-Dialect Lowering (`scf.if → arith.select` via `compileVerifiedPipeline`):
            #      After `@proof.assert_eq` erasure + DCE empties both branches to yield outer SSA values
            #      `%t` and `%f`, `ruleScfIfToSelect` lowers the entire `scf.if` to branchless `arith.select`!
            proof_mlir_lower_if = """
            module {
              func.func @if_to_select(%x: i32, %y: i32) -> i32 {
                %cond = arith.cmpi slt, %x, %y : i32
                %t = arith.addi %y, %x : i32
                %f = arith.xori %y, %x : i32
                %res = scf.if %cond -> (i32) {
                  %wt = arith.addi %x, %y : i32
                  "proof.assert_eq"(%t, %wt) : (i32, i32) -> ()
                  scf.yield %t : i32
                } else {
                  %wf = arith.xori %x, %y : i32
                  "proof.assert_eq"(%f, %wf) : (i32, i32) -> ()
                  scf.yield %f : i32
                }
                return %res : i32
              }
            }
            """
            self.assertTrue(verify_mlir_with_proof_dialect(proof_mlir_lower_if))
            br_low = compile_mlir_via_lean_core(
                proof_mlir_lower_if,
                func_name="if_to_select",
                out_func_name="select_lowered_by_lean",
                enable_lowering=True,
                emit_c_interface=True,
            )
            self.assertTrue(br_low.certified, br_low.reason)
            self.assertNotIn("proof.assert_eq", br_low.compiled_mlir)
            self.assertNotIn("scf.if", br_low.compiled_mlir)
            self.assertIn("arith.select", br_low.compiled_mlir)
            self.assertIn("arith.addi %arg0, %arg1", br_low.compiled_mlir)
            self.assertIn("arith.xori %arg0, %arg1", br_low.compiled_mlir)
            for xv, yv in ((3, 11), (-10, 4), (15, 3), (7, 7)):
                expected = ((xv + yv) if xv < yv else (xv ^ yv)) & 0xFFFFFFFF
                if expected >= 0x80000000:
                    expected -= 0x100000000
                self.assertEqual(
                    jit_run_i32(br_low.compiled_mlir, "select_lowered_by_lean", (xv, yv)),
                    expected,
                    f"Lean MlirCore lowered arith.select JIT mismatch for ({xv}, {yv})",
                )

            # 15f. Quantitative IEEE-754 Higham Error-Budget Ghost Op (`@proof.budget`):
            #      Large `steps = 1024`, `u_den = 2^24 = 16777216` (f32), `factor = 4`,
            #      `eps = 1/1000` proved in O(1) via Bernoulli-Nat `budget_cert_of_nat` + erased!
            self.assertIn("proof.budget", reg)
            proof_mlir_budget_ok = """
            module {
              func.func @with_budget(%x: i32, %y: i32) -> i32 {
                "proof.budget"() {eps_num = 1, eps_den = 1000, u_den = 16777216, steps = 1024, factor = 4} : () -> ()
                %s = arith.addi %y, %x : i32
                return %s : i32
              }
            }
            """
            proof_mlir_budget_fail = """
            module {
              func.func @with_bad_budget(%x: i32, %y: i32) -> i32 {
                "proof.budget"() {eps_num = 1, eps_den = 100000000, u_den = 16777216, steps = 1024, factor = 4} : () -> ()
                %s = arith.addi %y, %x : i32
                return %s : i32
              }
            }
            """
            self.assertTrue(verify_mlir_with_proof_dialect(proof_mlir_budget_ok))
            self.assertTrue(verify_mlir_with_proof_dialect(proof_mlir_budget_fail))

            br_b_ok = compile_mlir_via_lean_core(
                proof_mlir_budget_ok,
                func_name="with_budget",
                out_func_name="budget_compiled",
            )
            self.assertTrue(br_b_ok.certified, br_b_ok.reason)
            self.assertNotIn("proof.budget", br_b_ok.compiled_mlir)

            br_b_fail = compile_mlir_via_lean_core(
                proof_mlir_budget_fail,
                func_name="with_bad_budget",
            )
            self.assertFalse(
                br_b_fail.certified,
                "Impossible tight @proof.budget must be rejected by Lean 4",
            )

            # 15g. Stateful Memory (`memref.alloc` / `memref.load` / `memref.store`) + `scf.for`
            #      + `@proof.assert_eq` + Effect-Aware Recursive DCE + Certified LICM + LLVM JIT!
            proof_mlir_mem_licm = """
            module {
              func.func @mem_loop_licm(%a: i32, %b: i32) -> i32 {
                %buf = memref.alloc() : memref<4xi32>
                %c0 = arith.constant 0 : index
                %c4 = arith.constant 4 : index
                %c1 = arith.constant 1 : index
                scf.for %iv = %c0 to %c4 step %c1 {
                  %inv1 = arith.addi %a, %b : i32
                  %inv2 = arith.muli %inv1, %a : i32
                  %w = arith.addi %b, %a : i32
                  "proof.assert_eq"(%inv1, %w) : (i32, i32) -> ()
                  memref.store %inv2, %buf[%iv] : memref<4xi32>
                }
                %c3 = arith.constant 3 : index
                %r0 = memref.load %buf[%c0] : memref<4xi32>
                %r3 = memref.load %buf[%c3] : memref<4xi32>
                %sum = arith.addi %r0, %r3 : i32
                return %sum : i32
              }
            }
            """
            self.assertTrue(verify_mlir_with_proof_dialect(proof_mlir_mem_licm))
            br_mem = compile_stateful_mlir_via_lean_core(
                proof_mlir_mem_licm,
                func_name="mem_loop_licm",
                out_func_name="mem_licm_compiled",
                emit_c_interface=True,
            )
            self.assertTrue(br_mem.certified, br_mem.reason)
            self.assertNotIn("proof.assert_eq", br_mem.compiled_mlir)
            self.assertIn("memref.alloc", br_mem.compiled_mlir)
            self.assertIn("memref.store", br_mem.compiled_mlir)
            self.assertIn("memref.load", br_mem.compiled_mlir)
            self.assertIn("scf.for", br_mem.compiled_mlir)

            # Verify effect-aware DCE erased dead `%w` (only 2 `arith.addi`: hoisted `%inv1` + final `%sum`)
            # AND certified LICM hoisted BOTH `%inv1 = arith.addi` and `%inv2 = arith.muli` BEFORE `scf.for`,
            # leaving ONLY `memref.store` inside the `scf.for` body!
            mem_lines = [ln.strip() for ln in br_mem.compiled_mlir.splitlines()]
            for_idx = next(i for i, ln in enumerate(mem_lines) if ln.startswith("scf.for "))
            end_for_idx = next(i for i in range(for_idx + 1, len(mem_lines)) if mem_lines[i] == "}")
            pre_loop = mem_lines[:for_idx]
            in_loop = mem_lines[for_idx + 1 : end_for_idx]
            self.assertTrue(
                any("arith.addi" in ln for ln in pre_loop) and any("arith.muli" in ln for ln in pre_loop),
                f"Expected LICM to hoist arith.addi & arith.muli before scf.for:\n{br_mem.compiled_mlir}",
            )
            self.assertEqual(
                len([ln for ln in mem_lines if "arith.addi" in ln]),
                2,
                f"Expected effect-aware DCE to eliminate dead %w:\n{br_mem.compiled_mlir}",
            )
            self.assertEqual(
                len(in_loop),
                1,
                f"Expected only memref.store remaining inside scf.for after LICM + DCE:\n{br_mem.compiled_mlir}",
            )
            self.assertTrue(in_loop[0].startswith("memref.store "))

            # Bit-exact LLVM ExecutionEngine JIT verification across edge cases
            for av, bv in ((7, 5), (-11, 23), (0x12345, -77), (0x7FFFFFFF, 2)):
                expected = (2 * ((av + bv) * av)) & 0xFFFFFFFF
                if expected >= 0x80000000:
                    expected -= 0x100000000
                self.assertEqual(
                    jit_run_i32(br_mem.compiled_mlir, "mem_licm_compiled", (av, bv)),
                    expected,
                    f"Lean MlirMemCore stateful LICM JIT mismatch for ({av}, {bv})",
                )

            # Zero-trip loop soundness test: LICM hoists pure total arith ops before a 0-trip loop safely!
            proof_mlir_mem_0trip = """
            module {
              func.func @mem_loop_0trip(%a: i32, %b: i32) -> i32 {
                %buf = memref.alloc() : memref<4xi32>
                %c0 = arith.constant 0 : index
                %c4 = arith.constant 4 : index
                %c1 = arith.constant 1 : index
                memref.store %a, %buf[%c0] : memref<4xi32>
                scf.for %iv = %c4 to %c4 step %c1 {
                  %inv1 = arith.addi %a, %b : i32
                  %inv2 = arith.muli %inv1, %a : i32
                  memref.store %inv2, %buf[%iv] : memref<4xi32>
                }
                %r0 = memref.load %buf[%c0] : memref<4xi32>
                return %r0 : i32
              }
            }
            """
            self.assertTrue(verify_mlir_with_proof_dialect(proof_mlir_mem_0trip))
            br_0trip = compile_stateful_mlir_via_lean_core(
                proof_mlir_mem_0trip,
                func_name="mem_loop_0trip",
                out_func_name="mem_0trip_compiled",
                emit_c_interface=True,
            )
            self.assertTrue(br_0trip.certified, br_0trip.reason)
            z_lines = [ln.strip() for ln in br_0trip.compiled_mlir.splitlines()]
            z_for = next(i for i, ln in enumerate(z_lines) if ln.startswith("scf.for "))
            self.assertTrue(
                any("arith.addi" in ln for ln in z_lines[:z_for])
                and any("arith.muli" in ln for ln in z_lines[:z_for]),
                f"Expected LICM to hoist before 0-trip scf.for:\n{br_0trip.compiled_mlir}",
            )
            self.assertEqual(jit_run_i32(br_0trip.compiled_mlir, "mem_0trip_compiled", (42, 99)), 42)
            self.assertEqual(jit_run_i32(br_0trip.compiled_mlir, "mem_0trip_compiled", (-123, 7)), -123)

            # Negative stateful test: false `@proof.assert_eq` inside stateful `memref` loop MUST be rejected!
            proof_mlir_mem_bad = """
            module {
              func.func @mem_loop_bad(%a: i32, %b: i32) -> i32 {
                %buf = memref.alloc() : memref<4xi32>
                %c0 = arith.constant 0 : index
                %c4 = arith.constant 4 : index
                %c1 = arith.constant 1 : index
                scf.for %iv = %c0 to %c4 step %c1 {
                  %d1 = arith.subi %a, %b : i32
                  %d2 = arith.subi %b, %a : i32
                  "proof.assert_eq"(%d1, %d2) : (i32, i32) -> ()
                  memref.store %d1, %buf[%iv] : memref<4xi32>
                }
                %r0 = memref.load %buf[%c0] : memref<4xi32>
                return %r0 : i32
              }
            }
            """
            self.assertTrue(verify_mlir_with_proof_dialect(proof_mlir_mem_bad))
            br_mem_bad = compile_stateful_mlir_via_lean_core(
                proof_mlir_mem_bad,
                func_name="mem_loop_bad",
            )
            self.assertFalse(
                br_mem_bad.certified,
                "False @proof.assert_eq inside stateful memref scf.for must be rejected by Lean 4",
            )

        print(f"\nODS Differential checked: {checked} arith + {cast_checked} cast + {rep1.checked} ir-slice = {checked + cast_checked + rep1.checked} cases (0 false accept, 0 false reject)")
        print("ODS Import Ledgers:")
        for dia, info in ledgers.items():
            print(" ", info)


if __name__ == "__main__":
    unittest.main()
