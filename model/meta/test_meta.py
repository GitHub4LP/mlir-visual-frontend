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
            "unknown",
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


if __name__ == "__main__":
    unittest.main()
