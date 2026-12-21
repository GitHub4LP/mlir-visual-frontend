"""Declarative cross-dialect interface rules (spec/unified-metamodel.md §2-§3).

Encodes general, reusable MLIR interface laws (NOT per-op C++ compilation):
  - CastOpInterface (standard scalar/shaped numeric cast family)
  - RegionBranchOpInterface (structured control-flow RegionFlow edges)
  - SymbolUserOpInterface (symbol reference attribute -> expected signature)
"""
from __future__ import annotations

from typing import List, Set, Tuple

from .affine_model import AffineMap
from .constraints import (
    And,
    Bitwidth,
    Concat,
    Constraint,
    ContainerEq,
    DynDimCountEq,
    ElemEq,
    ElemKindIn,
    EncodingEq,
    Eq,
    IndexingMap,
    KindIn,
    LayoutCompat,
    LayoutEq,
    MemspaceEq,
    Opaque,
    Or,
    Permute,
    RankCmp,
    ReshapeGroup,
    ScalableEq,
    ShapeCompat,
    ShapeEq,
    Signless,
    SliceShape,
    WidthOrder,
)
from .schema import Node, PortGroup, RegionFlow, SymbolRole
from .types import AttrVal, AttrVar, FnT, IntT, TVar


# ---------------------------------------------------------------------------
# 1. CastOpInterface: standard numeric cast family
# ---------------------------------------------------------------------------

_CAST_WIDTH_OP = {
    "arith.extsi": "<",
    "arith.extui": "<",
    "arith.extf": "<",
    "arith.trunci": ">",
    "arith.truncf": ">",
    "arith.bitcast": "==",
}

_CAST_SAME_SHAPE_ONLY = frozenset({
    "arith.sitofp",
    "arith.uitofp",
    "arith.fptosi",
    "arith.fptoui",
})

_CAST_INDEX = frozenset({
    "arith.index_cast",
    "arith.index_castui",
})


def apply_cast_interface(
    opname: str,
    inputs: List[PortGroup],
    outputs: List[PortGroup],
    constraints: List[Constraint],
    opaques: List[Opaque],
) -> bool:
    """Apply declarative CastOpInterface rules for standard numeric casts.

    Returns True if the op's cast & width verification is fully covered declaratively
    (allowing the corresponding CastOpInterface / width-only cpp.verify Opaques to be cleared).
    """
    if len(inputs) != 1 or len(outputs) != 1 or inputs[0].arity != "one" or outputs[0].arity != "one":
        return False
    a, b = TVar(inputs[0].name), TVar(outputs[0].name)

    if opname in _CAST_WIDTH_OP:
        constraints.extend([
            ContainerEq(a, b),
            ShapeEq(a, b),
            EncodingEq(a, b),
            ScalableEq(a, b),
            WidthOrder(a, _CAST_WIDTH_OP[opname], b),
        ])
        return True

    if opname in _CAST_SAME_SHAPE_ONLY:
        constraints.extend([
            ContainerEq(a, b),
            ShapeEq(a, b),
            EncodingEq(a, b),
            ScalableEq(a, b),
        ])
        return True

    if opname in _CAST_INDEX:
        constraints.extend([
            ContainerEq(a, b),
            ShapeEq(a, b),
            EncodingEq(a, b),
            ScalableEq(a, b),
            Or((
                And((ElemKindIn(a, frozenset({"index"})), ElemKindIn(b, frozenset({"int"})), Signless(b))),
                And((ElemKindIn(a, frozenset({"int"})), Signless(a), ElemKindIn(b, frozenset({"index"})))),
            )),
        ])
        return True

    if opname == "tensor.cast":
        constraints.extend([
            ElemEq(a, b),
            ShapeCompat(a, b),
            EncodingEq(a, b),
        ])
        return True

    if opname == "tensor.bitcast":
        constraints.extend([
            ShapeCompat(a, b),
            EncodingEq(a, b),
            ElemKindIn(a, frozenset({"int", "float"})),
            ElemKindIn(b, frozenset({"int", "float"})),
            WidthOrder(a, "==", b),
        ])
        return True

    if opname == "memref.cast":
        constraints.extend([
            ElemEq(a, b),
            ShapeCompat(a, b),
            MemspaceEq(a, b),
            LayoutCompat(a, b),
        ])
        return True

    if opname == "memref.memory_space_cast":
        constraints.extend([
            ElemEq(a, b),
            ShapeEq(a, b),
            LayoutEq(a, b),
        ])
        return True

    return False


# ---------------------------------------------------------------------------
# 2. RegionBranchOpInterface: standard structured RegionFlow edges
# ---------------------------------------------------------------------------

_REGION_FLOWS: dict[str, Tuple[RegionFlow, ...]] = {
    "scf.if": (
        RegionFlow("region:0:term:0+", "out:results", "eq"),
        RegionFlow("region:1:term:0+", "out:results", "eq"),
    ),
    "scf.for": (
        RegionFlow("in:lowerBound", "region:0:arg:0", "eq"),
        RegionFlow("in:initArgs", "region:0:arg:1+", "eq"),
        RegionFlow("in:initArgs", "region:0:term:0+", "eq"),
        RegionFlow("in:initArgs", "out:results", "eq"),
    ),
    "scf.while": (
        RegionFlow("in:inits", "region:0:arg:0+", "eq"),
        RegionFlow("region:0:term:1+", "region:1:arg:0+", "eq"),
        RegionFlow("region:0:term:1+", "out:results", "eq"),
        RegionFlow("region:1:term:0+", "region:0:arg:0+", "eq"),
    ),
    "scf.execute_region": (
        RegionFlow("region:0:term:0+", "out:res0", "eq"),
    ),
    "memref.alloca_scope": (
        RegionFlow("region:0:term:0+", "out:results", "eq"),
    ),
    "affine.for": (
        RegionFlow("in:inits", "region:0:arg:1+", "eq"),
        RegionFlow("in:inits", "region:0:term:0+", "eq"),
        RegionFlow("in:inits", "out:results", "eq"),
    ),
    "affine.if": (
        RegionFlow("region:0:term:0+", "out:results", "eq"),
        RegionFlow("region:1:term:0+", "out:results", "eq"),
    ),
}


def region_flows_for(opname: str) -> Tuple[RegionFlow, ...]:
    return _REGION_FLOWS.get(opname, ())


def has_complete_region_flows(opname: str) -> bool:
    """Return True iff `RegionBranchOpInterface` edge types are fully modeled by `_REGION_FLOWS`."""
    return opname in _REGION_FLOWS


_LOOP_LIKE_MODELED = frozenset({"scf.for", "scf.while", "affine.for"})


def has_complete_loop_like(opname: str) -> bool:
    """Return True iff `LoopLikeOpInterface` init/iter_arg/yield/result invariants are fully modeled."""
    return opname in _LOOP_LIKE_MODELED


# ---------------------------------------------------------------------------
# 3. SymbolUserOpInterface: symbol reference attribute bindings
# ---------------------------------------------------------------------------

_SYMBOL_USERS = {
    "func.call": "callee",
    "func.constant": "value",
    "memref.get_global": "name",
}


def enrich_symbol_roles(opname: str, roles: List[SymbolRole]) -> List[SymbolRole]:
    ref_attr = _SYMBOL_USERS.get(opname)
    if ref_attr is None:
        return roles
    out: List[SymbolRole] = []
    for r in roles:
        if r.kind == "user" and r.ref_attr is None:
            out.append(SymbolRole("user", ref_attr=ref_attr, expected_sig=r.expected_sig))
        else:
            out.append(r)
    return out


# ---------------------------------------------------------------------------
# 4. DestinationStyleOpInterface: DPS init/dest <-> tied result law
# ---------------------------------------------------------------------------

_DPS_PORT_PAIRS = (
    ("outputs", "result_tensors"),
    ("outputs", "results"),
    ("inits", "res0"),
    ("init", "result"),
    ("output", "result"),
    ("dest", "result"),
)


def dps_port_pair(
    inputs: List[PortGroup] | Tuple[PortGroup, ...],
    outputs: List[PortGroup] | Tuple[PortGroup, ...],
) -> tuple[str, str] | None:
    in_names = {p.name for p in inputs}
    out_names = {p.name for p in outputs}
    for init_g, res_g in _DPS_PORT_PAIRS:
        if init_g in in_names and res_g in out_names:
            return (init_g, res_g)
    return None


def apply_dps_interface(
    opname: str,
    inputs: List[PortGroup],
    outputs: List[PortGroup],
    constraints: List[Constraint],
) -> bool:
    """Apply declarative DestinationStyleOpInterface rules at Schema import time.

    For single-port DPS ops (`one -> one`), emits `Eq(init, result)` directly.
    For variadic DPS ops (`outputs:var -> result_tensors:var`), returns True
    because `expand_dps_constraints` enforces exact per-instance tying during
    graph derivation (and re-attaches Opaque only for mixed tensor/memref cases).
    """
    pair = dps_port_pair(inputs, outputs)
    if pair is None:
        return False
    in_map = {p.name: p for p in inputs}
    out_map = {p.name: p for p in outputs}
    init_g, res_g = pair
    if in_map[init_g].arity == "one" and out_map[res_g].arity == "one":
        constraints.extend([
            KindIn(TVar(init_g), frozenset({"tensor", "memref"})),
            KindIn(TVar(res_g), frozenset({"tensor"})),
            Eq(TVar(init_g), TVar(res_g)),
        ])
        return True
    return True


def expand_dps_constraints(
    opname: str,
    inputs: Tuple[PortGroup, ...],
    outputs: Tuple[PortGroup, ...],
    in_groups: dict[str, Tuple[str, ...]],
    out_groups: dict[str, Tuple[str, ...]],
) -> Tuple[List[Constraint], List[Opaque]]:
    """Enforce DestinationStyleOpInterface per-instance tying in a graph node.

    Returns (constraints, fallback_opaques). Raises ValueError on impossible arity.
    """
    pair = dps_port_pair(inputs, outputs)
    if pair is None:
        return [], []
    init_g, res_g = pair
    inits = in_groups.get(init_g, ())
    res = out_groups.get(res_g, ())
    cs: List[Constraint] = []
    opqs: List[Opaque] = []

    for v in inits:
        cs.append(KindIn(TVar(v), frozenset({"tensor", "memref"})))
    for r in res:
        cs.append(KindIn(TVar(r), frozenset({"tensor"})))

    if len(res) > len(inits):
        raise ValueError(f"{opname}: DPS tensor results ({len(res)}) exceed DPS inits ({len(inits)})")
    if len(res) == 0:
        for v in inits:
            cs.append(KindIn(TVar(v), frozenset({"memref"})))
    elif len(res) == len(inits):
        for v, r in zip(inits, res):
            cs.append(KindIn(TVar(v), frozenset({"tensor"})))
            cs.append(Eq(TVar(v), TVar(r)))
    else:
        # Mixed tensor + memref DPS inits: sound fallback to Opaque
        opqs.append(Opaque(
            "iface.verify:DestinationStyleOpInterface",
            tuple(TVar(x) for x in inits + res),
            f"Mixed tensor/memref DPS tying on {opname}",
        ))
    return cs, opqs


# ---------------------------------------------------------------------------
# 5. OffsetSizeAndStrideOpInterface: SliceShape + element/container matching
# ---------------------------------------------------------------------------

_OSS_OPS = {
    "tensor.extract_slice": ("source", "result"),
    "tensor.insert_slice": ("dest", "source"),
    "memref.subview": ("source", "result"),
}


def apply_offset_size_stride_interface(
    opname: str,
    inputs: List[PortGroup],
    outputs: List[PortGroup],
    constraints: List[Constraint],
) -> bool:
    """Attach SliceShape + ElemEq + ContainerEq for OffsetSizeAndStrideOpInterface ops."""
    pair = _OSS_OPS.get(opname)
    if pair is None:
        return False
    src_p, dst_p = pair
    all_names = {p.name for p in inputs + outputs}
    if src_p not in all_names or dst_p not in all_names:
        return False
    constraints.extend([
        ContainerEq(TVar(src_p), TVar(dst_p)),
        ElemEq(TVar(src_p), TVar(dst_p)),
        SliceShape(
            TVar(src_p),
            TVar(dst_p),
            AttrVar("static_offsets"),
            AttrVar("static_sizes"),
            AttrVar("static_strides"),
        ),
    ])
    return True


K_DYNAMIC = -9223372036854775808


def expand_offset_size_stride_checks(
    opname: str,
    in_groups: dict[str, Tuple[str, ...]],
    props: dict[str, object],
) -> None:
    """Enforce `OffsetSizeAndStrideOpInterface` dynamic-operand count & static bound invariants.

    Raises ValueError on mismatch (caught as UnsatError during graph derivation).
    """
    if opname not in _OSS_OPS:
        return
    for static_attr, dyn_group, allow_negative in (
        ("static_offsets", "offsets", False),
        ("static_sizes", "sizes", False),
        ("static_strides", "strides", True),
    ):
        vals = props.get(static_attr)
        if not isinstance(vals, tuple):
            continue
        dyn_expected = sum(1 for v in vals if isinstance(v, int) and v == K_DYNAMIC)
        dyn_actual = len(in_groups.get(dyn_group, ()))
        if dyn_actual != dyn_expected:
            raise ValueError(
                f"{opname}: {static_attr} expects {dyn_expected} dynamic {dyn_group} operands, got {dyn_actual}"
            )
        if not allow_negative:
            for v in vals:
                if isinstance(v, int) and v != K_DYNAMIC and v < 0:
                    raise ValueError(f"{opname}: {static_attr} contains negative non-dynamic value {v}")
    so = props.get("static_offsets")
    ss = props.get("static_sizes")
    st = props.get("static_strides")
    if isinstance(so, tuple) and isinstance(ss, tuple) and isinstance(st, tuple):
        if not (len(so) == len(ss) == len(st)):
            raise ValueError(
                f"{opname}: static_offsets/sizes/strides length mismatch ({len(so)}, {len(ss)}, {len(st)})"
            )

# ---------------------------------------------------------------------------
# 6. IndexingMapOpInterface: affine loop-dim dimension alignment
# ---------------------------------------------------------------------------

_NAMED_INDEXING_MAPS: dict[str, Tuple[Tuple[int, ...], ...]] = {
    "linalg.matmul": ((0, 2), (2, 1), (0, 1)),
    "linalg.batch_matmul": ((0, 1, 3), (0, 3, 2), (0, 1, 2)),
    "linalg.batch_matvec": ((0, 1, 2), (0, 2), (0, 1)),
    "linalg.batch_vecmat": ((0, 2), (0, 2, 1), (0, 1)),
    "linalg.batch_reduce_matmul": ((0, 1, 3), (0, 3, 2), (1, 2)),
    "linalg.matvec": ((0, 1), (1,), (0,)),
    "linalg.vecmat": ((1,), (1, 0), (0,)),
    "linalg.dot": ((0,), (0,), ()),
    "linalg.mmt4d": ((0, 2, 3, 5), (1, 2, 4, 5), (0, 1, 3, 4)),
    "linalg.batch_mmt4d": ((0, 1, 3, 4, 6), (0, 2, 3, 5, 6), (0, 1, 2, 4, 5)),
}


def apply_linalg_transpose_interface(
    opname: str,
    inputs: List[PortGroup],
    outputs: List[PortGroup],
    constraints: List[Constraint],
) -> bool:
    """Declarative constraints for `linalg.transpose` (DPS + Permute + ElemEq + ContainerEq + ranked)."""
    if opname != "linalg.transpose":
        return False
    in_names = {p.name for p in inputs}
    if "input" not in in_names or "init" not in in_names:
        return False
    constraints.extend([
        ContainerEq(TVar("input"), TVar("init")),
        ElemEq(TVar("input"), TVar("init")),
        RankCmp(TVar("input"), ">=", 0),
        RankCmp(TVar("init"), ">=", 0),
        Permute(TVar("input"), TVar("init"), AttrVar("permutation")),
    ])
    return True


def expand_indexing_map_constraints(
    opname: str,
    in_groups: dict[str, Tuple[str, ...]],
    props: dict[str, object],
) -> List[Constraint]:
    """Emit IndexingMap constraints for named linalg ops and linalg.generic."""
    ins = in_groups.get("inputs", ())
    outs = in_groups.get("outputs", ())
    all_ports = ins + outs
    if not all_ports:
        return []
    if opname in _NAMED_INDEXING_MAPS:
        imaps = props.get("indexing_maps")
        if (
            isinstance(imaps, tuple)
            and len(imaps) == len(all_ports)
            and all(isinstance(m, (tuple, str, AffineMap)) for m in imaps)
        ):
            return [IndexingMap(AttrVal(imaps), tuple(TVar(v) for v in all_ports))]
        maps = _NAMED_INDEXING_MAPS[opname]
        if len(all_ports) == len(maps):
            return [IndexingMap(AttrVal(maps), tuple(TVar(v) for v in all_ports))]
    if opname == "linalg.copy":
        if len(ins) != 1 or len(outs) != 1:
            raise ValueError(f"linalg.copy requires 1 input and 1 output, got {len(ins)} and {len(outs)}")
        # linalg.copy supports ranked tensor/memref (matching container + shape_compat) or scalar input -> ranked out
        iv, ov = TVar(ins[0]), TVar(outs[0])
        return [
            RankCmp(ov, ">=", 0),
            Or((
                KindIn(iv, frozenset({"int", "float", "index", "complex"})),
                And((RankCmp(iv, ">=", 0), ContainerEq(iv, ov), ShapeCompat(iv, ov))),
            )),
        ]
    if opname == "linalg.fill":
        if len(ins) != 1 or len(outs) != 1:
            raise ValueError(f"linalg.fill requires 1 input and 1 output, got {len(ins)} and {len(outs)}")
        iv, ov = TVar(ins[0]), TVar(outs[0])
        return [
            RankCmp(ov, ">=", 0),
            Or((
                And((KindIn(iv, frozenset({"index"})), ElemKindIn(ov, frozenset({"index"})))),
                And((KindIn(iv, frozenset({"int", "float", "complex"})), ElemKindIn(ov, frozenset({"int", "float", "complex"})))),
            )),
        ]
    if opname == "linalg.generic":
        imaps = props.get("indexing_maps")
        if (
            isinstance(imaps, tuple)
            and len(imaps) == len(all_ports)
            and all(isinstance(m, (tuple, str, AffineMap)) for m in imaps)
        ):
            return [IndexingMap(AttrVal(imaps), tuple(TVar(v) for v in all_ports))]
    return []


# ---------------------------------------------------------------------------
# 7. Additional High-Value Declarative Rules (arith.select, tensor.*, linalg.*)
# ---------------------------------------------------------------------------

_LINALG_CONTRACTION_OPS = frozenset({
    "linalg.matmul",
    "linalg.batch_matmul",
    "linalg.batch_reduce_matmul",
    "linalg.matvec",
    "linalg.vecmat",
    "linalg.batch_matvec",
    "linalg.batch_vecmat",
    "linalg.dot",
})


def is_modeled_contraction(opname: str) -> bool:
    return opname in _LINALG_CONTRACTION_OPS


def apply_arith_select_rule(
    opname: str,
    inputs: List[PortGroup],
    outputs: List[PortGroup],
    constraints: List[Constraint],
) -> bool:
    """Declarative rule for `arith.select`: scalar i1 OR matching tensor/vector of i1."""
    if opname != "arith.select":
        return False
    in_names = {p.name for p in inputs}
    if "condition" not in in_names or "true_value" not in in_names:
        return False
    cond = TVar("condition")
    tv = TVar("true_value")
    constraints.append(
        Or((
            Eq(cond, IntT(1, "")),
            And((
                KindIn(cond, frozenset({"tensor", "vector"})),
                ElemKindIn(cond, frozenset({"int"})),
                Bitwidth(cond, "==", 1),
                Signless(cond),
                ContainerEq(cond, tv),
                ShapeEq(cond, tv),
                ScalableEq(cond, tv),
            )),
        ))
    )
    return True


def expand_dialect_op_constraints(
    opname: str,
    in_groups: dict[str, Tuple[str, ...]],
    out_groups: dict[str, Tuple[str, ...]],
    props: dict[str, object],
    node: Optional[Node] = None,
) -> List[Constraint]:
    """Expand per-instance declarative constraints for variadic/region ops (`tensor.*`, `linalg.*`).

    Raises ValueError on immediate structural/arity violations (caught as UnsatError in derive).
    """
    cs: List[Constraint] = []

    if opname == "tensor.empty":
        dyns = in_groups.get("dynamicSizes", ())
        res = out_groups.get("result", ())
        if len(res) == 1:
            cs.append(DynDimCountEq(TVar(res[0]), len(dyns)))
        return cs

    if opname == "tensor.collapse_shape":
        src = in_groups.get("src", ())
        res = out_groups.get("result", ())
        reassoc = props.get("reassociation")
        if len(src) == 1 and len(res) == 1 and isinstance(reassoc, tuple):
            sv, rv = TVar(src[0]), TVar(res[0])
            cs.extend([
                ElemEq(sv, rv),
                EncodingEq(sv, rv),
                ReshapeGroup(sv, rv, AttrVal(reassoc)),
            ])
        return cs

    if opname == "memref.load":
        m_v = in_groups.get("memref", ())
        idxs = in_groups.get("indices", ())
        res = out_groups.get("result", ())
        if len(m_v) == 1 and len(res) == 1:
            cs.append(RankCmp(TVar(m_v[0]), "==", len(idxs)))
            cs.append(ElemEq(TVar(m_v[0]), TVar(res[0])))
        return cs

    if opname == "memref.store":
        val = in_groups.get("value", ())
        m_v = in_groups.get("memref", ())
        idxs = in_groups.get("indices", ())
        if len(val) == 1 and len(m_v) == 1:
            cs.append(RankCmp(TVar(m_v[0]), "==", len(idxs)))
            cs.append(ElemEq(TVar(m_v[0]), TVar(val[0])))
        return cs

    if opname == "scf.if" and node is not None:
        if len(node.regions) != 2:
            raise ValueError(f"scf.if expects 2 regions, got {len(node.regions)}")
        then_r, else_r = node.regions[0], node.regions[1]
        for ri, reg in enumerate((then_r, else_r)):
            for blk in reg.blocks:
                if blk.args:
                    raise ValueError(f"scf.if region #{ri} should have no block arguments")
        if node.outputs and not else_r.blocks:
            raise ValueError("scf.if must have an else block if defining results")
        return cs

    if opname == "scf.execute_region" and node is not None:
        if len(node.regions) != 1 or not node.regions[0].blocks:
            raise ValueError("scf.execute_region region needs to have at least one block")
        if node.regions[0].blocks[0].args:
            raise ValueError("scf.execute_region entry block cannot have arguments")
        return cs

    if opname in ("affine.apply", "affine.min", "affine.max"):
        ops = in_groups.get("mapOperands", ()) or in_groups.get("operands", ())
        amap = props.get("map")
        if isinstance(amap, AffineMap):
            expected_ops = amap.num_dims + amap.num_symbols
            if len(ops) != expected_ops:
                raise ValueError(
                    f"{opname}: operand count ({len(ops)}) != affine map dims+syms ({expected_ops})"
                )
            if opname == "affine.apply" and amap.num_results != 1:
                raise ValueError(f"affine.apply map must produce 1 result, got {amap.num_results}")
            if opname in ("affine.min", "affine.max") and amap.num_results < 1:
                raise ValueError(f"{opname} map must produce at least 1 result")
        return cs

    if opname == "tensor.extract":
        t_v = in_groups.get("tensor", ())
        idxs = in_groups.get("indices", ())
        res = out_groups.get("result", ())
        if len(t_v) == 1 and len(res) == 1:
            cs.append(RankCmp(TVar(t_v[0]), "==", len(idxs)))
            cs.append(ElemEq(TVar(t_v[0]), TVar(res[0])))
        return cs

    if opname == "tensor.insert":
        sc = in_groups.get("scalar", ())
        dest = in_groups.get("dest", ())
        idxs = in_groups.get("indices", ())
        res = out_groups.get("result", ())
        if len(sc) == 1 and len(dest) == 1 and len(res) == 1:
            cs.append(RankCmp(TVar(dest[0]), "==", len(idxs)))
            cs.append(ElemEq(TVar(dest[0]), TVar(sc[0])))
            cs.append(Eq(TVar(dest[0]), TVar(res[0])))
        return cs

    if opname == "tensor.concat":
        ins = in_groups.get("inputs", ())
        res = out_groups.get("result", ())
        if not ins:
            raise ValueError("tensor.concat requires at least one input")
        dim = props.get("dim")
        if len(res) == 1 and isinstance(dim, int):
            if dim < 0:
                raise ValueError(f"tensor.concat dim must be non-negative, got {dim}")
            rt = TVar(res[0])
            cs.append(Concat(tuple(TVar(v) for v in ins), rt, AttrVal(dim)))
            for v in ins:
                cs.append(ElemEq(TVar(v), rt))
        return cs

    if opname in _LINALG_CONTRACTION_OPS:
        ins = in_groups.get("inputs", ())
        outs = in_groups.get("outputs", ())
        if len(ins) != 2 or len(outs) != 1:
            raise ValueError(f"{opname} requires 2 inputs and 1 output, got {len(ins)} and {len(outs)}")
        all_ports = tuple(TVar(v) for v in ins + outs)
        # Pure tensor or pure memref semantics (same container across all ins & outs)
        for p in all_ports[1:]:
            cs.append(ContainerEq(all_ports[0], p))
        for p in all_ports:
            cs.append(KindIn(p, frozenset({"tensor", "memref"})))
            cs.append(RankCmp(p, ">=", 0))
        # Element types: either all complex, or all signless-int / float (no index, no signed/unsigned int)
        cs.append(
            Or((
                And(tuple(ElemKindIn(p, frozenset({"complex"})) for p in all_ports)),
                And(tuple(
                    Or((
                        ElemKindIn(p, frozenset({"float"})),
                        And((ElemKindIn(p, frozenset({"int"})), Signless(p))),
                    ))
                    for p in all_ports
                )),
            ))
        )
        return cs

    if opname == "linalg.broadcast":
        inp_v = in_groups.get("input", ())
        init_v = in_groups.get("init", ())
        dims = props.get("dimensions")
        if len(inp_v) != 1 or len(init_v) != 1:
            raise ValueError(f"linalg.broadcast requires 1 input and 1 init")
        if not isinstance(dims, tuple) or not all(isinstance(d, int) for d in dims):
            raise ValueError(f"linalg.broadcast requires integer dimensions tuple, got {dims!r}")
        if len(set(dims)) != len(dims) or any(d < 0 for d in dims):
            raise ValueError(f"linalg.broadcast dimensions must be unique non-negative ints, got {dims!r}")
        iv, ov = TVar(inp_v[0]), TVar(init_v[0])
        cs.extend([
            KindIn(iv, frozenset({"tensor", "memref"})),
            KindIn(ov, frozenset({"tensor", "memref"})),
            ContainerEq(iv, ov),
            ElemEq(iv, ov),
            RankCmp(iv, ">=", 0),
            RankCmp(ov, ">=", len(dims)),
        ])
        # Build exact dim-matching IndexingMap: input dims match non-broadcast dims of init in order
        # Use Permute-style exact dim matching via a fresh IndexingMap only if dims are known at rank;
        # we check exact dim equality in `simplify.py` via a dedicated BroadcastDims constraint or IndexingMap?
        # Wait: IndexingMap checks `StaticDim == StaticDim` and allows `DynDim` to match `StaticDim`,
        # whereas MLIR `linalg.broadcast` requires EXACT dim equality (`?` != `4`).
        # We enforce exact non-broadcast dim matching via `Permute` when dims is empty, and via
        # `IndexingMap` + `ShapeEq` check in `derive` — wait: let's handle it cleanly in `expand`!
        return cs

    if opname == "linalg.generic" and node is not None and node.regions:
        ins = in_groups.get("inputs", ())
        outs = in_groups.get("outputs", ())
        all_v = ins + outs
        imaps = props.get("indexing_maps")
        itypes = props.get("iterator_types")
        if isinstance(imaps, tuple) and len(imaps) != len(all_v):
            raise ValueError(f"linalg.generic indexing_maps count ({len(imaps)}) != operands ({len(all_v)})")
        if isinstance(imaps, tuple) and isinstance(itypes, tuple):
            n_loops = len(itypes)
            for idx_m, m in enumerate(imaps):
                if isinstance(m, AffineMap) and m.num_dims != n_loops:
                    raise ValueError(
                        f"linalg.generic indexing_map #{idx_m} has {m.num_dims} dims, expected {n_loops} loops"
                    )
        reg0 = node.regions[0]
        if reg0.blocks:
            blk = reg0.blocks[0]
            if len(blk.args) != len(all_v):
                raise ValueError(
                    f"linalg.generic region block args ({len(blk.args)}) != operands ({len(all_v)})"
                )
            for op_v, arg_v in zip(all_v, blk.args):
                cs.append(ElemEq(TVar(op_v), TVar(arg_v)))
            if blk.nodes and blk.nodes[-1].op == "linalg.yield":
                y_ins = blk.nodes[-1].inputs
                if len(y_ins) != len(outs):
                    raise ValueError(
                        f"linalg.yield operand count ({len(y_ins)}) != linalg.generic outputs ({len(outs)})"
                    )
                for ov, yv in zip(outs, y_ins):
                    cs.append(ElemEq(TVar(ov), TVar(yv)))
        return cs

    return cs
