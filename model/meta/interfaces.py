"""Declarative cross-dialect interface rules (spec/unified-metamodel.md §2-§3).

Encodes general, reusable MLIR interface laws (NOT per-op C++ compilation):
  - CastOpInterface (standard scalar/shaped numeric cast family)
  - RegionBranchOpInterface (structured control-flow RegionFlow edges)
  - SymbolUserOpInterface (symbol reference attribute -> expected signature)
"""
from __future__ import annotations

from typing import List, Set, Tuple

from .constraints import (
    And,
    Constraint,
    ContainerEq,
    ElemEq,
    ElemKindIn,
    EncodingEq,
    Eq,
    IndexingMap,
    KindIn,
    Opaque,
    Or,
    ScalableEq,
    ShapeCompat,
    ShapeEq,
    Signless,
    SliceShape,
    WidthOrder,
)
from .schema import PortGroup, RegionFlow, SymbolRole
from .types import AttrVal, AttrVar, FnT, TVar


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
}


def region_flows_for(opname: str) -> Tuple[RegionFlow, ...]:
    return _REGION_FLOWS.get(opname, ())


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
        maps = _NAMED_INDEXING_MAPS[opname]
        if len(all_ports) == len(maps):
            return [IndexingMap(AttrVal(maps), tuple(TVar(v) for v in all_ports))]
    if opname == "linalg.generic":
        imaps = props.get("indexing_maps")
        if isinstance(imaps, tuple) and len(imaps) == len(all_ports) and all(isinstance(m, tuple) for m in imaps):
            return [IndexingMap(AttrVal(imaps), tuple(TVar(v) for v in all_ports))]
    return []
