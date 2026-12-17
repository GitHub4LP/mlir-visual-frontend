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
    ElemKindIn,
    EncodingEq,
    Eq,
    KindIn,
    Opaque,
    Or,
    ScalableEq,
    ShapeEq,
    Signless,
    WidthOrder,
)
from .schema import PortGroup, RegionFlow, SymbolRole
from .types import FnT, TVar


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
