"""Algebraic simplification, constraint propagation, and variable elimination.

This is the primary fast path for composite op derivation (spec/unified-metamodel.md §4.1):
- Substitutes internal type/attribute variables via equality & constructor unification.
- Evaluates ground constraints immediately and detects contradictions (UnsatError).
- Intersects KindIn / ElemKindIn / AttrDomain constraints.
- Eliminates transitive internal links (ElemEq / ShapeEq / RankEq).
- Prunes redundant constraints subsumed by stronger equalities.
- Propagates Opaque dependency sets onto external ports and lifted attributes.
"""
from __future__ import annotations

from dataclasses import dataclass
from typing import Any, Dict, Iterable, List, Mapping, Optional, Sequence, Set, Tuple

from .affine_model import (
    AddExpr,
    AffineExpr,
    AffineMap,
    CeilDivExpr,
    ConstExpr,
    DimExpr,
    FloorDivExpr,
    MulExpr,
    parse_affine_map,
)
from .constraints import (
    And,
    AttrCmp,
    AttrDomain,
    AttrEq,
    AttrTypeEq,
    Bitwidth,
    BroadcastTail,
    Concat,
    Constraint,
    ContainerEq,
    DimCmp,
    DynDimCountEq,
    ElemEq,
    ElemKindIn,
    EncodingEq,
    Eq,
    Implements,
    IndexingMap,
    IsStatic,
    KindIn,
    LastDimScale,
    LayoutCompat,
    LayoutEq,
    LayoutIdentity,
    MemspaceEq,
    NumelEq,
    Opaque,
    Or,
    Permute,
    RankCmp,
    RankEq,
    RankReduce,
    ReshapeGroup,
    ScalableEq,
    ShapeCompat,
    ShapeEq,
    Signless,
    SliceShape,
    WidthOrder,
)
from .dialect_registry import BUILTIN_TYPE_INTERFACES
from .types import (
    AttrTerm,
    AttrVal,
    AttrVar,
    ComplexT,
    Dim,
    DimVar,
    DynDim,
    ExtT,
    FloatT,
    FnT,
    IndexT,
    IntT,
    NoneT,
    Ranked,
    Shape,
    ShapedT,
    ShapeVar,
    StaticDim,
    TVar,
    TypeTerm,
    Unranked,
    bitwidth_of,
    elem_of,
    parse_type,
)

_TYPE_IFACE_MAP = {spec.name: spec.predicate for spec in BUILTIN_TYPE_INTERFACES}


def _affine_dims_used(expr: AffineExpr) -> Optional[Set[int]]:
    """Return referenced dim indices if `expr` is monotone non-negative in dims (no symbols/mod)."""
    if isinstance(expr, DimExpr):
        return {expr.pos}
    if isinstance(expr, ConstExpr):
        return set() if expr.value >= 0 else None
    if isinstance(expr, AddExpr):
        la, ra = _affine_dims_used(expr.lhs), _affine_dims_used(expr.rhs)
        return (la | ra) if (la is not None and ra is not None) else None
    if isinstance(expr, MulExpr):
        if isinstance(expr.lhs, ConstExpr) and expr.lhs.value >= 0:
            return _affine_dims_used(expr.rhs)
        if isinstance(expr.rhs, ConstExpr) and expr.rhs.value >= 0:
            return _affine_dims_used(expr.lhs)
        return None
    if isinstance(expr, (FloorDivExpr, CeilDivExpr)):
        if isinstance(expr.rhs, ConstExpr) and expr.rhs.value > 0:
            return _affine_dims_used(expr.lhs)
        return None
    return None


def _extract_attr_type(val: Any) -> Optional[TypeTerm]:
    """Extract a concrete TypeTerm from a typed attribute value (e.g. `(42, IntT(32))` or `'42 : i32'`)."""
    if isinstance(val, TypeTerm):
        return val
    if isinstance(val, tuple) and len(val) == 2 and isinstance(val[1], TypeTerm):
        return val[1]
    if isinstance(val, str) and ":" in val:
        rhs = val.rsplit(":", 1)[1].strip()
        try:
            return parse_type(rhs)
        except Exception:
            return None
    return None


class UnsatError(ValueError):
    """Raised when constraints are algebraically contradictory."""


@dataclass(frozen=True)
class SimplifyResult:
    constraints: Tuple[Constraint, ...]
    opaque: Tuple[Opaque, ...]
    existentials: Tuple[str, ...]
    type_subst: Tuple[Tuple[str, TypeTerm], ...]
    attr_subst: Tuple[Tuple[str, AttrTerm], ...]


def _cmp_int(lhs: int, op: str, rhs: int) -> bool:
    if op == "==":
        return lhs == rhs
    if op == "!=":
        return lhs != rhs
    if op == "<":
        return lhs < rhs
    if op == "<=":
        return lhs <= rhs
    if op == ">":
        return lhs > rhs
    if op == ">=":
        return lhs >= rhs
    raise ValueError(f"Unknown comparison operator: {op!r}")


def _check_attr_domain(val: Any, domain: str, spec: Any) -> Optional[bool]:
    if domain == "any":
        return True
    if domain == "enum":
        if val in spec:
            return True
        if isinstance(val, str) and "," in val:
            parts = [p.strip() for p in val.split(",") if p.strip()]
            return bool(parts) and all(p in spec for p in parts)
        return False
    if domain == "bool":
        return isinstance(val, bool)
    if domain == "nonneg_int":
        return isinstance(val, int) and not isinstance(val, bool) and val >= 0
    if domain == "int_range":
        if not isinstance(val, int) or isinstance(val, bool):
            return False
        lo, hi = spec
        if lo is not None and val < lo:
            return False
        if hi is not None and val > hi:
            return False
        return True
    if domain == "int_array":
        if not isinstance(val, (tuple, list)):
            return False
        if not all(isinstance(x, int) and not isinstance(x, bool) for x in val):
            return False
        if spec is not None and isinstance(spec, int):
            return len(val) == spec
        return True
    if domain == "sym_ref":
        return isinstance(val, str) and len(val) > 0
    if domain == "type":
        return isinstance(val, (str, TypeTerm))
    return None


def _shape_compat_ground(s1: Shape, s2: Shape) -> Optional[bool]:
    if isinstance(s1, Unranked) or isinstance(s2, Unranked):
        return True
    if isinstance(s1, Ranked) and isinstance(s2, Ranked):
        if len(s1.dims) != len(s2.dims):
            return False
        for d1, d2 in zip(s1.dims, s2.dims):
            if isinstance(d1, DynDim) or isinstance(d2, DynDim):
                continue
            if isinstance(d1, StaticDim) and isinstance(d2, StaticDim):
                if d1.val != d2.val:
                    return False
                continue
            if d1 == d2:
                continue
            return None
        return True
    return None


def _rank_reduce_dims(src: Tuple[Dim, ...], dst: Tuple[Dim, ...]) -> bool:
    """True iff `dst` can be obtained from `src` by dropping unit/dynamic dims and matching remaining dims."""
    m, n = len(src), len(dst)
    if n > m:
        return False
    dp = [[False] * (n + 1) for _ in range(m + 1)]
    dp[0][0] = True
    for i in range(1, m + 1):
        si = src[i - 1]
        droppable = isinstance(si, DynDim) or (isinstance(si, StaticDim) and si.val == 1)
        dp[i][0] = dp[i - 1][0] and droppable
        for j in range(1, n + 1):
            if droppable and dp[i - 1][j]:
                dp[i][j] = True
            elif dp[i - 1][j - 1]:
                dj = dst[j - 1]
                if isinstance(si, DynDim) or isinstance(dj, DynDim) or si == dj:
                    dp[i][j] = True
    return dp[m][n]


def _unify_types(
    lhs: TypeTerm,
    rhs: TypeTerm,
    ext_t: Set[str],
) -> Tuple[Optional[Tuple[str, TypeTerm]], List[Constraint], Optional[Tuple[str, AttrTerm]]]:
    """Unify lhs == rhs.

    Returns (tvar_binding, spawned_constraints, attr_binding).
    Raises UnsatError on conflict.
    """
    if lhs == rhs:
        return None, [], None

    # Variable orientation: prefer binding internal var -> external/concrete term
    if isinstance(lhs, TVar) and isinstance(rhs, TVar):
        le, re = lhs.name in ext_t, rhs.name in ext_t
        if not le and re:
            return (lhs.name, rhs), [], None
        if le and not re:
            return (rhs.name, lhs), [], None
        if not le and not re:
            a, b = sorted((lhs.name, rhs.name))
            return (b, TVar(a)), [], None
        # Both external: keep equality (handled via ext equivalence class)
        a, b = sorted((lhs.name, rhs.name))
        return None, [Eq(TVar(a), TVar(b))], None

    if isinstance(lhs, TVar):
        if lhs.name in rhs.free_tvars():
            raise UnsatError(f"Occurs check failed: {lhs.pretty()} = {rhs.pretty()}")
        if lhs.name not in ext_t:
            return (lhs.name, rhs), [], None
        return None, [Eq(lhs, rhs)], None

    if isinstance(rhs, TVar):
        if rhs.name in lhs.free_tvars():
            raise UnsatError(f"Occurs check failed: {rhs.pretty()} = {lhs.pretty()}")
        if rhs.name not in ext_t:
            return (rhs.name, lhs), [], None
        return None, [Eq(rhs, lhs)], None

    # Structural constructor decomposition
    if type(lhs) is not type(rhs):
        raise UnsatError(f"Type mismatch: {lhs.pretty()} != {rhs.pretty()}")

    if isinstance(lhs, IntT) and isinstance(rhs, IntT):
        if lhs.signedness != rhs.signedness:
            raise UnsatError(f"Signedness mismatch: {lhs.pretty()} != {rhs.pretty()}")
        if lhs.width == rhs.width:
            return None, [], None
        if isinstance(lhs.width, int) and isinstance(rhs.width, int):
            raise UnsatError(f"Bitwidth mismatch: {lhs.pretty()} != {rhs.pretty()}")
        lw = AttrVal(lhs.width, "int") if isinstance(lhs.width, int) else lhs.width
        rw = AttrVal(rhs.width, "int") if isinstance(rhs.width, int) else rhs.width
        return None, [AttrEq(lw, rw)], None

    if isinstance(lhs, FloatT) and isinstance(rhs, FloatT):
        if lhs.fmt != rhs.fmt:
            raise UnsatError(f"Float format mismatch: {lhs.pretty()} != {rhs.pretty()}")
        return None, [], None

    if isinstance(lhs, ComplexT) and isinstance(rhs, ComplexT):
        return None, [Eq(lhs.elem, rhs.elem)], None

    if isinstance(lhs, FnT) and isinstance(rhs, FnT):
        if len(lhs.inputs) != len(rhs.inputs) or len(lhs.outputs) != len(rhs.outputs):
            raise UnsatError(f"Function arity mismatch: {lhs.pretty()} != {rhs.pretty()}")
        sp = [Eq(a, b) for a, b in zip(lhs.inputs, rhs.inputs)] + [Eq(a, b) for a, b in zip(lhs.outputs, rhs.outputs)]
        return None, sp, None

    if isinstance(lhs, ExtT) and isinstance(rhs, ExtT):
        if lhs.name != rhs.name:
            raise UnsatError(f"External type mismatch: {lhs.pretty()} != {rhs.pretty()}")
        return None, [], None

    if isinstance(lhs, ShapedT) and isinstance(rhs, ShapedT):
        if lhs.container != rhs.container:
            raise UnsatError(f"Container mismatch: {lhs.pretty()} != {rhs.pretty()}")
        if lhs.mods != rhs.mods:
            raise UnsatError(f"Shaped modifier mismatch: {lhs.pretty()} != {rhs.pretty()}")
        spawned: List[Constraint] = [Eq(lhs.elem, rhs.elem)]
        s1, s2 = lhs.shape, rhs.shape
        if s1 != s2:
            if isinstance(s1, Unranked) or isinstance(s2, Unranked):
                if not isinstance(s1, ShapeVar) and not isinstance(s2, ShapeVar):
                    raise UnsatError(f"Rank mismatch: {lhs.pretty()} != {rhs.pretty()}")
            elif isinstance(s1, Ranked) and isinstance(s2, Ranked):
                if len(s1.dims) != len(s2.dims):
                    raise UnsatError(f"Rank mismatch: {lhs.pretty()} != {rhs.pretty()}")
                for d1, d2 in zip(s1.dims, s2.dims):
                    if d1 == d2:
                        continue
                    if isinstance(d1, DimVar) and isinstance(d2, StaticDim):
                        spawned.append(AttrEq(AttrVar(d1.name), AttrVal(d2.val, "int")))
                    elif isinstance(d2, DimVar) and isinstance(d1, StaticDim):
                        spawned.append(AttrEq(AttrVar(d2.name), AttrVal(d1.val, "int")))
                    elif isinstance(d1, DimVar) and isinstance(d2, DimVar):
                        spawned.append(AttrEq(AttrVar(d1.name), AttrVar(d2.name)))
                    else:
                        raise UnsatError(f"Dimension mismatch: {lhs.pretty()} != {rhs.pretty()}")
        return None, spawned, None

    return None, [], None


def _eval_ground(c: Constraint) -> Optional[bool]:
    """Evaluate a constraint if fully ground. Returns True/False, or None if symbolic."""
    if isinstance(c, Eq):
        if c.lhs == c.rhs:
            return True
        if not c.lhs.free_tvars() and not c.rhs.free_tvars() and not c.lhs.free_avars() and not c.rhs.free_avars():
            return False
        return None

    if isinstance(c, KindIn):
        k = c.t.kind()
        if k is not None:
            return k in c.kinds
        return None

    if isinstance(c, ElemKindIn):
        e = elem_of(c.t)
        if e is not None and e.kind() is not None:
            return e.kind() in c.kinds
        return None

    if isinstance(c, Signless):
        e = elem_of(c.t)
        if isinstance(e, IntT):
            return e.signedness == ""
        if e is not None and not isinstance(e, TVar):
            return False
        return None

    if isinstance(c, Bitwidth):
        bw = bitwidth_of(c.t)
        if bw is None:
            return None
        if isinstance(c.val, int):
            return _cmp_int(bw, c.op, c.val)
        if isinstance(c.val, AttrVal) and isinstance(c.val.value, int):
            return _cmp_int(bw, c.op, c.val.value)
        if isinstance(c.val, tuple) and c.op == "in":
            return bw in c.val
        return None

    if isinstance(c, WidthOrder):
        ba, bb = bitwidth_of(c.a), bitwidth_of(c.b)
        if ba is not None and bb is not None:
            return _cmp_int(ba, c.op, bb)
        return None

    if isinstance(c, Implements):
        if isinstance(c.t, ExtT):
            return c.iface in c.t.interfaces
        if c.iface in _TYPE_IFACE_MAP and not isinstance(c.t, TVar):
            return _TYPE_IFACE_MAP[c.iface](c.t)
        if isinstance(c.t, ShapedT) and c.iface == "ShapedType":
            return True
        if isinstance(c.t, (IntT, FloatT, IndexT, ComplexT)) and c.iface == "ShapedType":
            return False
        return None

    if isinstance(c, ElemEq):
        if c.a == c.b:
            return True
        ea, eb = elem_of(c.a), elem_of(c.b)
        if ea is not None and eb is not None and not ea.free_tvars() and not eb.free_tvars():
            return ea == eb
        return None

    if isinstance(c, RankEq):
        if c.a == c.b:
            return True
        if isinstance(c.a, ShapedT) and isinstance(c.b, ShapedT):
            if isinstance(c.a.shape, Ranked) and isinstance(c.b.shape, Ranked):
                return len(c.a.shape.dims) == len(c.b.shape.dims)
            if isinstance(c.a.shape, Unranked) or isinstance(c.b.shape, Unranked):
                return isinstance(c.a.shape, Unranked) and isinstance(c.b.shape, Unranked)
        return None

    if isinstance(c, RankCmp):
        if isinstance(c.t, ShapedT) and isinstance(c.t.shape, Ranked):
            r = len(c.t.shape.dims)
            if isinstance(c.val, int):
                return _cmp_int(r, c.op, c.val)
            if isinstance(c.val, AttrVal) and isinstance(c.val.value, int):
                return _cmp_int(r, c.op, c.val.value)
        if isinstance(c.t, ShapedT) and isinstance(c.t.shape, Unranked):
            return False
        if c.t.kind() in ("int", "index", "float", "complex", "none", "fn"):
            return False
        return None

    if isinstance(c, IsStatic):
        if isinstance(c.t, ShapedT):
            if isinstance(c.t.shape, Unranked):
                return False
            if isinstance(c.t.shape, Ranked):
                if any(isinstance(d, DynDim) for d in c.t.shape.dims):
                    return False
                if all(isinstance(d, StaticDim) for d in c.t.shape.dims):
                    return True
        return None

    if isinstance(c, ContainerEq):
        if c.a == c.b:
            return True
        ka, kb = c.a.kind(), c.b.kind()
        if ka is None or kb is None:
            return None
        sa = ka in ("tensor", "memref", "vector")
        sb = kb in ("tensor", "memref", "vector")
        if not sa and not sb:
            return True
        if sa and sb:
            return ka == kb
        return False

    if isinstance(c, ShapeEq):
        if c.a == c.b:
            return True
        if isinstance(c.a, ShapedT) and isinstance(c.b, ShapedT):
            if not c.a.shape.free_avars() and not c.b.shape.free_avars():
                if not isinstance(c.a.shape, ShapeVar) and not isinstance(c.b.shape, ShapeVar):
                    return c.a.shape == c.b.shape
        ka, kb = c.a.kind(), c.b.kind()
        if ka is not None and kb is not None:
            sa = ka in ("tensor", "memref", "vector")
            sb = kb in ("tensor", "memref", "vector")
            if not sa and not sb:
                return True
            if sa != sb:
                return False
        return None

    if isinstance(c, ShapeCompat):
        if c.a == c.b:
            return True
        if isinstance(c.a, ShapedT) and isinstance(c.b, ShapedT):
            return _shape_compat_ground(c.a.shape, c.b.shape)
        if c.a.kind() not in (None, "tensor", "memref", "vector") and c.b.kind() not in (None, "tensor", "memref", "vector"):
            return True
        if (c.a.kind() in ("tensor", "memref", "vector")) != (c.b.kind() in ("tensor", "memref", "vector")):
            if c.a.kind() is not None and c.b.kind() is not None:
                return False
        return None

    if isinstance(c, DimCmp):
        if isinstance(c.t, ShapedT) and isinstance(c.t.shape, Ranked):
            axis = c.axis.value if isinstance(c.axis, AttrVal) else c.axis
            val = c.val.value if isinstance(c.val, AttrVal) else c.val
            if isinstance(axis, int) and isinstance(val, int):
                if axis < 0 or axis >= len(c.t.shape.dims):
                    return False
                d = c.t.shape.dims[axis]
                if isinstance(d, StaticDim):
                    return _cmp_int(d.val, c.op, val)
        return None

    if isinstance(c, Permute):
        if isinstance(c.src, ShapedT) and isinstance(c.dst, ShapedT):
            if isinstance(c.src.shape, Ranked) and isinstance(c.dst.shape, Ranked) and isinstance(c.perm, AttrVal):
                perm = c.perm.value
                if not isinstance(perm, tuple) or not all(isinstance(x, int) for x in perm):
                    return False
                n = len(c.src.shape.dims)
                if len(c.dst.shape.dims) != n or len(perm) != n or sorted(perm) != list(range(n)):
                    return False
                for i, p in enumerate(perm):
                    ds, dd = c.src.shape.dims[p], c.dst.shape.dims[i]
                    if ds != dd:
                        return False
                return True
        return None

    if isinstance(c, BroadcastTail):
        if isinstance(c.a, ShapedT) and isinstance(c.b, ShapedT) and isinstance(c.out, ShapedT):
            if isinstance(c.a.shape, Ranked) and isinstance(c.b.shape, Ranked) and isinstance(c.out.shape, Ranked):
                da, db, do = c.a.shape.dims, c.b.shape.dims, c.out.shape.dims
                r = max(len(da), len(db))
                if len(do) != r:
                    return False
                pa = (StaticDim(1),) * (r - len(da)) + da
                pb = (StaticDim(1),) * (r - len(db)) + db
                for x, y, z in zip(pa, pb, do):
                    if isinstance(x, StaticDim) and isinstance(y, StaticDim):
                        if x.val != y.val and x.val != 1 and y.val != 1:
                            return False
                        exp = max(x.val, y.val)
                        if isinstance(z, StaticDim) and z.val != exp:
                            return False
                return True
        return None

    if isinstance(c, Concat):
        if not c.inputs:
            return False
        if isinstance(c.out, ShapedT) and isinstance(c.out.shape, Ranked) and isinstance(c.axis, AttrVal):
            ax = c.axis.value
            if not isinstance(ax, int) or ax < 0 or ax >= len(c.out.shape.dims):
                return False
            if all(isinstance(inp, ShapedT) and isinstance(inp.shape, Ranked) for inp in c.inputs):
                r = len(c.out.shape.dims)
                acc = 0
                all_static = True
                non_concat_static: Dict[int, int] = {}
                for inp in c.inputs:
                    assert isinstance(inp, ShapedT) and isinstance(inp.shape, Ranked)
                    if len(inp.shape.dims) != r:
                        return False
                    for i, (di, do) in enumerate(zip(inp.shape.dims, c.out.shape.dims)):
                        if i == ax:
                            if isinstance(di, StaticDim):
                                acc += di.val
                            else:
                                all_static = False
                        else:
                            if isinstance(di, StaticDim):
                                prev = non_concat_static.get(i)
                                if prev is not None and prev != di.val:
                                    return False
                                non_concat_static[i] = di.val
                                if isinstance(do, StaticDim) and di.val != do.val:
                                    return False
                out_ax = c.out.shape.dims[ax]
                if all_static and isinstance(out_ax, StaticDim) and acc != out_ax.val:
                    return False
                return True
        return None

    if isinstance(c, RankReduce):
        if isinstance(c.src, ShapedT) and isinstance(c.dst, ShapedT):
            if isinstance(c.src.shape, Ranked) and isinstance(c.dst.shape, Ranked):
                return _rank_reduce_dims(c.src.shape.dims, c.dst.shape.dims)
        return None

    if isinstance(c, ReshapeGroup):
        if isinstance(c.src, ShapedT) and isinstance(c.dst, ShapedT):
            if isinstance(c.src.shape, Ranked) and isinstance(c.dst.shape, Ranked) and isinstance(c.reassociation, AttrVal):
                groups = c.reassociation.value
                if not isinstance(groups, tuple):
                    return False
                s_dims, d_dims = c.src.shape.dims, c.dst.shape.dims
                hi, lo = (s_dims, d_dims) if len(s_dims) >= len(d_dims) else (d_dims, s_dims)
                # 0-D target (`lo == ()`) with empty reassociation `()` is valid for any ranked `hi` in MLIR
                if len(lo) == 0:
                    return len(groups) == 0
                if len(groups) != len(lo):
                    return False
                flat: List[int] = []
                for g in groups:
                    if not isinstance(g, tuple) or not g or not all(isinstance(x, int) for x in g):
                        return False
                    flat.extend(g)
                if flat != list(range(len(hi))):
                    return False
                for g, ld in zip(groups, lo):
                    prod = 1
                    all_st = True
                    for idx in g:
                        hd = hi[idx]
                        if isinstance(hd, StaticDim):
                            prod *= hd.val
                        else:
                            all_st = False
                    if all_st:
                        if not isinstance(ld, StaticDim) or prod != ld.val:
                            return False
                    else:
                        if isinstance(ld, StaticDim):
                            return False
                return True
        return None

    if isinstance(c, DynDimCountEq):
        if isinstance(c.t, ShapedT):
            if isinstance(c.t.shape, Unranked):
                return False
            if isinstance(c.t.shape, Ranked):
                if all(isinstance(d, (StaticDim, DynDim)) for d in c.t.shape.dims):
                    return sum(1 for d in c.t.shape.dims if isinstance(d, DynDim)) == c.count
        return None

    if isinstance(c, NumelEq):
        if isinstance(c.a, ShapedT) and isinstance(c.b, ShapedT):
            if isinstance(c.a.shape, Ranked) and isinstance(c.b.shape, Ranked):
                if all(isinstance(d, StaticDim) for d in c.a.shape.dims) and all(isinstance(d, StaticDim) for d in c.b.shape.dims):
                    pa = 1
                    for d in c.a.shape.dims:
                        assert isinstance(d, StaticDim)
                        pa *= d.val
                    pb = 1
                    for d in c.b.shape.dims:
                        assert isinstance(d, StaticDim)
                        pb *= d.val
                    return pa == pb
        return None

    if isinstance(c, LastDimScale):
        if isinstance(c.src, ShapedT) and isinstance(c.dst, ShapedT):
            if isinstance(c.src.shape, Ranked) and isinstance(c.dst.shape, Ranked):
                sd, dd = c.src.shape.dims, c.dst.shape.dims
                if len(sd) == 0:
                    if c.rank0_out is None:
                        return False
                    return len(dd) == 1 and isinstance(dd[0], StaticDim) and dd[0].val == c.rank0_out
                if len(sd) != len(dd):
                    return False
                for a_d, b_d in zip(sd[:-1], dd[:-1]):
                    if isinstance(a_d, StaticDim) and isinstance(b_d, StaticDim) and a_d.val != b_d.val:
                        return False
                sl, dl = sd[-1], dd[-1]
                if isinstance(sl, StaticDim) and isinstance(dl, StaticDim):
                    if sl.val * c.factor_num != dl.val * c.factor_den:
                        return False
                    if (sl.val * c.factor_num) % c.factor_den != 0:
                        return False
                    return dl.val > 0
                return None
        return None

    if isinstance(c, SliceShape):
        if isinstance(c.src, ShapedT) and isinstance(c.dst, ShapedT):
            if isinstance(c.src.shape, Ranked) and isinstance(c.dst.shape, Ranked) and isinstance(c.sizes, AttrVal):
                sizes = c.sizes.value
                if not isinstance(sizes, tuple) or len(sizes) != len(c.src.shape.dims):
                    return False
                # MLIR ShapedType::kDynamic = INT64_MIN = -9223372036854775808
                K_DYNAMIC = -9223372036854775808
                mid: List[Dim] = []
                offs = c.offsets.value if isinstance(c.offsets, AttrVal) and isinstance(c.offsets.value, tuple) else None
                strs = c.strides.value if isinstance(c.strides, AttrVal) and isinstance(c.strides.value, tuple) else None
                if offs is not None and len(offs) != len(sizes):
                    return False
                if strs is not None and len(strs) != len(sizes):
                    return False
                for i, (sd, sz) in enumerate(zip(c.src.shape.dims, sizes)):
                    if not isinstance(sz, int):
                        return False
                    if sz == K_DYNAMIC:
                        mid.append(DynDim())
                    elif sz < 0:
                        return False
                    else:
                        mid.append(StaticDim(sz))
                        if offs is not None and i < len(offs):
                            off = offs[i]
                            if isinstance(off, int) and off != K_DYNAMIC and off < 0:
                                return False
                            if strs is not None and i < len(strs):
                                st = strs[i]
                                if isinstance(off, int) and isinstance(st, int) and off >= 0 and st > 0:
                                    if isinstance(sd, StaticDim) and sz > 0 and off + (sz - 1) * st >= sd.val:
                                        return False
                return _rank_reduce_dims(tuple(mid), c.dst.shape.dims)
        return None

    if isinstance(c, IndexingMap):
        if isinstance(c.maps_attr, AttrVal) and isinstance(c.maps_attr.value, tuple):
            maps = c.maps_attr.value
            if len(maps) != len(c.ports):
                return False
            # Support both compact dim-index tuples AND full MLIR AffineMap / affine_map strings
            parsed_maps: List[Tuple[str, Any]] = []
            for m in maps:
                if isinstance(m, AffineMap):
                    parsed_maps.append(("affine", m))
                elif isinstance(m, str):
                    try:
                        parsed_maps.append(("affine", parse_affine_map(m)))
                    except ValueError:
                        return None
                elif isinstance(m, tuple):
                    parsed_maps.append(("tuple", m))
                else:
                    return None

            loop_dim_val: Dict[int, int] = {}
            all_ranked = True
            pending_affine: List[Tuple[AffineExpr, Dim, int]] = []  # (expr, dim, num_dims)

            for (kind, m), pt in zip(parsed_maps, c.ports):
                if not isinstance(pt, ShapedT) or not isinstance(pt.shape, Ranked):
                    all_ranked = False
                    continue
                if kind == "tuple":
                    if len(pt.shape.dims) != len(m):
                        return False
                    for loop_idx, d in zip(m, pt.shape.dims):
                        if isinstance(loop_idx, int) and isinstance(d, StaticDim):
                            prev = loop_dim_val.get(loop_idx)
                            if prev is not None and prev != d.val:
                                return False
                            loop_dim_val[loop_idx] = d.val
                else:
                    amap: AffineMap = m
                    if len(pt.shape.dims) != amap.num_results:
                        return False
                    for expr, d in zip(amap.results, pt.shape.dims):
                        if isinstance(expr, DimExpr):
                            if isinstance(d, StaticDim):
                                prev = loop_dim_val.get(expr.pos)
                                if prev is not None and prev != d.val:
                                    return False
                                loop_dim_val[expr.pos] = d.val
                        else:
                            pending_affine.append((expr, d, amap.num_dims))

            # Verify non-trivial monotone AffineExpr bounds (e.g. conv `d0 + d1` => dim >= D0 + D1 - 1)
            for expr, d, ndims in pending_affine:
                if isinstance(d, StaticDim):
                    used = _affine_dims_used(expr)
                    if used is not None and all(k in loop_dim_val and loop_dim_val[k] > 0 for k in used):
                        max_coords = [loop_dim_val.get(i, 1) - 1 for i in range(ndims)]
                        max_idx = expr.eval(max_coords)
                        if d.val < max_idx + 1:
                            return False
            return True if all_ranked else None
        return None

    if isinstance(c, LayoutIdentity):
        if isinstance(c.t, ShapedT) and c.t.container == "memref":
            return "layout" not in c.t.mod_dict()
        return None

    if isinstance(c, LayoutEq):
        if c.a == c.b:
            return True
        if isinstance(c.a, ShapedT) and isinstance(c.b, ShapedT):
            return c.a.mod_dict().get("layout") == c.b.mod_dict().get("layout")
        return None

    if isinstance(c, LayoutCompat):
        if c.a == c.b:
            return True
        if isinstance(c.a, ShapedT) and isinstance(c.b, ShapedT):
            if isinstance(c.a.shape, Unranked) or isinstance(c.b.shape, Unranked):
                return True
            la, lb = c.a.mod_dict().get("layout"), c.b.mod_dict().get("layout")
            if la == lb:
                return True
            # Compare strided<[s0, ...], offset: o> layouts if parseable
            def _parse_strided(s: Optional[str], shape: Shape) -> Optional[Tuple[Tuple[Optional[int], ...], Optional[int]]]:
                if s is None:
                    # Default row-major identity layout for ranked static shapes
                    if not isinstance(shape, Ranked):
                        return None
                    if all(isinstance(d, StaticDim) for d in shape.dims):
                        strides: List[Optional[int]] = []
                        acc = 1
                        for d in reversed(shape.dims):
                            assert isinstance(d, StaticDim)
                            strides.append(acc)
                            acc *= d.val
                        strides.reverse()
                        return (tuple(strides), 0)
                    return (tuple(None for _ in shape.dims), 0)
                if not isinstance(s, str) or not s.startswith("strided<[") or not s.endswith(">"):
                    return None
                inner = s[len("strided<[") : -1]
                if "]" not in inner:
                    return None
                st_str, tail = inner.split("]", 1)
                st_vals: List[Optional[int]] = []
                for tok in st_str.split(","):
                    tok = tok.strip()
                    if not tok:
                        continue
                    if tok == "?":
                        st_vals.append(None)
                    elif tok.lstrip("-").isdigit():
                        st_vals.append(int(tok))
                    else:
                        return None
                off: Optional[int] = 0
                if "offset:" in tail:
                    ot = tail.split("offset:", 1)[1].strip()
                    if ot == "?":
                        off = None
                    elif ot.lstrip("-").isdigit():
                        off = int(ot)
                    else:
                        return None
                return (tuple(st_vals), off)

            pa = _parse_strided(la, c.a.shape)
            pb = _parse_strided(lb, c.b.shape)
            if pa is not None and pb is not None:
                sa, oa = pa
                sb, ob = pb
                if len(sa) != len(sb):
                    return False
                if oa is not None and ob is not None and oa != ob:
                    return False
                for x, y in zip(sa, sb):
                    if x is not None and y is not None and x != y:
                        return False
                return True
        return None

    if isinstance(c, AttrTypeEq):
        if isinstance(c.attr, AttrVal) and not isinstance(c.t, TVar) and not c.t.free_tvars():
            at = _extract_attr_type(c.attr.value)
            if at is not None:
                return at == c.t
        return None

    if isinstance(c, (EncodingEq, MemspaceEq, ScalableEq)):
        if c.a == c.b:
            return True
        if isinstance(c.a, ShapedT) and isinstance(c.b, ShapedT):
            key = "encoding" if isinstance(c, EncodingEq) else ("space" if isinstance(c, MemspaceEq) else "scalable")
            return c.a.mod_dict().get(key) == c.b.mod_dict().get(key)
        ka, kb = c.a.kind(), c.b.kind()
        if ka is not None and kb is not None:
            sa = ka in ("tensor", "memref", "vector")
            sb = kb in ("tensor", "memref", "vector")
            if not sa and not sb:
                return True
        return None

    if isinstance(c, AttrDomain):
        if isinstance(c.attr, AttrVal):
            return _check_attr_domain(c.attr.value, c.domain, c.spec)
        return None

    if isinstance(c, AttrCmp):
        if isinstance(c.lhs, AttrVal) and isinstance(c.rhs, AttrVal):
            if isinstance(c.lhs.value, int) and isinstance(c.rhs.value, int):
                return _cmp_int(c.lhs.value, c.op, c.rhs.value)
            if c.op == "==":
                return c.lhs.value == c.rhs.value
            if c.op == "!=":
                return c.lhs.value != c.rhs.value
        return None

    if isinstance(c, And):
        any_unknown = False
        for cl in c.clauses:
            ev = _eval_ground(cl)
            if ev is False:
                return False
            if ev is None:
                any_unknown = True
        return None if any_unknown else True

    if isinstance(c, Or):
        any_unknown = False
        for b in c.branches:
            ev = _eval_ground(b)
            if ev is True:
                return True
            if ev is None:
                any_unknown = True
        return None if any_unknown else False

    return None


def _compose_subst(tmap: Dict[str, TypeTerm], amap: Dict[str, AttrTerm]) -> None:
    """Normalize substitution maps to fixpoint."""
    changed = True
    while changed:
        changed = False
        for k, v in list(amap.items()):
            nv = v.subst(amap)
            if nv != v:
                amap[k] = nv
                changed = True
        for k, v in list(tmap.items()):
            nv = v.subst(tmap, amap)
            if nv != v:
                tmap[k] = nv
                changed = True


def _elim_binary_internal(
    cons: List[Constraint],
    cls: type,
    ext_t: Set[str],
) -> List[Constraint]:
    """Eliminate transitive internal variable chains for symmetric equivalence relations (ElemEq/ShapeEq/RankEq)."""
    # Build connected components on TVar nodes for relation `cls`
    parent: Dict[TypeTerm, TypeTerm] = {}
    rel_edges: List[Constraint] = []
    other: List[Constraint] = []

    def find(x: TypeTerm) -> TypeTerm:
        while parent.get(x, x) != x:
            parent[x] = parent.get(parent[x], parent[x])
            x = parent[x]
        return x

    def union(a: TypeTerm, b: TypeTerm) -> None:
        ra, rb = find(a), find(b)
        if ra == rb:
            return
        # Prefer concrete > external TVar > internal TVar (lexicographic tie-break)
        def rank(t: TypeTerm) -> Tuple[int, str]:
            if not isinstance(t, TVar):
                return (0, t.pretty())
            if t.name in ext_t:
                return (1, t.name)
            return (2, t.name)
        if rank(ra) <= rank(rb):
            parent[rb] = ra
        else:
            parent[ra] = rb

    for c in cons:
        if isinstance(c, cls):
            rel_edges.append(c)
            parent.setdefault(c.a, c.a)
            parent.setdefault(c.b, c.b)
            union(c.a, c.b)
        else:
            other.append(c)

    if not rel_edges:
        return cons

    # Collect which internal variables still appear in `other`
    used_other: Set[str] = set()
    for c in other:
        used_other.update(c.free_tvars())

    groups: Dict[TypeTerm, List[TypeTerm]] = {}
    for node in parent:
        groups.setdefault(find(node), []).append(node)

    rebuilt: List[Constraint] = list(other)
    for rep, members in groups.items():
        # Keep only concrete terms, external TVars, and internal TVars still referenced elsewhere
        kept = [
            m for m in members
            if (not isinstance(m, TVar)) or (m.name in ext_t) or (m.name in used_other)
        ]
        if len(kept) <= 1:
            continue
        # Sort deterministically, anchor at first (preferred rep)
        kept.sort(key=lambda t: (0 if not isinstance(t, TVar) else (1 if t.name in ext_t else 2), t.pretty()))
        anchor = kept[0]
        for m in kept[1:]:
            rebuilt.append(cls(anchor, m))
    return rebuilt


def _merge_domains(cons: List[Constraint]) -> List[Constraint]:
    """Intersect KindIn, ElemKindIn, and AttrDomain on identical targets."""
    kinds: Dict[TypeTerm, frozenset[str]] = {}
    ekinds: Dict[TypeTerm, frozenset[str]] = {}
    a_enums: Dict[AttrTerm, frozenset[Any]] = {}
    a_ranges: Dict[AttrTerm, Tuple[Optional[int], Optional[int]]] = {}
    rest: List[Constraint] = []

    for c in cons:
        if isinstance(c, KindIn):
            cur = kinds.get(c.t)
            nxt = c.kinds if cur is None else (cur & c.kinds)
            if not nxt:
                raise UnsatError(f"Empty KindIn domain for {c.t.pretty()}")
            kinds[c.t] = nxt
        elif isinstance(c, ElemKindIn):
            cur = ekinds.get(c.t)
            nxt = c.kinds if cur is None else (cur & c.kinds)
            if not nxt:
                raise UnsatError(f"Empty ElemKindIn domain for {c.t.pretty()}")
            ekinds[c.t] = nxt
        elif isinstance(c, AttrDomain) and c.domain == "enum":
            cur = a_enums.get(c.attr)
            nxt = c.spec if cur is None else (cur & c.spec)
            if not nxt:
                raise UnsatError(f"Empty enum domain for {c.attr.pretty()}")
            a_enums[c.attr] = nxt
        elif isinstance(c, AttrDomain) and c.domain == "int_range":
            lo, hi = c.spec
            if c.attr in a_ranges:
                plo, phi = a_ranges[c.attr]
                lo = max(x for x in (plo, lo) if x is not None) if (plo is not None or lo is not None) else None
                hi = min(x for x in (phi, hi) if x is not None) if (phi is not None or hi is not None) else None
            if lo is not None and hi is not None and lo > hi:
                raise UnsatError(f"Empty int_range [{lo}, {hi}] for {c.attr.pretty()}")
            a_ranges[c.attr] = (lo, hi)
        else:
            rest.append(c)

    for t, ks in kinds.items():
        rest.append(KindIn(t, ks))
    for t, ks in ekinds.items():
        rest.append(ElemKindIn(t, ks))
    for a, es in a_enums.items():
        rest.append(AttrDomain(a, "enum", es))
    for a, rg in a_ranges.items():
        rest.append(AttrDomain(a, "int_range", rg))
    return rest


def _prune_subsumed(cons: List[Constraint]) -> List[Constraint]:
    """Drop constraints subsumed by stronger constraints (e.g. Eq => ShapeEq/ElemEq/RankEq/ShapeCompat)."""
    eq_pairs: Set[Tuple[TypeTerm, TypeTerm]] = set()
    shape_eq_pairs: Set[Tuple[TypeTerm, TypeTerm]] = set()

    for c in cons:
        if isinstance(c, Eq):
            eq_pairs.add((c.lhs, c.rhs))
            eq_pairs.add((c.rhs, c.lhs))
        elif isinstance(c, ShapeEq):
            shape_eq_pairs.add((c.a, c.b))
            shape_eq_pairs.add((c.b, c.a))

    out: List[Constraint] = []
    seen: Set[Constraint] = set()
    for c in cons:
        if isinstance(c, (ElemEq, RankEq, ShapeEq, ShapeCompat, ContainerEq, EncodingEq, MemspaceEq, ScalableEq)):
            if (c.a, c.b) in eq_pairs:
                continue
        if isinstance(c, (RankEq, ShapeCompat)):
            if (c.a, c.b) in shape_eq_pairs:
                continue
        if c not in seen:
            seen.add(c)
            out.append(c)
    return out


def simplify(
    constraints: Iterable[Constraint],
    external_tvars: Iterable[str] = (),
    external_avars: Iterable[str] = (),
    opaque: Iterable[Opaque] = (),
) -> SimplifyResult:
    """Simplify a constraint set and eliminate internal variables where algebraically possible."""
    ext_t = set(external_tvars)
    ext_a = set(external_avars)
    work: List[Constraint] = list(constraints)
    opaques: List[Opaque] = list(opaque)

    tmap: Dict[str, TypeTerm] = {}
    amap: Dict[str, AttrTerm] = {}
    # External equalities that must remain visible even if we propagate their binding
    pinned_ext: List[Constraint] = []
    ext_eq_rep: Dict[str, TypeTerm] = {}
    ext_attr_val: Dict[str, AttrTerm] = {}

    for _ in range(32):
        changed = False
        nxt: List[Constraint] = []

        for c in work:
            c = c.subst(tmap, amap)

            if isinstance(c, AttrEq):
                if c.lhs == c.rhs:
                    changed = True
                    continue
                if isinstance(c.lhs, AttrVal) and isinstance(c.rhs, AttrVal):
                    raise UnsatError(f"Attribute mismatch: {c.lhs.pretty()} != {c.rhs.pretty()}")
                if isinstance(c.lhs, AttrVar) and isinstance(c.rhs, AttrVal):
                    if c.lhs.name not in ext_a:
                        amap[c.lhs.name] = c.rhs
                    else:
                        if c.lhs.name in ext_attr_val and ext_attr_val[c.lhs.name] != c.rhs:
                            raise UnsatError(f"Conflicting attribute {c.lhs.pretty()}: {ext_attr_val[c.lhs.name].pretty()} vs {c.rhs.pretty()}")
                        ext_attr_val[c.lhs.name] = c.rhs
                        pinned_ext.append(AttrEq(c.lhs, c.rhs))
                        amap[c.lhs.name] = c.rhs
                    changed = True
                    continue
                if isinstance(c.rhs, AttrVar) and isinstance(c.lhs, AttrVal):
                    if c.rhs.name not in ext_a:
                        amap[c.rhs.name] = c.lhs
                    else:
                        if c.rhs.name in ext_attr_val and ext_attr_val[c.rhs.name] != c.lhs:
                            raise UnsatError(f"Conflicting attribute {c.rhs.pretty()}: {ext_attr_val[c.rhs.name].pretty()} vs {c.lhs.pretty()}")
                        ext_attr_val[c.rhs.name] = c.lhs
                        pinned_ext.append(AttrEq(c.rhs, c.lhs))
                        amap[c.rhs.name] = c.lhs
                    changed = True
                    continue
                if isinstance(c.lhs, AttrVar) and isinstance(c.rhs, AttrVar):
                    le, re = c.lhs.name in ext_a, c.rhs.name in ext_a
                    if not le and re:
                        amap[c.lhs.name] = c.rhs
                        changed = True
                        continue
                    if le and not re:
                        amap[c.rhs.name] = c.lhs
                        changed = True
                        continue
                    if not le and not re:
                        a, b = sorted((c.lhs.name, c.rhs.name))
                        amap[b] = AttrVar(a)
                        changed = True
                        continue
                    a, b = sorted((c.lhs.name, c.rhs.name))
                    pinned_ext.append(AttrEq(AttrVar(a), AttrVar(b)))
                    amap[b] = AttrVar(a)
                    changed = True
                    continue
                nxt.append(c)
                continue

            if isinstance(c, Eq):
                tb, spawned, ab = _unify_types(c.lhs, c.rhs, ext_t)
                if tb is not None:
                    tmap[tb[0]] = tb[1]
                    changed = True
                if ab is not None:
                    amap[ab[0]] = ab[1]
                    changed = True
                if spawned:
                    # Check if this is an external equality we can propagate
                    if len(spawned) == 1 and isinstance(spawned[0], Eq):
                        eq0 = spawned[0]
                        if isinstance(eq0.lhs, TVar) and eq0.lhs.name in ext_t:
                            if isinstance(eq0.rhs, TVar) and eq0.rhs.name in ext_t:
                                a, b = sorted((eq0.lhs.name, eq0.rhs.name))
                                pinned_ext.append(Eq(TVar(a), TVar(b)))
                                tmap[b] = TVar(a)
                                ext_eq_rep[b] = TVar(a)
                                changed = True
                                continue
                            if not eq0.rhs.free_tvars():
                                if eq0.lhs.name in ext_eq_rep and ext_eq_rep[eq0.lhs.name] != eq0.rhs:
                                    # Trigger structural unification for conflict check
                                    nxt.append(Eq(ext_eq_rep[eq0.lhs.name], eq0.rhs))
                                else:
                                    ext_eq_rep[eq0.lhs.name] = eq0.rhs
                                    pinned_ext.append(Eq(eq0.lhs, eq0.rhs))
                                    tmap[eq0.lhs.name] = eq0.rhs
                                changed = True
                                continue
                    nxt.extend(spawned)
                    if spawned != [c]:
                        changed = True
                elif tb is None and ab is None:
                    changed = True  # Eq(t, t) dropped
                continue

            # Ground evaluation
            ev = _eval_ground(c)
            if ev is True:
                changed = True
                continue
            if ev is False:
                raise UnsatError(f"Unsatisfied constraint: {c.pretty()}")

            # If AttrDomain(enum) has a single value, turn into AttrEq
            if isinstance(c, AttrDomain) and c.domain == "enum" and len(c.spec) == 1:
                only = next(iter(c.spec))
                nxt.append(AttrEq(c.attr, AttrVal(only, "enum")))
                changed = True
                continue

            nxt.append(c)

        _compose_subst(tmap, amap)
        nxt2 = _merge_domains(nxt)
        if nxt2 != nxt:
            changed = True
        work = nxt2
        if not changed:
            break

    # Transitive elimination of internal variables in ElemEq / ShapeEq / RankEq / ContainerEq
    for rel_cls in (ElemEq, ShapeEq, RankEq, ContainerEq):
        work = _elim_binary_internal(work, rel_cls, ext_t)

    # Re-evaluate ground after transitive collapse
    cleaned: List[Constraint] = []
    for c in work:
        ev = _eval_ground(c)
        if ev is True:
            continue
        if ev is False:
            raise UnsatError(f"Unsatisfied constraint: {c.pretty()}")
        cleaned.append(c)

    # Drop dead single-internal-var domain constraints disconnected from external ports & opaques
    new_opaques: List[Opaque] = []
    for o in opaques:
        sub_terms = tuple(t.subst(tmap, amap) if isinstance(t, TypeTerm) else t.subst(amap) for t in o.dep_terms)
        new_opaques.append(Opaque(o.id, sub_terms, o.summary))

    # Build reachability from external vars + opaques through constraints
    live_t: Set[str] = set(ext_t)
    for o in new_opaques:
        live_t.update(o.dep_ports())
    grow = True
    while grow:
        grow = False
        for c in cleaned:
            tvs = c.free_tvars()
            if tvs & live_t and not tvs <= live_t:
                live_t.update(tvs)
                grow = True

    final_cons = _prune_subsumed(pinned_ext + [c for c in cleaned if not c.free_tvars() or (c.free_tvars() & live_t)])

    # Deduplicate opaques
    seen_op: Set[Opaque] = set()
    dedup_op: List[Opaque] = []
    for o in new_opaques:
        if o not in seen_op:
            seen_op.add(o)
            dedup_op.append(o)

    # Collect remaining existential internal type vars
    rem_t: Set[str] = set()
    for c in final_cons:
        rem_t.update(c.free_tvars())
    for o in dedup_op:
        rem_t.update(o.dep_ports())
    existentials = tuple(sorted(rem_t - ext_t))

    # Deterministic ordering
    final_cons_sorted = tuple(sorted(final_cons, key=lambda c: c.pretty()))
    return SimplifyResult(
        constraints=final_cons_sorted,
        opaque=tuple(sorted(dedup_op, key=lambda o: o.pretty())),
        existentials=existentials,
        type_subst=tuple(sorted(tmap.items())),
        attr_subst=tuple(sorted(amap.items())),
    )
