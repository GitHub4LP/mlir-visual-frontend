"""Declarative constraint primitives & Opaque boundary (spec/unified-metamodel.md §3).

Every constraint is immutable, hashable, substitutable, and JSON-serializable.
"""
from __future__ import annotations

from dataclasses import dataclass, fields
from typing import Any, Mapping, Tuple

from .types import AttrTerm, AttrVal, AttrVar, TypeTerm, _freeze


def _sub(x: Any, tmap: Mapping[str, TypeTerm], amap: Mapping[str, AttrTerm]) -> Any:
    if isinstance(x, TypeTerm):
        return x.subst(tmap, amap)
    if isinstance(x, AttrTerm):
        return x.subst(amap)
    if isinstance(x, Constraint):
        return x.subst(tmap, amap)
    if isinstance(x, tuple):
        return tuple(_sub(e, tmap, amap) for e in x)
    return x


def _ftv(x: Any) -> frozenset[str]:
    if isinstance(x, TypeTerm):
        return x.free_tvars()
    if isinstance(x, Constraint):
        return x.free_tvars()
    if isinstance(x, tuple):
        out: set[str] = set()
        for e in x:
            out.update(_ftv(e))
        return frozenset(out)
    return frozenset()


def _fav(x: Any) -> frozenset[str]:
    if isinstance(x, (TypeTerm, AttrTerm, Constraint)):
        return x.free_avars()
    if isinstance(x, tuple):
        out: set[str] = set()
        for e in x:
            out.update(_fav(e))
        return frozenset(out)
    return frozenset()


def _val_dict(x: Any) -> Any:
    if isinstance(x, (TypeTerm, AttrTerm, Constraint)):
        return x.to_dict()
    if isinstance(x, frozenset):
        return sorted(_val_dict(e) for e in x)
    if isinstance(x, tuple):
        return [_val_dict(e) for e in x]
    return x


def _fmt(x: Any) -> str:
    if isinstance(x, (TypeTerm, AttrTerm)):
        return x.pretty()
    if isinstance(x, Constraint):
        return x.pretty()
    if isinstance(x, frozenset):
        return "{" + ", ".join(sorted(str(e) for e in x)) + "}"
    if isinstance(x, tuple):
        return "[" + ", ".join(_fmt(e) for e in x) + "]"
    return str(x)


class Constraint:
    def subst(
        self,
        tmap: Mapping[str, TypeTerm] = (),  # type: ignore[assignment]
        amap: Mapping[str, AttrTerm] = (),  # type: ignore[assignment]
    ) -> "Constraint":
        tm = tmap or {}
        am = amap or {}
        kw = {f.name: _sub(getattr(self, f.name), tm, am) for f in fields(self)}  # type: ignore[arg-type]
        return type(self)(**kw)

    def free_tvars(self) -> frozenset[str]:
        out: set[str] = set()
        for f in fields(self):  # type: ignore[arg-type]
            out.update(_ftv(getattr(self, f.name)))
        return frozenset(out)

    def free_avars(self) -> frozenset[str]:
        out: set[str] = set()
        for f in fields(self):  # type: ignore[arg-type]
            out.update(_fav(getattr(self, f.name)))
        return frozenset(out)

    def to_dict(self) -> dict[str, Any]:
        d: dict[str, Any] = {"op": type(self).__name__}
        for f in fields(self):  # type: ignore[arg-type]
            d[f.name] = _val_dict(getattr(self, f.name))
        return d

    def pretty(self) -> str:
        args = ", ".join(_fmt(getattr(self, f.name)) for f in fields(self))  # type: ignore[arg-type]
        return f"{type(self).__name__}({args})"


# ---------------------------------------------------------------------------
# A. Scalar & Kind
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class Eq(Constraint):
    lhs: TypeTerm
    rhs: TypeTerm

    def pretty(self) -> str:
        return f"{self.lhs.pretty()} = {self.rhs.pretty()}"


@dataclass(frozen=True)
class KindIn(Constraint):
    t: TypeTerm
    kinds: frozenset[str]

    def __post_init__(self) -> None:
        object.__setattr__(self, "kinds", frozenset(self.kinds))


@dataclass(frozen=True)
class ElemKindIn(Constraint):
    t: TypeTerm
    kinds: frozenset[str]

    def __post_init__(self) -> None:
        object.__setattr__(self, "kinds", frozenset(self.kinds))


@dataclass(frozen=True)
class ElemEq(Constraint):
    a: TypeTerm
    b: TypeTerm

    def pretty(self) -> str:
        return f"elem({self.a.pretty()}) = elem({self.b.pretty()})"


@dataclass(frozen=True)
class Bitwidth(Constraint):
    t: TypeTerm
    op: str  # "==", ">=", "<=", ">", "<", "in"
    val: int | AttrTerm | Tuple[int, ...]

    def __post_init__(self) -> None:
        if isinstance(self.val, (list, set, frozenset)):
            object.__setattr__(self, "val", tuple(sorted(self.val)))


@dataclass(frozen=True)
class WidthOrder(Constraint):
    a: TypeTerm
    op: str  # "<", "<=", "==", ">", ">="
    b: TypeTerm

    def pretty(self) -> str:
        return f"width({self.a.pretty()}) {self.op} width({self.b.pretty()})"


@dataclass(frozen=True)
class Signless(Constraint):
    t: TypeTerm


@dataclass(frozen=True)
class Implements(Constraint):
    t: TypeTerm
    iface: str


# ---------------------------------------------------------------------------
# B. Shape & Rank
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class RankEq(Constraint):
    a: TypeTerm
    b: TypeTerm


@dataclass(frozen=True)
class RankCmp(Constraint):
    t: TypeTerm
    op: str  # "==", ">=", "<=", ">", "<"
    val: int | AttrTerm


@dataclass(frozen=True)
class ContainerEq(Constraint):
    """Both types are scalars, or both are ShapedT with the same container kind (tensor/memref/vector)."""
    a: TypeTerm
    b: TypeTerm

    def pretty(self) -> str:
        return f"container({self.a.pretty()}) = container({self.b.pretty()})"


@dataclass(frozen=True)
class ShapeEq(Constraint):
    a: TypeTerm
    b: TypeTerm

    def pretty(self) -> str:
        return f"shape({self.a.pretty()}) = shape({self.b.pretty()})"


@dataclass(frozen=True)
class ShapeCompat(Constraint):
    a: TypeTerm
    b: TypeTerm

    def pretty(self) -> str:
        return f"shape({self.a.pretty()}) ~ shape({self.b.pretty()})"


@dataclass(frozen=True)
class IsStatic(Constraint):
    t: TypeTerm


@dataclass(frozen=True)
class DimCmp(Constraint):
    t: TypeTerm
    axis: int | AttrTerm
    op: str
    val: int | AttrTerm


@dataclass(frozen=True)
class BroadcastTail(Constraint):
    a: TypeTerm
    b: TypeTerm
    out: TypeTerm


@dataclass(frozen=True)
class Permute(Constraint):
    src: TypeTerm
    dst: TypeTerm
    perm: AttrTerm


@dataclass(frozen=True)
class Concat(Constraint):
    inputs: Tuple[TypeTerm, ...]
    out: TypeTerm
    axis: AttrTerm


@dataclass(frozen=True)
class SliceShape(Constraint):
    src: TypeTerm
    dst: TypeTerm
    offsets: AttrTerm
    sizes: AttrTerm
    strides: AttrTerm


@dataclass(frozen=True)
class RankReduce(Constraint):
    src: TypeTerm
    dst: TypeTerm


@dataclass(frozen=True)
class ReshapeGroup(Constraint):
    src: TypeTerm
    dst: TypeTerm
    reassociation: AttrTerm


@dataclass(frozen=True)
class NumelEq(Constraint):
    a: TypeTerm
    b: TypeTerm


# ---------------------------------------------------------------------------
# C. Layout & Mods
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class LayoutIdentity(Constraint):
    t: TypeTerm


@dataclass(frozen=True)
class EncodingEq(Constraint):
    a: TypeTerm
    b: TypeTerm


@dataclass(frozen=True)
class MemspaceEq(Constraint):
    a: TypeTerm
    b: TypeTerm


@dataclass(frozen=True)
class ScalableEq(Constraint):
    a: TypeTerm
    b: TypeTerm


# ---------------------------------------------------------------------------
# D. Cross-Dimensional
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class AttrDomain(Constraint):
    attr: AttrTerm
    domain: str  # "enum", "int_range", "bool", "nonneg_int", "int_array", "sym_ref", "type", "any"
    spec: Any = None

    def __post_init__(self) -> None:
        if self.domain == "enum" and isinstance(self.spec, (list, set, tuple)):
            object.__setattr__(self, "spec", frozenset(_freeze(self.spec)))
        else:
            object.__setattr__(self, "spec", _freeze(self.spec))


@dataclass(frozen=True)
class AttrEq(Constraint):
    lhs: AttrTerm
    rhs: AttrTerm

    def pretty(self) -> str:
        return f"{self.lhs.pretty()} = {self.rhs.pretty()}"


@dataclass(frozen=True)
class AttrCmp(Constraint):
    lhs: AttrTerm
    op: str  # "==", "!=", "<", "<=", ">", ">="
    rhs: AttrTerm

    def pretty(self) -> str:
        return f"{self.lhs.pretty()} {self.op} {self.rhs.pretty()}"


@dataclass(frozen=True)
class SegSize(Constraint):
    group: str
    attr: AttrTerm


@dataclass(frozen=True)
class SymSig(Constraint):
    ref_attr: AttrTerm
    expected_sig: TypeTerm


@dataclass(frozen=True)
class IndexingMap(Constraint):
    maps_attr: AttrTerm
    ports: Tuple[TypeTerm, ...]


# ---------------------------------------------------------------------------
# E. Combinators & Generic Named Predicate
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class Pred(Constraint):
    name: str
    args: Tuple[Any, ...] = ()

    def __post_init__(self) -> None:
        object.__setattr__(self, "args", tuple(_freeze(a) for a in self.args))


@dataclass(frozen=True)
class And(Constraint):
    clauses: Tuple[Constraint, ...]


@dataclass(frozen=True)
class Or(Constraint):
    branches: Tuple[Constraint, ...]


# ---------------------------------------------------------------------------
# F. Opaque Boundary (long-tail isolation)
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class Opaque(Constraint):
    id: str
    dep_terms: Tuple[TypeTerm | AttrTerm, ...] = ()
    summary: str = ""

    def dep_ports(self) -> Tuple[str, ...]:
        out: set[str] = set()
        for t in self.dep_terms:
            if isinstance(t, TypeTerm):
                out.update(t.free_tvars())
        return tuple(sorted(out))

    def dep_attrs(self) -> Tuple[str, ...]:
        out: set[str] = set()
        for t in self.dep_terms:
            if isinstance(t, (TypeTerm, AttrTerm)):
                out.update(t.free_avars())
        return tuple(sorted(out))

    def is_ground(self) -> bool:
        return not self.dep_ports() and not self.dep_attrs()

    def pretty(self) -> str:
        deps = ", ".join(list(self.dep_ports()) + [f"${a}" for a in self.dep_attrs()])
        return f"Opaque[{self.id}]({deps})"
