"""Algebraic terms for types, shapes, dimensions, and symbolic attributes.

All terms are immutable, hashable, and serializable to compact dicts for AI/UI.
"""
from __future__ import annotations

from dataclasses import dataclass
from typing import Any, Mapping, Optional, Tuple


# ---------------------------------------------------------------------------
# Attribute terms (semantic Properties; Metadata never enters the metamodel)
# ---------------------------------------------------------------------------

class AttrTerm:
    def subst(self, amap: Mapping[str, "AttrTerm"]) -> "AttrTerm":
        return self

    def free_avars(self) -> frozenset[str]:
        return frozenset()

    def to_dict(self) -> Any:
        raise NotImplementedError

    def pretty(self) -> str:
        raise NotImplementedError


def _freeze(val: Any) -> Any:
    if isinstance(val, list):
        return tuple(_freeze(x) for x in val)
    if isinstance(val, dict):
        return tuple(sorted((k, _freeze(v)) for k, v in val.items()))
    return val


@dataclass(frozen=True)
class AttrVar(AttrTerm):
    name: str

    def subst(self, amap: Mapping[str, AttrTerm]) -> AttrTerm:
        return amap.get(self.name, self)

    def free_avars(self) -> frozenset[str]:
        return frozenset({self.name})

    def to_dict(self) -> Any:
        return {"attr_var": self.name}

    def pretty(self) -> str:
        return f"${self.name}"


@dataclass(frozen=True)
class AttrVal(AttrTerm):
    value: Any
    kind: str = "any"

    def __post_init__(self) -> None:
        object.__setattr__(self, "value", _freeze(self.value))

    def to_dict(self) -> Any:
        v = self.value
        if isinstance(v, tuple) and v and all(isinstance(x, tuple) and len(x) == 2 for x in v):
            return dict(v)
        if isinstance(v, tuple):
            return list(v)
        return v

    def pretty(self) -> str:
        if isinstance(self.value, str):
            return repr(self.value)
        if isinstance(self.value, tuple):
            return "[" + ", ".join(str(x) for x in self.value) + "]"
        return str(self.value)


# ---------------------------------------------------------------------------
# Dimension & Shape terms (rank-unbounded)
# ---------------------------------------------------------------------------

class Dim:
    def subst(self, amap: Mapping[str, AttrTerm]) -> "Dim":
        return self

    def free_avars(self) -> frozenset[str]:
        return frozenset()

    def to_dict(self) -> Any:
        raise NotImplementedError

    def pretty(self) -> str:
        raise NotImplementedError


@dataclass(frozen=True)
class StaticDim(Dim):
    val: int

    def __post_init__(self) -> None:
        if self.val < 0:
            raise ValueError(f"StaticDim must be >= 0, got {self.val}")

    def to_dict(self) -> Any:
        return self.val

    def pretty(self) -> str:
        return str(self.val)


@dataclass(frozen=True)
class DynDim(Dim):
    def to_dict(self) -> Any:
        return "?"

    def pretty(self) -> str:
        return "?"


@dataclass(frozen=True)
class DimVar(Dim):
    name: str

    def subst(self, amap: Mapping[str, AttrTerm]) -> Dim:
        if self.name in amap:
            a = amap[self.name]
            if isinstance(a, AttrVal) and isinstance(a.value, int) and a.value >= 0:
                return StaticDim(a.value)
            if isinstance(a, AttrVar):
                return DimVar(a.name)
        return self

    def free_avars(self) -> frozenset[str]:
        return frozenset({self.name})

    def to_dict(self) -> Any:
        return {"dim_var": self.name}

    def pretty(self) -> str:
        return self.name


class Shape:
    def subst(self, amap: Mapping[str, AttrTerm]) -> "Shape":
        return self

    def free_avars(self) -> frozenset[str]:
        return frozenset()

    def to_dict(self) -> Any:
        raise NotImplementedError

    def pretty(self) -> str:
        raise NotImplementedError


@dataclass(frozen=True)
class Unranked(Shape):
    def to_dict(self) -> Any:
        return "*"

    def pretty(self) -> str:
        return "*"


@dataclass(frozen=True)
class Ranked(Shape):
    dims: Tuple[Dim, ...]

    def subst(self, amap: Mapping[str, AttrTerm]) -> Shape:
        return Ranked(tuple(d.subst(amap) for d in self.dims))

    def free_avars(self) -> frozenset[str]:
        out: set[str] = set()
        for d in self.dims:
            out.update(d.free_avars())
        return frozenset(out)

    def to_dict(self) -> Any:
        return [d.to_dict() for d in self.dims]

    def pretty(self) -> str:
        return "x".join(d.pretty() for d in self.dims)


@dataclass(frozen=True)
class ShapeVar(Shape):
    name: str

    def to_dict(self) -> Any:
        return {"shape_var": self.name}

    def pretty(self) -> str:
        return f"#{self.name}"


# ---------------------------------------------------------------------------
# Type terms
# ---------------------------------------------------------------------------

FLOAT_BITS = {
    "f8E4M3FN": 8, "f8E5M2": 8, "f16": 16, "bf16": 16, "f32": 32, "f64": 64, "f80": 80, "f128": 128,
}


class TypeTerm:
    def subst(
        self,
        tmap: Mapping[str, "TypeTerm"] = (),  # type: ignore[assignment]
        amap: Mapping[str, AttrTerm] = (),    # type: ignore[assignment]
    ) -> "TypeTerm":
        return self

    def free_tvars(self) -> frozenset[str]:
        return frozenset()

    def free_avars(self) -> frozenset[str]:
        return frozenset()

    def kind(self) -> Optional[str]:
        return None

    def to_dict(self) -> Any:
        raise NotImplementedError

    def pretty(self) -> str:
        raise NotImplementedError


@dataclass(frozen=True)
class TVar(TypeTerm):
    name: str

    def subst(self, tmap: Mapping[str, TypeTerm] = None, amap: Mapping[str, AttrTerm] = None) -> TypeTerm:  # type: ignore[assignment]
        if tmap and self.name in tmap:
            return tmap[self.name]
        return self

    def free_tvars(self) -> frozenset[str]:
        return frozenset({self.name})

    def to_dict(self) -> Any:
        return {"var": self.name}

    def pretty(self) -> str:
        return self.name


@dataclass(frozen=True)
class IntT(TypeTerm):
    width: int | AttrTerm
    signedness: str = ""  # "", "s", "u"

    def __post_init__(self) -> None:
        if self.signedness not in ("", "s", "u"):
            raise ValueError(f"Invalid signedness: {self.signedness!r}")
        if isinstance(self.width, int) and self.width <= 0:
            raise ValueError(f"Integer width must be > 0, got {self.width}")

    def subst(self, tmap=None, amap=None) -> TypeTerm:
        if amap and isinstance(self.width, AttrTerm):
            nw = self.width.subst(amap)
            if isinstance(nw, AttrVal) and isinstance(nw.value, int):
                nw = nw.value
            return IntT(nw, self.signedness)
        return self

    def free_avars(self) -> frozenset[str]:
        return self.width.free_avars() if isinstance(self.width, AttrTerm) else frozenset()

    def kind(self) -> str:
        return "int"

    def to_dict(self) -> Any:
        return {"kind": "int", "width": self.width.to_dict() if isinstance(self.width, AttrTerm) else self.width, "signedness": self.signedness}

    def pretty(self) -> str:
        w = self.width.pretty() if isinstance(self.width, AttrTerm) else str(self.width)
        return f"{self.signedness}i{w}"


@dataclass(frozen=True)
class IndexT(TypeTerm):
    def kind(self) -> str:
        return "index"

    def to_dict(self) -> Any:
        return "index"

    def pretty(self) -> str:
        return "index"


@dataclass(frozen=True)
class FloatT(TypeTerm):
    fmt: str

    def kind(self) -> str:
        return "float"

    def to_dict(self) -> Any:
        return self.fmt

    def pretty(self) -> str:
        return self.fmt


@dataclass(frozen=True)
class ComplexT(TypeTerm):
    elem: TypeTerm

    def subst(self, tmap=None, amap=None) -> TypeTerm:
        return ComplexT(self.elem.subst(tmap, amap))

    def free_tvars(self) -> frozenset[str]:
        return self.elem.free_tvars()

    def free_avars(self) -> frozenset[str]:
        return self.elem.free_avars()

    def kind(self) -> str:
        return "complex"

    def to_dict(self) -> Any:
        return {"kind": "complex", "elem": self.elem.to_dict()}

    def pretty(self) -> str:
        return f"complex<{self.elem.pretty()}>"


@dataclass(frozen=True)
class NoneT(TypeTerm):
    def kind(self) -> str:
        return "none"

    def to_dict(self) -> Any:
        return "none"

    def pretty(self) -> str:
        return "none"


@dataclass(frozen=True)
class ShapedT(TypeTerm):
    container: str  # "tensor" | "memref" | "vector"
    shape: Shape
    elem: TypeTerm
    mods: Tuple[Tuple[str, Any], ...] = ()

    def __post_init__(self) -> None:
        if self.container not in ("tensor", "memref", "vector"):
            raise ValueError(f"Invalid shaped container: {self.container!r}")
        if not isinstance(self.mods, tuple):
            object.__setattr__(self, "mods", tuple(sorted((k, _freeze(v)) for k, v in dict(self.mods).items())))

    def subst(self, tmap=None, amap=None) -> TypeTerm:
        ns = self.shape.subst(amap or {})
        ne = self.elem.subst(tmap, amap)
        return ShapedT(self.container, ns, ne, self.mods)

    def free_tvars(self) -> frozenset[str]:
        return self.elem.free_tvars()

    def free_avars(self) -> frozenset[str]:
        return self.shape.free_avars() | self.elem.free_avars()

    def kind(self) -> str:
        return self.container

    def mod_dict(self) -> dict[str, Any]:
        return dict(self.mods)

    def to_dict(self) -> Any:
        d: dict[str, Any] = {"kind": self.container, "shape": self.shape.to_dict(), "elem": self.elem.to_dict()}
        if self.mods:
            d["mods"] = {k: v for k, v in self.mods}
        return d

    def pretty(self) -> str:
        sp = self.shape.pretty()
        inner = f"{sp}x{self.elem.pretty()}" if sp else self.elem.pretty()
        if self.mods:
            ms = ", ".join(f"{k}={v}" for k, v in self.mods)
            return f"{self.container}<{inner}, {ms}>"
        return f"{self.container}<{inner}>"


@dataclass(frozen=True)
class FnT(TypeTerm):
    inputs: Tuple[TypeTerm, ...]
    outputs: Tuple[TypeTerm, ...]

    def subst(self, tmap=None, amap=None) -> TypeTerm:
        return FnT(
            tuple(t.subst(tmap, amap) for t in self.inputs),
            tuple(t.subst(tmap, amap) for t in self.outputs),
        )

    def free_tvars(self) -> frozenset[str]:
        out: set[str] = set()
        for t in self.inputs + self.outputs:
            out.update(t.free_tvars())
        return frozenset(out)

    def free_avars(self) -> frozenset[str]:
        out: set[str] = set()
        for t in self.inputs + self.outputs:
            out.update(t.free_avars())
        return frozenset(out)

    def kind(self) -> str:
        return "fn"

    def to_dict(self) -> Any:
        return {"kind": "fn", "inputs": [t.to_dict() for t in self.inputs], "outputs": [t.to_dict() for t in self.outputs]}

    def pretty(self) -> str:
        ins = ", ".join(t.pretty() for t in self.inputs)
        outs = ", ".join(t.pretty() for t in self.outputs)
        return f"({ins}) -> ({outs})"


@dataclass(frozen=True)
class ExtT(TypeTerm):
    name: str
    interfaces: frozenset[str] = frozenset()

    def kind(self) -> str:
        return "ext"

    def to_dict(self) -> Any:
        d: dict[str, Any] = {"kind": "ext", "name": self.name}
        if self.interfaces:
            d["interfaces"] = sorted(self.interfaces)
        return d

    def pretty(self) -> str:
        return self.name


# ---------------------------------------------------------------------------
# Helpers
# ---------------------------------------------------------------------------

def elem_of(t: TypeTerm) -> Optional[TypeTerm]:
    """Return element type for ShapedT, self for scalar/ext, None for TVar."""
    if isinstance(t, TVar):
        return None
    if isinstance(t, ShapedT):
        return t.elem
    return t


def bitwidth_of(t: TypeTerm) -> Optional[int]:
    if isinstance(t, IntT) and isinstance(t.width, int):
        return t.width
    if isinstance(t, FloatT):
        return FLOAT_BITS.get(t.fmt)
    if isinstance(t, ShapedT):
        return bitwidth_of(t.elem)
    return None


def _split_top_level_commas(s: str) -> list[str]:
    """Split `s` on commas outside `<>`, `[]`, `()`, `{}`."""
    parts: list[str] = []
    depth = 0
    start = 0
    for i, ch in enumerate(s):
        if ch in "<[({":
            depth += 1
        elif ch in ">])}":
            depth = max(0, depth - 1)
        elif ch == "," and depth == 0:
            parts.append(s[start:i].strip())
            start = i + 1
    tail = s[start:].strip()
    if tail:
        parts.append(tail)
    return parts


def parse_type(s: str) -> TypeTerm:
    """Compact parser for common MLIR-like type syntax (used in specs & tests)."""
    s = s.strip()
    if s == "index":
        return IndexT()
    if s == "none":
        return NoneT()
    if s in FLOAT_BITS:
        return FloatT(s)
    if s.startswith("i") and s[1:].isdigit():
        return IntT(int(s[1:]), "")
    if s.startswith(("si", "ui")) and s[2:].isdigit():
        return IntT(int(s[2:]), s[0])
    if s.startswith("complex<") and s.endswith(">"):
        return ComplexT(parse_type(s[8:-1]))
    for c in ("tensor", "memref", "vector"):
        if s.startswith(f"{c}<") and s.endswith(">"):
            body = s[len(c) + 1 : -1].strip()
            segs = _split_top_level_commas(body)
            main = segs[0] if segs else ""
            mods: list[tuple[str, Any]] = []
            trailing = segs[1:]
            has_layout = False
            for idx, seg in enumerate(trailing):
                if not seg:
                    continue
                if "=" in seg:
                    k, v = seg.split("=", 1)
                    ks = k.strip()
                    if ks == "layout":
                        has_layout = True
                    mods.append((ks, v.strip()))
                elif c == "memref":
                    if not has_layout and (
                        seg.startswith("strided<")
                        or seg.startswith("affine_map<")
                        or (len(trailing) >= 2 and idx == 0)
                    ):
                        mods.append(("layout", seg))
                        has_layout = True
                    elif seg.isdigit() or seg.startswith("#") or has_layout:
                        mods.append(("space", seg))
                    else:
                        mods.append(("mod", seg))
                elif c == "tensor":
                    mods.append(("encoding", seg))
                else:
                    mods.append(("mod", seg))
            if main.startswith("*x"):
                return ShapedT(c, Unranked(), parse_type(main[2:]), tuple(sorted(mods)))
            dims: list[Dim] = []
            scalable_axes: list[int] = []
            rest = main
            while True:
                idx = rest.find("x")
                if idx == -1:
                    break
                head = rest[:idx]
                if head == "?":
                    dims.append(DynDim())
                    rest = rest[idx + 1 :]
                elif head.isdigit():
                    dims.append(StaticDim(int(head)))
                    rest = rest[idx + 1 :]
                elif head.startswith("[") and head.endswith("]") and head[1:-1].isdigit():
                    scalable_axes.append(len(dims))
                    dims.append(StaticDim(int(head[1:-1])))
                    rest = rest[idx + 1 :]
                elif head.isidentifier() and rest not in ("index", "none") and not rest.startswith("complex<"):
                    dims.append(DimVar(head))
                    rest = rest[idx + 1 :]
                else:
                    break
            if scalable_axes and not any(k == "scalable" for k, _ in mods):
                mods.append(("scalable", tuple(scalable_axes)))
            return ShapedT(c, Ranked(tuple(dims)), parse_type(rest), tuple(sorted(mods)))
    if s.startswith("(") and "->" in s:
        lhs, rhs = s.split("->", 1)
        lhs = lhs.strip()[1:-1].strip()
        rhs = rhs.strip()
        if rhs.startswith("(") and rhs.endswith(")"):
            rhs = rhs[1:-1].strip()
        ins = tuple(parse_type(x) for x in lhs.split(",") if x.strip())
        outs = tuple(parse_type(x) for x in rhs.split(",") if x.strip())
        return FnT(ins, outs)
    if s.startswith("!"):
        return ExtT(s)
    return TVar(s)
