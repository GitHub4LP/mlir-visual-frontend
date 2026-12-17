"""Optional restricted SMT bridge (z3) for the decidable fragment of unified Schema.

Used ONLY on demand for:
  - `check_sat(schema)`: check if a derived/declared Schema has a valid instantiation.
  - `check_narrowing(user_cons, derived_cons)`: verify Φ_user ⊨ Φ_derived (with counterexample).

Never attempts to encode global quantifiers or arbitrary nonlinear/Opaque constraints;
returns "unknown" honestly whenever outside the decidable fragment.
"""
from __future__ import annotations

from typing import Any, Dict, Iterable, List, Optional, Tuple

try:
    import z3
except ImportError:
    z3 = None  # type: ignore[assignment]

from .constraints import (
    AttrCmp,
    AttrDomain,
    AttrEq,
    Bitwidth,
    Constraint,
    ElemEq,
    ElemKindIn,
    Eq,
    KindIn,
    Opaque,
    RankCmp,
    RankEq,
    ShapeEq,
    Signless,
    WidthOrder,
)
from .schema import Schema
from .types import (
    FLOAT_BITS,
    AttrTerm,
    AttrVal,
    AttrVar,
    FloatT,
    IndexT,
    IntT,
    NoneT,
    Ranked,
    ShapedT,
    TVar,
    TypeTerm,
    Unranked,
)

KINDS = ("int", "index", "float", "complex", "none", "tensor", "memref", "vector", "fn", "ext")
KIND_ID = {k: i for i, k in enumerate(KINDS)}


class _Encoder:
    """Quantifier-free integer-arithmetic encoder for scalar/rank/kind/attribute constraints."""

    def __init__(self) -> None:
        assert z3 is not None
        self.tv_kind: Dict[str, Any] = {}
        self.tv_ekind: Dict[str, Any] = {}
        self.tv_bw: Dict[str, Any] = {}
        self.tv_signless: Dict[str, Any] = {}
        self.tv_rank: Dict[str, Any] = {}
        self.tv_shape_id: Dict[str, Any] = {}
        self.av: Dict[str, Any] = {}
        self.enum_map: Dict[Any, int] = {}
        self.wf: List[Any] = []

    def _intern_enum(self, v: Any) -> int:
        if v not in self.enum_map:
            self.enum_map[v] = len(self.enum_map)
        return self.enum_map[v]

    def _ensure_tv(self, name: str) -> None:
        if name in self.tv_kind:
            return
        k = z3.Int(f"t_{name}_k")
        ek = z3.Int(f"t_{name}_ek")
        bw = z3.Int(f"t_{name}_bw")
        sg = z3.Bool(f"t_{name}_sg")
        rk = z3.Int(f"t_{name}_rk")
        sh = z3.Int(f"t_{name}_sh")
        self.tv_kind[name] = k
        self.tv_ekind[name] = ek
        self.tv_bw[name] = bw
        self.tv_signless[name] = sg
        self.tv_rank[name] = rk
        self.tv_shape_id[name] = sh
        is_shaped = z3.Or(k == KIND_ID["tensor"], k == KIND_ID["memref"], k == KIND_ID["vector"])
        self.wf.extend([
            k >= 0, k < len(KINDS),
            ek >= 0, ek < len(KINDS),
            bw >= 1,
            rk >= -1,  # -1 = unranked (or scalar)
            z3.Implies(z3.Not(is_shaped), ek == k),
            z3.Implies(z3.Not(is_shaped), rk == -1),
        ])

    def _fields(self, t: TypeTerm) -> Optional[Tuple[Any, Any, Any, Any, Any, Any]]:
        """Return (kind, ekind, bw, signless, rank, shape_id) or None if unsupported."""
        if isinstance(t, TVar):
            self._ensure_tv(t.name)
            return (
                self.tv_kind[t.name], self.tv_ekind[t.name], self.tv_bw[t.name],
                self.tv_signless[t.name], self.tv_rank[t.name], self.tv_shape_id[t.name],
            )
        if isinstance(t, IntT) and isinstance(t.width, int):
            return (
                z3.IntVal(KIND_ID["int"]), z3.IntVal(KIND_ID["int"]),
                z3.IntVal(t.width), z3.BoolVal(t.signedness == ""),
                z3.IntVal(-1), z3.IntVal(0),
            )
        if isinstance(t, IndexT):
            return (
                z3.IntVal(KIND_ID["index"]), z3.IntVal(KIND_ID["index"]),
                z3.IntVal(64), z3.BoolVal(True), z3.IntVal(-1), z3.IntVal(0),
            )
        if isinstance(t, FloatT) and t.fmt in FLOAT_BITS:
            return (
                z3.IntVal(KIND_ID["float"]), z3.IntVal(KIND_ID["float"]),
                z3.IntVal(FLOAT_BITS[t.fmt]), z3.BoolVal(False),
                z3.IntVal(-1), z3.IntVal(0),
            )
        if isinstance(t, NoneT):
            return (
                z3.IntVal(KIND_ID["none"]), z3.IntVal(KIND_ID["none"]),
                z3.IntVal(1), z3.BoolVal(False), z3.IntVal(-1), z3.IntVal(0),
            )
        if isinstance(t, ShapedT):
            ef = self._fields(t.elem)
            if ef is None:
                return None
            if isinstance(t.shape, Ranked):
                rk = z3.IntVal(len(t.shape.dims))
                sh = z3.IntVal(self._intern_enum(("shape", t.shape)))
            elif isinstance(t.shape, Unranked):
                rk = z3.IntVal(-1)
                sh = z3.IntVal(-1)
            else:
                return None
            return (z3.IntVal(KIND_ID[t.container]), ef[1], ef[2], ef[3], rk, sh)
        return None

    def _attr(self, a: AttrTerm, as_enum: bool = False) -> Optional[Any]:
        if isinstance(a, AttrVar):
            if a.name not in self.av:
                self.av[a.name] = z3.Int(f"a_{a.name}")
            return self.av[a.name]
        if isinstance(a, AttrVal):
            if as_enum:
                return z3.IntVal(self._intern_enum(a.value))
            if isinstance(a.value, bool):
                return z3.IntVal(1 if a.value else 0)
            if isinstance(a.value, int):
                return z3.IntVal(a.value)
        return None

    def _cmp(self, a: Any, op: str, b: Any) -> Any:
        return {"==": a == b, "!=": a != b, "<": a < b, "<=": a <= b, ">": a > b, ">=": a >= b}[op]

    def encode(self, c: Constraint) -> Optional[Any]:
        if isinstance(c, Eq):
            fa, fb = self._fields(c.lhs), self._fields(c.rhs)
            if fa is None or fb is None:
                return None
            return z3.And(*(x == y for x, y in zip(fa, fb)))
        if isinstance(c, KindIn):
            f = self._fields(c.t)
            if f is None or not all(k in KIND_ID for k in c.kinds):
                return None
            return z3.Or(*(f[0] == KIND_ID[k] for k in sorted(c.kinds)))
        if isinstance(c, ElemKindIn):
            f = self._fields(c.t)
            if f is None or not all(k in KIND_ID for k in c.kinds):
                return None
            return z3.Or(*(f[1] == KIND_ID[k] for k in sorted(c.kinds)))
        if isinstance(c, ElemEq):
            fa, fb = self._fields(c.a), self._fields(c.b)
            if fa is None or fb is None:
                return None
            return z3.And(fa[1] == fb[1], fa[2] == fb[2], fa[3] == fb[3])
        if isinstance(c, Signless):
            f = self._fields(c.t)
            return None if f is None else f[3]
        if isinstance(c, Bitwidth):
            f = self._fields(c.t)
            if f is None:
                return None
            if isinstance(c.val, int):
                return self._cmp(f[2], c.op, z3.IntVal(c.val))
            if isinstance(c.val, tuple) and c.op == "in":
                return z3.Or(*(f[2] == z3.IntVal(v) for v in c.val))
            if isinstance(c.val, AttrTerm):
                av = self._attr(c.val)
                return None if av is None else self._cmp(f[2], c.op, av)
            return None
        if isinstance(c, WidthOrder):
            fa, fb = self._fields(c.a), self._fields(c.b)
            return None if (fa is None or fb is None) else self._cmp(fa[2], c.op, fb[2])
        if isinstance(c, RankEq):
            fa, fb = self._fields(c.a), self._fields(c.b)
            return None if (fa is None or fb is None) else (fa[4] == fb[4])
        if isinstance(c, RankCmp):
            f = self._fields(c.t)
            if f is None:
                return None
            if isinstance(c.val, int):
                return self._cmp(f[4], c.op, z3.IntVal(c.val))
            if isinstance(c.val, AttrTerm):
                av = self._attr(c.val)
                return None if av is None else self._cmp(f[4], c.op, av)
            return None
        if isinstance(c, ShapeEq):
            fa, fb = self._fields(c.a), self._fields(c.b)
            return None if (fa is None or fb is None) else z3.And(fa[4] == fb[4], fa[5] == fb[5])
        if isinstance(c, AttrDomain):
            if c.domain == "enum":
                av = self._attr(c.attr, as_enum=True)
                return None if av is None else z3.Or(*(av == self._intern_enum(v) for v in sorted(c.spec, key=str)))
            if c.domain == "int_range":
                av = self._attr(c.attr)
                if av is None:
                    return None
                lo, hi = c.spec
                cs = []
                if lo is not None:
                    cs.append(av >= lo)
                if hi is not None:
                    cs.append(av <= hi)
                return z3.And(*cs) if cs else z3.BoolVal(True)
            if c.domain == "bool":
                av = self._attr(c.attr)
                return None if av is None else z3.Or(av == 0, av == 1)
            if c.domain == "nonneg_int":
                av = self._attr(c.attr)
                return None if av is None else (av >= 0)
            return None
        if isinstance(c, AttrEq):
            la, ra = self._attr(c.lhs), self._attr(c.rhs)
            if la is not None and ra is not None:
                return la == ra
            la, ra = self._attr(c.lhs, as_enum=True), self._attr(c.rhs, as_enum=True)
            return None if (la is None or ra is None) else (la == ra)
        if isinstance(c, AttrCmp):
            la, ra = self._attr(c.lhs), self._attr(c.rhs)
            return None if (la is None or ra is None) else self._cmp(la, c.op, ra)
        return None


def check_sat(schema: Schema, timeout_ms: int = 2000) -> str:
    """Return 'sat', 'unsat', or 'unknown' for the decidable fragment of `schema`."""
    if z3 is None or schema.traits.opaque:
        return "unknown"
    enc = _Encoder()
    encoded = []
    complete = True
    for c in schema.constraints:
        e = enc.encode(c)
        if e is None:
            complete = False
        else:
            encoded.append(e)
    s = z3.Solver()
    s.set("timeout", timeout_ms)
    s.add(*enc.wf, *encoded)
    r = s.check()
    if r == z3.unsat:
        return "unsat"  # Sound: unsatisfiable subset => whole schema unsatisfiable
    if r == z3.sat and complete:
        return "sat"
    return "unknown"


def check_narrowing(
    user_constraints: Iterable[Constraint],
    derived: Schema,
    timeout_ms: int = 2000,
) -> Tuple[str, Optional[Dict[str, Any]]]:
    """Check whether Φ_user ⊨ Φ_derived (user declaration is a valid narrowing of derived schema).

    Returns:
      - ('valid', None)             if proved Φ_user ∧ ¬Φ_derived is unsat
      - ('invalid', counterexample) if a counterexample satisfies Φ_user and violates Φ_derived
      - ('unknown', None)           if z3 unavailable, opaque present, or unencoded constraints exist
    """
    if z3 is None or derived.traits.opaque:
        return "unknown", None
    enc = _Encoder()
    u_enc = []
    u_complete = True
    for c in user_constraints:
        e = enc.encode(c)
        if e is None:
            u_complete = False
        else:
            u_enc.append(e)
    d_enc = []
    d_complete = True
    for c in derived.constraints:
        e = enc.encode(c)
        if e is None:
            d_complete = False
        else:
            d_enc.append(e)

    s = z3.Solver()
    s.set("timeout", timeout_ms)
    s.add(*enc.wf, *u_enc, z3.Not(z3.And(*d_enc) if d_enc else z3.BoolVal(True)))
    r = s.check()
    if r == z3.unsat and d_complete:
        return "valid", None
    if r == z3.sat and u_complete:
        m = s.model()
        ce: Dict[str, Any] = {}
        for nm, kv in enc.tv_kind.items():
            ki = m.eval(kv, model_completion=True).as_long()
            ce[nm] = {
                "kind": KINDS[ki] if 0 <= ki < len(KINDS) else ki,
                "bw": m.eval(enc.tv_bw[nm], model_completion=True).as_long(),
                "signless": bool(m.eval(enc.tv_signless[nm], model_completion=True)),
            }
        for nm, av in enc.av.items():
            ce[f"${nm}"] = m.eval(av, model_completion=True).as_long()
        return "invalid", ce
    return "unknown", None
