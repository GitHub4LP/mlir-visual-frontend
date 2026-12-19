"""MLIR AffineExpr, AffineMap, and IntegerSet first-order algebraic model.

Models MLIR's `AffineExpr` / `AffineMap` / `IntegerSet` (IR/AffineExpr.h, IR/AffineMap.h,
IR/IntegerSet.h):
  - `AffineExpr`: `DimExpr(pos)`, `SymExpr(pos)`, `ConstExpr(val)`, `AddExpr`, `MulExpr`,
    `FloorDivExpr`, `CeilDivExpr`, `ModExpr`
  - `AffineMap(num_dims, num_symbols, results)`:
      * `eval(dims, syms)` — exact integer evaluation (using MLIR floor/ceil/mod semantics)
      * `compose(other)` — map composition `f(g(x))`
      * `is_identity()`, `is_permutation()`, `is_projected_permutation()`, `is_minor_identity()`
      * `parse_affine_map(text)` — parses MLIR syntax like `(d0, d1)[s0] -> (d1 + s0, d0)`
  - `IntegerSet(num_dims, num_symbols, constraints)`:
      * constraints are `(expr, is_eq)` where `is_eq=True` means `expr == 0`,
        and `is_eq=False` means `expr >= 0` (exact MLIR IntegerSet convention).
      * `is_satisfied(dims, syms)` — exact evaluation of all equality/inequality constraints.
"""
from __future__ import annotations

import math
import re
from dataclasses import dataclass
from typing import Dict, List, Optional, Sequence, Tuple, Union


# ---------------------------------------------------------------------------
# AffineExpr AST
# ---------------------------------------------------------------------------

class AffineExpr:
    def eval(self, dims: Sequence[int], syms: Sequence[int] = ()) -> int:
        raise NotImplementedError

    def subst(self, dim_map: Sequence["AffineExpr"], sym_map: Sequence["AffineExpr"]) -> "AffineExpr":
        raise NotImplementedError

    def pretty(self) -> str:
        raise NotImplementedError

    def __add__(self, other: Union["AffineExpr", int]) -> "AffineExpr":
        rhs = ConstExpr(other) if isinstance(other, int) else other
        if isinstance(self, ConstExpr) and isinstance(rhs, ConstExpr):
            return ConstExpr(self.value + rhs.value)
        if isinstance(self, ConstExpr) and self.value == 0:
            return rhs
        if isinstance(rhs, ConstExpr) and rhs.value == 0:
            return self
        return AddExpr(self, rhs)

    def __sub__(self, other: Union["AffineExpr", int]) -> "AffineExpr":
        rhs = ConstExpr(other) if isinstance(other, int) else other
        return self + (rhs * ConstExpr(-1))

    def __mul__(self, other: Union["AffineExpr", int]) -> "AffineExpr":
        rhs = ConstExpr(other) if isinstance(other, int) else other
        if isinstance(self, ConstExpr) and isinstance(rhs, ConstExpr):
            return ConstExpr(self.value * rhs.value)
        if isinstance(self, ConstExpr) and self.value == 0:
            return ConstExpr(0)
        if isinstance(rhs, ConstExpr) and rhs.value == 0:
            return ConstExpr(0)
        if isinstance(self, ConstExpr) and self.value == 1:
            return rhs
        if isinstance(rhs, ConstExpr) and rhs.value == 1:
            return self
        return MulExpr(self, rhs)


@dataclass(frozen=True)
class DimExpr(AffineExpr):
    pos: int

    def eval(self, dims: Sequence[int], syms: Sequence[int] = ()) -> int:
        return dims[self.pos]

    def subst(self, dim_map: Sequence[AffineExpr], sym_map: Sequence[AffineExpr]) -> AffineExpr:
        return dim_map[self.pos]

    def pretty(self) -> str:
        return f"d{self.pos}"


@dataclass(frozen=True)
class SymExpr(AffineExpr):
    pos: int

    def eval(self, dims: Sequence[int], syms: Sequence[int] = ()) -> int:
        return syms[self.pos]

    def subst(self, dim_map: Sequence[AffineExpr], sym_map: Sequence[AffineExpr]) -> AffineExpr:
        return sym_map[self.pos]

    def pretty(self) -> str:
        return f"s{self.pos}"


@dataclass(frozen=True)
class ConstExpr(AffineExpr):
    value: int

    def eval(self, dims: Sequence[int], syms: Sequence[int] = ()) -> int:
        return self.value

    def subst(self, dim_map: Sequence[AffineExpr], sym_map: Sequence[AffineExpr]) -> AffineExpr:
        return self

    def pretty(self) -> str:
        return str(self.value)


@dataclass(frozen=True)
class AddExpr(AffineExpr):
    lhs: AffineExpr
    rhs: AffineExpr

    def eval(self, dims: Sequence[int], syms: Sequence[int] = ()) -> int:
        return self.lhs.eval(dims, syms) + self.rhs.eval(dims, syms)

    def subst(self, dim_map: Sequence[AffineExpr], sym_map: Sequence[AffineExpr]) -> AffineExpr:
        return self.lhs.subst(dim_map, sym_map) + self.rhs.subst(dim_map, sym_map)

    def pretty(self) -> str:
        return f"({self.lhs.pretty()} + {self.rhs.pretty()})"


@dataclass(frozen=True)
class MulExpr(AffineExpr):
    lhs: AffineExpr
    rhs: AffineExpr

    def eval(self, dims: Sequence[int], syms: Sequence[int] = ()) -> int:
        return self.lhs.eval(dims, syms) * self.rhs.eval(dims, syms)

    def subst(self, dim_map: Sequence[AffineExpr], sym_map: Sequence[AffineExpr]) -> AffineExpr:
        return self.lhs.subst(dim_map, sym_map) * self.rhs.subst(dim_map, sym_map)

    def pretty(self) -> str:
        return f"({self.lhs.pretty()} * {self.rhs.pretty()})"


@dataclass(frozen=True)
class FloorDivExpr(AffineExpr):
    lhs: AffineExpr
    rhs: AffineExpr

    def eval(self, dims: Sequence[int], syms: Sequence[int] = ()) -> int:
        a = self.lhs.eval(dims, syms)
        b = self.rhs.eval(dims, syms)
        if b <= 0:
            raise ValueError(f"Affine floordiv divisor must be positive, got {b}")
        return a // b

    def subst(self, dim_map: Sequence[AffineExpr], sym_map: Sequence[AffineExpr]) -> AffineExpr:
        return FloorDivExpr(self.lhs.subst(dim_map, sym_map), self.rhs.subst(dim_map, sym_map))

    def pretty(self) -> str:
        return f"({self.lhs.pretty()} floordiv {self.rhs.pretty()})"


@dataclass(frozen=True)
class CeilDivExpr(AffineExpr):
    lhs: AffineExpr
    rhs: AffineExpr

    def eval(self, dims: Sequence[int], syms: Sequence[int] = ()) -> int:
        a = self.lhs.eval(dims, syms)
        b = self.rhs.eval(dims, syms)
        if b <= 0:
            raise ValueError(f"Affine ceildiv divisor must be positive, got {b}")
        return -((-a) // b)

    def subst(self, dim_map: Sequence[AffineExpr], sym_map: Sequence[AffineExpr]) -> AffineExpr:
        return CeilDivExpr(self.lhs.subst(dim_map, sym_map), self.rhs.subst(dim_map, sym_map))

    def pretty(self) -> str:
        return f"({self.lhs.pretty()} ceildiv {self.rhs.pretty()})"


@dataclass(frozen=True)
class ModExpr(AffineExpr):
    lhs: AffineExpr
    rhs: AffineExpr

    def eval(self, dims: Sequence[int], syms: Sequence[int] = ()) -> int:
        a = self.lhs.eval(dims, syms)
        b = self.rhs.eval(dims, syms)
        if b <= 0:
            raise ValueError(f"Affine mod divisor must be positive, got {b}")
        return a % b

    def subst(self, dim_map: Sequence[AffineExpr], sym_map: Sequence[AffineExpr]) -> AffineExpr:
        return ModExpr(self.lhs.subst(dim_map, sym_map), self.rhs.subst(dim_map, sym_map))

    def pretty(self) -> str:
        return f"({self.lhs.pretty()} mod {self.rhs.pretty()})"


# ---------------------------------------------------------------------------
# AffineMap
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class AffineMap:
    num_dims: int
    num_symbols: int
    results: Tuple[AffineExpr, ...]

    @property
    def num_results(self) -> int:
        return len(self.results)

    def eval(self, dims: Sequence[int], syms: Sequence[int] = ()) -> Tuple[int, ...]:
        if len(dims) != self.num_dims:
            raise ValueError(f"Expected {self.num_dims} dims, got {len(dims)}")
        if len(syms) != self.num_symbols:
            raise ValueError(f"Expected {self.num_symbols} symbols, got {len(syms)}")
        return tuple(r.eval(dims, syms) for r in self.results)

    def compose(self, other: "AffineMap") -> "AffineMap":
        """Compose `self(other(d, s))`: requires `other.num_results == self.num_dims`."""
        if other.num_results != self.num_dims:
            raise ValueError(
                f"Cannot compose AffineMap({self.num_dims} -> {self.num_results}) "
                f"with AffineMap({other.num_dims} -> {other.num_results})"
            )
        # Symbols of self are appended after symbols of other
        sym_map = tuple(SymExpr(other.num_symbols + i) for i in range(self.num_symbols))
        new_results = tuple(r.subst(other.results, sym_map) for r in self.results)
        return AffineMap(other.num_dims, other.num_symbols + self.num_symbols, new_results)

    def is_identity(self) -> bool:
        return (
            self.num_dims == self.num_results
            and all(isinstance(r, DimExpr) and r.pos == i for i, r in enumerate(self.results))
        )

    def is_minor_identity(self) -> bool:
        if self.num_results > self.num_dims:
            return False
        offset = self.num_dims - self.num_results
        return all(isinstance(r, DimExpr) and r.pos == offset + i for i, r in enumerate(self.results))

    def is_permutation(self) -> bool:
        if self.num_dims != self.num_results:
            return False
        seen = set()
        for r in self.results:
            if not isinstance(r, DimExpr) or r.pos in seen or not (0 <= r.pos < self.num_dims):
                return False
            seen.add(r.pos)
        return len(seen) == self.num_dims

    def is_projected_permutation(self, allow_zero_in_results: bool = False) -> bool:
        if self.num_symbols != 0:
            return False
        seen = set()
        for r in self.results:
            if isinstance(r, DimExpr):
                if r.pos in seen or not (0 <= r.pos < self.num_dims):
                    return False
                seen.add(r.pos)
            elif allow_zero_in_results and isinstance(r, ConstExpr) and r.value == 0:
                continue
            else:
                return False
        return True

    def pretty(self) -> str:
        ds = ", ".join(f"d{i}" for i in range(self.num_dims))
        ss = f"[{', '.join(f's{i}' for i in range(self.num_symbols))}]" if self.num_symbols else ""
        rs = ", ".join(r.pretty() for r in self.results)
        return f"({ds}){ss} -> ({rs})"

    @staticmethod
    def identity(n: int) -> "AffineMap":
        return AffineMap(n, 0, tuple(DimExpr(i) for i in range(n)))


# ---------------------------------------------------------------------------
# IntegerSet
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class IntegerSet:
    """MLIR IntegerSet: conjunction of `expr == 0` (is_eq=True) and `expr >= 0` (is_eq=False)."""
    num_dims: int
    num_symbols: int
    constraints: Tuple[Tuple[AffineExpr, bool], ...]  # (expr, is_eq)

    def is_satisfied(self, dims: Sequence[int], syms: Sequence[int] = ()) -> bool:
        if len(dims) != self.num_dims:
            raise ValueError(f"Expected {self.num_dims} dims, got {len(dims)}")
        if len(syms) != self.num_symbols:
            raise ValueError(f"Expected {self.num_symbols} symbols, got {len(syms)}")
        for expr, is_eq in self.constraints:
            val = expr.eval(dims, syms)
            if is_eq:
                if val != 0:
                    return False
            else:
                if val < 0:
                    return False
        return True

    def pretty(self) -> str:
        ds = ", ".join(f"d{i}" for i in range(self.num_dims))
        ss = f"[{', '.join(f's{i}' for i in range(self.num_symbols))}]" if self.num_symbols else ""
        cs = ", ".join(f"{e.pretty()} {'==' if eq else '>='} 0" for e, eq in self.constraints)
        return f"({ds}){ss} : ({cs})"


# ---------------------------------------------------------------------------
# Parser for MLIR AffineMap syntax: `(d0, d1)[s0] -> (d1 + s0, d0 floordiv 2)`
# ---------------------------------------------------------------------------

_TOK_RE = re.compile(r"\s*(floordiv|ceildiv|mod|[A-Za-z_][A-Za-z0-9_]*|\d+|[+\-*(),])")


def _parse_expr(tokens: List[str], pos: List[int], dim_names: Dict[str, int], sym_names: Dict[str, int]) -> AffineExpr:
    def peek() -> Optional[str]:
        return tokens[pos[0]] if pos[0] < len(tokens) else None

    def consume(expected: Optional[str] = None) -> str:
        tok = peek()
        if tok is None or (expected is not None and tok != expected):
            raise ValueError(f"Expected {expected!r}, got {tok!r}")
        pos[0] += 1
        return tok

    def parse_add() -> AffineExpr:
        lhs = parse_mul()
        while peek() in ("+", "-"):
            op = consume()
            rhs = parse_mul()
            lhs = (lhs + rhs) if op == "+" else (lhs - rhs)
        return lhs

    def parse_mul() -> AffineExpr:
        lhs = parse_unary()
        while peek() in ("*", "floordiv", "ceildiv", "mod"):
            op = consume()
            rhs = parse_unary()
            if op == "*":
                lhs = lhs * rhs
            elif op == "floordiv":
                lhs = FloorDivExpr(lhs, rhs)
            elif op == "ceildiv":
                lhs = CeilDivExpr(lhs, rhs)
            else:
                lhs = ModExpr(lhs, rhs)
        return lhs

    def parse_unary() -> AffineExpr:
        if peek() == "-":
            consume("-")
            return parse_unary() * ConstExpr(-1)
        if peek() == "(":
            consume("(")
            e = parse_add()
            consume(")")
            return e
        tok = consume()
        if tok.isdigit():
            return ConstExpr(int(tok))
        if tok in dim_names:
            return DimExpr(dim_names[tok])
        if tok in sym_names:
            return SymExpr(sym_names[tok])
        raise ValueError(f"Unknown affine identifier: {tok!r}")

    return parse_add()


def parse_affine_map(text: str) -> AffineMap:
    """Parse an MLIR affine_map string like `(d0, d1)[s0] -> (d0 + s0, d1)`."""
    m = re.match(r"^\s*\(([^)]*)\)\s*(?:\[([^\]]*)\])?\s*->\s*\((.*)\)\s*$", text.strip())
    if not m:
        raise ValueError(f"Invalid AffineMap syntax: {text!r}")
    dims_str, syms_str, res_str = m.group(1), m.group(2) or "", m.group(3)
    dim_list = [x.strip() for x in dims_str.split(",") if x.strip()]
    sym_list = [x.strip() for x in syms_str.split(",") if x.strip()]
    dim_names = {name: i for i, name in enumerate(dim_list)}
    sym_names = {name: i for i, name in enumerate(sym_list)}

    results: List[AffineExpr] = []
    if res_str.strip():
        tokens = _TOK_RE.findall(res_str)
        pos = [0]
        while pos[0] < len(tokens):
            results.append(_parse_expr(tokens, pos, dim_names, sym_names))
            if pos[0] < len(tokens) and tokens[pos[0]] == ",":
                pos[0] += 1
    return AffineMap(len(dim_list), len(sym_list), tuple(results))
