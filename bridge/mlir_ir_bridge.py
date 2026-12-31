"""Thin bidirectional MLIR IR (`mlir.ir`) <-> MLIR Essence JSON bridge.

Architecture invariant:
  - ZERO constraint solving, ZERO type/effect/symbol/trait inference in Python.
  - Translates real parsed MLIR IR (`mlir.ir.Module`, `Operation`, `Region`,
    `Block`, `Type`, `Attribute`, `AffineMap`) directly into Essence JSON
    (`CompositeDef`, `IRRegion`, `Term`) so the proved Lean 4 kernel
    (`essence_cli`) performs all principal-signature derivation, 7-family
    mechanism synthesis, and L1–L8 well-formedness checking.
  - Also supports emitting Essence `CompositeDef` back to MLIR generic assembly.
"""

from __future__ import annotations

import re
from itertools import zip_longest
from typing import Any, Dict, List, Optional, Tuple

import mlir.ir as ir

from successors import read_edges
from roles import observe_roles, observe_routing

from ods_to_essence import (
    EssenceKernel,
    _extract_schema_audit_inputs,
    tc_eq_const,
    term_atom,
    term_ctor,
    term_float,
    term_index,
    term_int,
)

# ---------------------------------------------------------------------------
# 1. MLIR AffineExpr / AffineMap / IntegerSet -> Essence IntExpr / Term
# ---------------------------------------------------------------------------

def _downcast_ir(obj: Any) -> Any:
    """Downcast a base MLIR `ir.Type` or `ir.Attribute` to its concrete subclass if supported."""
    downcast = getattr(obj, "maybe_downcast", None)
    return downcast() if callable(downcast) else obj


def _iter_attr_map(mapping: Any):
    """Yield `(name, downcast_attr)` pairs from `ir.DictAttr` or `ir.OpAttributeMap` across MLIR versions.

    `ir.DictAttr` (and older `OpAttributeMap`) yields `ir.NamedAttribute` items (`.name`, `.attr`),
    while newer `OpAttributeMap` yields `str` keys indexed via `mapping[k]`.
    """
    for item in mapping:
        if hasattr(item, "name") and hasattr(item, "attr"):
            yield str(item.name), _downcast_ir(item.attr)
        else:
            key = str(item)
            yield key, _downcast_ir(mapping[key])


def _as_affine(expr: Any, cls: Any) -> Optional[Any]:
    """Compatibly downcast an MLIR `AffineExpr` across MLIR Python binding versions.

    Handles:
    - auto-downcast subclasses (`isinstance(expr, cls)`),
    - older bindings exposing `cls.isinstance(expr)` + `cls(expr)`,
    - newer bindings that dropped `.isinstance` while APIs like `IntegerSetConstraint.expr`
      still return base `ir.AffineExpr` (downcast via `cls(expr)` catching `ValueError`/`TypeError`).
    """
    if isinstance(expr, cls):
        return expr
    checker = getattr(cls, "isinstance", None)
    if checker is not None:
        return cls(expr) if checker(expr) else None
    try:
        return cls(expr)
    except (ValueError, TypeError):
        return None


class UnsupportedAffineExprError(ValueError):
    """Raised when an MLIR AffineExpr cannot be faithfully represented in Essence IntExpr
    (e.g. semi-affine division/modulo with a symbolic divisor or an unknown expr kind)."""


def affine_expr_to_int_expr(expr: Any) -> Dict[str, Any]:
    """Translate a pure MLIR `AffineExpr` into an Essence `IntExpr` JSON dict.

    Raises `UnsupportedAffineExprError` instead of silently mutating semantics when
    encountering semi-affine non-constant divisors, non-positive divisors, or unknown exprs.
    """
    c = _as_affine(expr, ir.AffineConstantExpr)
    if c is not None:
        return {"kind": "const", "value": int(c.value)}
    d = _as_affine(expr, ir.AffineDimExpr)
    if d is not None:
        return {"kind": "var", "var": f"d{d.position}"}
    s = _as_affine(expr, ir.AffineSymbolExpr)
    if s is not None:
        return {"kind": "var", "var": f"s{s.position}"}
    a = _as_affine(expr, ir.AffineAddExpr)
    if a is not None:
        return {
            "kind": "add",
            "lhs": affine_expr_to_int_expr(a.lhs),
            "rhs": affine_expr_to_int_expr(a.rhs),
        }
    m = _as_affine(expr, ir.AffineMulExpr)
    if m is not None:
        return {
            "kind": "mul",
            "lhs": affine_expr_to_int_expr(m.lhs),
            "rhs": affine_expr_to_int_expr(m.rhs),
        }
    fd = _as_affine(expr, ir.AffineFloorDivExpr)
    if fd is not None:
        rhs_c = _as_affine(fd.rhs, ir.AffineConstantExpr)
        if rhs_c is None or int(rhs_c.value) <= 0:
            raise UnsupportedAffineExprError(f"Non-constant or non-positive floorDiv divisor in {expr}")
        return {
            "kind": "floorDiv",
            "lhs": affine_expr_to_int_expr(fd.lhs),
            "divisor": int(rhs_c.value),
        }
    cd = _as_affine(expr, ir.AffineCeilDivExpr)
    if cd is not None:
        rhs_c = _as_affine(cd.rhs, ir.AffineConstantExpr)
        if rhs_c is None or int(rhs_c.value) <= 0:
            raise UnsupportedAffineExprError(f"Non-constant or non-positive ceilDiv divisor in {expr}")
        return {
            "kind": "ceilDiv",
            "lhs": affine_expr_to_int_expr(cd.lhs),
            "divisor": int(rhs_c.value),
        }
    md = _as_affine(expr, ir.AffineModExpr)
    if md is not None:
        rhs_c = _as_affine(md.rhs, ir.AffineConstantExpr)
        if rhs_c is None or int(rhs_c.value) <= 0:
            raise UnsupportedAffineExprError(f"Non-constant or non-positive mod divisor in {expr}")
        return {
            "kind": "mod",
            "lhs": affine_expr_to_int_expr(md.lhs),
            "divisor": int(rhs_c.value),
        }
    raise UnsupportedAffineExprError(f"Unsupported MLIR AffineExpr: {expr!r} ({type(expr).__name__})")


def affine_map_to_term(amap: ir.AffineMap) -> Dict[str, Any]:
    return {
        "kind": "affine",
        "map": {
            "numDims": int(amap.n_dims),
            "numSyms": int(amap.n_symbols),
            "results": [affine_expr_to_int_expr(e) for e in amap.results],
        },
    }


def integer_set_to_term(iset: ir.IntegerSet) -> Dict[str, Any]:
    conds = []
    for i, c in enumerate(iset.constraints):
        if hasattr(c, "expr") and hasattr(c, "is_eq"):
            expr_obj = c.expr
            is_eq = bool(c.is_eq)
        elif hasattr(iset, "is_eq"):
            expr_obj = c
            is_eq = bool(iset.is_eq(i))
        else:
            raise UnsupportedAffineExprError(
                f"Cannot determine equality flag for IntegerSet constraint {c!r}"
            )
        conds.append({"isEq": is_eq, "expr": affine_expr_to_int_expr(expr_obj)})
    return {
        "kind": "intSet",
        "set": {
            "numDims": int(iset.n_dims),
            "numSyms": int(iset.n_symbols),
            "conds": conds,
        },
    }


# ---------------------------------------------------------------------------
# 2. MLIR Type & Attribute -> Essence Term
# ---------------------------------------------------------------------------

def _dim_to_term(d: int) -> Dict[str, Any]:
    if ir.ShapedType.is_dynamic_size(d):
        return term_atom("dynDim")
    return term_atom("int", value=int(d))


def mlir_type_to_term(ty: ir.Type) -> Dict[str, Any]:
    """Translate any MLIR `ir.Type` into an Essence open `Term` JSON dict."""
    ty = _downcast_ir(ty)
    if isinstance(ty, ir.IntegerType):
        sign = "signed" if ty.is_signed else ("unsigned" if ty.is_unsigned else "signless")
        return term_int(int(ty.width), sign)
    if isinstance(ty, ir.IndexType):
        return term_index()
    if isinstance(ty, ir.NoneType):
        return term_ctor("builtin", "none", [])
    if isinstance(ty, ir.FloatType):
        raw = str(ty)
        return term_float(raw, int(ty.width))
    if isinstance(ty, ir.ComplexType):
        return term_ctor("builtin", "complex", [mlir_type_to_term(ty.element_type)])
    if isinstance(ty, ir.RankedTensorType):
        shape = term_ctor("builtin", "shape", [{"kind": "list", "elems": [_dim_to_term(d) for d in ty.shape]}])
        # An explicit UnitAttr and absence must remain distinguishable. Preserve
        # the full attribute spelling including types on numeric encodings.
        enc = (term_ctor("attr", "encoding", [term_atom("str", value=str(ty.encoding))])
               if ty.encoding is not None else term_atom("unit"))
        return term_ctor("builtin", "tensor", [shape, mlir_type_to_term(ty.element_type), enc])
    if isinstance(ty, ir.UnrankedTensorType):
        shape = term_ctor("builtin", "unranked", [])
        return term_ctor("builtin", "tensor", [shape, mlir_type_to_term(ty.element_type), term_atom("unit")])
    if isinstance(ty, ir.MemRefType):
        shape = term_ctor("builtin", "shape", [{"kind": "list", "elems": [_dim_to_term(d) for d in ty.shape]}])
        layout = mlir_attr_to_term(ty.layout) if ty.layout is not None else term_atom("unit")
        space = mlir_attr_to_term(ty.memory_space) if ty.memory_space is not None else term_atom("int", value=0)
        return term_ctor("builtin", "memref", [shape, mlir_type_to_term(ty.element_type), layout, space])
    if isinstance(ty, ir.UnrankedMemRefType):
        shape = term_ctor("builtin", "unranked", [])
        space = mlir_attr_to_term(ty.memory_space) if ty.memory_space is not None else term_atom("int", value=0)
        return term_ctor("builtin", "memref", [shape, mlir_type_to_term(ty.element_type), term_atom("unit"), space])
    if isinstance(ty, ir.VectorType):
        fixed = [_dim_to_term(d) for d in ty.shape]
        scalable = [term_atom("bool", value=bool(s)) for s in ty.scalable_dims]
        return term_ctor(
            "builtin",
            "vector",
            [
                {"kind": "list", "elems": fixed},
                {"kind": "list", "elems": scalable},
                mlir_type_to_term(ty.element_type),
            ],
        )
    if isinstance(ty, ir.FunctionType):
        return term_ctor(
            "builtin",
            "fn",
            [
                {"kind": "list", "elems": [mlir_type_to_term(t) for t in ty.inputs]},
                {"kind": "list", "elems": [mlir_type_to_term(t) for t in ty.results]},
            ],
        )
    if isinstance(ty, ir.TupleType):
        return term_ctor(
            "builtin",
            "tuple",
            [{"kind": "list", "elems": [mlir_type_to_term(ty.get_type(i)) for i in range(ty.num_types)]}],
        )
    # Open dialect type fallback: `!dialect.name<...>` (allowing dotted mnemonics like `!async.coro.handle`)
    raw = str(ty)
    m = re.match(r"^!([A-Za-z0-9_]+)\.([A-Za-z0-9_.]+)", raw)
    if m:
        return term_ctor(m.group(1), m.group(2), [term_atom("str", value=raw)])
    return term_ctor("dialect", "type", [term_atom("str", value=raw)])


def mlir_attr_to_term(attr: ir.Attribute) -> Dict[str, Any]:
    """Translate any MLIR `ir.Attribute` into an Essence `Term` JSON dict."""
    attr = _downcast_ir(attr)
    if isinstance(attr, ir.UnitAttr):
        return term_atom("unit")
    if isinstance(attr, ir.BoolAttr):
        return term_atom("bool", value=bool(attr.value))
    if isinstance(attr, ir.IntegerAttr):
        return term_atom("int", value=int(attr.value))
    if isinstance(attr, ir.StringAttr):
        return term_atom("str", value=str(attr.value))
    if isinstance(attr, ir.FlatSymbolRefAttr):
        return term_atom("symRef", path=[str(attr.value)])
    if isinstance(attr, ir.SymbolRefAttr):
        return term_atom("symRef", path=[str(s) for s in attr.value])
    if isinstance(attr, ir.TypeAttr):
        return mlir_type_to_term(attr.value)
    if isinstance(attr, ir.AffineMapAttr):
        try:
            return affine_map_to_term(attr.value)
        except UnsupportedAffineExprError:
            return term_ctor("builtin", "affineMapAttr", [term_atom("str", value=str(attr))])
    if isinstance(attr, ir.IntegerSetAttr):
        if hasattr(attr, "value"):
            try:
                return integer_set_to_term(attr.value)
            except UnsupportedAffineExprError:
                pass
        return term_ctor("builtin", "intSetAttr", [term_atom("str", value=str(attr))])
    if isinstance(attr, ir.DenseI64ArrayAttr):
        return term_ctor(
            "builtin",
            "denseI64Array",
            [{"kind": "list", "elems": [term_atom("int", value=int(x)) for x in attr]}],
        )
    if isinstance(attr, ir.DenseI32ArrayAttr):
        return term_ctor(
            "builtin",
            "denseI32Array",
            [{"kind": "list", "elems": [term_atom("int", value=int(x)) for x in attr]}],
        )
    if isinstance(attr, ir.DenseBoolArrayAttr):
        return term_ctor(
            "builtin",
            "denseBoolArray",
            [{"kind": "list", "elems": [term_atom("bool", value=bool(x)) for x in attr]}],
        )
    if isinstance(attr, ir.ArrayAttr):
        return {"kind": "list", "elems": [mlir_attr_to_term(a) for a in attr]}
    if isinstance(attr, ir.DictAttr):
        return {
            "kind": "dict",
            "entries": [{"key": k, "value": mlir_attr_to_term(v)} for k, v in _iter_attr_map(attr)],
        }
    return term_ctor("attr", type(attr).__name__, [term_atom("str", value=str(attr))])


def term_to_mlir_type_str(term: Dict[str, Any]) -> str:
    """Render an Essence `Term` representing a builtin MLIR Type back to MLIR assembly."""
    if term.get("kind") != "ctor":
        return "index"
    d, n, ps = term.get("dialect", ""), term.get("name", ""), term.get("params", [])
    if d == "builtin":
        if n == "index":
            return "index"
        if n == "none":
            return "none"
        if n == "int" and len(ps) == 2:
            w = ps[0]["atom"]["value"]
            sign = ps[1]["atom"]["value"]
            pfx = {"signless": "i", "signed": "si", "unsigned": "ui"}.get(sign, "i")
            return f"{pfx}{w}"
        if n == "float" and len(ps) == 2:
            return str(ps[0]["atom"]["value"])
        if n == "complex" and len(ps) == 1:
            return f"complex<{term_to_mlir_type_str(ps[0])}>"
        if n in ("tensor", "memref") and len(ps) >= 2:
            shp, elem = ps[0], term_to_mlir_type_str(ps[1])
            if shp.get("name") == "unranked":
                extra = ""
                if n == "memref" and len(ps) >= 4:
                    sp = ps[3]
                    if not (sp.get("kind") == "atom" and sp["atom"].get("kind") == "int" and sp["atom"].get("value") == 0):
                        extra = f", {_fmt_term_attr(sp)}"
                return f"{n}<*x{elem}{extra}>"
            dims = []
            for de in shp.get("params", [{}])[0].get("elems", []):
                a = de.get("atom", {})
                dims.append("?" if a.get("kind") == "dynDim" else str(a.get("value", "?")))
            dim_str = "x".join(dims) + ("x" if dims else "")
            extras: List[str] = []
            if n == "memref" and len(ps) >= 3:
                lay = ps[2]
                is_default_lay = (
                    (lay.get("kind") == "atom" and lay["atom"].get("kind") == "unit")
                    or (
                        lay.get("kind") == "affine"
                        and lay.get("map", {}).get("numSyms", 0) == 0
                        and lay.get("map", {}).get("results")
                        == [{"kind": "var", "var": f"d{i}"} for i in range(lay.get("map", {}).get("numDims", 0))]
                    )
                )
                if not is_default_lay:
                    extras.append(_fmt_term_attr(lay))
                if len(ps) >= 4:
                    sp = ps[3]
                    if not (sp.get("kind") == "atom" and sp["atom"].get("kind") == "int" and sp["atom"].get("value") == 0):
                        extras.append(_fmt_term_attr(sp))
            elif n == "tensor" and len(ps) >= 3:
                enc = ps[2]
                if not (enc.get("kind") == "atom" and enc["atom"].get("kind") == "unit"):
                    extras.append(_fmt_term_attr(enc))
            extra_str = (", " + ", ".join(extras)) if extras else ""
            return f"{n}<{dim_str}{elem}{extra_str}>"
        if n == "vector" and len(ps) == 3:
            fixed = ps[0].get("elems", [])
            scalable = ps[1].get("elems", [])
            elem = term_to_mlir_type_str(ps[2])
            dims = []
            for idx, de in enumerate(fixed):
                v = str(de.get("atom", {}).get("value", 1))
                is_sc = idx < len(scalable) and bool(scalable[idx].get("atom", {}).get("value", False))
                dims.append(f"[{v}]" if is_sc else v)
            return f"vector<{'x'.join(dims)}x{elem}>"
        if n == "fn" and len(ps) == 2:
            ins = ", ".join(term_to_mlir_type_str(t) for t in ps[0].get("elems", []))
            outs = ", ".join(term_to_mlir_type_str(t) for t in ps[1].get("elems", []))
            return f"({ins}) -> ({outs})"
        if n == "tuple" and len(ps) == 1:
            els = ", ".join(term_to_mlir_type_str(t) for t in ps[0].get("elems", []))
            return f"tuple<{els}>"
    if ps and ps[0].get("kind") == "atom" and ps[0]["atom"].get("kind") == "str":
        return str(ps[0]["atom"]["value"])
    return f"!{d}.{n}"


# ---------------------------------------------------------------------------
# 3. MLIR Operation / Region / Function / Module -> Essence JSON
# ---------------------------------------------------------------------------

def _fallback_schema(op_name: str, n_operands: int, n_results: int, n_regions: int, n_succs: int) -> Dict[str, Any]:
    """Conservative Essence OpSchema for an unregistered/unloaded op (never drops soundness)."""
    dialect, name = op_name.split(".", 1) if "." in op_name else ("", op_name)
    operands = [
        {"name": f"arg{i}", "variadicity": "single", "rangeVar": f"in_r:arg{i}", "elemVar": f"in:arg{i}"}
        for i in range(n_operands)
    ]
    results = [
        {"name": f"res{i}", "variadicity": "single", "rangeVar": f"out_r:res{i}", "elemVar": f"out:res{i}"}
        for i in range(n_results)
    ]
    regions = [
        {
            "name": f"reg{i}",
            "variadicity": "single",
            "kind": "ssaCFG",
            "singleBlock": False,
            "implicitTerminator": None,
            "entryArgRange": f"reg_entry:reg{i}",
            "yieldedRange": f"reg_yield:reg{i}",
        }
        for i in range(n_regions)
    ]
    successors = [
        {"name": f"succ{i}", "variadicity": "single", "argRange": f"succ:succ{i}"}
        for i in range(n_succs)
    ]
    return {
        "dialect": dialect,
        "name": name,
        "operands": operands,
        "results": results,
        "properties": [],
        "regions": regions,
        "successors": successors,
        "formula": {
            "core": [],
            "opaques": [{
                "id": f"unregistered:{op_name}",
                "termDeps": [o["elemVar"] for o in operands] + [r["elemVar"] for r in results],
                "intDeps": [],
                "rangeDeps": [],
            }],
        },
        "mechanisms": {
            "placement": {"isTerminator": n_succs > 0},
            "flow": {},
            "symbol": {},
            "effect": {"effects": {"kind": "unknown"}, "speculatability": "never"},
            "segment": {},
            "algebraic": {},
        },
    }


def _split_values_by_slots(
    flat_vals: List[str],
    slots: List[Dict[str, Any]],
    seg_sizes: Optional[List[int]] = None,
) -> List[List[str]]:
    """Split a flat MLIR operand/result list into per-PortSlot lists."""
    if not slots:
        return []
    if seg_sizes is not None and len(seg_sizes) == len(slots):
        out: List[List[str]] = []
        pos = 0
        for sz in seg_sizes:
            out.append(flat_vals[pos : pos + sz])
            pos += sz
        return out

    # Infer without segment sizes: at most one variadic/optional slot absorbs the remainder
    fixed_count = sum(1 for s in slots if s["variadicity"] == "single")
    var_indices = [i for i, s in enumerate(slots) if s["variadicity"] != "single"]
    if not var_indices:
        return [[flat_vals[i]] if i < len(flat_vals) else [] for i in range(len(slots))]

    rem = max(len(flat_vals) - fixed_count, 0)
    out = []
    pos = 0
    for i, s in enumerate(slots):
        if s["variadicity"] == "single":
            out.append([flat_vals[pos]] if pos < len(flat_vals) else [])
            pos += 1
        elif i == var_indices[0]:
            take = min(rem, 1) if (s["variadicity"] == "optional" and len(var_indices) > 1) else rem
            if len(var_indices) > 1 and s["variadicity"] == "variadic":
                take = rem // len(var_indices)
            out.append(flat_vals[pos : pos + take])
            pos += take
            rem -= take
        else:
            take = min(rem, 1) if s["variadicity"] == "optional" else rem
            out.append(flat_vals[pos : pos + take])
            pos += take
            rem -= take
    return out


def _contains_opaque_affine_attr(term: Any) -> bool:
    if not isinstance(term, dict):
        return False
    k = term.get("kind")
    if k == "ctor" and term.get("dialect") == "builtin" and term.get("name") in ("affineMapAttr", "intSetAttr"):
        return True
    if k == "list":
        return any(_contains_opaque_affine_attr(e) for e in term.get("elems", []))
    if k == "dict":
        return any(_contains_opaque_affine_attr(e.get("value")) for e in term.get("entries", []))
    if k == "ctor":
        return any(_contains_opaque_affine_attr(p) for p in term.get("params", []))
    return False


class _IRLowerer:
    def __init__(self, schemas: Dict[str, Dict[str, Any]]) -> None:
        self.schemas = schemas
        self.val_map: Dict[Any, str] = {}
        self.val_types: Dict[str, Dict[str, Any]] = {}
        self.val_counter = 0
        self.node_counter = 0
        self.region_counter = 0
        self.import_events: List[Dict[str, Any]] = []
        self.fallback_ops: List[str] = []
        self.opaque_nodes: int = 0
        self.checked_schemas: set[str] = set()
        self.reconciled = True
        self.inventory = {prefix + group: 0 for prefix in ("source", "emitted")
                          for group in ("Ops", "Operands", "Results", "Attrs", "Regions", "Successors",
                                        "OperandSegments", "ResultSegments")}
        self.unaccounted = 0

    def _account(self, nid: str, group: str, source: list, emitted: list) -> None:
        self.inventory["source" + group] += len(source)
        self.inventory["emitted" + group] += len(emitted)
        for i, (want, got) in enumerate(zip_longest(source, emitted)):
            if want != got:
                self.unaccounted += 1
                self.import_events.append(dict(kind="inventory.ir", nodeId=nid,
                                               detail=f"{group}[{i}] {want} -> {got}"))

    def _check_declaration(self, name: str, schema: dict, nid: str) -> None:
        # A caller can supply a modified declaration. Keep its model separate
        # from the claim that it still represents the original ODS record.
        if name in self.checked_schemas:
            return
        self.checked_schemas.add(name)
        payload, _, reconciled, drops = _extract_schema_audit_inputs(schema, name)
        self.reconciled &= reconciled
        self.unaccounted += drops
        if payload["hasFallback"]:
            self.fallback_ops.append(name)
        self.import_events.extend(dict(e, op=name, nodeId=nid) for e in payload["events"])

    def import_status(self) -> Dict[str, Any]:
        """Classify node-local inventory differences and opaque bodies in Lean."""
        downgrade_events: List[Dict[str, str]] = [
            {"kind": str(ev.get("kind", "unknown")), "detail": str(ev.get("detail") or ev.get("attr") or ev.get("op") or "")}
            for ev in self.import_events
        ]
        verdict = EssenceKernel().audit_import({
            "events": downgrade_events,
            "hasFallback": bool(self.fallback_ops),
            "unaccountedCount": self.unaccounted,
        })
        return {
            "status": verdict["status"],
            "declarationExact": verdict["declarationExact"],
            "bodyModeled": verdict["bodyModeled"],
            "declarationReasons": verdict["declarationReasons"],
            "bodyReasons": verdict["bodyReasons"],
            "fallbackOps": list(dict.fromkeys(self.fallback_ops)),
            "opaqueNodeCount": self.opaque_nodes,
            "events": list(self.import_events),
            "reconciled": self.reconciled,
            "silentDrops": self.unaccounted,
            "inventory": {**self.inventory, "unaccountedCount": self.unaccounted},
        }

    def val_id(self, v: ir.Value) -> str:
        if v not in self.val_map:
            vid = f"%v{self.val_counter}"
            self.val_counter += 1
            self.val_map[v] = vid
            self.val_types[vid] = mlir_type_to_term(v.type)
        return self.val_map[v]

    def lower_region(self, reg: ir.Region, kind: str = "ssaCFG") -> Dict[str, Any]:
        rid = f"r{self.region_counter}"
        self.region_counter += 1
        block_ids: Dict[ir.Block, str] = {}
        blocks_list = list(reg.blocks)
        for bi, blk in enumerate(blocks_list):
            block_ids[blk] = f"{rid}_bb{bi}"

        out_blocks: List[Dict[str, Any]] = []
        for blk in blocks_list:
            arg_ids = [self.val_id(a) for a in blk.arguments]
            nodes = [self.lower_op(op, block_ids) for op in blk.operations]
            out_blocks.append({
                "id": block_ids[blk],
                "args": arg_ids,
                "nodes": nodes,
            })
        return {"id": rid, "kind": kind, "blocks": out_blocks}

    def lower_op(self, op_view: Any, block_ids: Dict[ir.Block, str]) -> Dict[str, Any]:
        op = op_view.operation
        op_name = op.name
        nid = f"n{self.node_counter}"
        self.node_counter += 1

        schema = self.schemas.get(op_name)
        if schema is None:
            self.import_events.append({"kind": "fallback_schema", "op": op_name, "nodeId": nid})
            schema = _fallback_schema(
                op_name,
                len(op.operands),
                len(op.results),
                len(op.regions),
                len(op.successors),
            )
        self._check_declaration(op_name, schema, nid)
        self._account(nid, "Ops", [op_name], [f"{schema['dialect']}.{schema['name']}".lstrip(".")])
        # Segment sizes attributes (if present)
        opnd_segs: Optional[List[int]] = None
        res_segs: Optional[List[int]] = None
        if "operandSegmentSizes" in op.attributes:
            seg_attr = _downcast_ir(op.attributes["operandSegmentSizes"])
            opnd_segs = [int(x) for x in seg_attr]
        if "resultSegmentSizes" in op.attributes:
            seg_attr = _downcast_ir(op.attributes["resultSegmentSizes"])
            res_segs = [int(x) for x in seg_attr]

        flat_opnds = [self.val_id(v) for v in op.operands]
        flat_res = [self.val_id(v) for v in op.results]
        operand_vals = _split_values_by_slots(flat_opnds, schema["operands"], opnd_segs)
        result_vals = _split_values_by_slots(flat_res, schema["results"], res_segs)
        self._account(nid, "Operands", flat_opnds, [v for group in operand_vals for v in group])
        self._account(nid, "Results", flat_res, [v for group in result_vals for v in group])
        if opnd_segs is not None:
            self._account(nid, "OperandSegments", opnd_segs, list(map(len, operand_vals)))
        if res_segs is not None:
            self._account(nid, "ResultSegments", res_segs, list(map(len, result_vals)))

        # Separate semantic properties vs discardable attrs (L2)
        prop_names = {p["name"] for p in schema["properties"]}
        typed = {p["name"] for p in schema["properties"] if p.get("typeVar")}
        prop_terms: List[Dict[str, Any]] = []
        prop_types = []
        discardable: List[Dict[str, Any]] = []
        attr_names = []
        for k, raw_attr in _iter_attr_map(op.attributes):
            if k in ("operandSegmentSizes", "resultSegmentSizes"):
                continue
            attr_names.append(k)
            t = mlir_attr_to_term(raw_attr)
            if _contains_opaque_affine_attr(t):
                self.import_events.append({
                    "kind": "opaque_affine_attr",
                    "op": op_name,
                    "nodeId": nid,
                    "attr": k,
                })
            if k in prop_names:
                prop_terms.append({"name": k, "term": t})
                if isinstance(raw_attr, ir.IntegerAttr) or k in typed:
                    ty = _downcast_ir(raw_attr.type)
                    if not isinstance(ty, ir.NoneType):
                        prop_types.append([k, mlir_type_to_term(ty)])
            else:
                discardable.append({"name": k, "term": t})
        self._account(nid, "Attrs", sorted(attr_names), sorted(a["name"] for a in prop_terms + discardable))

        # Regions
        out_regs: List[Dict[str, Any]] = []
        region_ids = []
        for ri, reg in enumerate(op.regions):
            rkind = schema["regions"][ri]["kind"] if ri < len(schema["regions"]) else "ssaCFG"
            region_ids.append(f"r{self.region_counter}")
            out_regs.append(self.lower_region(reg, kind=rkind))
        self._account(nid, "Regions", region_ids, [reg["id"] for reg in out_regs])

        schema = observe_roles(op, schema, operand_vals, result_vals, self.import_events, nid)
        schema = observe_routing(op, schema, out_regs, self.import_events, nid)

        # Successors with branch arguments
        out_succs: List[Dict[str, Any]] = []
        succ_list = list(op.successors)
        if succ_list:
            rows = read_edges(op._CAPIPtr) if read_edges else None
            inventory = schema.get("_importInventory", {})
            exact = inventory.get("sourceName") == op_name and inventory.get("successorTypeEquality") is True
            if rows is not None and len(rows) != len(succ_list):
                raise ValueError(f"{op_name}: interface successor count mismatch")
            for si, sb in enumerate(succ_list):
                edge = dict(blockId=block_ids.get(sb, f"ext_bb{si}"), args=[], mode="unresolved")
                if rows is not None:
                    produced, start, size = rows[si]
                    if start + size > len(flat_opnds):
                        raise ValueError(f"{op_name}: invalid successor operand range")
                    edge.update(args=flat_opnds[start:start + size], produced=produced,
                                mode="exact" if exact or not size else "compatible")
                    if size:
                        edge["operandStart"] = start
                out_succs.append(edge)
            # The observed mapping is for this instance. Keep the dependency on the
            # native method when the graph is abstracted or instantiated again.
            if rows is None or any(s.arguments for s in succ_list) or any(e["args"] for e in out_succs):
                methods = ["getSuccessorOperands"]
                if any(e["mode"] == "compatible" for e in out_succs):
                    methods.append("areTypesCompatible")
                deps = list(schema.get("dependencies", []))
                for method in methods:
                    self.import_events.append(dict(kind="opaque_interface_body", op=op_name, nodeId=nid,
                                                   hook=f"BranchOpInterface.{method}", instanceMapping=rows is not None))
                    deps.append(dict(kind="interface", dialect=schema["dialect"], name=schema["name"],
                                     id="mlir::BranchOpInterface", method=method))
                schema = {**schema, "dependencies": deps}
                # Lean binds missing mappings and custom compatibility to the actual source and target values.
                if rows is not None:
                    formula = schema.get("formula", {})
                    ranges = [s["rangeVar"] for s in schema["operands"]] + [s["argRange"] for s in schema["successors"]]
                    obligation = dict(id=f"ir.BranchOpInterface.getSuccessorOperands:{op_name}",
                                      termDeps=[], intDeps=[], rangeDeps=ranges)
                    schema["formula"] = {**formula, "opaques": [*formula.get("opaques", []), obligation]}
        if (schema.get("formula", {}).get("opaques") or schema.get("positionBindings", {}).get("claims")
                or schema.get("mechanisms", {}).get("flow", {}).get("routing")
                or any(e["mode"] != "exact" for e in out_succs)):
            self.opaque_nodes += 1
        self._account(nid, "Successors", [block_ids.get(b) for b in succ_list], [s["blockId"] for s in out_succs])

        return {
            "id": nid,
            "schema": schema,
            "operandVals": operand_vals,
            "resultVals": result_vals,
            "propTerms": prop_terms,
            "propTypes": prop_types,
            "regions": out_regs,
            "successors": out_succs,
            "discardableAttrs": discardable,
        }


def _owning_context(op: ir.Operation) -> dict:
    """Bind the retained region owner. Its surroundings belong to this use only."""
    outer = []
    parent = op.parent
    while parent is not None:
        outer.append(parent.name)
        parent = parent.parent
    return dict(enclosingOp=op.name, bindsOwner=True,
                environment=dict(owners=outer, ownersComplete=True))


def _mlir_func_to_composite_with_status(
    func_op: Any,
    schemas: Dict[str, Dict[str, Any]],
    *,
    dialect: str = "user",
    preserve_concrete_types: bool = False,
) -> Tuple[Dict[str, Any], Dict[str, Dict[str, Any]], Dict[str, Any]]:
    """Translate a real `func.func` Operation into `(composite_def, val_types, import_status)`."""
    op = func_op.operation
    sym_name = str(_downcast_ir(op.attributes["sym_name"]).value) if "sym_name" in op.attributes else "anon"
    lowerer = _IRLowerer(schemas)
    lowerer._check_declaration(op.name, schemas.get(op.name, {}), "boundary")
    body_reg = lowerer.lower_region(op.regions[0], kind="ssaCFG")

    entry_args = body_reg["blocks"][0]["args"] if body_reg["blocks"] else []
    # These IDs name the result positions. Lean binds every ReturnLike exit.
    return_block = None
    ret_vals: List[str] = []
    for blk in body_reg["blocks"]:
        if blk["nodes"]:
            last = blk["nodes"][-1]
            if last["schema"]["mechanisms"]["placement"].get("returnLike"):
                return_block = blk
                ret_vals = [v for grp in last["operandVals"] for v in grp]
                break

    bound_ops = []
    for i, vid in enumerate(entry_args):
        bound_ops.append({
            "slot": {
                "name": f"arg{i}",
                "variadicity": "single",
                "rangeVar": f"ext_r:arg{i}",
                "elemVar": f"ext:arg{i}",
            },
            "vals": [vid],
        })
    bound_res = []
    for i, vid in enumerate(ret_vals):
        bound_res.append({
            "slot": {
                "name": f"res{i}",
                "variadicity": "single",
                "rangeVar": f"ext_r:res{i}",
                "elemVar": f"ext:res{i}",
            },
            "vals": [vid],
        })

    if preserve_concrete_types:
        # Attach signature types at the use of the representative tuple.
        pin_core = []
        pin_opnds = []
        pin_vals = []
        for idx, vid in enumerate(entry_args + ret_vals):
            if vid in lowerer.val_types:
                ev = f"pin:{idx}"
                pin_opnds.append({
                    "name": f"p{idx}",
                    "variadicity": "single",
                    "rangeVar": f"pin_r:{idx}",
                    "elemVar": ev,
                })
                pin_vals.append([vid])
                pin_core.append({
                    "kind": "termSat",
                    "var": ev,
                    "constraint": tc_eq_const(lowerer.val_types[vid]),
                })
        if pin_core and body_reg["blocks"]:
            pin_node = {
                "id": "n_concrete_pins",
                "schema": {
                    "dialect": "essence",
                    "name": "type_pin",
                    "operands": pin_opnds,
                    "results": [],
                    "properties": [],
                    "regions": [],
                    "successors": [],
                    "formula": {"core": pin_core, "opaques": []},
                    "mechanisms": {
                        "placement": {},
                        "flow": {},
                        "symbol": {},
                        "effect": {"effects": {"kind": "known", "effects": []}, "speculatability": "always"},
                        "segment": {},
                        "algebraic": {},
                    },
                },
                "operandVals": pin_vals,
                "resultVals": [],
                "propTerms": [],
                "regions": [],
                "successors": [],
                "discardableAttrs": [],
            }
            target_blk = return_block or body_reg["blocks"][0]
            if target_blk["nodes"]:
                target_blk["nodes"].insert(-1, pin_node)
            else:
                target_blk["nodes"].append(pin_node)

    comp = {
        "dialect": dialect,
        "name": sym_name,
        "boundary": {
            "operands": bound_ops,
            "results": bound_res,
            "isSymbolTable": False,
            **_owning_context(op),
            "regionKind": "ssaCFG",
        },
        "body": body_reg,
    }
    return comp, lowerer.val_types, lowerer.import_status()


def mlir_func_to_composite(
    func_op: Any,
    schemas: Dict[str, Dict[str, Any]],
    *,
    dialect: str = "user",
    preserve_concrete_types: bool = False,
) -> Tuple[Dict[str, Any], Dict[str, Dict[str, Any]]]:
    """Translate a real `func.func` Operation into an Essence `CompositeDef` JSON dict.

    - `preserve_concrete_types=False` (default): strips concrete function signature types
      so Lean 4 `deriveComposite` derives the most general polymorphic principal signature
      and 7-family mechanisms solely from the body operations.
    - `preserve_concrete_types=True`: attaches concrete argument/result types as boundary
      `eqConst` constraints to verify that the concrete instantiation satisfies the body.

    Returns `(composite_def, val_types)` where `val_types` maps `%vN` to its concrete Term.
    """
    comp, vtypes, _ = _mlir_func_to_composite_with_status(
        func_op,
        schemas,
        dialect=dialect,
        preserve_concrete_types=preserve_concrete_types,
    )
    return comp, vtypes


def mlir_module_to_composite(
    module_op: Any,
    schemas: Dict[str, Dict[str, Any]],
    *,
    name: str = "module_comp",
) -> Tuple[Dict[str, Any], Dict[str, Dict[str, Any]]]:
    """Translate an entire `builtin.module` into an Essence `SymbolTable` `CompositeDef`."""
    op = module_op.operation
    lowerer = _IRLowerer(schemas)
    body_reg = lowerer.lower_region(op.regions[0], kind="graphRegion")
    comp = {
        "dialect": "user",
        "name": name,
        "boundary": {
            "operands": [],
            "results": [],
            "isSymbolTable": True,
            **_owning_context(op),
            "regionKind": "graphRegion",
        },
        "body": body_reg,
    }
    return comp, lowerer.val_types


def _is_callable_func_op(op: Any, schemas: Dict[str, Dict[str, Any]]) -> bool:
    """Identify a callable function operation via its modeled `Callable`/`FunctionOpInterface`
    mechanism (`mechanisms.symbol.callable`), falling back structurally to `sym_name` +
    `function_type` + region when the op's schema is not in `schemas`."""
    if len(op.operation.regions) == 0:
        return False
    sc = schemas.get(op.operation.name)
    if sc is not None:
        return sc.get("mechanisms", {}).get("symbol", {}).get("callable") is not None
    return "sym_name" in op.operation.attributes and "function_type" in op.operation.attributes


def parse_mlir_func(
    mlir_src: str,
    schemas: Dict[str, Dict[str, Any]],
    func_name: Optional[str] = None,
    *,
    preserve_concrete_types: bool = False,
) -> Tuple[Dict[str, Any], Dict[str, Dict[str, Any]]]:
    """Parse MLIR assembly text and convert the selected callable op to an Essence `CompositeDef`."""
    with ir.Context() as ctx:
        ctx.allow_unregistered_dialects = True
        mod = ir.Module.parse(mlir_src)
        for op in mod.body.operations:
            if _is_callable_func_op(op, schemas):
                sname = str(_downcast_ir(op.operation.attributes["sym_name"]).value) if "sym_name" in op.operation.attributes else "anon"
                if func_name is None or sname == func_name:
                    return mlir_func_to_composite(
                        op, schemas, preserve_concrete_types=preserve_concrete_types
                    )
        raise ValueError(f"callable op {func_name!r} not found in MLIR module")


def parse_mlir_module(
    mlir_src: str,
    schemas: Dict[str, Dict[str, Any]],
    *,
    name: str = "module_comp",
) -> Tuple[Dict[str, Any], Dict[str, Dict[str, Any]]]:
    """Parse MLIR assembly text and convert the top-level `builtin.module` to an Essence `CompositeDef`."""
    with ir.Context() as ctx:
        ctx.allow_unregistered_dialects = True
        mod = ir.Module.parse(mlir_src)
        return mlir_module_to_composite(mod, schemas, name=name)


def parse_mlir_with_status(
    mlir_src: str,
    schemas: Dict[str, Dict[str, Any]],
    *,
    is_module: bool = False,
    func_name: Optional[str] = None,
    preserve_concrete_types: bool = False,
    name: str = "module_comp",
) -> Tuple[Dict[str, Any], Dict[str, Dict[str, Any]], Dict[str, Any]]:
    """Parse MLIR assembly and return `(composite, value_types, import_status)` so callers
    always observe whether lowering was `exact`, `opaque_boundary`, or `fallback`."""
    with ir.Context() as ctx:
        ctx.allow_unregistered_dialects = True
        mod = ir.Module.parse(mlir_src)
        if is_module:
            op = mod.operation
            lowerer = _IRLowerer(schemas)
            body_reg = lowerer.lower_region(op.regions[0], kind="graphRegion")
            comp = {
                "dialect": "user",
                "name": name,
                "boundary": {
                    "operands": [],
                    "results": [],
                    "isSymbolTable": True,
                    **_owning_context(op),
                    "regionKind": "graphRegion",
                },
                "body": body_reg,
            }
            return comp, lowerer.val_types, lowerer.import_status()
        for op in mod.body.operations:
            if _is_callable_func_op(op, schemas):
                sname = str(_downcast_ir(op.operation.attributes["sym_name"]).value) if "sym_name" in op.operation.attributes else "anon"
                if func_name is None or sname == func_name:
                    return _mlir_func_to_composite_with_status(
                        op, schemas, preserve_concrete_types=preserve_concrete_types
                    )
        raise ValueError(f"callable op {func_name!r} not found in MLIR module")


# ---------------------------------------------------------------------------
# 4. Essence CompositeDef -> MLIR Generic Assembly (round-trip emission)
# ---------------------------------------------------------------------------

def _fmt_int_expr(expr: Dict[str, Any]) -> str:
    k = expr.get("kind")
    if k == "const":
        return str(expr.get("value", 0))
    if k == "var":
        return str(expr.get("var", "d0"))
    if k == "add":
        return f"({_fmt_int_expr(expr['lhs'])} + {_fmt_int_expr(expr['rhs'])})"
    if k == "sub":
        return f"({_fmt_int_expr(expr['lhs'])} - {_fmt_int_expr(expr['rhs'])})"
    if k == "mul":
        return f"({_fmt_int_expr(expr['lhs'])} * {_fmt_int_expr(expr['rhs'])})"
    if k == "floorDiv":
        return f"({_fmt_int_expr(expr['lhs'])} floordiv {expr.get('divisor', 1)})"
    if k == "ceilDiv":
        return f"({_fmt_int_expr(expr['lhs'])} ceildiv {expr.get('divisor', 1)})"
    if k == "mod":
        return f"({_fmt_int_expr(expr['lhs'])} mod {expr.get('divisor', 1)})"
    raise ValueError(f"Unsupported Essence IntExpr kind: {k!r}")


def _fmt_term_attr(term: Dict[str, Any]) -> str:
    k = term.get("kind")
    if k == "atom":
        a = term["atom"]
        ak = a["kind"]
        if ak == "unit":
            return "unit"
        if ak == "bool":
            return "true" if a["value"] else "false"
        if ak == "int":
            return f"{a['value']} : i64"
        if ak == "str":
            return f"\"{a['value']}\""
        if ak == "symRef":
            return "::".join(f"@{p}" for p in a["path"])
    if k == "list":
        els = ", ".join(_fmt_term_attr(e) for e in term.get("elems", []))
        return f"[{els}]"
    if k == "dict":
        ents = ", ".join(
            f"{e['key']} = {_fmt_term_attr(e['value'])}" for e in term.get("entries", [])
        )
        return f"{{{ents}}}"
    if k == "affine":
        m = term.get("map", {})
        nd = int(m.get("numDims", 0))
        ns = int(m.get("numSyms", 0))
        dims = ", ".join(f"d{i}" for i in range(nd))
        syms = f"[{', '.join(f's{j}' for j in range(ns))}]" if ns > 0 else ""
        res = ", ".join(_fmt_int_expr(e) for e in m.get("results", []))
        return f"affine_map<({dims}){syms} -> ({res})>"
    if k == "intSet":
        s = term.get("set", {})
        nd = int(s.get("numDims", 0))
        ns = int(s.get("numSyms", 0))
        dims = ", ".join(f"d{i}" for i in range(nd))
        syms = f"[{', '.join(f's{j}' for j in range(ns))}]" if ns > 0 else ""
        cs = []
        for c in s.get("conds", []):
            op_s = "==" if c.get("isEq") else ">="
            cs.append(f"{_fmt_int_expr(c['expr'])} {op_s} 0")
        return f"affine_set<({dims}){syms} : ({', '.join(cs)})>"
    if k == "ctor":
        if term.get("dialect") == "builtin":
            cname = term.get("name", "")
            ps = term.get("params", [])
            if cname in ("affineMapAttr", "intSetAttr") and len(ps) == 1:
                return str(ps[0].get("atom", {}).get("value", ""))
            if cname in ("denseI64Array", "denseI32Array", "denseBoolArray") and len(ps) == 1:
                ety = {"denseI64Array": "i64", "denseI32Array": "i32", "denseBoolArray": "i1"}[cname]
                elems = ps[0].get("elems", [])
                if not elems:
                    return f"array<{ety}>"
                if cname == "denseBoolArray":
                    vals = ", ".join("true" if e.get("atom", {}).get("value") else "false" for e in elems)
                else:
                    vals = ", ".join(str(e.get("atom", {}).get("value", 0)) for e in elems)
                return f"array<{ety}: {vals}>"
            return term_to_mlir_type_str(term)
        ps = term.get("params", [])
        if ps and ps[0].get("kind") == "atom" and ps[0]["atom"].get("kind") == "str":
            return str(ps[0]["atom"]["value"])
    return "\"<essence_term>\""


def composite_to_mlir_generic(
    comp: Dict[str, Any],
    val_types: Dict[str, Dict[str, Any]],
    *,
    require_types: bool = False,
) -> str:
    """Emit a single-region Essence `CompositeDef` as valid MLIR generic assembly."""
    def vtype(vid: str) -> str:
        if require_types and vid not in val_types:
            raise ValueError(f"missing concrete type for {vid}")
        return term_to_mlir_type_str(val_types.get(vid, term_index()))

    def emit_region(reg: Dict[str, Any], indent: str) -> List[str]:
        lines = []
        for bi, blk in enumerate(reg["blocks"]):
            arg_str = ", ".join(f"{a}: {vtype(a)}" for a in blk["args"])
            if bi > 0 or blk["args"]:
                lbl = f"^{blk['id']}({arg_str}):" if blk["args"] else f"^{blk['id']}:"
                lines.append(f"{indent}{lbl}")
            for node in blk["nodes"]:
                sc = node["schema"]
                full_op = f"{sc['dialect']}.{sc['name']}" if sc["dialect"] else sc["name"]
                if full_op == "essence.type_pin":
                    continue
                opnds = [v for grp in node["operandVals"] for v in grp]
                res = [v for grp in node["resultVals"] for v in grp]
                lhs = (f"{', '.join(res)} = " if res else "")
                opnd_str = ", ".join(opnds)
                in_tys = ", ".join(vtype(v) for v in opnds)
                out_tys = ", ".join(vtype(v) for v in res)

                succ_str = ""
                if node.get("successors"):
                    succ_str = "[" + ", ".join(f"^{s['blockId']}" for s in node["successors"]) + "]"

                prop_parts = []
                attr_parts = []
                # For Callable definitions (e.g. `func.func`) with a non-empty body region,
                # derive live `function_type` from current entry block args & ReturnLike operands
                # so module-level signature conversion emits exact updated MLIR function types.
                live_fn_ty: Optional[str] = None
                if sc["mechanisms"]["symbol"].get("callable") is not None and node.get("regions"):
                    cal_ridx = int(sc["mechanisms"]["symbol"]["callable"].get("regionIdx", 0))
                    if cal_ridx < len(node["regions"]) and node["regions"][cal_ridx].get("blocks"):
                        cal_blks = node["regions"][cal_ridx]["blocks"]
                        cal_in = ", ".join(vtype(a) for a in cal_blks[0].get("args", []))
                        cal_ret_vs: List[str] = []
                        for cb in cal_blks:
                            if cb.get("nodes"):
                                clast = cb["nodes"][-1]
                                if clast["schema"]["mechanisms"]["placement"].get("returnLike"):
                                    cal_ret_vs = [v for grp in clast["operandVals"] for v in grp]
                                    break
                        cal_out = ", ".join(vtype(v) for v in cal_ret_vs)
                        live_fn_ty = f"({cal_in}) -> ({cal_out})"

                if node.get("signatureDomains") is not None and live_fn_ty is None:
                    raise ValueError(f"unresolved callable signature on {node['id']}")
                prop_types = dict(node.get("propTypes", []))
                for p in node.get("propTerms", []):
                    if p["name"] == "function_type" and live_fn_ty is not None:
                        prop_parts.append(f"function_type = {live_fn_ty}")
                    elif p.get("term") is not None:
                        aty = (term_to_mlir_type_str(prop_types[p["name"]]) if p["name"] in prop_types
                               else val_types.get(f"__attr_type__:{node['id']}:{p['name']}"))
                        if (
                            isinstance(aty, str)
                            and p["term"].get("kind") == "atom"
                            and p["term"]["atom"].get("kind") == "int"
                        ):
                            prop_parts.append(f"{p['name']} = {p['term']['atom']['value']} : {aty}")
                        elif (
                            sc["mechanisms"]["algebraic"].get("constantLike")
                            and p["name"] == "value"
                            and p["term"].get("kind") == "atom"
                            and p["term"]["atom"].get("kind") == "int"
                            and out_tys
                        ):
                            prop_parts.append(f"value = {p['term']['atom']['value']} : {out_tys}")
                        else:
                            prop_parts.append(f"{p['name']} = {_fmt_term_attr(p['term'])}")
                for a in node.get("discardableAttrs", []):
                    attr_parts.append(f"{a['name']} = {_fmt_term_attr(a['term'])}")
                has_seg_prop = False
                if sc["mechanisms"]["segment"].get("attrSizedOperandSegments"):
                    seg = ", ".join(str(len(grp)) for grp in node["operandVals"])
                    prop_parts.append(f"operandSegmentSizes = array<i32: {seg}>")
                    has_seg_prop = True
                if sc["mechanisms"]["segment"].get("attrSizedResultSegments"):
                    seg = ", ".join(str(len(grp)) for grp in node["resultVals"])
                    prop_parts.append(f"resultSegmentSizes = array<i32: {seg}>")
                    has_seg_prop = True
                if has_seg_prop:
                    prop_str = f" <{{{', '.join(prop_parts)}}}>" if prop_parts else ""
                    disc_str = f" {{{', '.join(attr_parts)}}}" if attr_parts else ""
                else:
                    prop_str = ""
                    combined = prop_parts + attr_parts
                    disc_str = f" {{{', '.join(combined)}}}" if combined else ""

                if node.get("regions"):
                    lines.append(f'{indent}{lhs}"{full_op}"({opnd_str}){succ_str}{prop_str} ({{')
                    for ri, subreg in enumerate(node["regions"]):
                        if ri > 0:
                            lines.append(f"{indent}}}, {{")
                        lines.extend(emit_region(subreg, indent + "  "))
                    lines.append(f"{indent}}}){disc_str} : ({in_tys}) -> ({out_tys})")
                else:
                    lines.append(f'{indent}{lhs}"{full_op}"({opnd_str}){succ_str}{prop_str}{disc_str} : ({in_tys}) -> ({out_tys})')
        return lines

    if comp["boundary"].get("isSymbolTable"):
        body_lines = emit_region(comp["body"], "  ")
        return "\n".join(["module {", *body_lines, "}"]) + "\n"

    in_tys = ", ".join(vtype(o["vals"][0]) for o in comp["boundary"]["operands"] if o["vals"])
    out_tys = ", ".join(vtype(r["vals"][0]) for r in comp["boundary"]["results"] if r["vals"])
    fn_ty = f"({in_tys}) -> ({out_tys})"
    body_lines = emit_region(comp["body"], "    ")
    lines = [
        "module {",
        f'  "func.func"() ({{',
        *body_lines,
        f'  }}) {{function_type = {fn_ty}, sym_name = "{comp["name"]}"}} : () -> ()',
        "}",
    ]
    return "\n".join(lines) + "\n"
