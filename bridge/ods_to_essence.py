"""Thin eudsl-tblgen -> MLIR Essence JSON bridge & Lean 4 kernel client.

Architecture invariant:
  - ZERO constraint solving, ZERO type/effect/symbol/trait synthesis in Python.
  - Translates real upstream LLVM MLIR TableGen (.td) definitions generically by
    declarative ODS mechanism into Essence `OpSchema` JSON.
  - Delegates ALL canonicalization, principal-signature derivation, 7-family
    mechanism synthesis, and well-formedness checking to the proved Lean 4
    kernel (`essence_cli`).
"""

from __future__ import annotations

import json
import os
import re
import subprocess
from collections import Counter
from itertools import zip_longest
from pathlib import Path
from typing import Any, Dict, Iterable, List, Optional, Sequence, Set, Tuple

import eudsl_tblgen as et

if __package__:
    from .element_layout import BUILTINS, ElementLayout, extend_layouts
else:
    from element_layout import BUILTINS, ElementLayout, extend_layouts


# ---------------------------------------------------------------------------
# Safe TableGen Record / Init helpers (avoid C++ assertions on unset fields)
# ---------------------------------------------------------------------------

def _get_str(rec: et.Record, field: str, default: str = "") -> str:
    rv = rec.get_value(field)
    if rv is None:
        return default
    v = rv.get_value()
    return v.get_value() if isinstance(v, et.StringInit) else default


def _get_bit(rec: et.Record, field: str, default: bool = False) -> bool:
    rv = rec.get_value(field)
    if rv is None:
        return default
    v = rv.get_value()
    return bool(v.get_value()) if isinstance(v, et.BitInit) else default


def _get_def_list(rec: et.Record, field: str) -> List[et.Record]:
    rv = rec.get_value(field)
    if rv is None:
        return []
    v = rv.get_value()
    if not isinstance(v, et.ListInit):
        return []
    return [v[i].get_def() for i in range(len(v)) if isinstance(v[i], et.DefInit)]


def _get_str_list(rec: et.Record, field: str) -> List[str]:
    rv = rec.get_value(field)
    if rv is None:
        return []
    v = rv.get_value()
    if not isinstance(v, et.ListInit):
        return []
    return [v[i].get_value() for i in range(len(v)) if isinstance(v[i], et.StringInit)]


def _flatten_traits(trec: et.Record) -> List[et.Record]:
    if trec.is_sub_class_of("TraitList"):
        out: List[et.Record] = []
        for sub in _get_def_list(trec, "traits"):
            out.extend(_flatten_traits(sub))
        return out
    return [trec]


# ---------------------------------------------------------------------------
# Essence JSON Term & TermConstraint constructors (mirror Essence/Json.lean)
# ---------------------------------------------------------------------------

def tc_any() -> Dict[str, Any]:
    return {"kind": "any"}


def tc_eq_const(term: Dict[str, Any]) -> Dict[str, Any]:
    return {"kind": "eqConst", "term": term}


def tc_base(dialect: str, name: str) -> Dict[str, Any]:
    return {"kind": "base", "dialect": dialect, "name": name}


def tc_param(dialect: str, name: str, params: List[Dict[str, Any]]) -> Dict[str, Any]:
    return {"kind": "param", "dialect": dialect, "name": name, "params": params}


def tc_var(var: str, inner: Optional[Dict[str, Any]] = None) -> Dict[str, Any]:
    return {"kind": "var", "var": var, "inner": inner or tc_any()}


def tc_all_of(cs: List[Dict[str, Any]]) -> Dict[str, Any]:
    return {"kind": "allOf", "constraints": cs}


def tc_any_of(cs: List[Dict[str, Any]]) -> Dict[str, Any]:
    return {"kind": "anyOf", "constraints": cs}


def tc_list_of(elem: Dict[str, Any], length: Optional[Dict[str, Any]] = None) -> Dict[str, Any]:
    return {"kind": "listOf", "elem": elem, "len": length}


def tc_int_val(expr: Dict[str, Any]) -> Dict[str, Any]:
    return {"kind": "intVal", "expr": expr}


def ie_const(v: int) -> Dict[str, Any]:
    return {"kind": "const", "value": v}


def ie_var(name: str) -> Dict[str, Any]:
    return {"kind": "var", "var": name}


def term_atom(kind: str, **kwargs: Any) -> Dict[str, Any]:
    return {"kind": "atom", "atom": {"kind": kind, **kwargs}}


def term_ctor(dialect: str, name: str, params: List[Dict[str, Any]]) -> Dict[str, Any]:
    return {"kind": "ctor", "dialect": dialect, "name": name, "params": params}


def term_int(width: int, sign: str = "signless") -> Dict[str, Any]:
    return term_ctor("builtin", "int", [term_atom("int", value=width), term_atom("str", value=sign)])


def term_float(kind: str, width: int) -> Dict[str, Any]:
    return term_ctor("builtin", "float", [term_atom("str", value=kind), term_atom("int", value=width)])


def term_index() -> Dict[str, Any]:
    return term_ctor("builtin", "index", [])


def tc_signless_int() -> Dict[str, Any]:
    return tc_param("builtin", "int", [tc_any(), tc_eq_const(term_atom("str", value="signless"))])


def tc_any_int() -> Dict[str, Any]:
    return tc_base("builtin", "int")


def tc_any_float() -> Dict[str, Any]:
    return tc_base("builtin", "float")


def tc_index() -> Dict[str, Any]:
    return tc_eq_const(term_index())


def tc_i1() -> Dict[str, Any]:
    return tc_eq_const(term_int(1, "signless"))


def tc_tensor_of(elem: Dict[str, Any], ranked: bool = False) -> Dict[str, Any]:
    shape = tc_base("builtin", "shape") if ranked else tc_any()
    return tc_param("builtin", "tensor", [shape, elem, tc_any()])


def tc_memref_of(elem: Dict[str, Any], ranked: bool = True) -> Dict[str, Any]:
    shape = tc_base("builtin", "shape") if ranked else tc_any()
    return tc_param("builtin", "memref", [shape, elem, tc_any(), tc_any()])


def tc_vector_of(elem: Dict[str, Any]) -> Dict[str, Any]:
    return tc_param("builtin", "vector", [tc_any(), tc_any(), elem])


def tc_container_like(elem: Dict[str, Any]) -> Dict[str, Any]:
    """MLIR TypeLike = scalar | tensor<*, elem> | vector<*, elem>."""
    return tc_any_of([elem, tc_tensor_of(elem), tc_vector_of(elem)])


# ---------------------------------------------------------------------------
# Generic ODS TypeConstraint / AttrConstraint -> Essence TermConstraint
# ---------------------------------------------------------------------------

_FIXED_INT_RE = re.compile(r"^(I|SI|UI)(\d+)$")
_FIXED_FLOAT_RE = re.compile(r"^(F16|F32|F64|BF16|TF32|F80|F128)$")
_CPRED_SIGNLESS_W_RE = re.compile(r"\$_self\.isSignlessInteger\((\d+)\)")
_CPRED_SIGNED_W_RE = re.compile(r"\$_self\.isSignedInteger\((\d+)\)")
_CPRED_UNSIGNED_W_RE = re.compile(r"\$_self\.isUnsignedInteger\((\d+)\)")
_CPRED_INT_W_RE = re.compile(r"\$_self\.isInteger\((\d+)\)")
_CPRED_RANK_EQ_RE = re.compile(r"\.getRank\(\)\s*==\s*(\d+)")
_CPRED_RANK_GE_RE = re.compile(r"\.getRank\(\)\s*>=\s*(\d+)")
_CPRED_RANK_GT_RE = re.compile(r"\.getRank\(\)\s*>\s*(\d+)")
_CPRED_DIALECT_TYPE_RE = re.compile(
    r"isa<(?:(?:::)?mlir::)([A-Za-z0-9_]+)::([A-Za-z0-9_]+)>\s*\(\s*\$_self\s*\)"
)
_CPRED_SAME_ELEM_OP_RE = re.compile(
    r"^\(?\s*(?:::mlir::)?getElementTypeOrSelf\(\$_op\.get(Operand|Result)\((\d+)\)\)\s*==\s*"
    r"(?:::mlir::)?getElementTypeOrSelf\(\$_op\.get(Operand|Result)\((\d+)\)\)\s*\)?$"
)
_CPRED_NUM_OPS_GT_RE = re.compile(r"^\(?\s*\$_op\.getNum(Operands|Results)\(\)\s*>\s*(\d+)\s*\)?$")
_CPRED_OP_GET_TYPE_RE = re.compile(r"^\$_op\.get(Operand|Result)\((\d+)\)\.getType\(\)$")
_CPRED_TENSOR_SHAPE_ARM_RE = re.compile(
    r"isa<(?:(?:::)?mlir::)?TensorType>\(\$(\w+)\.getType\(\)\)\s*\?\s*"
    r"(?:(?:::)?llvm::)?cast<(?:(?:::)?mlir::)?TensorType>\(\$\1\.getType\(\)\)\.getShape\(\)"
)


def _infer_container_kind_from_tc(tc: Dict[str, Any]) -> Optional[str]:
    """Infer uniform container constructor kind (`tensor` | `memref` | `vector`) if all branches match."""
    k = tc.get("kind")
    if k in ("base", "param", "project") and tc.get("dialect") == "builtin":
        name = tc.get("name")
        if name in ("tensor", "memref", "vector"):
            return name
    if k == "anyOf":
        kinds = {_infer_container_kind_from_tc(c) for c in tc.get("constraints", [])}
        if len(kinds) == 1:
            only = next(iter(kinds))
            if only is not None:
                return only
        if kinds and kinds.issubset({"tensor", "memref", "vector"}):
            return "shaped"
    return None


def _camel_type_to_mnemonic(cpp_name: str) -> str:
    """Convert MLIR C++ dialect type class name (e.g. `StorageSpecifierType`) to snake_case mnemonic."""
    stem = cpp_name[:-4] if cpp_name.endswith("Type") and len(cpp_name) > 4 else cpp_name
    s1 = re.sub(r"(.)([A-Z][a-z]+)", r"\1_\2", stem)
    return re.sub(r"([a-z0-9])([A-Z])", r"\1_\2", s1).lower()


def _flatten_and_children(pred_rec: et.Record) -> List[et.Record]:
    """Recursively flatten nested `And[...]` and singleton `Or[p]` conjuncts."""
    out: List[et.Record] = []
    for ch in _get_def_list(pred_rec, "children"):
        if ch.is_sub_class_of("And"):
            out.extend(_flatten_and_children(ch))
        elif ch.is_sub_class_of("Or"):
            sub = _get_def_list(ch, "children")
            if len(sub) == 1:
                if sub[0].is_sub_class_of("And"):
                    out.extend(_flatten_and_children(sub[0]))
                else:
                    out.append(sub[0])
            else:
                out.append(ch)
        else:
            out.append(ch)
    return out


def _compile_pred_ast(
    pred_rec: et.Record,
    depth: int = 0,
    cpp_type_map: Optional[Dict[str, Tuple[str, str]]] = None,
    extra_core: Optional[List[Dict[str, Any]]] = None,
    fresh_ctr: Optional[List[int]] = None,
    layouts: Tuple[ElementLayout, ...] = BUILTINS,
) -> Tuple[Dict[str, Any], bool]:
    """Structurally compile a TableGen `Pred` AST (`Or`/`And`/`SubstLeaves`/`Concat`/`CPred`)
    into an Essence `TermConstraint` (plus optional `IntRel` constraints in `extra_core`).

    Returns `(tc, is_exact)`. Any unrecognized C++ predicate degrades conservatively
    to `(tc_any(), False)` so the caller attaches an explicit `OpaquePred`.
    """
    if depth > 12:
        return tc_any(), False

    def _fresh_int_var(prefix: str) -> str:
        if fresh_ctr is None:
            return f"{prefix}:0"
        idx = fresh_ctr[0]
        fresh_ctr[0] = idx + 1
        return f"{prefix}:{idx}"

    # 1. Disjunction: Or<[p1, p2, ...]>
    if pred_rec.is_sub_class_of("Or"):
        children = _get_def_list(pred_rec, "children")
        if not children:
            return tc_any(), False
        compiled = [_compile_pred_ast(ch, depth + 1, cpp_type_map, extra_core, fresh_ctr, layouts) for ch in children]
        # Tautology: Or<[true, ...]> is exact `any` (e.g., AnyType element predicate)!
        if any(c.get("kind") == "any" and ex for c, ex in compiled):
            return tc_any(), True
        tcs = [c for c, _ in compiled]
        all_exact = all(ex for _, ex in compiled)
        if any(c.get("kind") == "any" for c in tcs):
            return tc_any(), False
        return (tcs[0] if len(tcs) == 1 else tc_any_of(tcs)), all_exact

    # 2. Conjunction: And<[p1, p2, ...]> (recursively flattened)
    if pred_rec.is_sub_class_of("And"):
        children = _flatten_and_children(pred_rec)
        if not children:
            return tc_any(), True
        # Recognize container-of-element + rank + non-zero-int patterns:
        #   And<[isa<Tensor/Vector/MemRef/ValueSemantics>, hasRank/getRank, SubstLeaves/Concat(elemPred)]>
        #   And<[isSignlessInteger()/isInteger(), !isInteger(0)]>
        container_kind: Optional[str] = None
        ranked_only = False
        rank_eq: Optional[int] = None
        rank_ge: Optional[int] = None
        elem_tc: Optional[Dict[str, Any]] = None
        int_kind: Optional[str] = None  # "signless" | "any"
        nonzero_int = False
        extra_tcs: List[Dict[str, Any]] = []
        all_exact = True

        for ch in children:
            expr = _get_str(ch, "predExpr").strip()
            if "HasValueSemantics" in ch.get_name() or "ValueSemantics" in expr:
                container_kind = "value_semantics"
                continue
            if "isa<::mlir::RankedTensorType>" in expr or "isa<RankedTensorType>" in expr:
                container_kind = "tensor"
                ranked_only = True
                continue
            if "isa<::mlir::TensorType>" in expr or "isa<TensorType>" in expr:
                container_kind = "tensor"
                continue
            if "isa<::mlir::MemRefType>" in expr or "isa<MemRefType>" in expr:
                container_kind = "memref"
                ranked_only = True
                continue
            if "isa<::mlir::BaseMemRefType>" in expr or "isa<BaseMemRefType>" in expr:
                container_kind = "memref"
                continue
            if "isa<::mlir::FixedVectorType>" in expr or "isa<FixedVectorType>" in expr:
                container_kind = "fixed_vector"
                continue
            if "isa<::mlir::ScalableVectorType>" in expr or "isa<ScalableVectorType>" in expr:
                container_kind = "vector"
                all_exact = False
                continue
            if "isa<::mlir::VectorType>" in expr or "isa<VectorType>" in expr:
                container_kind = "vector"
                continue
            if "isa<::mlir::ShapedType>" in expr or "isa<ShapedType>" in expr:
                container_kind = "shaped"
                continue
            if ".hasRank()" in expr and ("ShapedType" in expr or "TensorType" in expr or "MemRefType" in expr):
                ranked_only = True
                continue
            rm_eq = _CPRED_RANK_EQ_RE.search(expr)
            if rm_eq and ("ShapedType" in expr or "TensorType" in expr or "MemRefType" in expr or "VectorType" in expr):
                ranked_only = True
                rank_eq = int(rm_eq.group(1))
                continue
            rm_ge = _CPRED_RANK_GE_RE.search(expr)
            if rm_ge and ("ShapedType" in expr or "TensorType" in expr or "MemRefType" in expr or "VectorType" in expr):
                ranked_only = True
                k = int(rm_ge.group(1))
                rank_ge = max(rank_ge, k) if rank_ge is not None else k
                continue
            rm_gt = _CPRED_RANK_GT_RE.search(expr)
            if rm_gt and ("ShapedType" in expr or "TensorType" in expr or "MemRefType" in expr or "VectorType" in expr):
                ranked_only = True
                k = int(rm_gt.group(1)) + 1
                rank_ge = max(rank_ge, k) if rank_ge is not None else k
                continue
            if "$_self.isSignlessInteger()" in expr:
                int_kind = "signless"
                continue
            if "$_self.isUnsignedInteger()" in expr:
                int_kind = "unsigned"
                continue
            if "$_self.isSignedInteger()" in expr:
                int_kind = "signed"
                continue
            if "$_self.isInteger()" in expr:
                int_kind = int_kind or "any"
                continue
            if "!" in expr and "isInteger(0)" in expr:
                nonzero_int = True
                continue
            # Element predicate wrapped in Concat / SubstLeaves
            if ch.is_sub_class_of("Concat") or ch.is_sub_class_of("SubstLeaves"):
                sub_children = _get_def_list(ch, "children")
                if sub_children:
                    e_tc, e_ex = _compile_pred_ast(sub_children[0], depth + 1, cpp_type_map, extra_core, fresh_ctr, layouts)
                    elem_tc = e_tc
                    all_exact = all_exact and e_ex
                    continue
            sub_tc, sub_ex = _compile_pred_ast(ch, depth + 1, cpp_type_map, extra_core, fresh_ctr, layouts)
            all_exact = all_exact and sub_ex
            if sub_tc.get("kind") != "any":
                extra_tcs.append(sub_tc)

        if int_kind is not None:
            sign_tc = (
                tc_eq_const(term_atom("str", value=int_kind))
                if int_kind in ("signless", "signed", "unsigned")
                else tc_any()
            )
            if nonzero_int and extra_core is not None:
                wv = _fresh_int_var("ods_w")
                extra_core.append({"kind": "intRel", "cmp": "le", "lhs": ie_const(1), "rhs": ie_var(wv)})
                int_tc = tc_param("builtin", "int", [tc_int_val(ie_var(wv)), sign_tc])
            else:
                if nonzero_int:
                    all_exact = False
                int_tc = tc_param("builtin", "int", [tc_any(), sign_tc]) if int_kind != "any" else tc_any_int()
            extra_tcs.insert(0, int_tc)
        elif nonzero_int:
            # Standalone `!isInteger(0)` without `isInteger()` (allows floats etc.) -> conservative opaque
            all_exact = False

        if container_kind is None and elem_tc is not None:
            for etc in extra_tcs:
                inferred = _infer_container_kind_from_tc(etc)
                if inferred is not None:
                    container_kind = inferred
                    break

        if container_kind is not None:
            el = elem_tc if elem_tc is not None else tc_any()
            # Build shape/dims constraint with exact rank or lower-bounded rank
            dims_tc: Optional[Dict[str, Any]] = None
            if rank_eq is not None:
                dims_tc = tc_list_of(tc_any(), ie_const(rank_eq))
            elif rank_ge is not None:
                if extra_core is not None:
                    rv = _fresh_int_var("ods_rank")
                    extra_core.append({"kind": "intRel", "cmp": "le", "lhs": ie_const(rank_ge), "rhs": ie_var(rv)})
                    dims_tc = tc_list_of(tc_any(), ie_var(rv))
                else:
                    all_exact = False
            shape_tc = tc_param("builtin", "shape", [dims_tc]) if dims_tc is not None else (
                tc_base("builtin", "shape") if ranked_only else tc_any()
            )
            vec_dims_tc = dims_tc if dims_tc is not None else tc_any()

            guards = {"shape": shape_tc, "dims": vec_dims_tc}
            if container_kind in ("value_semantics", "shaped"):
                selected = [c for c in layouts if container_kind == "shaped" or c.value_semantics]
                if ranked_only and any(not {"dims", "shape"}.intersection(c.fields) for c in selected):
                    all_exact = False
                base_tc = tc_any_of([c.project(el, **guards) for c in selected])
            else:
                if container_kind == "fixed_vector":
                    guards["scalable"] = tc_list_of(tc_eq_const(term_atom("bool", value=False)))
                    container_kind = "vector"
                layout = next(c for c in BUILTINS if c.name == container_kind)
                base_tc = layout.project(el, **guards)
            if not extra_tcs:
                return base_tc, all_exact
            return tc_all_of([base_tc, *extra_tcs]), all_exact

        if not extra_tcs:
            return tc_any(), all_exact
        return (extra_tcs[0] if len(extra_tcs) == 1 else tc_all_of(extra_tcs)), all_exact

    # 3. Transparent wrapper: SubstLeaves / Concat
    if pred_rec.is_sub_class_of("SubstLeaves") or pred_rec.is_sub_class_of("Concat"):
        sub_children = _get_def_list(pred_rec, "children")
        if sub_children:
            return _compile_pred_ast(sub_children[0], depth + 1, cpp_type_map, extra_core, fresh_ctr, layouts)
        return tc_any(), False

    # 4. Leaf CPred
    expr = _get_str(pred_rec, "predExpr").strip()
    while expr.startswith("(") and expr.endswith(")"):
        inner = expr[1:-1].strip()
        depth_bal = 0
        balanced = True
        for ch_c in inner:
            if ch_c == "(":
                depth_bal += 1
            elif ch_c == ")":
                depth_bal -= 1
                if depth_bal < 0:
                    balanced = False
                    break
        if balanced and depth_bal == 0:
            expr = inner
        else:
            break
    if not expr or expr == "true":
        return tc_any(), True
    if "!" in expr and "isInteger(0)" in expr:
        # Standalone non-zero bitwidth refinement: keep exact=False so OpaquePred captures w != 0
        return tc_any(), False
    if "$_self.isSignlessIntOrIndex()" in expr:
        return tc_any_of([tc_signless_int(), tc_index()]), True
    m = _CPRED_SIGNLESS_W_RE.search(expr)
    if m:
        return tc_eq_const(term_int(int(m.group(1)), "signless")), True
    m = _CPRED_SIGNED_W_RE.search(expr)
    if m:
        return tc_eq_const(term_int(int(m.group(1)), "signed")), True
    m = _CPRED_UNSIGNED_W_RE.search(expr)
    if m:
        return tc_eq_const(term_int(int(m.group(1)), "unsigned")), True
    if "$_self.isSignlessInteger()" in expr:
        return tc_signless_int(), True
    if "$_self.isUnsignedInteger()" in expr:
        return tc_param("builtin", "int", [tc_any(), tc_eq_const(term_atom("str", value="unsigned"))]), True
    if "$_self.isSignedInteger()" in expr:
        return tc_param("builtin", "int", [tc_any(), tc_eq_const(term_atom("str", value="signed"))]), True
    if "$_self.isInteger()" in expr:
        return tc_any_int(), True
    if "$_self.isF16()" in expr:
        return tc_eq_const(term_float("f16", 16)), True
    if "$_self.isBF16()" in expr:
        return tc_eq_const(term_float("bf16", 16)), True
    if "$_self.isF32()" in expr:
        return tc_eq_const(term_float("f32", 32)), True
    if "$_self.isF64()" in expr:
        return tc_eq_const(term_float("f64", 64)), True
    if "isa<::mlir::FloatType>" in expr or "isa<FloatType>" in expr:
        return tc_any_float(), True
    if "isa<::mlir::IndexType>" in expr or "isa<IndexType>" in expr:
        return tc_index(), True
    if "isa<::mlir::NoneType>" in expr or "isa<NoneType>" in expr:
        return tc_eq_const(term_ctor("builtin", "none", [])), True
    if "isa<::mlir::TupleType>" in expr or "isa<TupleType>" in expr:
        return tc_base("builtin", "tuple"), True
    if "isa<::mlir::FunctionType>" in expr or "isa<FunctionType>" in expr:
        return tc_base("builtin", "fn"), True
    if "isa<::mlir::ComplexType>" in expr or "isa<ComplexType>" in expr:
        return tc_base("builtin", "complex"), True
    if "isa<::mlir::RankedTensorType>" in expr or "isa<RankedTensorType>" in expr:
        return tc_tensor_of(tc_any(), ranked=True), True
    if "isa<::mlir::UnrankedTensorType>" in expr or "isa<UnrankedTensorType>" in expr:
        return tc_param("builtin", "tensor", [tc_base("builtin", "unranked"), tc_any(), tc_any()]), True
    if "isa<::mlir::TensorType>" in expr or "isa<TensorType>" in expr:
        return tc_base("builtin", "tensor"), True
    if "isa<::mlir::MemRefType>" in expr or "isa<MemRefType>" in expr:
        return tc_memref_of(tc_any(), ranked=True), True
    if "isa<::mlir::UnrankedMemRefType>" in expr or "isa<UnrankedMemRefType>" in expr:
        return tc_param("builtin", "memref", [tc_base("builtin", "unranked"), tc_any(), tc_any(), tc_any()]), True
    if "isa<::mlir::BaseMemRefType>" in expr or "isa<BaseMemRefType>" in expr:
        return tc_base("builtin", "memref"), True
    if "isa<::mlir::FixedVectorType>" in expr or "isa<FixedVectorType>" in expr:
        return tc_param("builtin", "vector", [tc_any(), tc_list_of(tc_eq_const(term_atom("bool", value=False))), tc_any()]), True
    if "isa<::mlir::ScalableVectorType>" in expr or "isa<ScalableVectorType>" in expr:
        return tc_base("builtin", "vector"), False
    if "isa<::mlir::VectorType>" in expr or "isa<VectorType>" in expr:
        return tc_base("builtin", "vector"), True
    if "isa<::mlir::ShapedType>" in expr or "isa<ShapedType>" in expr:
        return tc_any_of([tc_base("builtin", "tensor"), tc_base("builtin", "memref"), tc_base("builtin", "vector")]), True
    # Generic MLIR concrete DialectType / TypeDef check: `isa<::mlir::<dialect>::<Name>Type>($_self)`
    # ONLY match concrete TypeDefs verified in `cpp_type_map` (never guess abstract C++ base classes
    # like `quant::QuantizedType` or open `TypeInterface`s like `BufferLikeType`!).
    dm = _CPRED_DIALECT_TYPE_RE.search(expr)
    if dm:
        ns, cls = dm.group(1), dm.group(2)
        if cpp_type_map and f"{ns}::{cls}" in cpp_type_map:
            dname, mn = cpp_type_map[f"{ns}::{cls}"]
            return tc_base(dname, mn), True
    return tc_any(), False


def translate_type_constraint(
    tc: et.TypeConstraint,
    cpp_type_map: Optional[Dict[str, Tuple[str, str]]] = None,
    extra_core: Optional[List[Dict[str, Any]]] = None,
    fresh_ctr: Optional[List[int]] = None,
    layouts: Tuple[ElementLayout, ...] = BUILTINS,
) -> Tuple[Dict[str, Any], bool]:
    """Translate any MLIR ODS TypeConstraint structurally into an Essence TermConstraint.

    Uses the underlying TableGen `Pred` AST (`Or`/`And`/`SubstLeaves`/`Concat`/`CPred`),
    making translation resilient to upstream LLVM def-name changes and custom dialects.
    Returns `(term_constraint, is_exact)`.
    """
    def_name = tc.get_def_name()

    if def_name in ("AnyType", "AnyTypeOf"):
        return tc_any(), True

    m = _FIXED_INT_RE.match(def_name)
    if m:
        prefix, bits = m.group(1), int(m.group(2))
        sign = {"I": "signless", "SI": "signed", "UI": "unsigned"}[prefix]
        return tc_eq_const(term_int(bits, sign)), True

    if _FIXED_FLOAT_RE.match(def_name):
        width = int(re.findall(r"\d+", def_name)[0])
        return tc_eq_const(term_float(def_name.lower(), width)), True

    # Structural compilation of the TableGen `predicate` AST
    rec = tc.get_def()
    pred_rv = rec.get_value("predicate")
    if pred_rv is not None and isinstance(pred_rv.get_value(), et.DefInit):
        compiled_tc, is_exact = _compile_pred_ast(
            pred_rv.get_value().get_def(), 0, cpp_type_map, extra_core, fresh_ctr, layouts
        )
        if compiled_tc.get("kind") != "any":
            return compiled_tc, is_exact

    # Conservative fallback if predicate was unparsed
    summary = (tc.get_summary() or "").lower()
    if "ranked tensor" in summary:
        return tc_tensor_of(tc_any(), ranked=True), False
    if "tensor" in summary:
        return tc_base("builtin", "tensor"), False
    if "memref" in summary:
        return tc_base("builtin", "memref"), False
    if "vector" in summary:
        return tc_base("builtin", "vector"), False
    return tc_any(), False


_FIXED_INT_ATTR_RE = re.compile(r"^(I|SI|UI)(\d+)Attr$")


def translate_attr_constraint(
    attr: et.Attribute,
    extra_core: Optional[List[Dict[str, Any]]] = None,
    fresh_ctr: Optional[List[int]] = None,
) -> Tuple[Dict[str, Any], bool]:
    """Translate an MLIR ODS Attribute constraint into `(TermConstraint, is_exact)`.
    Never silently drop a non-trivial attribute constraint: any constraint other than
    structurally compiled exact builtin attributes returns `is_exact = False`,
    so the caller emits an explicit argument-bound `OpaquePred`."""
    cur = attr
    # Safely unwrap OptionalAttr / DefaultValuedAttr (never unwrap ConfinedAttr)
    for _ in range(4):
        rec = cur.get_def()
        if rec.is_sub_class_of("ConfinedAttr"):
            break
        if rec.is_sub_class_of("OptionalAttr") or rec.is_sub_class_of("DefaultValuedAttr") or rec.is_sub_class_of("DefaultValuedOptionalAttr"):
            base_rv = rec.get_value("baseAttr")
            if base_rv is not None and isinstance(base_rv.get_value(), et.DefInit):
                cur = et.Attribute(base_rv.get_value().get_def())
                continue
        break

    def_name = cur.get_def_name()
    if def_name == "AnyAttr":
        return tc_any(), True
    if def_name == "UnitAttr":
        return tc_eq_const(term_atom("unit")), True
    if def_name == "BoolAttr":
        return tc_any_of([
            tc_eq_const(term_atom("bool", value=True)),
            tc_eq_const(term_atom("bool", value=False)),
        ]), True
    if def_name == "BoolArrayAttr":
        return tc_list_of(tc_any_of([
            tc_eq_const(term_atom("bool", value=True)),
            tc_eq_const(term_atom("bool", value=False)),
        ])), True
    if def_name == "IndexAttr" and fresh_ctr is not None:
        fresh_ctr[0] += 1
        iv = f"ods_attr_i_{fresh_ctr[0]}"
        return tc_int_val(ie_var(iv)), True
    m = _FIXED_INT_ATTR_RE.match(def_name)
    if m and extra_core is not None and fresh_ctr is not None:
        prefix, bits = m.group(1), int(m.group(2))
        if bits <= 64:
            fresh_ctr[0] += 1
            iv = f"ods_attr_i_{fresh_ctr[0]}"
            if prefix == "UI":
                lo, hi = 0, (1 << bits) - 1
            elif prefix == "SI":
                lo, hi = -(1 << (bits - 1)), (1 << (bits - 1)) - 1
            else:
                # Signless integer attr accepts both signed and unsigned bit-patterns in MLIR
                lo, hi = -(1 << (bits - 1)), (1 << bits) - 1
            extra_core.append({"kind": "intRel", "cmp": "le", "lhs": ie_const(lo), "rhs": ie_var(iv)})
            extra_core.append({"kind": "intRel", "cmp": "le", "lhs": ie_var(iv), "rhs": ie_const(hi)})
            return tc_int_val(ie_var(iv)), True
    return tc_any(), False


# ---------------------------------------------------------------------------
# Extract per-operand / per-result ODS SideEffect decorators (MemRead/Write/Alloc/Free)
# ---------------------------------------------------------------------------

_EFFECT_MAP = {
    "::mlir::MemoryEffects::Read": "read",
    "::mlir::MemoryEffects::Write": "write",
    "::mlir::MemoryEffects::Allocate": "alloc",
    "::mlir::MemoryEffects::Free": "free",
}


def _extract_dag_slot_effects(
    op: et.Operator,
    rec: et.Record,
    field: str,
    is_operand: bool,
) -> List[Dict[str, Any]]:
    """Inspect `arguments` or `results` TableGen DAG for `Arg`/`Res` effect decorators."""
    rv = rec.get_value(field)
    if rv is None or not isinstance(rv.get_value(), et.DagInit):
        return []
    dag: et.DagInit = rv.get_value()

    # Map argument/result name -> operand/result slot index
    if is_operand:
        slot_by_name = {op.get_operand(i).name: i for i in range(op.get_num_operands())}
    else:
        slot_by_name = {op.get_result(i).name: i for i in range(op.get_num_results())}

    effects: List[Dict[str, Any]] = []
    op_idx_counter = 0
    for i in range(dag.get_num_args()):
        arg = dag.get_arg(i)
        arg_name = dag.get_arg_name_str(i)
        if not isinstance(arg, et.DefInit):
            continue
        d = arg.get_def()
        is_attr_arg = d.is_sub_class_of("Attr") or d.is_sub_class_of("Property")
        if is_operand and is_attr_arg:
            continue
        slot_idx = slot_by_name.get(arg_name, op_idx_counter)
        op_idx_counter += 1
        for dec in _get_def_list(d, "decorators"):
            eff_cpp = _get_str(dec, "effect")
            kind = _EFFECT_MAP.get(eff_cpp)
            if kind is None:
                continue
            res_rv = dec.get_value("resource")
            resource = "DefaultResource"
            if res_rv is not None and isinstance(res_rv.get_value(), et.DefInit):
                resource = res_rv.get_value().get_def().get_name()
            target = (
                {"kind": "operandSlot", "index": slot_idx}
                if is_operand
                else {"kind": "resultSlot", "index": slot_idx}
            )
            effects.append({"kind": kind, "resource": resource, "target": target})
    return effects


# ---------------------------------------------------------------------------
# Main generic Operator -> Essence OpSchema JSON translator
# ---------------------------------------------------------------------------

# Explicitly audited MLIR ODS traits/interfaces that carry NO static IR
# verification semantics (pure assembly formatting, pass-query interfaces,
# codegen/builder adaptors, or empty marker tags in MLIR C++).
# Any trait NOT modeled into Mechanisms/Core and NOT in this audited set
# MUST emit an explicit argument-bound `ods.trait:...` OpaquePred so that
# no ODS trait constraint is ever silently dropped.
_NON_VERIFYING_ODS_TRAITS: Set[str] = {
    # Assembly printing/parsing helper
    "OpAsmOpInterface::Trait",
    # Pure optimization / pass-query interfaces (no static verifier)
    "VectorUnrollOpInterface::Trait",
    "TilingInterface::Trait",
    "MaskableOpInterface::Trait",
    "MaskingOpInterface::Trait",
    "AggregatedOpInterface::Trait",
    "PromotableMemOpInterface::Trait",
    "PromotableAllocationOpInterface::Trait",
    "DestructurableAccessorOpInterface::Trait",
    "DestructurableAllocationOpInterface::Trait",
    "MemorySpaceCastConsumerOpInterface::Trait",
    "InferIntRangeInterface::Trait",
    "InferStridedMetadataOpInterface::Trait",
    "AlignmentAttrOpInterface::Trait",
    "ArithFastMathInterface::Trait",
    "ArithIntegerOverflowFlagsInterface::Trait",
    "ArithRoundingModeInterface::Trait",
    "QueryProfileInterface::Trait",
    "QueryExtensionInterface::Trait",
    "StageWithSortSparseOp::Trait",
    "AffineMapAccessInterface::Trait",
    "PatternDescriptorOpInterface::Trait",
    "ConversionPatternDescriptorOpInterface::Trait",
    "MatchOpInterface::Trait",
    "TosaOp::Trait",
    # Empty C++ marker / builder-adaptor traits (no verifyTrait in MLIR C++)
    "Scalarizable",
    "Vectorizable",
    "Tensorizable",
    "MemRefsNormalizable",
    "AutomaticAllocationScope",
    "AffineScope",
    "InferShapedTypeOpAdaptor",
    "InferTensorType",
}

_MODELED_IFACE_VERIFIERS: Set[str] = {
    "Symbol", "SymbolTable", "IsolatedFromAbove", "InferTypeOpInterface",
    "ConditionallySpeculatable", "MemoryEffectOpInterface",
    "RegionBranchOpInterface", "RegionBranchTerminatorOpInterface",
}


def _normalize_trait_name(tname: str) -> str:
    for pfx in ("::mlir::OpTrait::", "mlir::OpTrait::", "::mlir::", "mlir::"):
        if tname.startswith(pfx):
            return tname[len(pfx):]
    return tname


def _parse_has_parent_ops(trait_name: str) -> List[str]:
    m = re.search(r"Has(?:Parent|Ancestor)<(.+)>::Impl", trait_name)
    if not m:
        return []
    return [p.strip() for p in m.group(1).split(",") if p.strip()]


def _resolve_cpp_op_refs(
    refs: Optional[List[str]],
    own_dialect: str,
    cpp_map: Dict[str, str],
    dialect_cpp_map: Dict[Tuple[str, str], str],
) -> Optional[List[str]]:
    """Resolve TableGen C++ class names (e.g. `IfOp`, `::mlir::tensor::GenerateOp`)
    to canonical MLIR `dialect.op` names using the loaded TableGen Operator records."""
    if not refs:
        return refs
    out: List[str] = []
    for r in refs:
        norm = r.strip()
        if "." in norm and "::" not in norm:
            out.append(norm)
        elif norm in cpp_map:
            out.append(cpp_map[norm])
        elif norm.lstrip(":") in cpp_map:
            out.append(cpp_map[norm.lstrip(":")])
        elif (own_dialect, norm) in dialect_cpp_map:
            out.append(dialect_cpp_map[(own_dialect, norm)])
        else:
            # Strip namespace prefix if present (e.g. mlir::scf::IfOp -> (scf, IfOp))
            parts = [p for p in norm.split("::") if p]
            if len(parts) >= 2 and (parts[-2], parts[-1]) in dialect_cpp_map:
                out.append(dialect_cpp_map[(parts[-2], parts[-1])])
            elif len(parts) >= 1 and (own_dialect, parts[-1]) in dialect_cpp_map:
                out.append(dialect_cpp_map[(own_dialect, parts[-1])])
            else:
                out.append(norm)
    return out


def _parse_implicit_terminator(trait_name: str) -> Optional[str]:
    m = re.search(r"SingleBlockImplicitTerminator<(.+)>::Impl", trait_name)
    return m.group(1).strip() if m else None


_SLOT_GROUPS = ("operands", "results", "properties", "regions", "successors")


def _source_slots(rec: et.Record) -> Dict[str, list]:
    """Read the raw DAGs independently of Operator's projected slot lists."""
    slots = {k: [] for k in _SLOT_GROUPS}
    for field, group, stem, variadic in (
        ("arguments", "operands", "arg", "Variadic"), ("results", "results", "res", "Variadic"),
        ("regions", "regions", "region", "VariadicRegion"), ("successors", "successors", "succ", "VariadicSuccessor"),
    ):
        dag = rec.get_value(field).get_value()
        for i in range(dag.get_num_args()):
            name = dag.get_arg_name_str(i)
            d = dag.get_arg(i).get_def()
            if d.is_sub_class_of("OpVariable"):
                d = d.get_value("constraint").get_value().get_def()
            if field == "arguments" and (d.is_sub_class_of("Attr") or d.is_sub_class_of("Property")):
                required = not (_get_bit(d, "isOptional") or _get_str(d, "defaultValue"))
                slots["properties"].append(dict(name=name, required=required, termVar=f"prop:{name}"))
                continue
            name = name or f"{stem}{len(slots[group])}"
            mode = "optional" if d.is_sub_class_of("Optional") else "single"
            if d.is_sub_class_of(variadic):
                mode = "variadic"
            slot = dict(name=name, variadicity=mode)
            if group == "regions":
                slot.update(entryArgRange=f"reg_entry:{name}", yieldedRange=f"reg_yield:{name}")
            elif group == "successors":
                slot.update(argRange=f"succ:{name}")
            else:
                side = "in" if group == "operands" else "out"
                slot.update(rangeVar=f"{side}_r:{name}", elemVar=f"{side}:{name}" if mode == "single" else None)
            slots[group].append(slot)
    return slots


def _opaque_key(pred: Dict[str, Any]) -> str:
    return json.dumps([pred.get("id"), *(pred.get(k, []) for k in ("termDeps", "intDeps", "rangeDeps"))],
                      separators=(",", ":"))


def operator_to_essence_schema(
    rec: et.Record,
    cpp_type_map: Optional[Dict[str, Tuple[str, str]]] = None,
    layouts: Tuple[ElementLayout, ...] = BUILTINS,
) -> Dict[str, Any]:
    """Translate any MLIR TableGen `Op` Record into an Essence `OpSchema` JSON dict."""
    op = et.Operator(rec)
    full_name = op.get_operation_name()
    if "." in full_name:
        dialect, op_name = full_name.split(".", 1)
    else:
        dialect, op_name = "", full_name

    core: List[Dict[str, Any]] = []
    opaques: List[Dict[str, Any]] = []
    fresh_ctr: List[int] = [0]

    # Translation coverage counts supplement the independent DAG inventory.
    src_inexact_type_constraints = 0
    src_inexact_attr_constraints = 0
    src_traits_total = 0
    traits_modeled = 0
    traits_non_verifying = 0
    traits_opaque = 0
    traits_deferred_iface_verifier = 0
    src_verifiers_total = 0
    has_unknown_mem_effect = False

    # 1. Operands & Results
    operands: List[Dict[str, Any]] = []
    results: List[Dict[str, Any]] = []
    slot_elem_var: Dict[str, str] = {}
    slot_range_var: Dict[str, str] = {}
    all_term_vars: List[str] = []
    all_range_vars: List[str] = []

    for i in range(op.get_num_operands()):
        o = op.get_operand(i)
        sname = o.name or f"arg{i}"
        variadicity = "variadic" if o.is_variadic() else ("optional" if o.is_optional() else "single")
        rvar = f"in_r:{sname}"
        evar = f"in:{sname}" if variadicity == "single" else None
        operands.append({
            "name": sname,
            "variadicity": variadicity,
            "rangeVar": rvar,
            "elemVar": evar,
        })
        slot_range_var[sname] = rvar
        all_range_vars.append(rvar)
        tc, is_exact = translate_type_constraint(o.constraint, cpp_type_map, core, fresh_ctr, layouts)
        if not is_exact:
            src_inexact_type_constraints += 1
        if evar is not None:
            slot_elem_var[sname] = evar
            all_term_vars.append(evar)
            if tc.get("kind") != "any":
                core.append({"kind": "termSat", "var": evar, "constraint": tc})
            if not is_exact:
                opaques.append({
                    "id": f"ods.type:{full_name}.in.{sname}:{o.constraint.get_def_name()}",
                    "termDeps": [evar],
                    "intDeps": [],
                    "rangeDeps": [],
                })
        else:
            if tc.get("kind") != "any":
                core.append({
                    "kind": "rangeSat",
                    "var": rvar,
                    "constraint": {"kind": "rangeOf", "constraint": tc},
                })
            if not is_exact:
                opaques.append({
                    "id": f"ods.type:{full_name}.in.{sname}:{o.constraint.get_def_name()}",
                    "termDeps": [],
                    "intDeps": [],
                    "rangeDeps": [rvar],
                })

    for i in range(op.get_num_results()):
        r = op.get_result(i)
        sname = r.name or f"res{i}"
        variadicity = "variadic" if r.is_variadic() else ("optional" if r.is_optional() else "single")
        rvar = f"out_r:{sname}"
        evar = f"out:{sname}" if variadicity == "single" else None
        results.append({
            "name": sname,
            "variadicity": variadicity,
            "rangeVar": rvar,
            "elemVar": evar,
        })
        slot_range_var[sname] = rvar
        all_range_vars.append(rvar)
        tc, is_exact = translate_type_constraint(r.constraint, cpp_type_map, core, fresh_ctr, layouts)
        if not is_exact:
            src_inexact_type_constraints += 1
        if evar is not None:
            slot_elem_var[sname] = evar
            all_term_vars.append(evar)
            if tc.get("kind") != "any":
                core.append({"kind": "termSat", "var": evar, "constraint": tc})
            if not is_exact:
                opaques.append({
                    "id": f"ods.type:{full_name}.out.{sname}:{r.constraint.get_def_name()}",
                    "termDeps": [evar],
                    "intDeps": [],
                    "rangeDeps": [],
                })
        else:
            if tc.get("kind") != "any":
                core.append({
                    "kind": "rangeSat",
                    "var": rvar,
                    "constraint": {"kind": "rangeOf", "constraint": tc},
                })
            if not is_exact:
                opaques.append({
                    "id": f"ods.type:{full_name}.out.{sname}:{r.constraint.get_def_name()}",
                    "termDeps": [],
                    "intDeps": [],
                    "rangeDeps": [rvar],
                })

    # 2. Properties / Semantic Attributes
    properties: List[Dict[str, Any]] = []
    sym_ref_prop_names: List[str] = []
    fn_type_prop_var: Optional[str] = None
    sym_name_prop_var: Optional[str] = None

    # Operator keeps attributes and native properties in separate arrays.
    # Walk its argument mapping to preserve their original interleaving.
    for i in range(op.get_num_args()):
        arg = op.get_arg_to_operand_attr_or_prop(i)
        if arg.kind() == arg.Kind.Operand:
            continue
        idx = arg.operand_or_attribute_index()
        native = arg.kind() == arg.Kind.Property
        if native:
            prop = op.get_property(idx)
            aname, attr = prop.name, prop.prop
            tag, definition = "ods.property", attr.get_property_def_name()
            atc, attr_exact = tc_any(), False
        else:
            na = op.get_attribute(idx)
            aname, attr = na.name, na.attr
            tag, definition = "ods.attr", attr.get_def_name()
            atc, attr_exact = translate_attr_constraint(attr, core, fresh_ctr)
        default = attr.get_default_value() if attr.has_default_value() else ""
        pvar = f"prop:{aname}"
        properties.append({
            "name": aname,
            "required": not (default or (not native and attr.is_optional())),
            "defaultVal": None,
            "termVar": pvar,
        })
        slot_elem_var[aname] = pvar
        all_term_vars.append(pvar)
        if atc.get("kind") != "any":
            core.append({"kind": "termSat", "var": pvar, "constraint": atc})
        # A C++ default expression is evidence to retain, not a literal MLIR term.
        if not attr_exact or default:
            src_inexact_attr_constraints += 1
            suffix = f":default={default}" if default else ""
            opaques.append({
                "id": f"{tag}:{full_name}:{aname}:{definition}{suffix}",
                "termDeps": [pvar],
                "intDeps": [],
                "rangeDeps": [],
            })
        if native:
            continue
        if attr.is_symbol_ref_attr() or attr.get_def_name() in ("FlatSymbolRefAttr", "SymbolRefAttr"):
            sym_ref_prop_names.append(aname)
        if aname == "function_type" or (attr.is_type_attr() and "function" in (attr.get_summary() or "").lower()):
            fn_type_prop_var = pvar
        if aname == "sym_name" or attr.get_def_name() == "SymbolNameAttr":
            sym_name_prop_var = pvar

    # 3. Traits & Interfaces -> Mechanism Families
    placement = {
        "hasParent": None,
        "hasAncestor": None,
        "isTerminator": False,
        "returnLike": False,
        "noTerminator": False,
        "isolatedFromAbove": False,
    }
    flow = {
        "isRegionBranchTerminator": False,
        "regionBranches": [],
        "invocationBounds": [],
    }
    symbol = {
        "isSymbolTable": False,
        "symbolDef": None,
        "symbolNameVar": None,
        "symbolUses": [],
        "callable": None,
    }
    segment = {
        "attrSizedOperandSegments": False,
        "attrSizedResultSegments": False,
        "attrSizedRegionSegments": False,
        "attrSizedSuccessorSegments": False,
        "nestedOperandSegments": any(op.get_operand(i).is_variadic_of_variadic() for i in range(op.get_num_operands())),
        "sameVariadicOperandSize": False,
        "sameVariadicResultSize": False,
    }
    algebraic = {
        "sameOperandsAndResultType": False,
        "inferableResultSlots": [],
        "commutative": False,
        "idempotent": False,
        "constantLike": False,
    }
    interfaces = {
        "models": [],
        "isDestinationStyle": False,
        "isBufferizable": False,
        "isViewLike": False,
        "isOffsetSizeStride": False,
        "isLoopLike": False,
        "isBranchOp": False,
        "isInferShapedType": False,
        "isValueBounds": False,
        "isDataLayout": False,
    }

    has_only_graph_region = False
    single_block = False
    implicit_terminator: Optional[str] = None
    has_no_mem_effect = False
    has_recursive_mem_effects = False
    has_mem_effect_iface = False
    has_always_spec = False
    has_recursive_spec = False
    has_cond_spec = False
    has_view_like = False
    has_dps_iface = False
    has_region_branch_iface = False
    successor_type_equality = False
    has_infer_type_iface = False
    op_level_effects: List[Dict[str, Any]] = []
    pred_idx = 0

    def _emit_same_elem_type(evars: List[str], tag: str) -> None:
        if len(evars) < 2:
            return
        el_var = f"elem:{tag}"
        # Scalar terms bind themselves. Every shaped arm binds the same element witness.
        el_tc = tc_any_of([
            tc_var(el_var, tc_any_int()),
            tc_var(el_var, tc_any_float()),
            tc_var(el_var, tc_index()),
            tc_var(el_var, tc_param("builtin", "complex", [tc_any()])),
            *(layout.project(tc_var(el_var)) for layout in layouts),
        ])
        for ev in evars:
            core.append({"kind": "termSat", "var": ev, "constraint": el_tc})

    def _emit_same_shape(evars: List[str], tag: str) -> None:
        if len(evars) < 2:
            return
        dims_var = f"dims:{tag}"
        shp_tc = tc_any_of([
            tc_param("builtin", "tensor", [tc_param("builtin", "shape", [tc_var(dims_var)]), tc_any(), tc_any()]),
            tc_param("builtin", "memref", [tc_param("builtin", "shape", [tc_var(dims_var)]), tc_any(), tc_any(), tc_any()]),
            tc_param("builtin", "vector", [tc_var(dims_var), tc_any(), tc_any()]),
        ])
        for ev in evars:
            core.append({"kind": "termSat", "var": ev, "constraint": shp_tc})

    def _emit_same_rank(evars: List[str], tag: str) -> None:
        if len(evars) < 2:
            return
        rk_var = f"rank:{tag}"
        rk_dims = tc_list_of(tc_any(), ie_var(rk_var))
        rk_tc = tc_any_of([
            tc_param("builtin", "tensor", [tc_param("builtin", "shape", [rk_dims]), tc_any(), tc_any()]),
            tc_param("builtin", "memref", [tc_param("builtin", "shape", [rk_dims]), tc_any(), tc_any(), tc_any()]),
            tc_param("builtin", "vector", [rk_dims, tc_any(), tc_any()]),
        ])
        for ev in evars:
            core.append({"kind": "termSat", "var": ev, "constraint": rk_tc})

    # Pre-scan whether SameOperandsAndResultShape is present (used to certify exactness of TensorType::getShape() preds)
    has_same_shape_trait = any(
        _normalize_trait_name(_get_str(tr, "trait") or tr.get_name()) == "SameOperandsAndResultShape"
        for raw_tr in _get_def_list(rec, "traits")
        for tr in _flatten_traits(raw_tr)
    )
    seen_iface_verifiers: Set[str] = set()
    seen_unmodeled_traits: Set[str] = set()

    for raw_tr in _get_def_list(rec, "traits"):
        for tr in _flatten_traits(raw_tr):
            src_traits_total += 1
            tname = _normalize_trait_name(_get_str(tr, "trait") or tr.get_name())
            if tr.is_sub_class_of("OpInterfaceTrait"):
                cls = _get_str(tr, "cppInterfaceName")
                trait = _get_str(tr, "trait")
                if not cls and trait.endswith("::Trait"):
                    cls = trait.removesuffix("::Trait")
                if cls:
                    ns = _get_str(tr, "cppNamespace").strip(":")
                    identity = cls.lstrip(":") if cls.startswith("::") or not ns else f"{ns}::{cls}"
                    methods = [name for m in _get_def_list(tr, "methods") if (name := _get_str(m, "name"))]
                    model = dict(id=identity, methods=methods)
                    if model not in interfaces["models"]:
                        interfaces["models"].append(model)

            # MemoryEffects trait (includes NoMemoryEffect with empty effects list)
            if tr.is_sub_class_of("MemoryEffects"):
                eff_recs = _get_def_list(tr, "effects")
                if not eff_recs:
                    has_no_mem_effect = True
                    traits_modeled += 1
                else:
                    unmodeled_eff = False
                    for er in eff_recs:
                        raw_eff = _get_str(er, "effect")
                        kind = _EFFECT_MAP.get(raw_eff)
                        if kind:
                            op_level_effects.append({
                                "kind": kind,
                                "resource": "DefaultResource",
                                "target": {"kind": "global"},
                            })
                        else:
                            unmodeled_eff = True
                            has_unknown_mem_effect = True
                            opaques.append({
                                "id": f"ods.effect:{full_name}:{raw_eff or er.get_name()}",
                                "termDeps": list(all_term_vars),
                                "intDeps": [],
                                "rangeDeps": list(all_range_vars),
                            })
                    if unmodeled_eff:
                        traits_opaque += 1
                    else:
                        traits_modeled += 1
                continue

            # PredOpTrait: AllTypesMatch / AllElementTypesMatch / AllShapesMatch / AllRanksMatch / TypesMatchWith / generic PredOpTrait
            if tr.is_sub_class_of("PredOpTrait"):
                pred_idx += 1
                if tr.is_sub_class_of("AllTypesMatch"):
                    vals = _get_str_list(tr, "values")
                    # Only equate SSA port type vars (and TypeAttr props); TypedAttr payload != Type!
                    evars = [
                        slot_elem_var[v]
                        for v in vals
                        if v in slot_elem_var and not slot_elem_var[v].startswith("prop:")
                    ]
                    if len(evars) >= 2:
                        for other in evars[1:]:
                            core.append({"kind": "termEq", "lhs": evars[0], "rhs": other})
                        if len(evars) == len(vals):
                            traits_modeled += 1
                            continue
                    # Fall through to OpaquePred if a TypedAttr property participated in AllTypesMatch
                if tr.is_sub_class_of("AllElementTypesMatch"):
                    vals = _get_str_list(tr, "values")
                    evars = [
                        slot_elem_var[v]
                        for v in vals
                        if v in slot_elem_var and not slot_elem_var[v].startswith("prop:")
                    ]
                    if len(evars) == len(vals) and len(evars) >= 2:
                        _emit_same_elem_type(evars, f"pred_{pred_idx}")
                        traits_modeled += 1
                        continue
                if tr.is_sub_class_of("AllShapesMatch"):
                    vals = _get_str_list(tr, "values")
                    evars = [
                        slot_elem_var[v]
                        for v in vals
                        if v in slot_elem_var and not slot_elem_var[v].startswith("prop:")
                    ]
                    if len(evars) == len(vals) and len(evars) >= 2:
                        _emit_same_shape(evars, f"pred_{pred_idx}")
                        traits_modeled += 1
                        continue
                if tr.is_sub_class_of("AllRanksMatch"):
                    vals = _get_str_list(tr, "values")
                    evars = [
                        slot_elem_var[v]
                        for v in vals
                        if v in slot_elem_var and not slot_elem_var[v].startswith("prop:")
                    ]
                    if len(evars) == len(vals) and len(evars) >= 2:
                        _emit_same_rank(evars, f"pred_{pred_idx}")
                        traits_modeled += 1
                        continue
                if tr.is_sub_class_of("TypesMatchWith"):
                    lhs_name = _get_str(tr, "lhs")
                    rhs_name = _get_str(tr, "rhs")
                    xform = _get_str(tr, "transformer").strip()
                    lhs_var = slot_elem_var.get(lhs_name)
                    rhs_var = slot_elem_var.get(rhs_name)
                    if lhs_var and rhs_var:
                        if xform in ("$_self", ""):
                            core.append({"kind": "termEq", "lhs": lhs_var, "rhs": rhs_var})
                            traits_modeled += 1
                            continue
                        if ".getElementType()" in xform:
                            if "MemRefType" in xform:
                                core.append({
                                    "kind": "termSat",
                                    "var": lhs_var,
                                    "constraint": tc_memref_of(tc_var(rhs_var), ranked=False),
                                })
                                traits_modeled += 1
                                continue
                            if "TensorType" in xform or "RankedTensorType" in xform:
                                core.append({
                                    "kind": "termSat",
                                    "var": lhs_var,
                                    "constraint": tc_tensor_of(tc_var(rhs_var), ranked=False),
                                })
                                traits_modeled += 1
                                continue
                            if "ShapedType" in xform:
                                core.append({
                                    "kind": "termSat",
                                    "var": lhs_var,
                                    "constraint": tc_any_of([c.project(tc_var(rhs_var)) for c in layouts]),
                                })
                                traits_modeled += 1
                                continue
                            if "ComplexType" in xform:
                                core.append({
                                    "kind": "termSat",
                                    "var": lhs_var,
                                    "constraint": tc_param("builtin", "complex", [tc_var(rhs_var)]),
                                })
                                traits_modeled += 1
                                continue
                        if "getI1SameShape($_self)" in xform:
                            # Sound shape-coupling projection for `getI1SameShape`:
                            # preserves OpaquePred below for exact scalar-vs-container coupling,
                            # while enabling Lean 4 `unsat` detection on shaped mismatches!
                            shp_v = f"i1shp:pred_{pred_idx}"
                            vd_v = f"i1vd:pred_{pred_idx}"
                            vsc_v = f"i1vsc:pred_{pred_idx}"
                            core.append({
                                "kind": "termSat",
                                "var": lhs_var,
                                "constraint": tc_any_of([
                                    tc_any_int(),
                                    tc_any_float(),
                                    tc_index(),
                                    tc_param("builtin", "tensor", [tc_var(shp_v), tc_any(), tc_any()]),
                                    tc_param("builtin", "vector", [tc_var(vd_v), tc_var(vsc_v), tc_any()]),
                                ]),
                            })
                            core.append({
                                "kind": "termSat",
                                "var": rhs_var,
                                "constraint": tc_any_of([
                                    tc_i1(),
                                    tc_param("builtin", "tensor", [tc_var(shp_v), tc_i1(), tc_any()]),
                                    tc_param("builtin", "vector", [tc_var(vd_v), tc_var(vsc_v), tc_i1()]),
                                ]),
                            })
                # Generic CPred / And-composed PredOpTrait inspection
                prv_tr = tr.get_value("predicate")
                if prv_tr is not None and isinstance(prv_tr.get_value(), et.DefInit):
                    pred_def = prv_tr.get_value().get_def()

                    def _slot_evar(kind: str, idx: int) -> Optional[str]:
                        arr = operands if kind == "Operand" else results
                        if 0 <= idx < len(arr):
                            return arr[idx]["elemVar"]
                        return None

                    def _try_compile_op_pred(p_rec: et.Record, sub_idx: int) -> bool:
                        if p_rec.is_sub_class_of("And"):
                            ch_list = _flatten_and_children(p_rec)
                            if not ch_list:
                                return True
                            ok_all = True
                            for ci, ch in enumerate(ch_list):
                                if not _try_compile_op_pred(ch, sub_idx * 16 + ci):
                                    ok_all = False
                            return ok_all
                        if p_rec.is_sub_class_of("SubstLeaves"):
                            pat = _get_str(p_rec, "pattern").strip()
                            repl = _get_str(p_rec, "replacement").strip()
                            m_gt = _CPRED_OP_GET_TYPE_RE.match(repl)
                            sub_chs = _get_def_list(p_rec, "children")
                            if pat == "$_self" and m_gt and sub_chs:
                                ev = _slot_evar(m_gt.group(1), int(m_gt.group(2)))
                                if ev:
                                    sub_tc, sub_ex = _compile_pred_ast(
                                        sub_chs[0], 0, cpp_type_map, core, fresh_ctr, layouts
                                    )
                                    if sub_tc.get("kind") != "any":
                                        core.append({"kind": "termSat", "var": ev, "constraint": sub_tc})
                                    return sub_ex
                            return False
                        tr_expr = _get_str(p_rec, "predExpr").strip()
                        m_num = _CPRED_NUM_OPS_GT_RE.match(tr_expr)
                        if m_num:
                            kind_nr, thresh = m_num.group(1), int(m_num.group(2))
                            arr = operands if kind_nr == "Operands" else results
                            single_cnt = sum(1 for s in arr if s["variadicity"] == "single")
                            return single_cnt > thresh
                        m_se = _CPRED_SAME_ELEM_OP_RE.match(tr_expr)
                        if m_se:
                            ev1 = _slot_evar(m_se.group(1), int(m_se.group(2)))
                            ev2 = _slot_evar(m_se.group(3), int(m_se.group(4)))
                            if ev1 and ev2:
                                _emit_same_elem_type([ev1, ev2], f"pred_{pred_idx}_{sub_idx}")
                                return True
                            return False
                        # Generic TensorType::getShape() equality (e.g. SameInputOutputTensorDims)
                        t_arms = _CPRED_TENSOR_SHAPE_ARM_RE.findall(tr_expr)
                        uniq_names = list(dict.fromkeys(t_arms))
                        if len(uniq_names) >= 2 and "==" in tr_expr and "ArrayRef<int64_t>{}" in tr_expr:
                            evars = [
                                slot_elem_var[v]
                                for v in uniq_names
                                if v in slot_elem_var and not slot_elem_var[v].startswith("prop:")
                            ]
                            if len(evars) == len(uniq_names):
                                shp_v = f"tdims:pred_{pred_idx}_{sub_idx}"
                                for ev in evars:
                                    core.append({
                                        "kind": "termSat",
                                        "var": ev,
                                        "constraint": tc_any_of([
                                            tc_any_int(),
                                            tc_any_float(),
                                            tc_index(),
                                            tc_param("builtin", "complex", [tc_any()]),
                                            tc_vector_of(tc_any()),
                                            tc_memref_of(tc_any(), ranked=False),
                                            tc_param(
                                                "builtin",
                                                "tensor",
                                                [tc_param("builtin", "shape", [tc_var(shp_v)]), tc_any(), tc_any()],
                                            ),
                                        ]),
                                    })
                                # Exact when SameOperandsAndResultShape already prevents tensor-vs-scalar mixing
                                return has_same_shape_trait
                        return False

                    if _try_compile_op_pred(pred_def, 0):
                        traits_modeled += 1
                        continue
                # Generic `all of {v1, v2, ...} have same element type` summary pattern
                summ = _get_str(tr, "summary")
                m_elem = re.match(r"^all of \{([^}]+)\} have same element type$", summ.strip())
                if m_elem:
                    vals = [v.strip() for v in m_elem.group(1).split(",")]
                    evars = [
                        slot_elem_var[v]
                        for v in vals
                        if v in slot_elem_var and not slot_elem_var[v].startswith("prop:")
                    ]
                    if len(evars) == len(vals) and len(evars) >= 2:
                        _emit_same_elem_type(evars, f"pred_{pred_idx}")
                        traits_modeled += 1
                        continue
                # Unparsed PredOpTrait -> explicit argument-bound OpaquePred!
                opaques.append({
                    "id": f"ods.pred:{full_name}#{pred_idx}:{_get_str(tr, 'summary')[:48]}",
                    "termDeps": list(all_term_vars),
                    "intDeps": [],
                    "rangeDeps": list(all_range_vars),
                })
                traits_opaque += 1
                continue

            # Native & Interface traits
            if tname == "IsTerminator":
                placement["isTerminator"] = True
            elif tname == "ReturnLike":
                placement["returnLike"] = True
            elif tname == "NoTerminator":
                placement["noTerminator"] = True
            elif tname == "IsIsolatedFromAbove":
                placement["isolatedFromAbove"] = True
            elif tname.startswith("HasParent<"):
                placement["hasParent"] = _parse_has_parent_ops(tname)
            elif tname.startswith("HasAncestor<"):
                placement["hasAncestor"] = _parse_has_parent_ops(tname)
            elif tname == "HasOnlyGraphRegion":
                has_only_graph_region = True
            elif tname == "SingleBlock":
                single_block = True
            elif tname.startswith("SingleBlockImplicitTerminator<"):
                single_block = True
                implicit_terminator = _parse_implicit_terminator(tname)
            elif tname == "RegionBranchTerminatorOpInterface::Trait":
                flow["isRegionBranchTerminator"] = True
            elif tname == "RegionBranchOpInterface::Trait":
                has_region_branch_iface = True
            elif tname == "SymbolTable":
                symbol["isSymbolTable"] = True
            elif tname in ("SymbolOpInterface::Trait", "FunctionOpInterface::Trait"):
                symbol["symbolDef"] = "pub"
                symbol["symbolNameVar"] = sym_name_prop_var
                if tname == "FunctionOpInterface::Trait":
                    symbol["callable"] = {"regionIdx": 0, "fnTypePropVar": fn_type_prop_var}
            elif tname == "HasRecursiveMemoryEffects":
                has_recursive_mem_effects = True
            elif tname == "MemoryEffectOpInterface::Trait":
                has_mem_effect_iface = True
            elif tname == "AlwaysSpeculatableImplTrait":
                has_always_spec = True
            elif tname == "RecursivelySpeculatableImplTrait":
                has_recursive_spec = True
            elif tname == "ConditionallySpeculatable::Trait":
                has_cond_spec = True
            elif tname == "ViewLikeOpInterface::Trait":
                has_view_like = True
                interfaces["isViewLike"] = True
            elif tname == "DestinationStyleOpInterface::Trait":
                has_dps_iface = True
                interfaces["isDestinationStyle"] = True
            elif tname == "BufferizableOpInterface::Trait":
                interfaces["isBufferizable"] = True
            elif tname == "OffsetSizeAndStrideOpInterface::Trait":
                interfaces["isOffsetSizeStride"] = True
            elif tname == "LoopLikeOpInterface::Trait":
                interfaces["isLoopLike"] = True
            elif tname == "BranchOpInterface::Trait":
                interfaces["isBranchOp"] = True
                # A successful check on concrete types cannot establish this polymorphic law.
                successor_type_equality = (
                    _get_str(tr, "cppNamespace").strip(":") == "mlir"
                    and "areTypesCompatible" not in _get_str_list(tr, "alwaysOverriddenMethods")
                    and "areTypesCompatible" not in _get_str(rec, "extraClassDeclaration")
                    and any(_get_str(m, "name") == "areTypesCompatible"
                            and not _get_str(m, "body").strip()
                            and _get_str(m, "defaultBody").strip() == "return lhs == rhs;"
                            for m in _get_def_list(tr, "methods"))
                )
            elif tname in ("InferShapedTypeOpInterface::Trait", "ReifyRankedShapedTypeOpInterface::Trait"):
                interfaces["isInferShapedType"] = True
            elif tname == "ValueBoundsOpInterface::Trait":
                interfaces["isValueBounds"] = True
            elif tname == "DataLayoutOpInterface::Trait":
                interfaces["isDataLayout"] = True
            elif tname == "AttrSizedOperandSegments":
                segment["attrSizedOperandSegments"] = True
            elif tname == "AttrSizedResultSegments":
                segment["attrSizedResultSegments"] = True
            elif tname == "AttrSizedRegionSegments":
                segment["attrSizedRegionSegments"] = True
            elif tname == "AttrSizedSuccessorSegments":
                segment["attrSizedSuccessorSegments"] = True
            elif tname == "SameVariadicOperandSize":
                segment["sameVariadicOperandSize"] = True
            elif tname == "SameVariadicResultSize":
                segment["sameVariadicResultSize"] = True
            elif tname == "SameOperandsAndResultType":
                algebraic["sameOperandsAndResultType"] = True
            elif tname == "SameOperandsAndResultShape":
                evars = [o["elemVar"] for o in operands if o["elemVar"]] + [
                    r["elemVar"] for r in results if r["elemVar"]
                ]
                for other in evars[1:]:
                    core.append({"kind": "compatShp", "lhs": evars[0], "rhs": other})
            elif tname == "SameTypeOperands":
                evars = [o["elemVar"] for o in operands if o["elemVar"]]
                for other in evars[1:]:
                    core.append({"kind": "termEq", "lhs": evars[0], "rhs": other})
            elif tname == "SameOperandsAndResultElementType":
                evars = [o["elemVar"] for o in operands if o["elemVar"]] + [
                    r["elemVar"] for r in results if r["elemVar"]
                ]
                _emit_same_elem_type(evars, "same_op_res_elem")
            elif tname == "SameOperandsElementType":
                evars = [o["elemVar"] for o in operands if o["elemVar"]]
                _emit_same_elem_type(evars, "same_op_elem")
            elif tname == "IsCommutative":
                algebraic["commutative"] = True
            elif tname == "IsIdempotent":
                algebraic["idempotent"] = True
            elif tname == "ConstantLike":
                algebraic["constantLike"] = True
            elif tname in ("InferTypeOpInterface::Trait", "InferTypeOpAdaptor"):
                has_infer_type_iface = True
            elif tname in _NON_VERIFYING_ODS_TRAITS:
                # Audited non-verifying metadata / pass-query / builder trait.
                traits_non_verifying += 1
                continue
            elif tr.is_sub_class_of("OpInterfaceTrait") and _get_str(tr, "verify").strip():
                # OpInterface with explicit C++ verify body: emitted in section 6 below
                # as `ods.interface_verifier:<op>:<iface>` (unless modeled).
                traits_deferred_iface_verifier += 1
                continue
            else:
                # Exhaustive fallback: NEVER silently drop an unmodeled ODS trait or
                # verifying interface (e.g. Elementwise, SameOperandsAndResultRank,
                # ResultsBroadcastableShape, NoRegionArguments, SymbolUserOpInterface,
                # CastOpInterface, or arbitrary custom dialect NativeOpTraits).
                traits_opaque += 1
                if tname not in seen_unmodeled_traits:
                    seen_unmodeled_traits.add(tname)
                    opaques.append({
                        "id": f"ods.trait:{full_name}:{tname}",
                        "termDeps": list(all_term_vars),
                        "intDeps": [],
                        "rangeDeps": list(all_range_vars),
                    })
                continue
            traits_modeled += 1

    # Emit SameOperandsAndResultType equalities into the declarative formula
    if algebraic["sameOperandsAndResultType"]:
        evars = [o["elemVar"] for o in operands if o["elemVar"]] + [
            r["elemVar"] for r in results if r["elemVar"]
        ]
        if len(evars) >= 2:
            for other in evars[1:]:
                core.append({"kind": "termEq", "lhs": evars[0], "rhs": other})

    if has_infer_type_iface or algebraic["sameOperandsAndResultType"]:
        if op.all_result_types_known() or algebraic["sameOperandsAndResultType"]:
            algebraic["inferableResultSlots"] = list(range(len(results)))

    # Generic LoopLikeOpInterface contract: variadic loop init args match variadic loop results
    if interfaces["isLoopLike"] and len(results) == 1 and results[0]["variadicity"] == "variadic":
        init_slots = [
            o for o in operands
            if o["variadicity"] == "variadic" and o["name"] in ("initArgs", "inits")
        ]
        if len(init_slots) == 1:
            core.append({
                "kind": "rangeEq",
                "lhs": init_slots[0]["rangeVar"],
                "rhs": results[0]["rangeVar"],
            })

    # Symbol uses from symbol-ref properties (e.g. func.call's `callee`)
    for pname in sym_ref_prop_names:
        symbol["symbolUses"].append({
            "propVar": pname,
            "symName": None,
            "sigVar": None,
            "expectedOp": None,
            "expectedSig": None,
        })

    # 4. Regions & Successors
    regions: List[Dict[str, Any]] = []
    for i in range(op.get_num_regions()):
        rg = op.get_region(i)
        rname = rg.name or f"region{i}"
        rc_def = rg.constraint.get_def_name()
        rc_summ = (rg.constraint.get_summary() or "").strip()
        is_sized_one = rc_def in ("SizedRegion", "MaxSizedRegion") or rc_summ in (
            "region with 1 blocks",
            "region with at most 1 blocks",
        )
        r_single = single_block or is_sized_one
        # Any non-trivial region constraint beyond AnyRegion / SizedRegion<1> / MaxSizedRegion<1>
        # must be surfaced as an explicit `ods.region:` OpaquePred rather than silently dropped.
        if not is_sized_one and rc_def != "AnyRegion" and rc_summ not in ("", "any region"):
            opaques.append({
                "id": f"ods.region:{full_name}.{rname}:{rc_def}",
                "termDeps": list(all_term_vars),
                "intDeps": [],
                "rangeDeps": list(all_range_vars),
            })
        entry_rv = f"reg_entry:{rname}"
        yield_rv = f"reg_yield:{rname}"
        regions.append({
            "name": rname,
            "variadicity": "variadic" if rg.is_variadic() else "single",
            "kind": "graphRegion" if has_only_graph_region else "ssaCFG",
            "singleBlock": r_single,
            "implicitTerminator": implicit_terminator,
            "entryArgRange": entry_rv,
            "yieldedRange": yield_rv,
        })
        # Note: RegionBranchOpInterface edges to parentExit are synthesized only
        # in `load_dialect_schemas` after resolving `implicitTerminator` to verify
        # that the terminator is a pure ReturnLike leaf RegionBranchTerminator
        # (never blindly assuming e.g. scf.while's scf.condition or scf.forall.in_parallel!).
        if has_region_branch_iface and results and implicit_terminator is not None:
            flow["regionBranches"].append({
                "src": {"kind": "regionTerm", "regionIdx": i, "termOp": implicit_terminator},
                "dst": {"kind": "parentExit"},
                "srcRangeVar": yield_rv,
                "dstRangeVar": results[0]["rangeVar"],
                "compatMode": "exact",
            })

    successors: List[Dict[str, Any]] = []
    for i in range(op.get_num_successors()):
        sc = op.get_successor(i)
        sname = sc.name or f"succ{i}"
        successors.append({
            "name": sname,
            "variadicity": "variadic" if sc.is_variadic() else "single",
            "argRange": f"succ:{sname}",
        })

    # 5. Effects, Aliasing, Speculatability
    slot_effects = (
        _extract_dag_slot_effects(op, rec, "arguments", is_operand=True)
        + _extract_dag_slot_effects(op, rec, "results", is_operand=False)
    )
    all_effects = slot_effects + op_level_effects
    # Soundness rule: if an op implements custom C++ `MemoryEffectOpInterface` without
    # `NoMemoryEffect` and without ODS Arg/Res decorators (e.g. `linalg.generic` on memrefs),
    # its own effects are dynamically computed in C++ -> must stay `unknown`!
    if has_unknown_mem_effect:
        eff_set = {"kind": "unknown"}
    elif has_no_mem_effect or all_effects:
        eff_set = {"kind": "known", "effects": all_effects}
    elif has_recursive_mem_effects and not has_mem_effect_iface:
        eff_set = {"kind": "known", "effects": []}
    else:
        eff_set = {"kind": "unknown"}

    if has_always_spec:
        spec = "always"
    elif has_recursive_spec:
        spec = "recursive"
    elif has_cond_spec:
        spec = "conditional"
    else:
        spec = "never"

    aliasing: List[Dict[str, Any]] = []
    if has_view_like and operands and results:
        aliasing.append({"resultSlot": 0, "operandSlot": 0})
    if has_dps_iface and operands and results:
        outs_idx = next(
            (i for i, o in enumerate(operands) if o["name"] in ("outputs", "outs", "dest", "init")),
            len(operands) - 1,
        )
        edge = {"resultSlot": 0, "operandSlot": outs_idx}
        if edge not in aliasing:
            aliasing.append(edge)

    effect_mech = {
        "effects": eff_set,
        "recursiveMemoryEffects": has_recursive_mem_effects,
        "aliasing": aliasing,
        "speculatability": spec,
    }

    # 6. Explicit Soundness Boundary for C++ verifiers & OpInterface C++ verifiers (never silently drop!)
    if _get_bit(rec, "hasVerifier"):
        src_verifiers_total += 1
        opaques.append({
            "id": f"ods.cpp_verifier:{full_name}",
            "termDeps": list(all_term_vars),
            "intDeps": [],
            "rangeDeps": list(all_range_vars),
        })
    if _get_bit(rec, "hasRegionVerifier"):
        src_verifiers_total += 1
        opaques.append({
            "id": f"ods.cpp_region_verifier:{full_name}",
            "termDeps": list(all_term_vars),
            "intDeps": [],
            "rangeDeps": list(all_range_vars),
        })
    for raw_tr in _get_def_list(rec, "traits"):
        for tr in _flatten_traits(raw_tr):
            if tr.is_sub_class_of("OpInterfaceTrait"):
                vcode = _get_str(tr, "verify").strip()
                tname = tr.get_name()
                if vcode and tname not in _MODELED_IFACE_VERIFIERS and tname not in seen_iface_verifiers:
                    seen_iface_verifiers.add(tname)
                    src_verifiers_total += 1
                    opaques.append({
                        "id": f"ods.interface_verifier:{full_name}:{tname}",
                        "termDeps": list(all_term_vars),
                        "intDeps": [],
                        "rangeDeps": list(all_range_vars),
                    })

    # 7. Preserve the source identities separately from the translation snapshot.
    emitted_type_opaques = sum(1 for oq in opaques if str(oq.get("id", "")).startswith("ods.type:"))
    emitted_attr_opaques = sum(1 for oq in opaques if str(oq.get("id", "")).startswith(("ods.attr:", "ods.property:")))
    emitted_verifier_opaques = sum(
        1 for oq in opaques
        if str(oq.get("id", "")).startswith(("ods.cpp_verifier:", "ods.cpp_region_verifier:", "ods.interface_verifier:"))
    )
    accounted_traits = traits_modeled + traits_non_verifying + traits_opaque + traits_deferred_iface_verifier
    dialect_rec = rec.get_value("opDialect").get_value().get_def()
    inventory = {
        "sourceRecord": rec.get_name(),
        "successorTypeEquality": successor_type_equality,
        "sourceName": ".".join(filter(None, (_get_str(dialect_rec, "name"), _get_str(rec, "opName")))),
        "sourceSlots": _source_slots(rec),
        # A translation snapshot detects later loss or rebinding, independently
        # of the source counts. It does not prove the predicate translation.
        "opaqueBindings": [_opaque_key(pred) for pred in opaques],
        "sourceInexactTypeConstraints": src_inexact_type_constraints,
        "emittedTypeOpaques": emitted_type_opaques,
        "sourceInexactAttrConstraints": src_inexact_attr_constraints,
        "emittedAttrOpaques": emitted_attr_opaques,
        "sourceTraits": src_traits_total,
        "accountedTraits": accounted_traits,
        "traitsModeled": traits_modeled,
        "traitsNonVerifying": traits_non_verifying,
        "traitsOpaque": traits_opaque,
        "traitsDeferredIfaceVerifier": traits_deferred_iface_verifier,
        "sourceVerifiers": src_verifiers_total,
        "emittedVerifierOpaques": emitted_verifier_opaques,
        "unaccountedCount": (
            max(0, src_traits_total - accounted_traits)
            + max(0, src_inexact_type_constraints - emitted_type_opaques)
            + max(0, src_inexact_attr_constraints - emitted_attr_opaques)
            + max(0, src_verifiers_total - emitted_verifier_opaques)
        ),
    }

    return {
        "dialect": dialect,
        "name": op_name,
        "operands": operands,
        "results": results,
        "properties": properties,
        "regions": regions,
        "successors": successors,
        "formula": {"core": core, "opaques": opaques},
        "mechanisms": {
            "placement": placement,
            "flow": flow,
            "symbol": symbol,
            "effect": effect_mech,
            "segment": segment,
            "algebraic": algebraic,
            "interfaces": interfaces,
        },
        "_importInventory": inventory,
    }


def default_mlir_include_dir() -> str:
    """Locate the upstream MLIR .td include root shipped with mlir-python-bindings."""
    env_inc = os.environ.get("MLIR_TD_INCLUDE")
    if env_inc:
        return env_inc
    import mlir  # type: ignore

    for base in getattr(mlir, "__path__", []):
        cand = Path(base) / "_mlir_libs" / "include"
        if cand.is_dir():
            return str(cand)
    raise FileNotFoundError("Could not locate MLIR .td include directory; set MLIR_TD_INCLUDE")


_OPTIONAL_TD_FALLBACK_DIR: Optional[str] = None


def _ensure_optional_td_fallback(inc: str) -> List[str]:
    """Provide a fallback include dir when a wheel omits build-generated optional `.td` files
    (e.g. `LinalgNamedStructuredOps.yamlgen.td` in LLVM 22 `mlir-python-bindings`). Real files
    in `inc` always take precedence."""
    global _OPTIONAL_TD_FALLBACK_DIR
    rel = "mlir/Dialect/Linalg/IR/LinalgNamedStructuredOps.yamlgen.td"
    if (Path(inc) / rel).exists():
        return [inc]
    if _OPTIONAL_TD_FALLBACK_DIR is None:
        import atexit
        import shutil
        import tempfile

        tmp = tempfile.mkdtemp(prefix="essence_td_fallback_")
        atexit.register(shutil.rmtree, tmp, True)
        stub = Path(tmp) / rel
        stub.parent.mkdir(parents=True, exist_ok=True)
        stub.write_text("// Fallback stub when build-generated yamlgen.td is absent from wheel.\n", encoding="utf-8")
        _OPTIONAL_TD_FALLBACK_DIR = tmp
    return [inc, _OPTIONAL_TD_FALLBACK_DIR]


def load_dialect_schemas(
    td_path: str, include_dirs: Optional[List[str]] = None, *,
    element_layouts: Tuple[ElementLayout, ...] = (),
) -> Dict[str, Dict[str, Any]]:
    """Parse an upstream MLIR `.td` file via `eudsl-tblgen` and return `{full_op_name: OpSchema}`."""
    layouts = extend_layouts(element_layouts)
    incs = include_dirs if include_dirs is not None else _ensure_optional_td_fallback(default_mlir_include_dir())
    rk = et.RecordKeeper()
    rk.parse_td(td_path, incs)
    # Build generic C++ TypeDef class -> (dialect, mnemonic) map from all TypeDefs in scope.
    cpp_type_map: Dict[str, Tuple[str, str]] = {}
    for tdef in rk.get_all_derived_definitions("TypeDef"):
        mn = _get_str(tdef, "mnemonic")
        cls = _get_str(tdef, "cppClassName")
        drv = tdef.get_value("dialect")
        if mn and cls and drv is not None and isinstance(drv.get_value(), et.DefInit):
            drec = drv.get_value().get_def()
            dname = _get_str(drec, "name")
            cpp_ns = _get_str(drec, "cppNamespace").strip(":")
            ns = cpp_ns.split("::")[-1] if cpp_ns else dname
            if dname:
                cpp_type_map[f"{ns}::{cls}"] = (dname, mn)
                cpp_type_map[f"{dname}::{cls}"] = (dname, mn)
    # Mark all TypeInterfaces so open interfaces (e.g. BufferLikeType, TensorLikeType)
    # are never miscompiled as closed concrete dialect types!
    for tiface in rk.get_all_derived_definitions("TypeInterface"):
        cls = _get_str(tiface, "cppClassName") or tiface.get_name()
        cpp_ns = _get_str(tiface, "cppNamespace").strip(":")
        ns = cpp_ns.split("::")[-1] if cpp_ns else ""
        if cls and ns:
            cpp_type_map[f"!iface:{ns}::{cls}"] = ("", "")
    recs = list(et.get_requested_op_definitions(rk))
    expected = Counter(rec.get_name() for rec in rk.get_all_derived_definitions("Op"))
    selected = Counter(rec.get_name() for rec in recs)
    if selected != expected:
        raise ValueError(f"{td_path}: missing Op records {expected - selected}, unexpected {selected - expected}")
    cpp_map: Dict[str, str] = {}
    dialect_cpp_map: Dict[Tuple[str, str], str] = {}
    schemas: Dict[str, Dict[str, Any]] = {}
    for rec in recs:
        op = et.Operator(rec)
        schema = operator_to_essence_schema(rec, cpp_type_map, layouts)
        full = f"{schema['dialect']}.{schema['name']}" if schema["dialect"] else schema["name"]
        if full in schemas:
            raise ValueError(f"{td_path}: duplicate operation name {full!r} at {rec.get_name()}")
        schemas[full] = schema
        cpp_cls = op.get_cpp_class_name()
        qual_cls = op.get_qual_cpp_class_name()
        if qual_cls:
            cpp_map[qual_cls] = full
            cpp_map[qual_cls.lstrip(":")] = full
        if cpp_cls and schema["dialect"]:
            dialect_cpp_map[(schema["dialect"], cpp_cls)] = full
    for schema in schemas.values():
        pl = schema["mechanisms"]["placement"]
        pl["hasParent"] = _resolve_cpp_op_refs(pl.get("hasParent"), schema["dialect"], cpp_map, dialect_cpp_map)
        pl["hasAncestor"] = _resolve_cpp_op_refs(pl.get("hasAncestor"), schema["dialect"], cpp_map, dialect_cpp_map)
        # Resolve RegionSlot.implicitTerminator and prune any speculative
        # RegionBranchEdge whose terminator is NOT a pure leaf ReturnLike
        # RegionBranchTerminator (e.g. scf.forall.in_parallel, scf.reduce).
        for rg in schema["regions"]:
            it = rg.get("implicitTerminator")
            if it:
                resolved = _resolve_cpp_op_refs([it], schema["dialect"], cpp_map, dialect_cpp_map)
                rg["implicitTerminator"] = resolved[0] if resolved else it
        valid_rbs = []
        for edge in schema["mechanisms"]["flow"]["regionBranches"]:
            top = edge["src"].get("termOp")
            if top is not None:
                resolved = _resolve_cpp_op_refs([top], schema["dialect"], cpp_map, dialect_cpp_map)
                top_name = resolved[0] if resolved else top
                tschema = schemas.get(top_name)
                if tschema is not None:
                    tpl = tschema["mechanisms"]["placement"]
                    tfl = tschema["mechanisms"]["flow"]
                    if not (tpl.get("returnLike") and tfl.get("isRegionBranchTerminator")
                            and not tpl.get("noTerminator") and not tschema.get("regions")):
                        continue
                edge["src"]["termOp"] = top_name
            valid_rbs.append(edge)
        schema["mechanisms"]["flow"]["regionBranches"] = valid_rbs
    return schemas


def _extract_schema_audit_inputs(
    schema: Dict[str, Any], registry_name: Optional[str] = None,
) -> Tuple[Dict[str, Any], Dict[str, int], bool, int]:
    """Extract raw inventory reconciliation counts and downgrade events from an OpSchema
    (pure data extraction — zero classification logic in Python)."""
    opaques = schema.get("formula", {}).get("opaques", [])
    categories: Dict[str, int] = {}
    events: List[Dict[str, str]] = []
    is_fallback = False
    for opq in opaques:
        oid = str(opq.get("id", "unknown"))
        cat = oid.split(":", 1)[0]
        categories[cat] = categories.get(cat, 0) + 1
        if cat in ("fallback", "unregistered") or oid.startswith("fallback."):
            is_fallback = True
        events.append({"kind": cat, "detail": oid})
    inv = schema.get("_importInventory")
    reconciled = (
        isinstance(inv, dict) and {"sourceName", "sourceRecord", "opaqueBindings", "unaccountedCount"} <= inv.keys()
        and isinstance(inv.get("sourceSlots"), dict) and inv["sourceSlots"].keys() == set(_SLOT_GROUPS)
    )
    silent_drops = 0
    if not reconciled:
        events.append({"kind": "inventory.missing", "detail": "no source identities"})
    else:
        silent_drops = inv["unaccountedCount"]
        source = inv["sourceName"]
        if silent_drops:
            events.append({"kind": "inventory.unaccounted", "detail": inv["sourceRecord"]})
        name = f"{schema.get('dialect', '')}.{schema.get('name', '')}".lstrip(".")
        if source != name or (registry_name is not None and registry_name != source):
            events.append({"kind": "inventory.name", "detail": f"{source} as {name} under {registry_name or name}"})
            silent_drops += 1
        for group, expected in inv["sourceSlots"].items():
            for i, (want, got) in enumerate(zip_longest(expected, schema.get(group, []))):
                if want is None or got is None or any(got.get(k) != v for k, v in want.items()):
                    events.append({"kind": "inventory.slot", "detail": f"{source}.{group}[{i}] {want} -> {got}"})
                    silent_drops += 1
        expected = Counter(inv["opaqueBindings"])
        actual = Counter(_opaque_key(p) for p in opaques if str(p.get("id")).startswith("ods."))
        missing, extra = expected - actual, actual - expected
        for key in sorted(missing | extra):
            events.append({"kind": "inventory.binding", "detail": f"{expected[key]} -> {actual[key]} {key}"})
        silent_drops += max(sum(missing.values()), sum(extra.values()))
    payload = {
        "events": events,
        "hasFallback": is_fallback,
        "unaccountedCount": silent_drops,
    }
    return payload, categories, reconciled, silent_drops


def audit_schema_import(schema: Dict[str, Any], kernel: Optional["EssenceKernel"] = None) -> Dict[str, Any]:
    """Classify a single Essence OpSchema's import fidelity status by delegating two-axis
    exactness (`declarationExact` vs `bodyModeled`, fail-closed) to the Lean 4 kernel
    (`essence_cli audit-import`), with live source-vs-emitted inventory reconciliation."""
    payload, categories, reconciled, silent_drops = _extract_schema_audit_inputs(schema)
    k = kernel if kernel is not None else EssenceKernel()
    verdict = k.audit_import(payload)
    return {
        "opName": f"{schema.get('dialect', '')}.{schema.get('name', '')}".lstrip("."),
        "status": verdict["status"],
        "declarationExact": verdict["declarationExact"],
        "bodyModeled": verdict["bodyModeled"],
        "declarationReasons": verdict["declarationReasons"],
        "bodyReasons": verdict["bodyReasons"],
        "opaqueCount": sum(categories.values()),
        "opaqueByCategory": categories,
        "reconciled": reconciled,
        "silentDrops": silent_drops,
    }


def audit_schemas_import(
    schemas: Dict[str, Dict[str, Any]], kernel: Optional["EssenceKernel"] = None
) -> Dict[str, Any]:
    """Aggregate unified `ImportStatus` across a loaded `{op_name: OpSchema}` registry,
    batching two-axis classification in one `essence_cli audit-import` call."""
    exact_ops: List[str] = []
    opaque_ops: List[str] = []
    fallback_ops: List[str] = []
    by_cat: Dict[str, int] = {}
    total_silent_drops = 0
    discrepancies = {}
    reconciled_count = 0
    unreconciled_count = 0
    names = sorted(schemas)
    extracted = [_extract_schema_audit_inputs(schemas[name], name) for name in names]
    k = kernel if kernel is not None else EssenceKernel()
    verdicts = k.audit_import([item[0] for item in extracted]) if names else []
    for name, (_, categories, reconciled, silent_drops), verdict in zip(names, extracted, verdicts):
        st = verdict["status"]
        if st == "exact":
            exact_ops.append(name)
        elif st == "fallback":
            fallback_ops.append(name)
        else:
            opaque_ops.append(name)
        if reconciled:
            reconciled_count += 1
        else:
            unreconciled_count += 1
        total_silent_drops += int(silent_drops)
        if silent_drops or not reconciled:
            discrepancies[name] = verdict["declarationReasons"]
        for cat, cnt in categories.items():
            by_cat[cat] = by_cat.get(cat, 0) + cnt
    overall = (
        "fallback"
        if fallback_ops
        else ("opaque_boundary" if opaque_ops else "exact")
    )
    return {
        "status": overall,
        "totalOps": len(schemas),
        "exactCount": len(exact_ops),
        "opaqueBoundaryCount": len(opaque_ops),
        "fallbackCount": len(fallback_ops),
        "reconciledCount": reconciled_count,
        "unreconciledCount": unreconciled_count,
        "silentDrops": total_silent_drops,
        "discrepancies": discrepancies,
        "opaqueByCategory": by_cat,
    }


HIGH_LEVEL_UPSTREAM_DIALECTS: Tuple[str, ...] = (
    "builtin", "arith", "tensor", "scf", "memref", "func", "cf", "affine",
    "linalg", "vector", "math", "complex", "index", "tosa", "bufferization",
    "shape", "quant", "sparse_tensor", "ub", "ml_program", "async",
    "pdl", "transform", "irdl", "shard",
)


def merge_dialect_schemas(registry: dict, added: dict) -> None:
    """Permit repeated includes, but keep a conflicting load from replacing a declaration."""
    conflicts = sorted(k for k in added.keys() & registry.keys() if added[k] != registry[k])
    if conflicts:
        raise ValueError(f"Conflicting ODS declarations for {', '.join(conflicts)}")
    registry.update(added)


def load_upstream_dialects(dialects: Iterable[str] = ("builtin", "arith", "tensor", "scf", "memref", "func")) -> Dict[str, Dict[str, Any]]:
    """Load real upstream LLVM MLIR `.td` dialects via `eudsl-tblgen` (builtin & high/mid-level above LLVM)."""
    inc = default_mlir_include_dir()
    td_map = {
        "builtin": [f"{inc}/mlir/IR/BuiltinOps.td"],
        "arith": [f"{inc}/mlir/Dialect/Arith/IR/ArithOps.td"],
        "tensor": [f"{inc}/mlir/Dialect/Tensor/IR/TensorOps.td"],
        "scf": [f"{inc}/mlir/Dialect/SCF/IR/SCFOps.td"],
        "memref": [f"{inc}/mlir/Dialect/MemRef/IR/MemRefOps.td"],
        "func": [f"{inc}/mlir/Dialect/Func/IR/FuncOps.td"],
        "cf": [f"{inc}/mlir/Dialect/ControlFlow/IR/ControlFlowOps.td"],
        "affine": [f"{inc}/mlir/Dialect/Affine/IR/AffineOps.td"],
        "linalg": [
            f"{inc}/mlir/Dialect/Linalg/IR/LinalgOps.td",
            f"{inc}/mlir/Dialect/Linalg/IR/LinalgStructuredOps.td",
        ],
        "vector": [f"{inc}/mlir/Dialect/Vector/IR/VectorOps.td"],
        "math": [f"{inc}/mlir/Dialect/Math/IR/MathOps.td"],
        "complex": [f"{inc}/mlir/Dialect/Complex/IR/ComplexOps.td"],
        "index": [f"{inc}/mlir/Dialect/Index/IR/IndexOps.td"],
        "tosa": [f"{inc}/mlir/Dialect/Tosa/IR/TosaOps.td"],
        "bufferization": [f"{inc}/mlir/Dialect/Bufferization/IR/BufferizationOps.td"],
        "shape": [f"{inc}/mlir/Dialect/Shape/IR/ShapeOps.td"],
        "quant": [f"{inc}/mlir/Dialect/Quant/IR/QuantOps.td"],
        "sparse_tensor": [f"{inc}/mlir/Dialect/SparseTensor/IR/SparseTensorOps.td"],
        "ub": [f"{inc}/mlir/Dialect/UB/IR/UBOps.td"],
        "ml_program": [f"{inc}/mlir/Dialect/MLProgram/IR/MLProgramOps.td"],
        "async": [f"{inc}/mlir/Dialect/Async/IR/AsyncOps.td"],
        "pdl": [f"{inc}/mlir/Dialect/PDL/IR/PDLOps.td"],
        "transform": [f"{inc}/mlir/Dialect/Transform/IR/TransformOps.td"],
        "irdl": [f"{inc}/mlir/Dialect/IRDL/IR/IRDLOps.td"],
        "shard": [f"{inc}/mlir/Dialect/Shard/IR/ShardOps.td"],
    }
    all_schemas: Dict[str, Dict[str, Any]] = {}
    inc_dirs = _ensure_optional_td_fallback(inc)
    for d in dialects:
        if d in td_map:
            for td_path in td_map[d]:
                merge_dialect_schemas(all_schemas, load_dialect_schemas(td_path, inc_dirs))
        elif os.path.isfile(d):
            # Zero-code arbitrary `.td` file ingestion!
            merge_dialect_schemas(all_schemas, load_dialect_schemas(d, [*inc_dirs, str(Path(d).resolve().parent)]))
        else:
            raise ValueError(f"Unknown dialect shortcut or missing .td file: {d!r}")
    return all_schemas


# ---------------------------------------------------------------------------
# Thin subprocess client for the proved Lean 4 kernel (`essence_cli`)
# ---------------------------------------------------------------------------

class EssenceKernel:
    """Thin JSON pipe to the compiled Lean 4 `essence_cli` binary."""

    def __init__(self, cli_path: Optional[str] = None) -> None:
        if cli_path is None:
            repo_root = Path(__file__).resolve().parent.parent
            cand = repo_root / "essence" / ".lake" / "build" / "bin" / "essence_cli"
            cli_path = os.environ.get("ESSENCE_CLI", str(cand))
        self.cli_path = cli_path

    def _call(self, args: List[str], payload: Any) -> Any:
        proc = subprocess.run(
            [self.cli_path, *args],
            input=json.dumps(payload),
            text=True,
            capture_output=True,
            check=False,
        )
        if proc.returncode != 0:
            raise RuntimeError(f"essence_cli {args} failed (rc={proc.returncode}): {proc.stderr.strip()}")
        return json.loads(proc.stdout)

    def inspect_schemas(self, schemas: List[Dict[str, Any]]) -> Dict[str, Any]:
        return self._call(["inspect-schemas"], schemas)

    def audit_import(self, payload: Any) -> Any:
        return self._call(["audit-import"], payload)

    def derive(self, composite: Dict[str, Any], rounds: int = 8) -> Dict[str, Any]:
        return self._call(["derive", "--rounds", str(rounds)], composite)

    def observe(self, declarations: list, graph: dict, arguments: list[int], *,
                definitions: Sequence[dict] = (), depth: int = 2,
                replacement: Optional[dict] = None, results: Optional[list[int]] = None) -> dict:
        """Check the joint type contract and laws on a target-to-source wiring."""
        payload = dict(declarations=declarations, definitions=definitions,
                       graph=graph, arguments=arguments, depth=depth)
        if replacement is not None:
            payload["replacement"] = replacement
        if results is not None:
            payload["results"] = results
        return self._call(["observe"], payload)

    def inline(
        self,
        host: Dict[str, Any],
        definitions: List[Any],
        branch: Optional[Dict[str, Any]],
        value_types: Optional[Dict[str, Any]] = None,
    ) -> Dict[str, Any]:
        return self._call(["inline"], {
            "host": host,
            "definitions": definitions,
            "branch": branch,
            "valueTypes": None if value_types is None else list(value_types.items()),
        })

    def check_wf(self, composite: Dict[str, Any]) -> bool:
        return bool(self._call(["check-wf"], composite)["wellFormed"])

    def diagnose_wf(self, composite: Dict[str, Any]) -> Dict[str, Any]:
        return self._call(["check-wf"], composite)

    def refine(self, user_schema: Dict[str, Any], derived_schema: Dict[str, Any]) -> Dict[str, Any]:
        return self._call(["refine"], {"user": user_schema, "derived": derived_schema})

    def connectable(
        self,
        src_schema: Dict[str, Any],
        src_idx: int,
        dst_schema: Dict[str, Any],
        dst_idx: int,
        *,
        environment: Optional[Dict[str, Any]] = None,
    ) -> Dict[str, Any]:
        return self._call(
            ["connectable"],
            {
                "srcSchema": src_schema,
                "srcIdx": src_idx,
                "dstSchema": dst_schema,
                "dstIdx": dst_idx,
                "environment": environment,
            },
        )

    def check_rewrite(
        self,
        lhs_composite: Dict[str, Any],
        rhs_composite: Dict[str, Any],
        name: str = "rewrite",
    ) -> Dict[str, Any]:
        """Query Lean 4 `checkGraphRewrite` for a `Graph₁ ⟹ Graph₂` rewrite rule."""
        return self._call(
            ["check-rewrite"],
            {"name": name, "lhs": lhs_composite, "rhs": rhs_composite},
        )

    def check_morphism(
        self,
        lhs_composite: Dict[str, Any],
        rhs_composite: Dict[str, Any],
        operand_arities: Optional[List[int]] = None,
        result_arities: Optional[List[int]] = None,
        name: str = "morphism",
        *,
        type_converter: Optional[Any] = None,
        created_operands: Optional[List[int]] = None,
        created_results: Optional[List[int]] = None,
        changes_types: bool = False,
        operand_cast_mask: Optional[List[bool]] = None,
        result_cast_mask: Optional[List[bool]] = None,
        target_op_domains: Optional[List[Dict[str, Any]]] = None,
        target_res_domains: Optional[List[Dict[str, Any]]] = None,
        allowed_added_effects: Optional[List[str]] = None,
        allow_weaker_spec: bool = False,
    ) -> Dict[str, Any]:
        """Query Lean 4 `checkGraphMorphism` for a general `Graph₁ ⟹_τ Graph₂` morphism."""
        boundary: Dict[str, Any] = {
            "operandArities": operand_arities if operand_arities is not None else [],
            "resultArities": result_arities if result_arities is not None else [],
        }
        if created_operands is not None:
            boundary["createdOperands"] = created_operands
        if created_results is not None:
            boundary["createdResults"] = created_results
        if changes_types:
            boundary["changesTypes"] = True
        if operand_cast_mask is not None:
            boundary["operandCastMask"] = operand_cast_mask
        if result_cast_mask is not None:
            boundary["resultCastMask"] = result_cast_mask
        if target_op_domains is not None:
            boundary["targetOpDomains"] = target_op_domains
        if target_res_domains is not None:
            boundary["targetResDomains"] = target_res_domains
        if allowed_added_effects is not None:
            boundary["allowedAddedEffects"] = allowed_added_effects
        if allow_weaker_spec:
            boundary["allowWeakerSpec"] = True
        payload: Dict[str, Any] = {
            "name": name,
            "lhs": lhs_composite,
            "rhs": rhs_composite,
            "boundary": boundary,
        }
        if type_converter is not None:
            payload["typeConverter"] = type_converter
        return self._call(["check-morphism"], payload)

    def apply_rewrite(
        self,
        host: Dict[str, Any],
        lhs: Dict[str, Any],
        rhs: Dict[str, Any],
        *,
        block_idx: int,
        start_idx: int,
        end_idx: int,
        operand_vals: List[str],
        result_vals: List[str],
        name: str = "rewrite",
        value_types: Optional[Dict[str, Any]] = None,
    ) -> Dict[str, Any]:
        """Execute pure Lean 4 `applyGraphRewrite` (certify + hygienic splice + global WF)."""
        return self._call(
            ["apply-rewrite"],
            {
                "name": name,
                "host": host,
                "lhs": lhs,
                "rhs": rhs,
                "blockIdx": block_idx,
                "startIdx": start_idx,
                "endIdx": end_idx,
                "operandVals": operand_vals,
                "resultVals": result_vals,
                "valueTypes": list((value_types or {}).items()),
            },
        )

    def greedy_rewrite(
        self,
        host: Dict[str, Any],
        rules: List[Dict[str, Any]],
        *,
        enable_dce: bool = True,
        max_steps: int = 16,
        schemas: Sequence[Dict[str, Any]] = (),
        value_types: Optional[Dict[str, Any]] = None,
    ) -> Dict[str, Any]:
        """Execute pure Lean 4 `runGreedyRewrites` (certify + nested pattern match + DCE + WF)."""
        return self._call(
            ["greedy-rewrite"],
            {
                "host": host,
                "rules": rules,
                "schemas": schemas,
                "valueTypes": [[v, t] for v, t in (value_types or {}).items() if v.startswith("%")],
                "enableDCE": enable_dce,
                "maxSteps": max_steps,
            },
        )

    def dialect_convert(
        self,
        host: Dict[str, Any],
        target: Dict[str, Any],
        morphisms: List[Dict[str, Any]],
        cast_schema: Dict[str, Any],
        *,
        max_steps: int = 16,
        value_types: Optional[Dict[str, Any]] = None,
    ) -> Dict[str, Any]:
        """Specialize host inputs and retain instance types for checking cast redirects."""
        if value_types:
            boundary = host["boundary"]
            inputs = [v for slot in boundary.get("operands", []) for v in slot["vals"]]
            typed = [[v, value_types[v]] for v in inputs if v in value_types]
            if typed:
                host = {**host, "boundary": {**boundary, "inputTypes": [*boundary.get("inputTypes", []), *typed]}}
        return self._call(
            ["dialect-convert"],
            {
                "host": host,
                "target": target,
                "morphisms": morphisms,
                "castSchema": cast_schema,
                "valueTypes": list((value_types or {}).items()),
                "maxSteps": max_steps,
            },
        )


if __name__ == "__main__":
    schemas = load_upstream_dialects()
    kernel = EssenceKernel()
    summary = kernel.inspect_schemas(list(schemas.values()))
    print(json.dumps(summary, indent=2))
