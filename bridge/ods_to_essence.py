"""Thin eudsl-tblgen -> MLIR Essence JSON bridge & Lean 4 kernel client.

Architecture invariant:
  - ZERO constraint solving, ZERO type/effect/symbol/trait synthesis in Python.
  - Translates real upstream LLVM MLIR TableGen (.td) definitions generically by
    declarative ODS mechanism into Essence `OpSchema` JSON.
  - Delegates ALL canonicalization, principal-signature derivation, 6-family
    mechanism synthesis, and well-formedness checking to the proved Lean 4
    kernel (`essence_cli`).
"""

from __future__ import annotations

import json
import os
import re
import subprocess
from pathlib import Path
from typing import Any, Dict, Iterable, List, Optional, Tuple

import eudsl_tblgen as et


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


def _compile_pred_ast(pred_rec: et.Record, depth: int = 0) -> Tuple[Dict[str, Any], bool]:
    """Structurally compile a TableGen `Pred` AST (`Or`/`And`/`SubstLeaves`/`Concat`/`CPred`)
    into an Essence `TermConstraint`.

    Returns `(tc, is_exact)`. Any unrecognized C++ predicate degrades conservatively
    to `(tc_any(), False)` so the caller attaches an explicit `OpaquePred`.
    """
    if depth > 12:
        return tc_any(), False

    # 1. Disjunction: Or<[p1, p2, ...]>
    if pred_rec.is_sub_class_of("Or"):
        children = _get_def_list(pred_rec, "children")
        if not children:
            return tc_any(), False
        compiled = [_compile_pred_ast(ch, depth + 1) for ch in children]
        tcs = [c for c, _ in compiled]
        all_exact = all(ex for _, ex in compiled)
        if any(c.get("kind") == "any" for c in tcs):
            return tc_any(), False
        return (tcs[0] if len(tcs) == 1 else tc_any_of(tcs)), all_exact

    # 2. Conjunction: And<[p1, p2, ...]>
    if pred_rec.is_sub_class_of("And"):
        children = _get_def_list(pred_rec, "children")
        if not children:
            return tc_any(), True
        # Recognize container-of-element pattern:
        #   And<[isa<Tensor/Vector/MemRef/ValueSemantics>, SubstLeaves/Concat(getElementType, elemPred)]>
        container_kind: Optional[str] = None
        ranked_only = False
        elem_tc: Optional[Dict[str, Any]] = None
        extra_tcs: List[Dict[str, Any]] = []
        all_exact = True

        for ch in children:
            expr = _get_str(ch, "predExpr")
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
            if "isa<::mlir::VectorType>" in expr or "isa<VectorType>" in expr:
                container_kind = "vector"
                continue
            # Element predicate wrapped in Concat / SubstLeaves
            if ch.is_sub_class_of("Concat") or ch.is_sub_class_of("SubstLeaves"):
                sub_children = _get_def_list(ch, "children")
                if sub_children:
                    e_tc, e_ex = _compile_pred_ast(sub_children[0], depth + 1)
                    elem_tc = e_tc
                    all_exact = all_exact and e_ex
                    continue
            sub_tc, sub_ex = _compile_pred_ast(ch, depth + 1)
            all_exact = all_exact and sub_ex
            if sub_tc.get("kind") != "any":
                extra_tcs.append(sub_tc)

        if container_kind is not None:
            el = elem_tc if elem_tc is not None else tc_any()
            if container_kind == "value_semantics":
                base_tc = tc_any_of([tc_tensor_of(el), tc_vector_of(el)])
            elif container_kind == "tensor":
                base_tc = tc_tensor_of(el, ranked=ranked_only)
            elif container_kind == "memref":
                base_tc = tc_memref_of(el, ranked=ranked_only)
            else:
                base_tc = tc_vector_of(el)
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
            return _compile_pred_ast(sub_children[0], depth + 1)
        return tc_any(), False

    # 4. Leaf CPred
    expr = _get_str(pred_rec, "predExpr").strip()
    if not expr or expr == "true":
        return tc_any(), True
    if "!" in expr and "isInteger(0)" in expr:
        # Non-zero bitwidth refinement: keep exact=False so OpaquePred captures w != 0 if needed
        return tc_any(), False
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
    if "isa<::mlir::FunctionType>" in expr or "isa<FunctionType>" in expr:
        return tc_base("builtin", "fn"), True
    if "isa<::mlir::ComplexType>" in expr or "isa<ComplexType>" in expr:
        return tc_base("builtin", "complex"), True
    if "isa<::mlir::RankedTensorType>" in expr or "isa<RankedTensorType>" in expr:
        return tc_tensor_of(tc_any(), ranked=True), True
    if "isa<::mlir::TensorType>" in expr or "isa<TensorType>" in expr:
        return tc_base("builtin", "tensor"), True
    if "isa<::mlir::MemRefType>" in expr or "isa<MemRefType>" in expr:
        return tc_memref_of(tc_any(), ranked=True), True
    if "isa<::mlir::BaseMemRefType>" in expr or "isa<BaseMemRefType>" in expr:
        return tc_base("builtin", "memref"), True
    if "isa<::mlir::VectorType>" in expr or "isa<VectorType>" in expr:
        return tc_base("builtin", "vector"), True
    if "isa<::mlir::ShapedType>" in expr or "isa<ShapedType>" in expr:
        return tc_any_of([tc_base("builtin", "tensor"), tc_base("builtin", "memref"), tc_base("builtin", "vector")]), True
    return tc_any(), False


def translate_type_constraint(tc: et.TypeConstraint) -> Tuple[Dict[str, Any], bool]:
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
        compiled_tc, is_exact = _compile_pred_ast(pred_rv.get_value().get_def())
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


def translate_attr_constraint(attr: et.Attribute) -> Dict[str, Any]:
    """Translate an MLIR ODS Attribute constraint into an Essence TermConstraint."""
    def_name = attr.get_def_name()
    if attr.is_symbol_ref_attr() or def_name in ("FlatSymbolRefAttr", "SymbolRefAttr"):
        return tc_any()
    if attr.is_type_attr() or def_name == "TypeAttr":
        return tc_any()
    if def_name in ("I64Attr", "I32Attr", "I16Attr", "I8Attr", "IndexAttr", "APIntAttr"):
        return tc_any()
    if def_name in ("BoolAttr", "StrAttr", "SymbolNameAttr", "UnitAttr", "DenseI64ArrayAttr"):
        return tc_any()
    return tc_any()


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


def operator_to_essence_schema(rec: et.Record) -> Dict[str, Any]:
    """Translate any MLIR TableGen `Op` Record into an Essence `OpSchema` JSON dict."""
    op = et.Operator(rec)
    full_name = op.get_operation_name()
    if "." in full_name:
        dialect, op_name = full_name.split(".", 1)
    else:
        dialect, op_name = "", full_name

    core: List[Dict[str, Any]] = []
    opaques: List[Dict[str, Any]] = []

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
        tc, is_exact = translate_type_constraint(o.constraint)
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
        tc, is_exact = translate_type_constraint(r.constraint)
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

    # 2. Properties / Semantic Attributes
    properties: List[Dict[str, Any]] = []
    sym_ref_prop_names: List[str] = []
    fn_type_prop_var: Optional[str] = None
    sym_name_prop_var: Optional[str] = None

    for i in range(op.get_num_attributes()):
        na = op.get_attribute(i)
        attr = na.attr
        if attr.is_derived_attr():
            continue
        aname = na.name
        pvar = f"prop:{aname}"
        required = not (attr.is_optional() or attr.has_default_value())
        properties.append({
            "name": aname,
            "required": required,
            "defaultVal": None,
            "termVar": pvar,
        })
        slot_elem_var[aname] = pvar
        all_term_vars.append(pvar)
        atc = translate_attr_constraint(attr)
        if atc.get("kind") != "any":
            core.append({"kind": "termSat", "var": pvar, "constraint": atc})
        if attr.is_symbol_ref_attr() or attr.get_def_name() in ("FlatSymbolRefAttr", "SymbolRefAttr"):
            sym_ref_prop_names.append(aname)
        if aname == "function_type" or (attr.is_type_attr() and "function" in (attr.get_summary() or "").lower()):
            fn_type_prop_var = pvar
        if aname == "sym_name" or attr.get_def_name() == "SymbolNameAttr":
            sym_name_prop_var = pvar

    # 3. Traits & Interfaces -> 6 Mechanism Families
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
    has_infer_type_iface = False
    op_level_effects: List[Dict[str, Any]] = []
    pred_idx = 0

    def _emit_same_elem_type(evars: List[str], tag: str) -> None:
        if len(evars) < 2:
            return
        el_var = f"elem:{tag}"
        el_tc = tc_any_of([
            tc_var(el_var),
            tc_tensor_of(tc_var(el_var)),
            tc_memref_of(tc_var(el_var), ranked=False),
            tc_vector_of(tc_var(el_var)),
        ])
        for ev in evars:
            core.append({"kind": "termSat", "var": ev, "constraint": el_tc})

    for raw_tr in _get_def_list(rec, "traits"):
        for tr in _flatten_traits(raw_tr):
            tname = _get_str(tr, "trait") or tr.get_name()

            # MemoryEffects trait (includes NoMemoryEffect with empty effects list)
            if tr.is_sub_class_of("MemoryEffects"):
                eff_recs = _get_def_list(tr, "effects")
                if not eff_recs:
                    has_no_mem_effect = True
                else:
                    for er in eff_recs:
                        kind = _EFFECT_MAP.get(_get_str(er, "effect"))
                        if kind:
                            op_level_effects.append({
                                "kind": kind,
                                "resource": "DefaultResource",
                                "target": {"kind": "global"},
                            })
                continue

            # PredOpTrait: AllTypesMatch / TypesMatchWith / generic PredOpTrait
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
                            continue
                    # Fall through to OpaquePred if a TypedAttr property participated in AllTypesMatch
                if tr.is_sub_class_of("AllElementTypesMatch"):
                    vals = _get_str_list(tr, "values")
                    evars = [slot_elem_var[v] for v in vals if v in slot_elem_var]
                    if len(evars) >= 2:
                        _emit_same_elem_type(evars, f"pred{pred_idx}")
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
                            continue
                        if ".getElementType()" in xform:
                            if "MemRefType" in xform:
                                core.append({
                                    "kind": "termSat",
                                    "var": lhs_var,
                                    "constraint": tc_memref_of(tc_var(rhs_var), ranked=False),
                                })
                                continue
                            if "TensorType" in xform or "RankedTensorType" in xform:
                                core.append({
                                    "kind": "termSat",
                                    "var": lhs_var,
                                    "constraint": tc_tensor_of(tc_var(rhs_var), ranked=False),
                                })
                                continue
                            if "ShapedType" in xform:
                                core.append({
                                    "kind": "termSat",
                                    "var": lhs_var,
                                    "constraint": tc_any_of([
                                        tc_tensor_of(tc_var(rhs_var)),
                                        tc_memref_of(tc_var(rhs_var), ranked=False),
                                        tc_vector_of(tc_var(rhs_var)),
                                    ]),
                                })
                                continue
                # Unparsed PredOpTrait -> explicit argument-bound OpaquePred!
                opaques.append({
                    "id": f"ods.pred:{full_name}#{pred_idx}:{_get_str(tr, 'summary')[:48]}",
                    "termDeps": list(all_term_vars),
                    "intDeps": [],
                    "rangeDeps": list(all_range_vars),
                })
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
            elif tname == "DestinationStyleOpInterface::Trait":
                has_dps_iface = True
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
        r_single = single_block or rg.constraint.get_def_name() in ("SizedRegion", "MaxSizedRegion")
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
    if has_no_mem_effect or all_effects:
        eff_set: Dict[str, Any] = {"kind": "known", "effects": all_effects}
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

    # 6. Explicit Soundness Boundary for C++ verifiers (never silently drop!)
    if _get_bit(rec, "hasVerifier"):
        opaques.append({
            "id": f"ods.cpp_verifier:{full_name}",
            "termDeps": list(all_term_vars),
            "intDeps": [],
            "rangeDeps": list(all_range_vars),
        })
    if _get_bit(rec, "hasRegionVerifier"):
        opaques.append({
            "id": f"ods.cpp_region_verifier:{full_name}",
            "termDeps": list(all_term_vars),
            "intDeps": [],
            "rangeDeps": list(all_range_vars),
        })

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
        },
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


def load_dialect_schemas(td_path: str, include_dirs: Optional[List[str]] = None) -> Dict[str, Dict[str, Any]]:
    """Parse an upstream MLIR `.td` file via `eudsl-tblgen` and return `{full_op_name: OpSchema}`."""
    incs = include_dirs if include_dirs is not None else [default_mlir_include_dir()]
    rk = et.RecordKeeper()
    rk.parse_td(td_path, incs)
    recs = list(et.get_requested_op_definitions(rk))
    cpp_map: Dict[str, str] = {}
    dialect_cpp_map: Dict[Tuple[str, str], str] = {}
    schemas: Dict[str, Dict[str, Any]] = {}
    for rec in recs:
        op = et.Operator(rec)
        schema = operator_to_essence_schema(rec)
        full = f"{schema['dialect']}.{schema['name']}" if schema["dialect"] else schema["name"]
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


def load_upstream_dialects(dialects: Iterable[str] = ("builtin", "arith", "tensor", "scf", "memref", "func")) -> Dict[str, Dict[str, Any]]:
    """Load real upstream LLVM MLIR `.td` dialects via `eudsl-tblgen`."""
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
    }
    all_schemas: Dict[str, Dict[str, Any]] = {}
    for d in dialects:
        if d not in td_map:
            raise ValueError(f"Unknown dialect shortcut {d!r}; pass explicit .td path to load_dialect_schemas")
        for td_path in td_map[d]:
            all_schemas.update(load_dialect_schemas(td_path, [inc]))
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

    def derive(self, composite: Dict[str, Any], rounds: int = 8) -> Dict[str, Any]:
        return self._call(["derive", "--rounds", str(rounds)], composite)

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
    ) -> Dict[str, Any]:
        return self._call(
            ["connectable"],
            {
                "srcSchema": src_schema,
                "srcIdx": src_idx,
                "dstSchema": dst_schema,
                "dstIdx": dst_idx,
            },
        )


if __name__ == "__main__":
    schemas = load_upstream_dialects()
    kernel = EssenceKernel()
    summary = kernel.inspect_schemas(list(schemas.values()))
    print(json.dumps(summary, indent=2))
