"""Adapter from real MLIR ODS JSON (via llvm-tblgen) to the 6-dim unified Schema.

Strictly avoids importing `cppverify` or `cppcomp`.
- ODS type constraints, traits, attributes, structure, and symbol roles are imported declaratively.
- C++ `verify()`, `verifyRegions()`, interface `verify`, `inferReturnTypes`, and unmodeled Preds
  are emitted as explicit `Opaque` constraints with honest dependency tracking.
"""
from __future__ import annotations

import os
import re
from typing import Any, Dict, List, Mapping, Optional, Set, Tuple

from .constraints import (
    And,
    AttrDomain,
    AttrTypeEq,
    Bitwidth,
    Constraint,
    ElemEq,
    ElemKindIn,
    Eq,
    IsStatic,
    KindIn,
    LastDimScale,
    Opaque,
    Or,
    Pred,
    RankCmp,
    RankEq,
    ScalableEq,
    ShapeCompat,
    ShapeEq,
    Signless,
    WidthOrder,
)
from .dialect_registry import DialectRegistry, DialectSpec
from .interfaces import (
    apply_arith_select_rule,
    apply_cast_interface,
    apply_dps_interface,
    apply_linalg_transpose_interface,
    apply_offset_size_stride_interface,
    enrich_symbol_roles,
    has_complete_loop_like,
    has_complete_region_flows,
    is_modeled_contraction,
    region_flows_for,
)
from .schema import (
    AttrSpec,
    Effect,
    EffectsSpec,
    Op,
    PortGroup,
    PrimitiveImpl,
    RegionSpec,
    Registry,
    Schema,
    StructureSpec,
    SymbolRole,
    TraitsSpec,
)
from .types import AttrVar, TVar, TypeTerm

_WS = re.compile(r"\s+")


def _norm(s: str) -> str:
    return _WS.sub("", s)


def _configure_odsjson():
    """Lazily import `odsjson` and point SITE/TOOLS at the active venv/tools if needed."""
    import glob
    import odsjson as O

    if not os.path.isdir(O.SITE):
        try:
            import mlir._mlir_libs as libs
            cand = os.path.join(os.path.dirname(libs.__file__), "include")
            if os.path.isdir(cand):
                O.SITE = cand
        except ImportError:
            pass
    if not O.TOOLS:
        root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
        O.TOOLS = (
            glob.glob(f"{root}/../tools/mlir_native_tools-*.data/data/bin")
            + glob.glob(f"{root}/tools/mlir_native_tools-*.data/data/bin")
            + glob.glob("/tmp/nt/mlir_native_tools-*.data/data/bin")
        )
    return O


def _collect_traits(d: Mapping, t_ref: Any, out: List[Tuple[str, dict]]) -> None:  # type: ignore[name-defined]
    if not isinstance(t_ref, dict) or t_ref.get("kind") != "def":
        return
    name = t_ref["def"]
    tr = d.get(name)
    if not isinstance(tr, dict):
        return
    sc = tr.get("!superclasses") or []
    if "TraitList" in sc:
        for u in tr.get("traits") or []:
            _collect_traits(d, u, out)
    else:
        out.append((name, tr))


def _interface_closure(d: dict, traits: List[Tuple[str, dict]]) -> Set[str]:
    out: Set[str] = set()

    def add(name: str, tr: Optional[dict] = None) -> None:
        if tr is None:
            tr = d.get(name)
        if not isinstance(tr, dict):
            out.add(name)
            return
        sc = tr.get("!superclasses") or []
        if "TraitList" in sc:
            for u in tr.get("traits") or []:
                if isinstance(u, dict) and u.get("kind") == "def":
                    add(u["def"])
            return
        nm = tr.get("cppInterfaceName") or tr.get("trait") or name
        if nm in out:
            return
        out.add(nm)
        for b in tr.get("baseInterfaces") or []:
            if isinstance(b, dict) and b.get("kind") == "def":
                add(b["def"])

    for nm, tr in traits:
        add(nm, tr)
    return out


def _has_iface(closure: Set[str], target: str) -> bool:
    return any(x == target or x.endswith("::" + target) for x in closure)


def _short_iface_name(trait_str: str) -> str:
    s = trait_str
    if s.endswith("::Trait"):
        s = s[:-7]
    return s.split("::")[-1]


_EFF_KIND_MAP = {
    "Read": "Read",
    "Write": "Write",
    "Allocate": "Alloc",
    "Free": "Free",
}


def _parse_memory_effect(d: dict, ref: Any, target: Optional[str]) -> Optional[Effect]:
    if not isinstance(ref, dict) or ref.get("kind") != "def":
        return None
    r = d.get(ref["def"]) or {}
    sc = r.get("!superclasses") or []
    if "MemoryEffect" not in sc and "SideEffect" not in sc:
        return None
    eff_raw = (r.get("effect") or "").split("::")[-1]
    kind = _EFF_KIND_MAP.get(eff_raw)
    if kind is None:
        return None
    res_raw = (r.get("resource") or "DefaultResource").split("::")[-1]
    if res_raw.endswith("Resource"):
        res_raw = res_raw[:-8] or "Default"
    return Effect(kind=kind, resource=res_raw, target=target)


# Known simple ODS CPred leaf patterns -> declarative constraint list factory(target_tvar, elem_mode)
_SIMPLE_CPRED = [
    (re.compile(r"::llvm::isa<::mlir::IntegerType>\(\$_self\)"), lambda t, em: [(ElemKindIn if em else KindIn)(t, frozenset({"int"}))]),
    (re.compile(r"::llvm::isa<::mlir::FloatType>\(\$_self\)"), lambda t, em: [(ElemKindIn if em else KindIn)(t, frozenset({"float"}))]),
    (re.compile(r"::llvm::isa<::mlir::IndexType>\(\$_self\)"), lambda t, em: [(ElemKindIn if em else KindIn)(t, frozenset({"index"}))]),
    (re.compile(r"::llvm::isa<::mlir::ComplexType>\(\$_self\)"), lambda t, em: [(ElemKindIn if em else KindIn)(t, frozenset({"complex"}))]),
    (re.compile(r"::llvm::isa<::mlir::FunctionType>\(\$_self\)"), lambda t, em: [KindIn(t, frozenset({"fn"}))]),
    (re.compile(r"::llvm::isa<::mlir::TensorType>\(\$_self\)"), lambda t, em: [KindIn(t, frozenset({"tensor"}))]),
    (re.compile(r"::llvm::isa<::mlir::RankedTensorType>\(\$_self\)"), lambda t, em: [KindIn(t, frozenset({"tensor"})), RankCmp(t, ">=", 0)]),
    (re.compile(r"::llvm::isa<::mlir::MemRefType>\(\$_self\)"), lambda t, em: [KindIn(t, frozenset({"memref"})), RankCmp(t, ">=", 0)]),
    (re.compile(r"::llvm::isa<::mlir::BaseMemRefType>\(\$_self\)"), lambda t, em: [KindIn(t, frozenset({"memref"}))]),
    (re.compile(r"::llvm::isa<::mlir::VectorType>\(\$_self\)"), lambda t, em: [KindIn(t, frozenset({"vector"}))]),
    (re.compile(r"::llvm::isa<::mlir::FixedVectorType>\(\$_self\)"), lambda t, em: [KindIn(t, frozenset({"vector"})), RankCmp(t, ">=", 0)]),
    (re.compile(r"::llvm::isa<::mlir::ScalableVectorType>\(\$_self\)"), lambda t, em: [KindIn(t, frozenset({"vector"})), RankCmp(t, ">=", 0)]),
    (re.compile(r"isStrided\(\)"), lambda t, em: [KindIn(t, frozenset({"memref"})), RankCmp(t, ">=", 0)]),
    (re.compile(r"::llvm::isa<::mlir::ShapedType>\(\$_self\)"), lambda t, em: [KindIn(t, frozenset({"tensor", "memref", "vector"}))]),
    (re.compile(r"\$_self\.isSignlessInteger\(\)"), lambda t, em: [(ElemKindIn if em else KindIn)(t, frozenset({"int"})), Signless(t)]),
    (re.compile(r"\$_self\.isSignlessInteger\((\d+)\)"), lambda t, em, w: [(ElemKindIn if em else KindIn)(t, frozenset({"int"})), Signless(t), Bitwidth(t, "==", int(w))]),
    (re.compile(r"\$_self\.isSignlessIntOrIndex\(\)"), lambda t, em: [Or((And(((ElemKindIn if em else KindIn)(t, frozenset({"int"})), Signless(t))), (ElemKindIn if em else KindIn)(t, frozenset({"index"}))))]),
    (re.compile(r"\$_self\.isSignlessIntOrIndexOrFloat\(\)"), lambda t, em: [Or((And(((ElemKindIn if em else KindIn)(t, frozenset({"int"})), Signless(t))), (ElemKindIn if em else KindIn)(t, frozenset({"index", "float"}))))]),
    (re.compile(r"\$_self\.isSignlessIntOrFloat\(\)"), lambda t, em: [Or((And(((ElemKindIn if em else KindIn)(t, frozenset({"int"})), Signless(t))), (ElemKindIn if em else KindIn)(t, frozenset({"float"}))))]),
    (re.compile(r"hasStaticShape\(\)"), lambda t, em: [IsStatic(t)]),
    (re.compile(r"hasRank\(\)"), lambda t, em: [RankCmp(t, ">=", 0)]),
    (re.compile(r"getRank\(\)(==|>=|>)(\d+)"), lambda t, em, op, n: [RankCmp(t, op, int(n))]),
]


def _translate_type_constraint(
    d: dict,
    rec_name: str,
    target: TVar,
    elem_mode: bool = False,
) -> Tuple[List[Constraint], bool]:
    """Best-effort translation of an ODS TypeConstraint/Pred record into declarative constraints.

    Returns (constraints, complete). If complete is False, caller attaches an Opaque note.
    """
    r = d.get(rec_name)
    if not isinstance(r, dict):
        return [], False
    sc = r.get("!superclasses") or []

    if rec_name == "AnyType" or "TruePred" in sc:
        return [], True
    if rec_name == "SignlessFixedWidthIntegerLike":
        return [KindIn(target, frozenset({"int", "tensor", "vector"})), ElemKindIn(target, frozenset({"int"})), Signless(target)], True
    if rec_name == "IndexCastTypeConstraint":
        return [KindIn(target, frozenset({"int", "index", "tensor", "vector"})), ElemKindIn(target, frozenset({"int", "index"}))], True
    if rec_name == "BitcastTypeConstraint":
        return [KindIn(target, frozenset({"int", "float", "tensor", "vector"})), ElemKindIn(target, frozenset({"int", "float"}))], True
    if "SignlessIntegerLike" in rec_name:
        return [KindIn(target, frozenset({"int", "tensor", "vector"})), ElemKindIn(target, frozenset({"int"})), Signless(target)], True
    if "SignlessIntegerOrIndex" in rec_name or "SignlessIntOrIndex" in rec_name:
        elem_ok = Or((And((ElemKindIn(target, frozenset({"int"})), Signless(target))), ElemKindIn(target, frozenset({"index"}))))
        if "Like" in rec_name:
            return [KindIn(target, frozenset({"int", "index", "tensor", "vector"})), ElemKindIn(target, frozenset({"int", "index"})), elem_ok], True
        return [KindIn(target, frozenset({"int", "index"})), ElemKindIn(target, frozenset({"int", "index"})), elem_ok], True
    if rec_name in ("FloatLike", "AnyFloatLike"):
        return [KindIn(target, frozenset({"float", "tensor", "vector"})), ElemKindIn(target, frozenset({"float"}))], True
    if rec_name == "AnyFloat":
        return [KindIn(target, frozenset({"float"}))], True
    if rec_name == "AnyInteger":
        return [KindIn(target, frozenset({"int"}))], True
    if rec_name == "AnySignlessInteger":
        return [KindIn(target, frozenset({"int"})), Signless(target)], True
    if rec_name == "Index":
        return [KindIn(target, frozenset({"index"}))], True
    if rec_name == "FunctionType":
        return [KindIn(target, frozenset({"fn"}))], True
    if rec_name == "AnyShaped":
        return [KindIn(target, frozenset({"tensor", "memref", "vector"}))], True
    if rec_name == "TensorOrMemref":
        return [KindIn(target, frozenset({"tensor", "memref"}))], True
    if rec_name == "AnyTensor":
        return [KindIn(target, frozenset({"tensor"}))], True
    if rec_name == "AnyRankedTensor":
        return [KindIn(target, frozenset({"tensor"})), RankCmp(target, ">=", 0)], True
    if rec_name == "AnyStaticShapeTensor":
        return [KindIn(target, frozenset({"tensor"})), IsStatic(target)], True
    if rec_name == "AnyMemRef":
        return [KindIn(target, frozenset({"memref"})), RankCmp(target, ">=", 0)], True
    if rec_name == "AnyRankedOrUnrankedMemRef":
        return [KindIn(target, frozenset({"memref"}))], True
    if rec_name == "AnyStridedMemRef":
        return [KindIn(target, frozenset({"memref"})), RankCmp(target, ">=", 0)], True
    if rec_name == "AnyNon0RankedOrUnrankedMemRef":
        return [KindIn(target, frozenset({"memref"})), RankCmp(target, "!=", 0)], True
    if rec_name == "AnyNon0RankedOrUnrankedTensor":
        return [KindIn(target, frozenset({"tensor"})), RankCmp(target, "!=", 0)], True
    if rec_name == "AnyStaticShapeMemRef":
        return [KindIn(target, frozenset({"memref"})), IsStatic(target)], True
    if rec_name in ("AnyVectorOfAnyRank", "AnyFixedVectorOfAnyRank"):
        return [KindIn(target, frozenset({"vector"}))], True
    if rec_name == "AnyVectorOfNonZeroRank":
        return [KindIn(target, frozenset({"vector"})), RankCmp(target, ">=", 1)], True
    if rec_name == "I1":
        return [KindIn(target, frozenset({"int"})), Signless(target), Bitwidth(target, "==", 1)], True
    if rec_name == "BoolLike":
        return [KindIn(target, frozenset({"int", "tensor", "vector"})), ElemKindIn(target, frozenset({"int"})), Signless(target), Bitwidth(target, "==", 1)], True
    if rec_name.startswith("I") and rec_name[1:].isdigit():
        return [KindIn(target, frozenset({"int"})), Signless(target), Bitwidth(target, "==", int(rec_name[1:]))], True

    # Inspect predicate tree
    pred_ref = r.get("predicate")
    if isinstance(pred_ref, dict) and pred_ref.get("kind") == "def":
        return _translate_pred(d, pred_ref["def"], target, elem_mode)
    return [], False


def _translate_pred(d: dict, pred_name: str, target: TVar, elem_mode: bool = False) -> Tuple[List[Constraint], bool]:
    r = d.get(pred_name)
    if not isinstance(r, dict):
        return [], False
    sc = r.get("!superclasses") or []
    if "TruePred" in sc or pred_name == "TruePred":
        return [], True
    if "CPred" in sc:
        txt = _norm(r.get("predExpr") or "")
        if txt in ("true", "(true)"):
            return [], True
        for rx, fn in _SIMPLE_CPRED:
            m = rx.search(txt)
            if m:
                if m.groups():
                    return fn(target, elem_mode, *m.groups()), True
                return fn(target, elem_mode), True
        return [], False
    if "And" in sc:
        out: List[Constraint] = []
        ok = True
        for c in r.get("children") or []:
            if isinstance(c, dict) and c.get("kind") == "def":
                cs, ck = _translate_pred(d, c["def"], target, elem_mode)
                out.extend(cs)
                ok = ok and ck
        return out, ok
    if "Or" in sc:
        # Special sound pattern: Or(isSignlessInteger, isUnsignedInteger, isSignedInteger, ...) -> any int
        child_defs = [
            c["def"] for c in (r.get("children") or [])
            if isinstance(c, dict) and c.get("kind") == "def"
        ]
        child_exprs = [
            _norm((d.get(cd) or {}).get("predExpr") or "")
            if "CPred" in ((d.get(cd) or {}).get("!superclasses") or [])
            else ""
            for cd in child_defs
        ]
        has_all_int_signs = (
            any("$_self.isSignlessInteger()" in e for e in child_exprs)
            and any("$_self.isUnsignedInteger()" in e for e in child_exprs)
            and any("$_self.isSignedInteger()" in e for e in child_exprs)
        )
        branches: List[Constraint] = []
        ok = True
        added_any_int = False
        for cd, expr in zip(child_defs, child_exprs):
            if has_all_int_signs and (
                "$_self.isSignlessInteger()" in expr
                or "$_self.isUnsignedInteger()" in expr
                or "$_self.isSignedInteger()" in expr
            ):
                if not added_any_int:
                    branches.append((ElemKindIn if elem_mode else KindIn)(target, frozenset({"int"})))
                    added_any_int = True
                continue
            cs, ck = _translate_pred(d, cd, target, elem_mode)
            if ck and not cs:
                return [], True
            if ck and len(cs) == 1:
                branches.append(cs[0])
            elif ck and len(cs) > 1:
                branches.append(And(tuple(cs)))
            else:
                ok = False
        if ok and branches:
            # Merge KindIn/ElemKindIn unions cleanly
            if all(isinstance(b, KindIn) and b.t == target for b in branches):
                merged: Set[str] = set()
                for b in branches:
                    merged.update(b.kinds)  # type: ignore[attr-defined]
                return [KindIn(target, frozenset(merged))], True
            if all(isinstance(b, ElemKindIn) and b.t == target for b in branches):
                merged = set()
                for b in branches:
                    merged.update(b.kinds)  # type: ignore[attr-defined]
                return [ElemKindIn(target, frozenset(merged))], True
            return [Or(tuple(branches))], True
        return [], False
    if "SubstLeaves" in sc:
        rep = _norm(r.get("replacement") or "")
        kids = r.get("children") or ([r["child"]] if r.get("child") else [])
        if len(kids) == 1 and isinstance(kids[0], dict) and kids[0].get("kind") == "def":
            if "getElementType" in rep:
                return _translate_pred(d, kids[0]["def"], target, elem_mode=True)
            return _translate_pred(d, kids[0]["def"], target, elem_mode)
    if "Concat" in sc:
        # ShapedContainerType wraps element predicates in:
        #   Concat("[](::mlir::Type elementType) { return ", child, "; }(::llvm::cast<::mlir::ShapedType>($_self).getElementType())")
        prefix = _norm(r.get("prefix") or "")
        suffix = _norm(r.get("suffix") or "")
        kids = r.get("children") or ([r["child"]] if r.get("child") else [])
        if len(kids) == 1 and isinstance(kids[0], dict) and kids[0].get("kind") == "def":
            if "getElementType" in suffix or "elementType" in prefix:
                return _translate_pred(d, kids[0]["def"], target, elem_mode=True)
            return _translate_pred(d, kids[0]["def"], target, elem_mode)
    return [], False


def _attr_spec_from_ods(d: dict, con: str, name: str) -> AttrSpec:
    r = d.get(con) or {}
    sc = r.get("!superclasses") or []
    opt = (
        con in ("UnitAttr", "UnitProp")
        or any(k in sc for k in ("OptionalAttr", "DefaultValuedAttr", "DefaultValuedOptionalAttr", "UnitAttr", "UnitProp"))
        or r.get("isOptional") == 1
        or bool((r.get("defaultValue") or "").strip())
    )
    dflt = (r.get("defaultValue") or "").strip() or None
    if con in ("UnitAttr", "UnitProp") or "UnitAttr" in sc or "UnitProp" in sc:
        dflt = False
    base_ref = r.get("baseAttr")
    base = base_ref["def"] if isinstance(base_ref, dict) and base_ref.get("kind") == "def" else con
    br = d.get(base) or {}
    domain: Optional[Tuple[str, Any]] = None
    ens = br.get("enumerants")
    if not ens:
        eref = br.get("enum")
        if isinstance(eref, dict) and eref.get("kind") == "def":
            ens = (d.get(eref["def"]) or {}).get("enumerants")
    if ens:
        vals = []
        for e in ens:
            if isinstance(e, dict) and e.get("kind") == "def":
                er = d.get(e["def"]) or {}
                v = er.get("str") or er.get("symbol")
                if v is not None:
                    vals.append(v)
                iv = er.get("value")
                if isinstance(iv, int):
                    vals.append(iv)
        if vals:
            domain = ("enum", tuple(dict.fromkeys(vals)))
            if isinstance(dflt, str) and dflt not in vals:
                tail = dflt.split("::")[-1]
                if tail in vals:
                    dflt = tail
    elif "BoolAttr" in base or "UnitAttr" in base or "BoolProp" in base:
        domain = ("bool", None)
        if dflt == "false":
            dflt = False
        elif dflt == "true":
            dflt = True
    elif "SymbolRefAttr" in base or "FlatSymbolRefAttr" in base:
        domain = ("sym_ref", None)
    elif "TypeAttr" in base:
        domain = ("type", None)
    return AttrSpec(name=name, required=not opt, default=dflt, domain=domain, summary=(br.get("summary") or "")[:80])


def import_op(dialect: str, opname: str) -> Op:
    """Import a single MLIR op from ODS JSON into a unified 6-dim Op."""
    O = _configure_odsjson()
    d = O.records(dialect)
    rec = d[O.ops(dialect)[opname]]

    def unwrap_var(c: str) -> str:
        rr = d.get(c) or {}
        if "OpVariable" in (rr.get("!superclasses") or []):
            cr = rr.get("constraint")
            if isinstance(cr, dict) and cr.get("kind") == "def":
                return cr["def"]
        return c

    def base_arity(c: str) -> Tuple[str, str]:
        rr = d.get(c) or {}
        sc = rr.get("!superclasses") or []
        if "VariadicOfVariadic" in sc or "Variadic" in sc:
            bt = rr.get("baseType")
            return (bt["def"] if isinstance(bt, dict) and bt.get("kind") == "def" else c), "var"
        if "Optional" in sc:
            bt = rr.get("baseType")
            return (bt["def"] if isinstance(bt, dict) and bt.get("kind") == "def" else c), "opt"
        return c, "one"

    inputs: List[PortGroup] = []
    outputs: List[PortGroup] = []
    attrs: List[AttrSpec] = []
    constraints: List[Constraint] = []
    opaques: List[Opaque] = []
    port_effects: List[Effect] = []

    def collect_port_effects(raw_c: str, pname: str) -> None:
        rr = d.get(raw_c) or {}
        if "OpVariable" in (rr.get("!superclasses") or []):
            for dec in rr.get("decorators") or []:
                eff = _parse_memory_effect(d, dec, pname)
                if eff is not None:
                    port_effects.append(eff)

    for idx, (c, nm) in enumerate(O.dag_args(rec.get("arguments"))):
        if not isinstance(c, str):
            continue
        pname = nm or f"in{idx}"
        uc = unwrap_var(c)
        sc = (d.get(uc) or {}).get("!superclasses") or []
        if "TypeConstraint" in sc:
            bc, arity = base_arity(uc)
            inputs.append(PortGroup(pname, arity))
            collect_port_effects(c, pname)
            if arity in ("one", "opt", "var"):
                cs, ok = _translate_type_constraint(d, bc, TVar(pname))
                constraints.extend(cs)
                if not ok and arity == "one":
                    opaques.append(Opaque(f"ods.type:{bc}", (TVar(pname),), f"ODS TypeConstraint {bc}"))
        else:
            attrs.append(_attr_spec_from_ods(d, uc, pname))

    for idx, (c, nm) in enumerate(O.dag_args(rec.get("results"))):
        if not isinstance(c, str):
            continue
        pname = nm or f"res{idx}"
        bc, arity = base_arity(unwrap_var(c))
        outputs.append(PortGroup(pname, arity))
        collect_port_effects(c, pname)
        if arity in ("one", "opt", "var"):
            cs, ok = _translate_type_constraint(d, bc, TVar(pname))
            constraints.extend(cs)
            if not ok and arity == "one":
                opaques.append(Opaque(f"ods.type:{bc}", (TVar(pname),), f"ODS TypeConstraint {bc}"))

    all_port_terms: Tuple[TypeTerm | AttrVar, ...] = tuple(TVar(p.name) for p in inputs + outputs) + tuple(AttrVar(a.name) for a in attrs)

    # Traits & Interfaces
    raw_traits: List[Tuple[str, dict]] = []
    for t in rec.get("traits") or []:
        _collect_traits(d, t, raw_traits)
    closure = _interface_closure(d, raw_traits)

    # Index OpInterfaces by trait name for verify detection
    iface_by_trait: Dict[str, dict] = {}
    for iname in d.get("!instanceof", {}).get("OpInterface", []):
        ir = d.get(iname) or {}
        if not ir.get("!anonymous") and ir.get("trait"):
            iface_by_trait[ir["trait"]] = ir

    derived_traits: Set[str] = set()
    parametric_traits: Set[str] = set()
    has_no_mem_effect = False
    has_recursive_mem = False
    has_mem_effects_list = False
    effects: List[Effect] = []

    single_in = [p.name for p in inputs if p.arity == "one"]
    single_out = [p.name for p in outputs if p.arity == "one"]
    all_single = single_in + single_out
    all_one = (len(single_in) == len(inputs)) and (len(single_out) == len(outputs))

    for tname, tr in raw_traits:
        sc = tr.get("!superclasses") or []
        trait_str = tr.get("trait") or tname
        if trait_str == "SameOperandsAndResultType":
            derived_traits.add("SameOperandsAndResultType")
            if all_one and len(all_single) >= 2:
                for p in all_single[1:]:
                    constraints.append(Eq(TVar(all_single[0]), TVar(p)))
        elif trait_str == "SameTypeOperands":
            if len(single_in) == len(inputs) and len(single_in) >= 2:
                for p in single_in[1:]:
                    constraints.append(Eq(TVar(single_in[0]), TVar(p)))
        elif trait_str == "SameOperandsAndResultShape":
            # Note: `memref.cast` carries SameOperandsAndResultShape in ODS, which in MLIR
            # means *compatible* shapes (verifyCompatibleShapes: 4x <-> ?x <-> *x), not strict ShapeEq!
            if opname == "memref.cast":
                if all_one and len(all_single) >= 2:
                    for p in all_single[1:]:
                        constraints.append(ShapeCompat(TVar(all_single[0]), TVar(p)))
            else:
                derived_traits.add("AllShapesMatch")
                if all_one and len(all_single) >= 2:
                    for p in all_single[1:]:
                        constraints.append(ShapeEq(TVar(all_single[0]), TVar(p)))
        elif trait_str == "SameOperandsAndResultElementType":
            derived_traits.add("AllElementTypesMatch")
            if all_one and len(all_single) >= 2:
                for p in all_single[1:]:
                    constraints.append(ElemEq(TVar(all_single[0]), TVar(p)))
        elif trait_str == "SameOperandsAndResultRank":
            if all_one and len(all_single) >= 2:
                for p in all_single[1:]:
                    constraints.append(RankEq(TVar(all_single[0]), TVar(p)))
        elif trait_str == "Elementwise":
            # MLIR Elementwise trait: all *non-scalar* (tensor/vector) operands & results share shape
            # and container, while scalar operands (e.g. scalar i1 in arith.select) are allowed alongside shaped ones.
            derived_traits.add("Elementwise")
            if opname != "arith.select" and all_one and len(all_single) >= 2:
                for p in all_single[1:]:
                    constraints.append(ShapeEq(TVar(all_single[0]), TVar(p)))
        elif any(k in sc for k in ("AllTypesMatch", "AllElementTypesMatch", "AllRanksMatch", "AllShapesMatch")):
            vals = tr.get("values") or []
            port_names = {p.name for p in inputs + outputs}
            attr_names = {a.name for a in attrs}
            if len(vals) >= 2:
                if all(v in port_names for v in vals):
                    cls = Eq if "AllTypesMatch" in sc else (ElemEq if "AllElementTypesMatch" in sc else (RankEq if "AllRanksMatch" in sc else ShapeEq))
                    for v in vals[1:]:
                        constraints.append(cls(TVar(vals[0]), TVar(v)))
                elif "AllTypesMatch" in sc and all(v in (port_names | attr_names) for v in vals):
                    p_vals = [v for v in vals if v in port_names]
                    a_vals = [v for v in vals if v in attr_names]
                    if p_vals:
                        for v in p_vals[1:]:
                            constraints.append(Eq(TVar(p_vals[0]), TVar(v)))
                        for av in a_vals:
                            constraints.append(AttrTypeEq(AttrVar(av), TVar(p_vals[0])))
                    else:
                        opaques.append(Opaque(f"ods.AllTypesMatch:{opname}", all_port_terms, f"attr-only match {vals}"))
                else:
                    opaques.append(Opaque(f"ods.AllTypesMatch:{opname}", all_port_terms, f"attr-port match {vals}"))
        elif "TypesMatchWith" in sc:
            xf = _norm(tr.get("transformer") or "")
            lhs, rhs = tr.get("lhs"), tr.get("rhs")
            port_names = {p.name for p in inputs + outputs}
            if lhs and rhs:
                if lhs not in port_names or rhs not in port_names:
                    # One side is an attribute (e.g. TypedAttr `value` on arith.constant)
                    opaques.append(Opaque(f"ods.TypesMatchWith:{opname}", all_port_terms, f"attr-port match {lhs}<->{rhs}"))
                elif xf in ("$_self", "::llvm::cast<Type>($_self)"):
                    constraints.append(Eq(TVar(lhs), TVar(rhs)))
                elif "getElementType()" in xf:
                    constraints.append(ElemEq(TVar(lhs), TVar(rhs)))
                elif "getI1SameShape" in xf:
                    constraints.append(ShapeEq(TVar(lhs), TVar(rhs)))
                    constraints.append(Bitwidth(TVar(rhs), "==", 1))
                elif "ResultIsHalfSourceVectorType" in sc or tname == "ResultIsHalfSourceVectorType" or "getDimSize(lastDim)/2" in xf.replace(" ", ""):
                    constraints.extend([
                        ElemEq(TVar(lhs), TVar(rhs)),
                        ScalableEq(TVar(lhs), TVar(rhs)),
                        LastDimScale(TVar(lhs), TVar(rhs), 1, 2, rank0_out=None),
                    ])
                elif "ResultIsDoubleSourceVectorType" in sc or tname == "ResultIsDoubleSourceVectorType" or "getDimSize(lastDim)*2" in xf.replace(" ", ""):
                    constraints.extend([
                        ElemEq(TVar(lhs), TVar(rhs)),
                        ScalableEq(TVar(lhs), TVar(rhs)),
                        LastDimScale(TVar(lhs), TVar(rhs), 2, 1, rank0_out=2),
                    ])
                else:
                    opaques.append(Opaque(f"ods.TypesMatchWith:{opname}", (TVar(lhs), TVar(rhs)), f"transformer={xf[:60]}"))
        elif "MemoryEffects" in sc or trait_str.startswith("MemoryEffects"):
            has_mem_effects_list = True
            eff_list = tr.get("effects") or []
            if not eff_list:
                has_no_mem_effect = True
            else:
                for ef_ref in eff_list:
                    eff = _parse_memory_effect(d, ef_ref, None)
                    if eff is not None:
                        effects.append(eff)
        elif trait_str == "HasRecursiveMemoryEffects":
            has_recursive_mem = True
        elif trait_str in ("AlwaysSpeculatableImplTrait", "AlwaysSpeculatable"):
            derived_traits.add("Speculatable")
        elif trait_str in ("IsTerminator", "ReturnLike"):
            derived_traits.add(trait_str)
        elif trait_str == "NoTerminator":
            derived_traits.add("NoTerminator")
        elif trait_str == "Commutative":
            derived_traits.add("Commutative")
        elif "OpInterfaceTrait" in sc or "InterfaceTrait" in sc or "DeclareOpInterfaceMethods" in sc:
            it = iface_by_trait.get(trait_str) or tr
            short = _short_iface_name(trait_str)
            if short in ("IndexingMapOpInterface", "RegionBranchOpInterface", "LoopLikeOpInterface", "DestinationStyleOpInterface", "InferTypeOpInterface", "CastOpInterface", "FunctionOpInterface"):
                parametric_traits.add(short)
            if it.get("verify"):
                opaques.append(Opaque(f"iface.verify:{short}", all_port_terms, f"Interface verify {short}"))

    # Explicit C++ verify / verifyRegions -> Opaque
    if rec.get("hasVerifier"):
        opaques.append(Opaque(f"cpp.verify:{opname}", all_port_terms, "C++ Op::verify()"))
    if rec.get("hasRegionVerifier"):
        opaques.append(Opaque(f"cpp.verifyRegions:{opname}", all_port_terms, "C++ Op::verifyRegions()"))

    # Apply general declarative interface rules (reduces boilerplate Opaques cleanly)
    if "CastOpInterface" in parametric_traits:
        if apply_cast_interface(opname, inputs, outputs, constraints, opaques):
            if opname not in ("tensor.cast", "tensor.bitcast", "memref.cast"):
                derived_traits.add("AllShapesMatch")
            cleared = {"iface.verify:CastOpInterface", f"cpp.verify:{opname}"}
            if opname == "memref.memory_space_cast":
                cleared.add("iface.verify:MemorySpaceCastOpInterface")
            opaques = [o for o in opaques if o.id not in cleared]
    if "DestinationStyleOpInterface" in parametric_traits:
        if apply_dps_interface(opname, inputs, outputs, constraints):
            opaques = [o for o in opaques if o.id != "iface.verify:DestinationStyleOpInterface"]
    if opname in ("tensor.dim", "memref.dim"):
        opaques = [o for o in opaques if o.id != "iface.verify:ShapedDimOpInterface"]
    if opname == "func.call_indirect":
        opaques = [o for o in opaques if o.id != "ods.TypesMatchWith:func.call_indirect"]
    if apply_offset_size_stride_interface(opname, inputs, outputs, constraints):
        opaques = [o for o in opaques if o.id != "iface.verify:OffsetSizeAndStrideOpInterface"]
    # RegionBranchTerminatorOpInterface verify is pure compile-time static_assert on IsTerminator/ZeroResults/ZeroSuccessors
    opaques = [o for o in opaques if o.id != "iface.verify:RegionBranchTerminatorOpInterface"]
    # BranchOpInterface & WeightedBranchOpInterface for cf.br / cf.cond_br enforced by derive._collect_cfg_branch_constraints
    if opname in ("cf.br", "cf.cond_br"):
        opaques = [
            o for o in opaques
            if o.id not in ("iface.verify:BranchOpInterface", "iface.verify:WeightedBranchOpInterface")
        ]
    # RegionBranchOpInterface / LoopLikeOpInterface covered by unified RegionFlow
    if has_complete_region_flows(opname):
        opaques = [o for o in opaques if o.id != "iface.verify:RegionBranchOpInterface"]
    if has_complete_loop_like(opname):
        opaques = [o for o in opaques if o.id != "iface.verify:LoopLikeOpInterface"]
    if opname == "scf.if":
        opaques = [o for o in opaques if o.id != "iface.verify:InferTypeOpInterface"]
    if apply_arith_select_rule(opname, inputs, outputs, constraints):
        opaques = [o for o in opaques if o.id != "cpp.verify:arith.select"]
    if opname in (
        "func.return",
        "tensor.extract",
        "tensor.insert",
        "tensor.concat",
        "tensor.empty",
        "tensor.collapse_shape",
        "memref.load",
        "memref.store",
        "scf.if",
        "scf.execute_region",
        "affine.apply",
        "affine.min",
        "affine.max",
    ):
        opaques = [o for o in opaques if o.id != f"cpp.verify:{opname}"]
    if is_modeled_contraction(opname):
        opaques = [
            o for o in opaques
            if o.id not in (
                "iface.verify:LinalgOp",
                "iface.verify:ContractionOpInterface",
                f"cpp.verify:{opname}",
            )
        ]
    if apply_linalg_transpose_interface(opname, inputs, outputs, constraints):
        opaques = [o for o in opaques if o.id not in ("iface.verify:LinalgOp", "cpp.verify:linalg.transpose")]
    if opname == "linalg.fill":
        opaques = [o for o in opaques if o.id not in ("iface.verify:LinalgOp", "iface.verify:FillOpInterface")]
    if opname == "linalg.copy":
        opaques = [o for o in opaques if o.id != "iface.verify:LinalgOp"]

    # Structure
    reg_args = O.dag_args(rec.get("regions"))
    regions = tuple(RegionSpec(nm or f"region{i}", "Graph" if _has_iface(closure, "HasOnlyGraphRegion") else "SSACFG") for i, (_, nm) in enumerate(reg_args))
    flows = region_flows_for(opname)
    structure = StructureSpec(
        regions=regions,
        flows=flows,
        isolated_from_above=_has_iface(closure, "IsIsolatedFromAbove"),
        alloc_scope=_has_iface(closure, "AutomaticAllocationScope"),
        has_successors=bool(O.dag_args(rec.get("successors"))),
    )
    if structure.isolated_from_above:
        derived_traits.add("IsolatedFromAbove")

    # Symbols
    symbols: List[SymbolRole] = []
    if _has_iface(closure, "SymbolOpInterface"):
        symbols.append(SymbolRole("definer", name_attr="sym_name", vis_attr="sym_visibility"))
    if _has_iface(closure, "SymbolTable"):
        symbols.append(SymbolRole("table"))
    if _has_iface(closure, "SymbolUserOpInterface"):
        symbols.append(SymbolRole("user"))
    symbols = enrich_symbol_roles(opname, symbols)

    # Effects: combine port-level MemoryEffects decorators + op-level MemoryEffects trait
    all_effs = tuple(dict.fromkeys(port_effects + effects))
    if all_effs:
        effects_spec = EffectsSpec(effects=all_effs)
    elif has_no_mem_effect or (_has_iface(closure, "Pure") and not has_recursive_mem):
        effects_spec = EffectsSpec()
        derived_traits.add("Pure")
    elif has_recursive_mem and not has_mem_effects_list:
        effects_spec = EffectsSpec()
    else:
        effects_spec = EffectsSpec(unknown_effects=True)

    if not outputs:
        derived_traits.add("ZeroResults")
    elif len(outputs) == 1 and outputs[0].arity == "one":
        derived_traits.add("OneResult")

    # Deduplicate constraints & opaques
    schema = Schema(
        name=opname,
        inputs=tuple(inputs),
        outputs=tuple(outputs),
        attrs=tuple(attrs),
        constraints=tuple(dict.fromkeys(constraints)),
        structure=structure,
        symbols=tuple(symbols),
        effects=effects_spec,
        traits=TraitsSpec(
            derived=frozenset(derived_traits),
            parametric=frozenset(parametric_traits),
            opaque=tuple(dict.fromkeys(opaques)),
        ),
    )
    dia, short_nm = opname.split(".", 1)
    return Op(schema=schema, impl=PrimitiveImpl(dia, short_nm))


def import_dialect(
    dialect: str,
    registry: Optional[Registry] = None,
    dialect_registry: Optional[DialectRegistry] = None,
) -> Dict[str, Any]:
    """Import all ops of an MLIR dialect and return a summary ledger."""
    O = _configure_odsjson()
    opnames = sorted(O.ops(dialect))
    clean = 0
    with_opaque = 0
    opaque_kinds: Dict[str, int] = {}
    iface_violations: List[str] = []
    if dialect_registry is not None:
        dialect_registry.register_dialect(DialectSpec(name=dialect, ops=tuple(opnames)))
    for opname in opnames:
        op = import_op(dialect, opname)
        if registry is not None:
            registry.register(op)
        if dialect_registry is not None:
            ok_if, errs_if = dialect_registry.verify_op_interfaces(op)
            if not ok_if:
                iface_violations.extend(errs_if)
        if not op.schema.traits.opaque:
            clean += 1
        else:
            with_opaque += 1
            for o in op.schema.traits.opaque:
                cat = o.id.split(":", 1)[0]
                opaque_kinds[cat] = opaque_kinds.get(cat, 0) + 1
    ledger: Dict[str, Any] = {
        "dialect": dialect,
        "total": len(opnames),
        "fully_declarative": clean,
        "with_opaque": with_opaque,
        "opaque_kinds": opaque_kinds,
    }
    if dialect_registry is not None:
        ledger["interface_violations"] = iface_violations
    return ledger
