"""Bidirectional bridge between real MLIR (`mlir.ir`) and `model/meta` Graph/Module IR.

Strictly stops at MLIR builtin/upstream dialects & native MLIR Verifier (no LLVM lowering or JIT):
  1. Importing real MLIR `func.func` / `builtin.module` into `GraphImpl` / `FuncDef` / `ModuleIR`.
  2. Emitting `GraphImpl` / `FuncDef` / `ModuleIR` back to valid MLIR generic assembly
     (preserving multi-block CFGs, nested regions, inherent properties, discardable metadata,
     `operandSegmentSizes`, `SymbolTable` declarations/definitions, and `loc("node:<id>")`).
  3. Native MLIR Verifier invocation with node-level Location diagnostic attribution (`VerifyResult`).
  4. Differential auditing (`diff_composite_cases`) against the native MLIR Verifier.
"""
from __future__ import annotations

import re
from dataclasses import dataclass, field
from typing import Any, Dict, List, Mapping, Optional, Sequence, Tuple

from .affine_model import AffineMap, parse_affine_map
from .check import Verdict, check_instance
from .schema import Block, GraphImpl, Node, Region, Schema


_NODE_LOC_RE = re.compile(r'loc\("node:([^"]+)"\)')


@dataclass(frozen=True)
class Diagnostic:
    """A native MLIR diagnostic mapped back to a frontend node id (if present)."""
    node_id: Optional[str]
    location: str
    message: str


@dataclass(frozen=True)
class VerifyResult:
    """Result of running the native MLIR parser + verifier with diagnostic attribution."""
    ok: bool
    diagnostics: Tuple[Diagnostic, ...] = ()

    def node_ids(self) -> Tuple[str, ...]:
        return tuple(d.node_id for d in self.diagnostics if d.node_id is not None)


@dataclass(frozen=True)
class FuncDef:
    """A `func.func` declaration or definition with full SSA value type map."""
    name: str
    graph: Optional[GraphImpl]
    in_types: Tuple[Tuple[str, str], ...]
    out_types: Tuple[Tuple[str, str], ...]
    value_types: Tuple[Tuple[str, str], ...] = ()
    visibility: str = "public"  # "public" | "private" | "nested"
    metadata: Tuple[Tuple[str, Any], ...] = ()

    @property
    def is_declaration(self) -> bool:
        return self.graph is None

    def value_type_dict(self) -> Dict[str, str]:
        d = dict(self.value_types)
        d.update(self.in_types)
        d.update(self.out_types)
        return d


@dataclass(frozen=True)
class ModuleIR:
    """A `builtin.module` containing multiple functions (definitions & declarations)."""
    funcs: Tuple[FuncDef, ...]
    sym_name: Optional[str] = None
    metadata: Tuple[Tuple[str, Any], ...] = ()

    def func_map(self) -> Dict[str, FuncDef]:
        return {f.name: f for f in self.funcs}


def _py_attr(attr: Any) -> Any:
    """Convert an mlir.ir.Attribute to a simple Python value when possible."""
    from mlir import ir

    if isinstance(attr, ir.UnitAttr):
        return True
    if isinstance(attr, ir.BoolAttr):
        return bool(attr.value)
    if isinstance(attr, ir.IntegerAttr):
        try:
            if hasattr(attr.type, "width") and attr.type.width > 64:
                return str(attr)
        except Exception:
            pass
        return int(attr.value)
    if isinstance(attr, ir.StringAttr):
        return str(attr.value)
    if isinstance(attr, ir.FlatSymbolRefAttr):
        return str(attr.value)
    if isinstance(attr, ir.DenseI32ArrayAttr):
        return tuple(int(x) for x in attr)
    if isinstance(attr, ir.DenseI64ArrayAttr):
        return tuple(int(x) for x in attr)
    if isinstance(attr, ir.AffineMapAttr):
        amap = attr.value
        try:
            return parse_affine_map(str(amap))
        except ValueError:
            res: List[Optional[int]] = []
            for expr in amap.results:
                if ir.AffineDimExpr.isinstance(expr):
                    res.append(int(ir.AffineDimExpr(expr).position))
                else:
                    res.append(None)
            return tuple(res)
    if isinstance(attr, ir.ArrayAttr):
        return tuple(_py_attr(a) for a in attr)
    s = str(attr)
    # Strip dialect enum wrappers like `#arith.fastmath<none>` -> "none" or `#index<cmp_predicate eq>` -> "eq"
    if s.startswith("#") and "<" in s and s.endswith(">"):
        inner = s[s.index("<") + 1 : -1].strip()
        if " " in inner and "," not in inner:
            return inner.split()[-1]
        return inner
    return s


def _raw_attr_dict(op: Any) -> Dict[str, str]:
    out: Dict[str, str] = {}
    for attr_item in op.attributes:
        if isinstance(attr_item, str):
            out[attr_item] = str(op.attributes[attr_item])
        else:
            out[attr_item.name] = str(attr_item.attr)
    return out


def _mlir_func_to_parts(
    func_op: Any,
    preserve_returns: bool = False,
) -> Tuple[Optional[GraphImpl], Dict[str, str], Dict[str, str], Dict[str, str]]:
    """Internal helper converting `func.func` to `(graph, in_types, out_types, value_types)`."""
    val_names: Dict[Any, str] = {}
    val_types: Dict[str, str] = {}
    counter = [0]

    def vname(v: Any, hint: str = "v") -> str:
        if v not in val_names:
            counter[0] += 1
            nm = f"{hint}{counter[0]}"
            val_names[v] = nm
            val_types[nm] = str(v.type)
        return val_names[v]

    entry_region = func_op.regions[0]
    blocks_list = list(entry_region.blocks)
    if not blocks_list:
        # External function declaration
        raw = _raw_attr_dict(func_op)
        ftype = raw.get("function_type", "() -> ()")
        in_t, out_t = _parse_fn_type_strings(ftype)
        return None, in_t, out_t, {}

    entry_block = blocks_list[0]
    inputs: List[str] = []
    in_types: Dict[str, str] = {}
    for i, arg in enumerate(entry_block.arguments):
        nm = f"in{i}"
        val_names[arg] = nm
        ty_s = str(arg.type)
        val_types[nm] = ty_s
        inputs.append(nm)
        in_types[nm] = ty_s

    outputs: List[str] = []
    out_types: Dict[str, str] = {}
    node_id = [0]

    # Count top-level func.returns to know whether stripping is lossless
    top_returns = sum(
        1 for blk in blocks_list for op in blk.operations if op.operation.name == "func.return"
    )
    keep_ret = preserve_returns or (top_returns > 1)

    def convert_region(mlir_reg: Any, is_top: bool = False) -> Region:
        blk_names = {blk: f"bb{bi}" for bi, blk in enumerate(mlir_reg.blocks)}
        blocks: List[Block] = []
        for bi, blk in enumerate(mlir_reg.blocks):
            b_args: List[str] = []
            if not (is_top and bi == 0):
                for ai, a in enumerate(blk.arguments):
                    b_args.append(vname(a, f"ba{bi}_{ai}_"))
            nodes: List[Node] = []
            for op in blk.operations:
                opname = op.operation.name
                if is_top and opname == "func.return":
                    if not outputs:
                        for operand in op.operands:
                            nm = vname(operand)
                            outputs.append(nm)
                            out_types[nm] = str(operand.type)
                    if not keep_ret:
                        continue
                node_id[0] += 1
                nid = f"n{node_id[0]}"
                n_ins = tuple(vname(x) for x in op.operands)
                n_outs = tuple(vname(r, "r") for r in op.results)
                props: Dict[str, Any] = {}
                raw_attrs: Dict[str, str] = {}
                for attr_item in op.attributes:
                    if isinstance(attr_item, str):
                        k = attr_item
                        a_obj = op.attributes[k]
                    else:
                        k = attr_item.name
                        a_obj = attr_item.attr
                    props[k] = _py_attr(a_obj)
                    raw_attrs[k] = str(a_obj)
                sub_regs = tuple(convert_region(sr, is_top=False) for sr in op.regions)
                succs = tuple(blk_names[s] for s in getattr(op, "successors", ()) if s in blk_names)
                meta = {"__mlir_attrs__": tuple(sorted(raw_attrs.items()))} if raw_attrs else ()
                nodes.append(
                    Node(nid, opname, n_ins, n_outs, props=props, metadata=meta, regions=sub_regs, successors=succs)
                )
            blocks.append(Block(f"bb{bi}", tuple(b_args), tuple(nodes)))
        return Region(tuple(blocks))

    body = convert_region(entry_region, is_top=True)
    return GraphImpl(tuple(inputs), tuple(outputs), body), in_types, out_types, val_types


def _split_top_level_csv(s: str) -> List[str]:
    out: List[str] = []
    cur: List[str] = []
    depth = 0
    for ch in s:
        if ch in "(<[":
            depth += 1
        elif ch in ")>]":
            depth -= 1
        if ch == "," and depth == 0:
            tok = "".join(cur).strip()
            if tok:
                out.append(tok)
            cur = []
        else:
            cur.append(ch)
    tok = "".join(cur).strip()
    if tok:
        out.append(tok)
    return out


def _parse_fn_type_strings(ftype: str) -> Tuple[Dict[str, str], Dict[str, str]]:
    """Split `(t0, t1) -> (r0, r1)` or `(t0) -> r0` into `in_types`, `out_types` dicts."""
    s = ftype.strip()
    if "->" not in s:
        return {}, {}
    lhs, rhs = s.split("->", 1)
    lhs = lhs.strip()
    rhs = rhs.strip()
    if lhs.startswith("(") and lhs.endswith(")"):
        lhs = lhs[1:-1]
    if rhs.startswith("(") and rhs.endswith(")"):
        rhs = rhs[1:-1]
    ins = {f"in{i}": t for i, t in enumerate(_split_top_level_csv(lhs))}
    outs = {f"out{i}": t for i, t in enumerate(_split_top_level_csv(rhs))}
    return ins, outs


def mlir_func_to_graph(func_op: Any) -> Tuple[GraphImpl, Dict[str, str], Dict[str, str]]:
    """Convert a parsed MLIR `func.func` operation into a `GraphImpl`.

    Returns (graph, orig_in_types, orig_out_types) where type dicts map
    graph port names to MLIR type strings.
    """
    g, in_t, out_t, _ = _mlir_func_to_parts(func_op, preserve_returns=False)
    if g is None:
        raise ValueError("Cannot convert external func.func declaration to GraphImpl")
    return g, in_t, out_t


def mlir_func_to_funcdef(func_op: Any) -> FuncDef:
    """Convert a parsed MLIR `func.func` (definition or declaration) into a `FuncDef`."""
    raw = _raw_attr_dict(func_op)
    sym_name = raw.get("sym_name", '"anonymous"').strip('"')
    vis = raw.get("sym_visibility", '"public"').strip('"')
    g, in_t, out_t, val_t = _mlir_func_to_parts(func_op, preserve_returns=True)
    return FuncDef(
        name=sym_name,
        graph=g,
        in_types=tuple(in_t.items()),
        out_types=tuple(out_t.items()),
        value_types=tuple(sorted(val_t.items())),
        visibility=vis,
    )


def parse_mlir_func_to_graph(mlir_src: str) -> Tuple[GraphImpl, Dict[str, str], Dict[str, str]]:
    """Parse an MLIR module containing a single `func.func` into a `GraphImpl`."""
    from mlir import ir

    with ir.Context() as ctx:
        mod = ir.Module.parse(mlir_src, ctx)
        mod.operation.verify()
        for op in mod.body.operations:
            if op.operation.name == "func.func":
                return mlir_func_to_graph(op)
    raise ValueError("No func.func found in MLIR source")


def parse_mlir_module(mlir_src: str) -> ModuleIR:
    """Parse a `builtin.module` containing zero or more `func.func` ops into `ModuleIR`."""
    from mlir import ir

    with ir.Context() as ctx:
        mod = ir.Module.parse(mlir_src, ctx)
        mod.operation.verify()
        funcs: List[FuncDef] = []
        for op in mod.body.operations:
            if op.operation.name == "func.func":
                funcs.append(mlir_func_to_funcdef(op))
        raw = _raw_attr_dict(mod.operation)
        sym = raw.get("sym_name")
        if sym is not None:
            sym = sym.strip('"')
        return ModuleIR(funcs=tuple(funcs), sym_name=sym)


# ---------------------------------------------------------------------------
# Bidirectional Emit: GraphImpl / FuncDef / ModuleIR -> MLIR generic assembly
# ---------------------------------------------------------------------------

def _format_mlir_attr(key: str, val: Any, opname: str) -> str:
    """Format a Python property value into MLIR attribute assembly syntax."""
    if isinstance(val, bool):
        return "true" if val else "false"
    if isinstance(val, int):
        return f"{val} : i64"
    if isinstance(val, AffineMap):
        return f"affine_map<{val.pretty()}>"
    if isinstance(val, tuple):
        if key in ("operandSegmentSizes", "resultSegmentSizes", "branch_weights"):
            elems = ", ".join(str(int(x)) for x in val)
            return f"array<i32: {elems}>"
        if all(isinstance(x, int) for x in val):
            elems = ", ".join(str(x) for x in val)
            return f"array<i64: {elems}>"
        if all(isinstance(x, AffineMap) for x in val):
            elems = ", ".join(f"affine_map<{x.pretty()}>" for x in val)
            return f"[{elems}]"
        return "[" + ", ".join(_format_mlir_attr(key, x, opname) for x in val) + "]"
    if isinstance(val, str):
        if key in ("callee", "value") and opname in ("func.call", "func.constant", "memref.get_global"):
            return f"@{val.lstrip('@')}"
        if key == "name" and opname == "memref.get_global":
            return f"@{val.lstrip('@')}"
        if val.startswith("#") or val.startswith("@") or val.startswith("affine_map<") or val.startswith("dense<"):
            return val
        escaped = val.replace("\\", "\\\\").replace('"', '\\"')
        return f'"{escaped}"'
    return str(val)


def _format_type_tuple(tys: Sequence[str]) -> str:
    if len(tys) == 0:
        return "()"
    if len(tys) == 1:
        return tys[0]
    return "(" + ", ".join(tys) + ")"


def _emit_region(
    reg: Region,
    val_types: Mapping[str, str],
    indent: str,
    emit_locs: bool,
    top_entry_args: Optional[Sequence[str]] = None,
    auto_return_outs: Optional[Sequence[str]] = None,
) -> List[str]:
    lines: List[str] = []
    for bi, blk in enumerate(reg.blocks):
        args = top_entry_args if (bi == 0 and top_entry_args is not None) else blk.args
        if args or len(reg.blocks) > 1:
            arg_str = ", ".join(f"%{a}: {val_types[a]}" for a in args)
            if args:
                lines.append(f"{indent}^{blk.name}({arg_str}):")
            else:
                lines.append(f"{indent}^{blk.name}:")
        for n in blk.nodes:
            lines.extend(_emit_node(n, val_types, indent + "  ", emit_locs))
        # Auto-append func.return for top-level single-exit graphs whose return was stripped
        if auto_return_outs is not None and bi == len(reg.blocks) - 1:
            has_term = bool(blk.nodes) and (
                blk.nodes[-1].op == "func.return" or bool(blk.nodes[-1].successors)
            )
            if not has_term:
                ops_s = ", ".join(f"%{v}" for v in auto_return_outs)
                tys_s = ", ".join(val_types[v] for v in auto_return_outs)
                loc_s = ' loc("node:__return__")' if emit_locs else ""
                lines.append(f'{indent}  "func.return"({ops_s}) : ({tys_s}) -> (){loc_s}')
    return lines


def _emit_node(
    node: Node,
    val_types: Mapping[str, str],
    indent: str,
    emit_locs: bool,
) -> List[str]:
    meta_dict = dict(node.metadata)
    raw_attrs: Dict[str, str] = dict(meta_dict.get("__mlir_attrs__", ()))
    discardable_meta = {k: v for k, v in meta_dict.items() if k != "__mlir_attrs__"}

    # Result prefix
    if len(node.outputs) == 0:
        lhs = ""
    elif len(node.outputs) == 1:
        lhs = f"%{node.outputs[0]} = "
    else:
        lhs = ", ".join(f"%{o}" for o in node.outputs) + " = "

    ops_s = ", ".join(f"%{i}" for i in node.inputs)
    succ_s = "[" + ", ".join(f"^{s}" for s in node.successors) + "]" if node.successors else ""

    # Inherent properties `<{...}>` vs discardable attributes `{...}`
    prop_parts: List[str] = []
    for k, v in node.props:
        if k in raw_attrs:
            prop_parts.append(f"{k} = {raw_attrs[k]}")
        else:
            prop_parts.append(f"{k} = {_format_mlir_attr(k, v, node.op)}")
    # Include any raw attrs not present in node.props (rare)
    prop_keys = {k for k, _ in node.props}
    for k, rv in raw_attrs.items():
        if k not in prop_keys:
            prop_parts.append(f"{k} = {rv}")
    prop_s = " <{" + ", ".join(prop_parts) + "}>" if prop_parts else ""

    meta_parts: List[str] = []
    for k, v in sorted(discardable_meta.items()):
        meta_parts.append(f"{k} = {_format_mlir_attr(k, v, node.op)}")
    meta_s = " {" + ", ".join(meta_parts) + "}" if meta_parts else ""

    in_tys = ", ".join(val_types[i] for i in node.inputs)
    out_tys = _format_type_tuple([val_types[o] for o in node.outputs])
    loc_s = f' loc("node:{node.id}")' if emit_locs else ""

    if not node.regions:
        return [f'{indent}{lhs}"{node.op}"({ops_s}){succ_s}{prop_s}{meta_s} : ({in_tys}) -> {out_tys}{loc_s}']

    out_lines: List[str] = []
    out_lines.append(f'{indent}{lhs}"{node.op}"({ops_s}){succ_s}{prop_s} ({{')
    for ri, reg in enumerate(node.regions):
        if ri > 0:
            out_lines.append(f"{indent}}}, {{")
        out_lines.extend(_emit_region(reg, val_types, indent + "  ", emit_locs))
    out_lines.append(f"{indent}}}){meta_s} : ({in_tys}) -> {out_tys}{loc_s}")
    return out_lines


def emit_func_mlir(func: FuncDef, emit_locs: bool = True, indent: str = "  ") -> str:
    """Emit a `FuncDef` (definition or external declaration) as MLIR generic assembly."""
    in_ty_str = ", ".join(ty for _, ty in func.in_types)
    out_ty_str = _format_type_tuple([ty for _, ty in func.out_types])
    fn_type = f"({in_ty_str}) -> {out_ty_str}"
    props = [f"function_type = {fn_type}", f'sym_name = "{func.name}"']
    if func.visibility != "public":
        props.append(f'sym_visibility = "{func.visibility}"')
    prop_s = "<{" + ", ".join(props) + "}>"
    loc_s = f' loc("node:{func.name}")' if emit_locs else ""

    if func.graph is None:
        return f'{indent}"func.func"() {prop_s} ({{\n{indent}}}) : () -> (){loc_s}'

    vtypes = func.value_type_dict()
    body_lines = _emit_region(
        func.graph.body,
        vtypes,
        indent + "  ",
        emit_locs,
        top_entry_args=func.graph.inputs,
        auto_return_outs=func.graph.outputs,
    )
    body = "\n".join(body_lines)
    return f'{indent}"func.func"() {prop_s} ({{\n{body}\n{indent}}}) : () -> (){loc_s}'


def emit_module_mlir(mod: ModuleIR, emit_locs: bool = True) -> str:
    """Emit a `ModuleIR` as a complete `builtin.module` in MLIR generic assembly."""
    attrs = [f'sym_name = "{mod.sym_name}"'] if mod.sym_name else []
    attr_s = " {" + ", ".join(attrs) + "}" if attrs else ""
    body = "\n".join(emit_func_mlir(f, emit_locs=emit_locs, indent="  ") for f in mod.funcs)
    return f'"builtin.module"() ({{\n{body}\n}}){attr_s} : () -> ()'


def verify_mlir_with_diagnostics(mlir_src: str) -> VerifyResult:
    """Parse and verify `mlir_src` with native MLIR, mapping `loc("node:<id>")` back to node ids."""
    from mlir import ir

    with ir.Context() as ctx:
        try:
            mod = ir.Module.parse(mlir_src, ctx)
            mod.operation.verify()
            return VerifyResult(ok=True, diagnostics=())
        except Exception as exc:
            diags: List[Diagnostic] = []
            for ed in getattr(exc, "error_diagnostics", ()):
                loc_s = str(ed.location)
                m = _NODE_LOC_RE.search(loc_s)
                nid = m.group(1) if m else None
                diags.append(Diagnostic(node_id=nid, location=loc_s, message=str(ed.message)))
            if not diags:
                diags.append(Diagnostic(node_id=None, location="", message=str(exc)))
            return VerifyResult(ok=False, diagnostics=tuple(diags))


def verify_module_ir(mod: ModuleIR) -> VerifyResult:
    """Emit `ModuleIR` with node locations and run native MLIR Verifier with node attribution."""
    return verify_mlir_with_diagnostics(emit_module_mlir(mod, emit_locs=True))


def verify_mlir_src(mlir_src: str) -> bool:
    """Return True iff MLIR parses and verifies `mlir_src` without error."""
    return verify_mlir_with_diagnostics(mlir_src).ok


@dataclass(frozen=True)
class DiffReport:
    name: str
    checked: int
    false_accepts: Tuple[str, ...]
    false_rejects: Tuple[str, ...]
    unknowns: int

    @property
    def ok(self) -> bool:
        return not self.false_accepts and not self.false_rejects


def diff_composite_cases(
    schema: Schema,
    cases: Sequence[Tuple[Mapping[str, str], Mapping[str, str], str]],
) -> DiffReport:
    """Differentially test `schema` against real MLIR verifier on `(in_types, out_types, mlir_src)` cases."""
    fa: List[str] = []
    fr: List[str] = []
    unk = 0
    for in_t, out_t, mlir_src in cases:
        v: Verdict = check_instance(schema, in_t, out_t)
        mlir_ok = verify_mlir_src(mlir_src)
        if v.status == "accept" and not mlir_ok:
            fa.append(f"False accept on in={dict(in_t)} out={dict(out_t)}")
        elif v.status == "reject" and mlir_ok:
            fr.append(f"False reject on in={dict(in_t)} out={dict(out_t)}: {v.reasons}")
        elif v.status == "unknown":
            unk += 1
    return DiffReport(schema.name, len(cases), tuple(fa), tuple(fr), unk)
