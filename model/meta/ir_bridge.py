"""Bridge between real MLIR Python bindings (`mlir.ir`) and `model/meta` GraphImpl.

Enables:
  1. Importing real MLIR `func.func` bodies into `GraphImpl` for composite Schema derivation.
  2. Emitting concrete MLIR IR for any `(GraphImpl, port_types)` instantiation.
  3. Differential auditing of derived composite Schemas against the real MLIR verifier.
"""
from __future__ import annotations

from dataclasses import dataclass
from typing import Any, Dict, List, Mapping, Optional, Sequence, Tuple

from .check import Verdict, check_instance
from .derive import derive_composite
from .schema import Block, GraphImpl, Node, Region, Registry, Schema
from .types import Ranked, ShapedT, StaticDim, TypeTerm, parse_type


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


def mlir_func_to_graph(func_op: Any) -> Tuple[GraphImpl, Dict[str, str], Dict[str, str]]:
    """Convert a parsed MLIR `func.func` operation into a `GraphImpl`.

    Returns (graph, orig_in_types, orig_out_types) where type dicts map
    graph port names to MLIR type strings.
    """
    val_names: Dict[Any, str] = {}
    counter = [0]

    def vname(v: Any, hint: str = "v") -> str:
        if v not in val_names:
            counter[0] += 1
            val_names[v] = f"{hint}{counter[0]}"
        return val_names[v]

    entry_region = func_op.regions[0]
    entry_block = entry_region.blocks[0]
    inputs: List[str] = []
    in_types: Dict[str, str] = {}
    for i, arg in enumerate(entry_block.arguments):
        nm = f"in{i}"
        val_names[arg] = nm
        inputs.append(nm)
        in_types[nm] = str(arg.type)

    outputs: List[str] = []
    out_types: Dict[str, str] = {}
    node_id = [0]

    def convert_region(mlir_reg: Any, is_top: bool = False) -> Region:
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
                    for oi, operand in enumerate(op.operands):
                        nm = vname(operand)
                        outputs.append(nm)
                        out_types[nm] = str(operand.type)
                    continue
                node_id[0] += 1
                nid = f"n{node_id[0]}"
                n_ins = tuple(vname(x) for x in op.operands)
                n_outs = tuple(vname(r, "r") for r in op.results)
                props: Dict[str, Any] = {}
                for attr_item in op.attributes:
                    if isinstance(attr_item, str):
                        props[attr_item] = _py_attr(op.attributes[attr_item])
                    else:
                        props[attr_item.name] = _py_attr(attr_item.attr)
                sub_regs = tuple(convert_region(sr, is_top=False) for sr in op.regions)
                nodes.append(Node(nid, opname, n_ins, n_outs, props=props, regions=sub_regs))
            blocks.append(Block(f"bb{bi}", tuple(b_args), tuple(nodes)))
        return Region(tuple(blocks))

    body = convert_region(entry_region, is_top=True)
    return GraphImpl(tuple(inputs), tuple(outputs), body), in_types, out_types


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


def verify_mlir_src(mlir_src: str) -> bool:
    """Return True iff MLIR parses and verifies `mlir_src` without error."""
    from mlir import ir

    with ir.Context() as ctx:
        try:
            mod = ir.Module.parse(mlir_src, ctx)
            mod.operation.verify()
            return True
        except Exception:
            return False


def emit_mlir_func_i32(graph: GraphImpl, func_name: str, *, c_interface: bool = True) -> str:
    """Emit a single-block pure `i32` `GraphImpl` as executable MLIR `func.func` text."""
    if len(graph.body.blocks) != 1:
        raise ValueError("emit_mlir_func_i32 requires a single-block GraphImpl")
    bool_vals: set[str] = set()
    for n in graph.all_nodes():
        if n.op in ("arith.select", "scf.if") and n.inputs:
            bool_vals.add(n.inputs[0])
        if n.op == "arith.cmpi" and n.outputs:
            bool_vals.add(n.outputs[0])

    def ty_of(v: str) -> str:
        return "i1" if v in bool_vals else "i32"

    in_sig = ", ".join(f"%{v}: {ty_of(v)}" for v in graph.inputs)
    out_sig = ", ".join(ty_of(v) for v in graph.outputs)
    attr_str = " attributes { llvm.emit_c_interface }" if c_interface else ""
    lines = [f"func.func @{func_name}({in_sig}) -> ({out_sig}){attr_str} {{"]
    for n in graph.body.blocks[0].nodes:
        if n.op in ("arith.addi", "arith.subi", "arith.muli", "arith.andi", "arith.ori", "arith.xori"):
            o = n.outputs[0]
            lines.append(f"  %{o} = {n.op} %{n.inputs[0]}, %{n.inputs[1]} : i32")
        elif n.op == "arith.constant":
            o = n.outputs[0]
            val = n.prop_dict().get("value", 0)
            lines.append(f"  %{o} = arith.constant {val} : i32")
        elif n.op == "arith.select":
            o = n.outputs[0]
            lines.append(f"  %{o} = arith.select %{n.inputs[0]}, %{n.inputs[1]}, %{n.inputs[2]} : i32")
        else:
            raise ValueError(f"Unsupported op in emit_mlir_func_i32: {n.op!r}")
    ret_vals = ", ".join(f"%{v}" for v in graph.outputs)
    lines.append(f"  return {ret_vals} : {out_sig}")
    lines.append("}")
    return "\n".join(lines)


_CMPI_PRED_TO_STR = {
    0: "eq", "eq": "eq",
    1: "ne", "ne": "ne",
    2: "slt", "slt": "slt",
    3: "sle", "sle": "sle",
    4: "sgt", "sgt": "sgt",
    5: "sge", "sge": "sge",
    6: "ult", "ult": "ult",
    7: "ule", "ule": "ule",
    8: "ugt", "ugt": "ugt",
    9: "uge", "uge": "uge",
}


def _parse_tensor_nd_shape(ty_str: str) -> Tuple[Tuple[int, ...], str]:
    """Parse static N-D `tensor<D0xD1x...xElem>` (or scalar `Elem`) -> `(dims, elem)`."""
    t = parse_type(ty_str)
    if isinstance(t, ShapedT) and t.container == "tensor" and isinstance(t.shape, Ranked):
        dims: List[int] = []
        for d in t.shape.dims:
            if not isinstance(d, StaticDim):
                raise ValueError(f"Expected static tensor dims, got {ty_str!r}")
            dims.append(d.val)
        return tuple(dims), t.elem.pretty()
    if not isinstance(t, ShapedT):
        return (), t.pretty()
    raise ValueError(f"Expected static tensor or scalar type, got {ty_str!r}")


def _parse_tensor2d_shape(ty_str: str) -> Tuple[int, int, str]:
    """Parse `tensor<RxCxElem>` -> `(R, C, elem)`."""
    dims, elem = _parse_tensor_nd_shape(ty_str)
    if len(dims) != 2:
        raise ValueError(f"Expected static 2D tensor type, got {ty_str!r}")
    return dims[0], dims[1], elem


def _fmt_nd_tensor(dims: Tuple[int, ...], elem: str) -> str:
    if not dims:
        return f"tensor<{elem}>"
    return "tensor<" + "x".join(str(d) for d in dims) + f"x{elem}>"


def _fmt_affine_map(n_loops: int, dims: Sequence[int]) -> str:
    lhs = ", ".join(f"d{i}" for i in range(n_loops))
    rhs = ", ".join(f"d{p}" for p in dims)
    return f"affine_map<({lhs}) -> ({rhs})>"


def _emit_generic_body_lines(blk: Block, elem_ty: str, indent: str = "    ") -> List[str]:
    out_lines: List[str] = []
    args_sig = ", ".join(f"%{a}: {elem_ty}" for a in blk.args)
    out_lines.append(f"  ^bb0({args_sig}):")
    for bn in blk.nodes:
        if bn.op in ("arith.addi", "arith.subi", "arith.muli", "arith.andi", "arith.ori", "arith.xori"):
            out_lines.append(f"{indent}%{bn.outputs[0]} = {bn.op} %{bn.inputs[0]}, %{bn.inputs[1]} : {elem_ty}")
        elif bn.op == "arith.constant":
            val = bn.prop_dict().get("value", 0)
            out_lines.append(f"{indent}%{bn.outputs[0]} = arith.constant {val} : {elem_ty}")
        elif bn.op == "arith.cmpi":
            pred = _CMPI_PRED_TO_STR[bn.prop_dict()["predicate"]]
            out_lines.append(f"{indent}%{bn.outputs[0]} = arith.cmpi {pred}, %{bn.inputs[0]}, %{bn.inputs[1]} : {elem_ty}")
        elif bn.op == "arith.select":
            out_lines.append(
                f"{indent}%{bn.outputs[0]} = arith.select %{bn.inputs[0]}, %{bn.inputs[1]}, %{bn.inputs[2]} : {elem_ty}"
            )
        elif bn.op == "linalg.yield":
            out_lines.append(f"{indent}linalg.yield %{bn.inputs[0]} : {elem_ty}")
        else:
            raise ValueError(f"Unsupported op in linalg.generic body emission: {bn.op!r}")
    return out_lines


def _infer_concrete_linalg_shapes(
    graph: GraphImpl,
    in_types: Mapping[str, str],
) -> Tuple[Dict[str, Tuple[int, ...]], str]:
    """Forward + backward fixpoint concrete N-D shape inference for a single-block `linalg` graph."""
    if len(graph.body.blocks) != 1:
        raise ValueError("_infer_concrete_linalg_shapes requires a single-block GraphImpl")
    nodes = graph.body.blocks[0].nodes

    shapes: Dict[str, Tuple[int, ...]] = {}
    elem_ty: Optional[str] = None
    for inp in graph.inputs:
        dims, elem = _parse_tensor_nd_shape(in_types[inp])
        shapes[inp] = dims
        if elem_ty is None:
            elem_ty = elem
    if elem_ty is None:
        elem_ty = "i32"

    for _ in range(len(nodes) + 4):
        changed = False

        def set_sh(v: str, sh: Tuple[int, ...]) -> None:
            nonlocal changed
            if v not in shapes:
                shapes[v] = sh
                changed = True
            elif shapes[v] != sh:
                raise ValueError(f"Shape conflict on {v}: {shapes[v]} vs {sh}")

        for n in nodes:
            if n.op == "linalg.matmul":
                a, b, c = n.inputs
                out = n.outputs[0]
                if a in shapes and b in shapes:
                    if shapes[a][1] != shapes[b][0]:
                        raise ValueError(f"Matmul contracting dim mismatch: {shapes[a]} x {shapes[b]}")
                    sh = (shapes[a][0], shapes[b][1])
                    set_sh(out, sh)
                    set_sh(c, sh)
            elif n.op == "linalg.add":
                x, y, dst = n.inputs
                out = n.outputs[0]
                sh = shapes.get(x) or shapes.get(y) or shapes.get(dst) or shapes.get(out)
                if sh is not None:
                    set_sh(x, sh)
                    set_sh(y, sh)
                    set_sh(dst, sh)
                    set_sh(out, sh)
            elif n.op == "linalg.transpose":
                src, dst = n.inputs
                out = n.outputs[0]
                perm = n.prop_dict().get("permutation", (1, 0))
                if src in shapes:
                    sh = tuple(shapes[src][p] for p in perm)
                    set_sh(dst, sh)
                    set_sh(out, sh)
                elif out in shapes:
                    inv = [0] * len(perm)
                    for q, p in enumerate(perm):
                        inv[p] = shapes[out][q]
                    set_sh(src, tuple(inv))
                    set_sh(dst, shapes[out])
            elif n.op == "linalg.fill":
                _, dst = n.inputs
                out = n.outputs[0]
                if out in shapes:
                    set_sh(dst, shapes[out])
                elif dst in shapes:
                    set_sh(out, shapes[dst])
            elif n.op == "linalg.generic":
                props = n.prop_dict()
                imaps = props["indexing_maps"]
                itypes = props["iterator_types"]
                n_loops = len(itypes)
                loop_sz: List[Optional[int]] = [None] * n_loops
                out_v = n.outputs[0]
                pairs = list(zip(n.inputs, imaps)) + [(out_v, imaps[-1])]
                for v, m in pairs:
                    if v in shapes:
                        for q, p in enumerate(m):
                            if loop_sz[p] is None:
                                loop_sz[p] = shapes[v][q]
                            elif loop_sz[p] != shapes[v][q]:
                                raise ValueError(
                                    f"linalg.generic dim conflict on axis {p}: {loop_sz[p]} vs {shapes[v][q]}"
                                )
                for v, m in pairs:
                    if v not in shapes and all(loop_sz[p] is not None for p in m):
                        set_sh(v, tuple(int(loop_sz[p]) for p in m))  # type: ignore[arg-type]
        if not changed:
            break

    return shapes, elem_ty


def emit_mlir_linalg_func(
    graph: GraphImpl,
    func_name: str,
    in_types: Mapping[str, str],
    *,
    c_interface: bool = False,
) -> str:
    """Emit a single-block pure tensor `linalg` / `linalg.generic` `GraphImpl` as valid MLIR text.

    Automatically infers concrete N-D `tensor<...xT>` types for every intermediate
    SSA value (including `tensor.empty()`) from `in_types`.
    """
    shapes, elem_ty = _infer_concrete_linalg_shapes(graph, in_types)
    nodes = graph.body.blocks[0].nodes

    def tty(v: str) -> str:
        return _fmt_nd_tensor(shapes[v], elem_ty)

    in_sig = ", ".join(f"%{v}: {tty(v)}" for v in graph.inputs)
    out_sig = ", ".join(tty(v) for v in graph.outputs)
    attr_str = " attributes { llvm.emit_c_interface }" if c_interface else ""
    lines = [f"func.func @{func_name}({in_sig}) -> ({out_sig}){attr_str} {{"]

    for n in nodes:
        if n.op == "arith.constant":
            val = n.prop_dict().get("value", 0)
            lines.append(f"  %{n.outputs[0]} = arith.constant {val} : {elem_ty}")
        elif n.op == "tensor.empty":
            o = n.outputs[0]
            lines.append(f"  %{o} = tensor.empty() : {tty(o)}")
        elif n.op == "linalg.fill":
            val_v, dst_v = n.inputs
            o = n.outputs[0]
            lines.append(
                f"  %{o} = linalg.fill ins(%{val_v} : {elem_ty}) outs(%{dst_v} : {tty(dst_v)}) -> {tty(o)}"
            )
        elif n.op == "linalg.add":
            x, y, dst = n.inputs
            o = n.outputs[0]
            lines.append(
                f"  %{o} = linalg.add ins(%{x}, %{y} : {tty(x)}, {tty(y)}) outs(%{dst} : {tty(dst)}) -> {tty(o)}"
            )
        elif n.op == "linalg.transpose":
            src, dst = n.inputs
            o = n.outputs[0]
            perm = n.prop_dict().get("permutation", (1, 0))
            perm_s = ", ".join(str(p) for p in perm)
            lines.append(
                f"  %{o} = linalg.transpose ins(%{src} : {tty(src)}) outs(%{dst} : {tty(dst)}) permutation = [{perm_s}]"
            )
        elif n.op == "linalg.matmul":
            a, b, c = n.inputs
            o = n.outputs[0]
            lines.append(
                f"  %{o} = linalg.matmul ins(%{a}, %{b} : {tty(a)}, {tty(b)}) outs(%{c} : {tty(c)}) -> {tty(o)}"
            )
        elif n.op == "linalg.generic":
            props = n.prop_dict()
            imaps = props["indexing_maps"]
            itypes = props["iterator_types"]
            n_loops = len(itypes)
            maps_str = ", ".join(_fmt_affine_map(n_loops, m) for m in imaps)
            iters_str = ", ".join(f'"{it}"' for it in itypes)
            ins_vals = n.inputs[:-1]
            out_init = n.inputs[-1]
            o = n.outputs[0]
            ins_part = (
                "ins("
                + ", ".join(f"%{v}" for v in ins_vals)
                + " : "
                + ", ".join(tty(v) for v in ins_vals)
                + ") "
                if ins_vals
                else ""
            )
            lines.append(
                f"  %{o} = linalg.generic {{indexing_maps = [{maps_str}], iterator_types = [{iters_str}]}} "
                f"{ins_part}outs(%{out_init} : {tty(out_init)}) {{"
            )
            lines.extend(_emit_generic_body_lines(n.regions[0].blocks[0], elem_ty))
            lines.append(f"  }} -> {tty(o)}")
        else:
            raise ValueError(f"Unsupported op in emit_mlir_linalg_func: {n.op!r}")

    ret_vals = ", ".join(f"%{v}" for v in graph.outputs)
    lines.append(f"  return {ret_vals} : {out_sig}")
    lines.append("}")
    return "\n".join(lines)


def jit_run_i32(mlir_src: str, func_name: str, args: Sequence[int]) -> int:
    """Lower a single-result `i32` MLIR `func.func` to LLVM and execute via MLIR ExecutionEngine."""
    import ctypes
    import os
    from mlir import ir
    from mlir.execution_engine import ExecutionEngine
    from mlir.passmanager import PassManager

    shared_libs: List[str] = []
    if getattr(ir, "__file__", None):
        c_runner = os.path.join(os.path.dirname(ir.__file__), "_mlir_libs", "libmlir_c_runner_utils.so")
        if os.path.isfile(c_runner):
            shared_libs.append(c_runner)

    with ir.Context() as ctx:
        mod = ir.Module.parse(mlir_src, ctx)
        mod.operation.verify()
        pm = PassManager.parse(
            "builtin.module("
            "one-shot-bufferize{bufferize-function-boundaries},"
            "convert-linalg-to-loops,"
            "expand-strided-metadata,"
            "lower-affine,"
            "convert-scf-to-cf,"
            "convert-cf-to-llvm,"
            "convert-math-to-llvm,"
            "convert-arith-to-llvm,"
            "finalize-memref-to-llvm,"
            "convert-func-to-llvm,"
            "reconcile-unrealized-casts"
            ")",
            ctx,
        )
        pm.run(mod.operation)
        ee = ExecutionEngine(mod, opt_level=2, shared_libs=shared_libs)
        c_args = [ctypes.pointer(ctypes.c_int32(a)) for a in args]
        c_res = ctypes.c_int32(0)
        ee.invoke(func_name, *c_args, ctypes.pointer(c_res))
        return int(c_res.value)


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
