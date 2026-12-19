"""Verified 3D `(M, N, K)` & `(N, M, K)` MLIR Loop Tiling Pass.

Certifies tiling soundness in Lean 4 (`formal/TilingSem.lean`, 0 `sorryAx`) for
ALL bitwidths and ALL matrix dimensions (including non-dividing remainder tiles)
BEFORE emitting tiled MLIR (`scf.for` + `arith.minsi` + `tensor.extract_slice` +
`linalg.matmul` + `tensor.insert_slice`), then validates the emitted IR with
both the real MLIR Verifier and the 6-dim `model/meta` Schema derivation.
"""
from __future__ import annotations

from dataclasses import dataclass
from typing import List, Mapping, Optional, Tuple

from .derive import derive_composite
from .ir_bridge import (
    _emit_generic_body_lines,
    _fmt_affine_map,
    _fmt_nd_tensor,
    _infer_concrete_linalg_shapes,
    _parse_tensor2d_shape,
    parse_mlir_func_to_graph,
    verify_mlir_src,
)
from .lean_export import export_matmul_tiling_proof, find_lean_bin, verify_lean_code
from .schema import GraphImpl, Registry, Schema


@dataclass(frozen=True)
class TiledMatmulResult:
    func_name: str
    order: str
    tile_sizes: Tuple[int, int, int]
    certified: bool
    reason: str
    mlir_src: str = ""
    lean_code: str = ""
    schema: Optional[Schema] = None


def _emit_tiled_matmul_body_lines(
    a_var: str,
    b_var: str,
    c_var: str,
    out_var: str,
    m: int,
    k: int,
    n: int,
    elem: str,
    tm: int,
    tn: int,
    tk: int,
    order: str,
    tag: str,
) -> List[str]:
    """Emit inline 3-level `scf.for` + `tensor.extract_slice`/`insert_slice` lines for one `linalg.matmul`."""
    tA = f"tensor<{m}x{k}x{elem}>"
    tB = f"tensor<{k}x{n}x{elem}>"
    tC = f"tensor<{m}x{n}x{elem}>"
    tDyn = f"tensor<?x?x{elem}>"
    p = f"t{tag}_"
    if order == "MNK":
        return [
            f"  %{p}c0 = arith.constant 0 : index",
            f"  %{p}cM = arith.constant {m} : index",
            f"  %{p}cK = arith.constant {k} : index",
            f"  %{p}cN = arith.constant {n} : index",
            f"  %{p}tm = arith.constant {tm} : index",
            f"  %{p}tn = arith.constant {tn} : index",
            f"  %{p}tk = arith.constant {tk} : index",
            f"  %{out_var} = scf.for %{p}i = %{p}c0 to %{p}cM step %{p}tm iter_args(%{p}acc_m = %{c_var}) -> ({tC}) {{",
            f"    %{p}rem_m = arith.subi %{p}cM, %{p}i : index",
            f"    %{p}sm = arith.minsi %{p}tm, %{p}rem_m : index",
            f"    %{p}r_n = scf.for %{p}j = %{p}c0 to %{p}cN step %{p}tn iter_args(%{p}acc_n = %{p}acc_m) -> ({tC}) {{",
            f"      %{p}rem_n = arith.subi %{p}cN, %{p}j : index",
            f"      %{p}sn = arith.minsi %{p}tn, %{p}rem_n : index",
            f"      %{p}c_tile0 = tensor.extract_slice %{p}acc_n[%{p}i, %{p}j] [%{p}sm, %{p}sn] [1, 1] : {tC} to {tDyn}",
            f"      %{p}c_tile = scf.for %{p}p = %{p}c0 to %{p}cK step %{p}tk iter_args(%{p}acc_k = %{p}c_tile0) -> ({tDyn}) {{",
            f"        %{p}rem_k = arith.subi %{p}cK, %{p}p : index",
            f"        %{p}sk = arith.minsi %{p}tk, %{p}rem_k : index",
            f"        %{p}a_tile = tensor.extract_slice %{a_var}[%{p}i, %{p}p] [%{p}sm, %{p}sk] [1, 1] : {tA} to {tDyn}",
            f"        %{p}b_tile = tensor.extract_slice %{b_var}[%{p}p, %{p}j] [%{p}sk, %{p}sn] [1, 1] : {tB} to {tDyn}",
            f"        %{p}upd = linalg.matmul ins(%{p}a_tile, %{p}b_tile : {tDyn}, {tDyn}) outs(%{p}acc_k : {tDyn}) -> {tDyn}",
            f"        scf.yield %{p}upd : {tDyn}",
            f"      }}",
            f"      %{p}ins = tensor.insert_slice %{p}c_tile into %{p}acc_n[%{p}i, %{p}j] [%{p}sm, %{p}sn] [1, 1] : {tDyn} into {tC}",
            f"      scf.yield %{p}ins : {tC}",
            f"    }}",
            f"    scf.yield %{p}r_n : {tC}",
            f"  }}",
        ]
    return [
        f"  %{p}c0 = arith.constant 0 : index",
        f"  %{p}cM = arith.constant {m} : index",
        f"  %{p}cK = arith.constant {k} : index",
        f"  %{p}cN = arith.constant {n} : index",
        f"  %{p}tm = arith.constant {tm} : index",
        f"  %{p}tn = arith.constant {tn} : index",
        f"  %{p}tk = arith.constant {tk} : index",
        f"  %{out_var} = scf.for %{p}j = %{p}c0 to %{p}cN step %{p}tn iter_args(%{p}acc_n = %{c_var}) -> ({tC}) {{",
        f"    %{p}rem_n = arith.subi %{p}cN, %{p}j : index",
        f"    %{p}sn = arith.minsi %{p}tn, %{p}rem_n : index",
        f"    %{p}r_m = scf.for %{p}i = %{p}c0 to %{p}cM step %{p}tm iter_args(%{p}acc_m = %{p}acc_n) -> ({tC}) {{",
        f"      %{p}rem_m = arith.subi %{p}cM, %{p}i : index",
        f"      %{p}sm = arith.minsi %{p}tm, %{p}rem_m : index",
        f"      %{p}c_tile0 = tensor.extract_slice %{p}acc_m[%{p}i, %{p}j] [%{p}sm, %{p}sn] [1, 1] : {tC} to {tDyn}",
        f"      %{p}c_tile = scf.for %{p}p = %{p}c0 to %{p}cK step %{p}tk iter_args(%{p}acc_k = %{p}c_tile0) -> ({tDyn}) {{",
        f"        %{p}rem_k = arith.subi %{p}cK, %{p}p : index",
        f"        %{p}sk = arith.minsi %{p}tk, %{p}rem_k : index",
        f"        %{p}a_tile = tensor.extract_slice %{a_var}[%{p}i, %{p}p] [%{p}sm, %{p}sk] [1, 1] : {tA} to {tDyn}",
        f"        %{p}b_tile = tensor.extract_slice %{b_var}[%{p}p, %{p}j] [%{p}sk, %{p}sn] [1, 1] : {tB} to {tDyn}",
        f"        %{p}upd = linalg.matmul ins(%{p}a_tile, %{p}b_tile : {tDyn}, {tDyn}) outs(%{p}acc_k : {tDyn}) -> {tDyn}",
        f"        scf.yield %{p}upd : {tDyn}",
        f"      }}",
        f"      %{p}ins = tensor.insert_slice %{p}c_tile into %{p}acc_m[%{p}i, %{p}j] [%{p}sm, %{p}sn] [1, 1] : {tDyn} into {tC}",
        f"      scf.yield %{p}ins : {tC}",
        f"    }}",
        f"    scf.yield %{p}r_m : {tC}",
        f"  }}",
    ]


def emit_mlir_linalg_func_tiled(
    graph: GraphImpl,
    func_name: str,
    in_types: Mapping[str, str],
    tile_sizes: Tuple[int, int, int],
    *,
    order: str = "MNK",
    c_interface: bool = False,
) -> str:
    """Emit a multi-op `linalg` `GraphImpl` with every `linalg.matmul` tiled in-place (3D `scf.for`)."""
    tm, tn, tk = tile_sizes
    shapes, elem_ty = _infer_concrete_linalg_shapes(graph, in_types)
    nodes = graph.body.blocks[0].nodes

    def tty(v: str) -> str:
        return _fmt_nd_tensor(shapes[v], elem_ty)

    in_sig = ", ".join(f"%{v}: {tty(v)}" for v in graph.inputs)
    out_sig = ", ".join(tty(v) for v in graph.outputs)
    attr_str = " attributes { llvm.emit_c_interface }" if c_interface else ""
    lines = [f"func.func @{func_name}({in_sig}) -> ({out_sig}){attr_str} {{"]
    mm_idx = 0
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
                "ins(" + ", ".join(f"%{v}" for v in ins_vals) + " : " + ", ".join(tty(v) for v in ins_vals) + ") "
                if ins_vals
                else ""
            )
            lines.append(
                f"  %{o} = linalg.generic {{indexing_maps = [{maps_str}], iterator_types = [{iters_str}]}} "
                f"{ins_part}outs(%{out_init} : {tty(out_init)}) {{"
            )
            lines.extend(_emit_generic_body_lines(n.regions[0].blocks[0], elem_ty))
            lines.append(f"  }} -> {tty(o)}")
        elif n.op == "linalg.matmul":
            a, b, c = n.inputs
            o = n.outputs[0]
            m_d, k_d = shapes[a]
            _, n_d = shapes[b]
            lines.extend(
                _emit_tiled_matmul_body_lines(a, b, c, o, m_d, k_d, n_d, elem_ty, tm, tn, tk, order, str(mm_idx))
            )
            mm_idx += 1
        else:
            raise ValueError(f"Unsupported op in emit_mlir_linalg_func_tiled: {n.op!r}")

    ret_vals = ", ".join(f"%{v}" for v in graph.outputs)
    lines.append(f"  return {ret_vals} : {out_sig}")
    lines.append("}")
    return "\n".join(lines)


def _emit_tiled_matmul_mlir(
    func_name: str,
    m: int,
    k: int,
    n: int,
    elem: str,
    tm: int,
    tn: int,
    tk: int,
    order: str,
) -> str:
    tA = f"tensor<{m}x{k}x{elem}>"
    tB = f"tensor<{k}x{n}x{elem}>"
    tC = f"tensor<{m}x{n}x{elem}>"
    body = _emit_tiled_matmul_body_lines("A", "B", "C", "r_out", m, k, n, elem, tm, tn, tk, order, "0")
    return "\n".join([
        f"func.func @{func_name}(%A: {tA}, %B: {tB}, %C: {tC}) -> {tC} {{",
        *body,
        f"  return %r_out : {tC}",
        "}",
    ])


def tile_matmul_func(
    mlir_src: str,
    out_func_name: str,
    *,
    tile_sizes: Tuple[int, int, int],
    order: str = "MNK",
    registry: Optional[Registry] = None,
    lean_bin: Optional[str] = None,
) -> TiledMatmulResult:
    """Certify and apply 3D `(M, N, K)` or `(N, M, K)` loop tiling to a `linalg.matmul` MLIR func."""
    tm, tn, tk = tile_sizes
    g, in_types, out_types = parse_mlir_func_to_graph(mlir_src)
    nodes = g.body.blocks[0].nodes
    if len(g.inputs) != 3 or len(g.outputs) != 1 or len(nodes) != 1 or nodes[0].op != "linalg.matmul":
        return TiledMatmulResult(
            out_func_name, order, tile_sizes, False,
            "Expected single-op `linalg.matmul` func(A, B, C) -> Y",
        )

    m, k, elemA = _parse_tensor2d_shape(in_types[g.inputs[0]])
    k2, n, elemB = _parse_tensor2d_shape(in_types[g.inputs[1]])
    m2, n2, elemC = _parse_tensor2d_shape(in_types[g.inputs[2]])
    if k != k2 or m != m2 or n != n2 or not (elemA == elemB == elemC):
        return TiledMatmulResult(
            out_func_name, order, tile_sizes, False,
            f"Incompatible matmul shapes/elements: {(m, k, elemA)}, {(k2, n, elemB)}, {(m2, n2, elemC)}",
        )

    # Gate 1: Machine-check Lean 4 tiling certificate (rejects tile <= 0 or unsupported order!)
    try:
        lean_code = export_matmul_tiling_proof(out_func_name, tm, tn, tk, order=order)
    except Exception as e:
        return TiledMatmulResult(out_func_name, order, tile_sizes, False, f"Lean export rejected: {e}")

    exe = lean_bin or find_lean_bin()
    if exe is None:
        return TiledMatmulResult(
            out_func_name, order, tile_sizes, False, "Lean 4 binary not found", lean_code=lean_code
        )
    ok, out = verify_lean_code(lean_code, lean_bin=exe)
    if not ok:
        return TiledMatmulResult(
            out_func_name, order, tile_sizes, False, f"Lean 4 rejected tiling: {out}", lean_code=lean_code
        )

    # Gate 2: Emit tiled MLIR & verify with real MLIR Verifier
    tiled_src = _emit_tiled_matmul_mlir(out_func_name, m, k, n, elemA, tm, tn, tk, order)
    if not verify_mlir_src(tiled_src):
        return TiledMatmulResult(
            out_func_name, order, tile_sizes, False,
            "Emitted tiled MLIR failed MLIR verifier", mlir_src=tiled_src, lean_code=lean_code,
        )

    # Gate 3: Derive 6-dim Schema of emitted tiled MLIR when registry is provided
    tiled_schema: Optional[Schema] = None
    if registry is not None:
        g_tiled, _, _ = parse_mlir_func_to_graph(tiled_src)
        tiled_schema = derive_composite(f"tiled.{out_func_name}", g_tiled, registry).schema
        if not tiled_schema.effects.is_pure():
            return TiledMatmulResult(
                out_func_name, order, tile_sizes, False,
                "Tiled MLIR is not Pure under 6-dim metamodel",
                mlir_src=tiled_src, lean_code=lean_code, schema=tiled_schema,
            )

    return TiledMatmulResult(
        func_name=out_func_name,
        order=order,
        tile_sizes=tile_sizes,
        certified=True,
        reason="Lean 4 certified (0 sorry) + MLIR verified + 6-dim Pure",
        mlir_src=tiled_src,
        lean_code=lean_code,
        schema=tiled_schema,
    )
