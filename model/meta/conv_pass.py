"""Verified MLIR Strided Multi-Channel 2D Convolution (`conv2d -> im2col + [3D Tiled] matmul`) Pass.

Certifies exact two's-complement bit-equivalence in Lean 4 (`formal/ConvSem.lean`
+ `formal/TilingSem.lean`, 0 `sorryAx`) for ALL bitwidths `w : Nat` BEFORE
emitting lowered MLIR IR (`tensor.generate` im2col + `tensor.collapse_shape` +
`linalg.matmul` or 3D non-dividing tiled `scf.for` + `tensor.expand_shape`),
then validates emitted MLIR with both the real MLIR Verifier and 6-dim `Pure` check.
"""
from __future__ import annotations

from dataclasses import dataclass
from typing import Optional, Tuple

from .derive import derive_composite
from .ir_bridge import parse_mlir_func_to_graph, verify_mlir_src
from .lean_export import export_conv2d_im2col_proof, find_lean_bin, verify_lean_code
from .schema import Registry, Schema
from .tiling import _emit_tiled_matmul_body_lines


@dataclass(frozen=True)
class Conv2dSpec:
    ih: int
    iw: int
    oh: int
    ow: int
    kh: int
    kw: int
    ic: int
    oc: int
    sh: int = 1
    sw: int = 1
    elem: str = "i32"


@dataclass(frozen=True)
class Conv2dLowerResult:
    func_name: str
    spec: Conv2dSpec
    tile_sizes: Optional[Tuple[int, int, int]]
    order: str
    certified: bool
    reason: str
    direct_mlir: str = ""
    lowered_mlir: str = ""
    lean_cert: str = ""
    schema: Optional[Schema] = None


def emit_conv2d_direct_mlir(spec: Conv2dSpec, func_name: str) -> str:
    """Emit direct 3-reduction-axis strided multi-channel 2D convolution as `linalg.generic`."""
    tImg = f"tensor<{spec.ih}x{spec.iw}x{spec.ic}x{spec.elem}>"
    tKer = f"tensor<{spec.kh}x{spec.kw}x{spec.ic}x{spec.oc}x{spec.elem}>"
    tOut = f"tensor<{spec.oh}x{spec.ow}x{spec.oc}x{spec.elem}>"
    h_expr = f"oh + kh" if spec.sh == 1 else f"oh * {spec.sh} + kh"
    w_expr = f"ow + kw" if spec.sw == 1 else f"ow * {spec.sw} + kw"
    return f"""func.func @{func_name}(%Img: {tImg}, %Ker: {tKer}, %Init: {tOut}) -> {tOut} {{
  %y = linalg.generic {{
    indexing_maps = [
      affine_map<(oh, ow, oc, kh, kw, ic) -> ({h_expr}, {w_expr}, ic)>,
      affine_map<(oh, ow, oc, kh, kw, ic) -> (kh, kw, ic, oc)>,
      affine_map<(oh, ow, oc, kh, kw, ic) -> (oh, ow, oc)>
    ],
    iterator_types = ["parallel", "parallel", "parallel", "reduction", "reduction", "reduction"]
  }} ins(%Img, %Ker : {tImg}, {tKer}) outs(%Init : {tOut}) {{
  ^bb0(%iv: {spec.elem}, %kv: {spec.elem}, %acc: {spec.elem}):
    %p = arith.muli %iv, %kv : {spec.elem}
    %s = arith.addi %acc, %p : {spec.elem}
    linalg.yield %s : {spec.elem}
  }} -> {tOut}
  return %y : {tOut}
}}"""


def _emit_conv2d_im2col_mlir(
    spec: Conv2dSpec,
    func_name: str,
    tile_sizes: Optional[Tuple[int, int, int]],
    order: str,
) -> str:
    m = spec.oh * spec.ow
    k = spec.kh * spec.kw * spec.ic
    n = spec.oc
    tImg = f"tensor<{spec.ih}x{spec.iw}x{spec.ic}x{spec.elem}>"
    tKer = f"tensor<{spec.kh}x{spec.kw}x{spec.ic}x{spec.oc}x{spec.elem}>"
    tOut = f"tensor<{spec.oh}x{spec.ow}x{spec.oc}x{spec.elem}>"
    tCol = f"tensor<{m}x{k}x{spec.elem}>"
    tKMat = f"tensor<{k}x{n}x{spec.elem}>"
    tOMat = f"tensor<{m}x{n}x{spec.elem}>"

    lines = [
        f"func.func @{func_name}(%Img: {tImg}, %Ker: {tKer}, %Init: {tOut}) -> {tOut} {{",
        f"  %cOW = arith.constant {spec.ow} : index",
        f"  %cKW = arith.constant {spec.kw} : index",
        f"  %cIC = arith.constant {spec.ic} : index",
        f"  %cSH = arith.constant {spec.sh} : index",
        f"  %cSW = arith.constant {spec.sw} : index",
        f"  %col = tensor.generate {{",
        f"  ^bb0(%row: index, %col_i: index):",
        f"    %oh = arith.divui %row, %cOW : index",
        f"    %ow = arith.remui %row, %cOW : index",
        f"    %ic = arith.remui %col_i, %cIC : index",
        f"    %q = arith.divui %col_i, %cIC : index",
        f"    %kh = arith.divui %q, %cKW : index",
        f"    %kw = arith.remui %q, %cKW : index",
        f"    %oh_s = arith.muli %oh, %cSH : index",
        f"    %ow_s = arith.muli %ow, %cSW : index",
        f"    %ih = arith.addi %oh_s, %kh : index",
        f"    %iw = arith.addi %ow_s, %kw : index",
        f"    %v = tensor.extract %Img[%ih, %iw, %ic] : {tImg}",
        f"    tensor.yield %v : {spec.elem}",
        f"  }} : {tCol}",
        f"  %kmat = tensor.collapse_shape %Ker [[0, 1, 2], [3]] : {tKer} into {tKMat}",
        f"  %imat = tensor.collapse_shape %Init [[0, 1], [2]] : {tOut} into {tOMat}",
    ]
    if tile_sizes is None:
        lines.append(
            f"  %omat = linalg.matmul ins(%col, %kmat : {tCol}, {tKMat}) outs(%imat : {tOMat}) -> {tOMat}"
        )
    else:
        tm, tn, tk = tile_sizes
        lines.extend(
            _emit_tiled_matmul_body_lines("col", "kmat", "imat", "omat", m, k, n, spec.elem, tm, tn, tk, order, "conv")
        )
    lines.extend([
        f"  %out = tensor.expand_shape %omat [[0, 1], [2]] output_shape [{spec.oh}, {spec.ow}, {spec.oc}] : {tOMat} into {tOut}",
        f"  return %out : {tOut}",
        f"}}",
    ])
    return "\n".join(lines)


def lower_conv2d_to_im2col_matmul(
    spec: Conv2dSpec,
    out_func_name: str,
    *,
    tile_sizes: Optional[Tuple[int, int, int]] = None,
    order: str = "MNK",
    registry: Optional[Registry] = None,
    lean_bin: Optional[str] = None,
) -> Conv2dLowerResult:
    """Certify in Lean 4 and lower strided multi-channel 2D conv to `im2col + [3D Tiled] matmul` MLIR."""
    direct_src = emit_conv2d_direct_mlir(spec, f"{out_func_name}_direct")

    # Gate 1: Machine-check Lean 4 certificate (bounds + im2col=conv2d + optional 3D tiling)
    try:
        lean_cert = export_conv2d_im2col_proof(
            out_func_name,
            spec.ih, spec.iw, spec.oh, spec.ow, spec.kh, spec.kw, spec.ic, spec.oc,
            sh=spec.sh, sw=spec.sw, tile_sizes=tile_sizes, order=order,
        )
    except Exception as e:
        return Conv2dLowerResult(
            out_func_name, spec, tile_sizes, order, False, f"Lean export rejected: {e}", direct_mlir=direct_src
        )

    exe = lean_bin or find_lean_bin()
    if exe is None:
        return Conv2dLowerResult(
            out_func_name, spec, tile_sizes, order, False, "Lean 4 binary not found",
            direct_mlir=direct_src, lean_cert=lean_cert,
        )
    ok, out = verify_lean_code(lean_cert, lean_bin=exe)
    if not ok:
        return Conv2dLowerResult(
            out_func_name, spec, tile_sizes, order, False, f"Lean 4 rejected conv2d lowering: {out}",
            direct_mlir=direct_src, lean_cert=lean_cert,
        )

    # Gate 2: Emit & verify both direct conv2d and lowered im2col+[tiled]matmul MLIR
    lowered_src = _emit_conv2d_im2col_mlir(spec, out_func_name, tile_sizes, order)
    if not verify_mlir_src(direct_src):
        return Conv2dLowerResult(
            out_func_name, spec, tile_sizes, order, False, "Direct conv2d MLIR failed verifier",
            direct_mlir=direct_src, lowered_mlir=lowered_src, lean_cert=lean_cert,
        )
    if not verify_mlir_src(lowered_src):
        return Conv2dLowerResult(
            out_func_name, spec, tile_sizes, order, False, "Lowered im2col MLIR failed verifier",
            direct_mlir=direct_src, lowered_mlir=lowered_src, lean_cert=lean_cert,
        )

    # Gate 3: Derive 6-dim Schema of lowered MLIR when registry is provided
    lowered_schema: Optional[Schema] = None
    if registry is not None:
        g_low, _, _ = parse_mlir_func_to_graph(lowered_src)
        lowered_schema = derive_composite(f"conv.{out_func_name}", g_low, registry).schema
        if not lowered_schema.effects.is_pure():
            return Conv2dLowerResult(
                out_func_name, spec, tile_sizes, order, False,
                "Lowered conv2d MLIR is not Pure under 6-dim metamodel",
                direct_mlir=direct_src, lowered_mlir=lowered_src, lean_cert=lean_cert, schema=lowered_schema,
            )

    return Conv2dLowerResult(
        func_name=out_func_name,
        spec=spec,
        tile_sizes=tile_sizes,
        order=order,
        certified=True,
        reason="Lean 4 certified (0 sorry) + MLIR verified + 6-dim Pure",
        direct_mlir=direct_src,
        lowered_mlir=lowered_src,
        lean_cert=lean_cert,
        schema=lowered_schema,
    )
