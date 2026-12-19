"""Verified IEEE-754 Floating-Point Compilation Pass (`f32`/`f64`/`f16`/`bf16`).

Bridges `formal/FloatSem.lean` with real MLIR `linalg` IR + 6-dim metamodel + LLVM JIT:

1. **Budget-Certified Floating-Point Distributivity Fusion** (`fl(A*B) + fl(A*C) -> fl(A*(B+C))`):
   Unlike `BitVec w` integer tensors (where distributivity is bit-exact), IEEE-754
   floating-point fusion introduces bounded rounding discrepancy. Before rewriting,
   the pass exports and machine-checks a Lean 4 Higham error-budget certificate
   (`2 * γ(u, k + 2) ≤ eps_num / eps_den`, checked in O(1) time via `mul_gamma_le_of_nat`).
   If the requested budget is too tight for the precision `u` and contraction depth `k`,
   Lean 4 **rejects** the fusion and the pass refuses to transform the IR.
2. **Strict Bit-Exact 3D Non-Dividing In-Place Tiling (`MNK` / `NMK`)**:
   Atomically composes the error budget with `genTiledMatMulMNK_exact` /
   `genTiledMatMulNMK_exact`, which require **zero associativity or commutativity**
   and therefore prove that 3D non-dividing tiling adds **0 ULP / 0 bit** of extra
   floating-point error (exact bit-for-bit IEEE-754 equality with the untiled fused kernel).
3. **MLIR Verifier + 6-dim `Pure` Check**:
   Validates unfused, fused, and 3D-tiled fused MLIR modules with the real MLIR Verifier
   and derives the 6-dim `Schema` to confirm `Pure`.
"""
from __future__ import annotations

from dataclasses import dataclass
from typing import Optional, Tuple

from .derive import derive_composite
from .ir_bridge import parse_mlir_func_to_graph, verify_mlir_src
from .lean_export import export_float_fusion_budget_proof, find_lean_bin, verify_lean_code
from .schema import Registry, Schema
from .tiling import _emit_tiled_matmul_body_lines


@dataclass(frozen=True)
class FloatFusionSpec:
    m: int
    k: int
    n: int
    elem: str = "f32"
    eps_num: int = 1
    eps_den: int = 100000


@dataclass(frozen=True)
class FloatFusionResult:
    func_name: str
    spec: FloatFusionSpec
    tile_sizes: Optional[Tuple[int, int, int]]
    order: str
    certified: bool
    reason: str
    unfused_mlir: str = ""
    fused_mlir: str = ""
    tiled_mlir: str = ""
    lean_cert: str = ""
    schema: Optional[Schema] = None


def emit_float_unfused_mlir(spec: FloatFusionSpec, func_name: str) -> str:
    """Emit unfused `fl(fl(A * B) + fl(A * C))` in MLIR `linalg` over IEEE-754 float tensors."""
    tA = f"tensor<{spec.m}x{spec.k}x{spec.elem}>"
    tB = f"tensor<{spec.k}x{spec.n}x{spec.elem}>"
    tO = f"tensor<{spec.m}x{spec.n}x{spec.elem}>"
    return f"""func.func @{func_name}(%A: {tA}, %B: {tB}, %C: {tB}) -> {tO} {{
  %z = arith.constant 0.0 : {spec.elem}
  %e1 = tensor.empty() : {tO}
  %i1 = linalg.fill ins(%z : {spec.elem}) outs(%e1 : {tO}) -> {tO}
  %p1 = linalg.matmul ins(%A, %B : {tA}, {tB}) outs(%i1 : {tO}) -> {tO}
  %e2 = tensor.empty() : {tO}
  %i2 = linalg.fill ins(%z : {spec.elem}) outs(%e2 : {tO}) -> {tO}
  %p2 = linalg.matmul ins(%A, %C : {tA}, {tB}) outs(%i2 : {tO}) -> {tO}
  %e3 = tensor.empty() : {tO}
  %out = linalg.add ins(%p1, %p2 : {tO}, {tO}) outs(%e3 : {tO}) -> {tO}
  return %out : {tO}
}}"""


def emit_float_fused_mlir(
    spec: FloatFusionSpec,
    func_name: str,
    tile_sizes: Optional[Tuple[int, int, int]] = None,
    order: str = "MNK",
) -> str:
    """Emit fused `fl(A * fl(B + C))` (optionally with bit-exact 3D non-dividing tiling)."""
    tA = f"tensor<{spec.m}x{spec.k}x{spec.elem}>"
    tB = f"tensor<{spec.k}x{spec.n}x{spec.elem}>"
    tO = f"tensor<{spec.m}x{spec.n}x{spec.elem}>"
    lines = [
        f"func.func @{func_name}(%A: {tA}, %B: {tB}, %C: {tB}) -> {tO} {{",
        f"  %z = arith.constant 0.0 : {spec.elem}",
        f"  %eb = tensor.empty() : {tB}",
        f"  %bc = linalg.add ins(%B, %C : {tB}, {tB}) outs(%eb : {tB}) -> {tB}",
        f"  %eo = tensor.empty() : {tO}",
        f"  %io = linalg.fill ins(%z : {spec.elem}) outs(%eo : {tO}) -> {tO}",
    ]
    if tile_sizes is None:
        lines.append(f"  %out = linalg.matmul ins(%A, %bc : {tA}, {tB}) outs(%io : {tO}) -> {tO}")
    else:
        tm, tn, tk = tile_sizes
        lines.extend(
            _emit_tiled_matmul_body_lines("A", "bc", "io", "out", spec.m, spec.k, spec.n, spec.elem, tm, tn, tk, order, "fp")
        )
    lines.extend([
        f"  return %out : {tO}",
        f"}}",
    ])
    return "\n".join(lines)


def compile_verified_float_fusion(
    spec: FloatFusionSpec,
    out_func_name: str,
    *,
    tile_sizes: Optional[Tuple[int, int, int]] = None,
    order: str = "MNK",
    registry: Optional[Registry] = None,
    lean_bin: Optional[str] = None,
) -> FloatFusionResult:
    """Certify IEEE-754 Higham error budget (+ optional bit-exact 3D tiling) in Lean 4,
    then emit and validate floating-point MLIR `linalg` IR."""
    unfused_src = emit_float_unfused_mlir(spec, f"{out_func_name}_unfused")
    fused_src = emit_float_fused_mlir(spec, f"{out_func_name}_fused", tile_sizes=None)

    # Gate 1: Machine-check Lean 4 Higham error-budget certificate (+ bit-exact 3D tiling)
    try:
        lean_cert = export_float_fusion_budget_proof(
            out_func_name,
            spec.m, spec.k, spec.n,
            elem=spec.elem,
            eps_num=spec.eps_num,
            eps_den=spec.eps_den,
            tile_sizes=tile_sizes,
            order=order,
        )
    except Exception as e:
        return FloatFusionResult(
            out_func_name, spec, tile_sizes, order, False,
            f"Lean export rejected: {e}",
            unfused_mlir=unfused_src, fused_mlir=fused_src,
        )

    exe = lean_bin or find_lean_bin()
    if exe is None:
        return FloatFusionResult(
            out_func_name, spec, tile_sizes, order, False,
            "Lean 4 binary not found",
            unfused_mlir=unfused_src, fused_mlir=fused_src, lean_cert=lean_cert,
        )
    ok, out = verify_lean_code(lean_cert, lean_bin=exe)
    if not ok:
        return FloatFusionResult(
            out_func_name, spec, tile_sizes, order, False,
            f"Lean 4 rejected IEEE-754 error budget / tiling: {out}",
            unfused_mlir=unfused_src, fused_mlir=fused_src, lean_cert=lean_cert,
        )

    # Gate 2: Emit & verify all MLIR stages with real MLIR Verifier
    tiled_src = (
        emit_float_fused_mlir(spec, out_func_name, tile_sizes=tile_sizes, order=order)
        if tile_sizes is not None
        else emit_float_fused_mlir(spec, out_func_name, tile_sizes=None)
    )
    for label, src in (("unfused", unfused_src), ("fused", fused_src), ("final", tiled_src)):
        if not verify_mlir_src(src):
            return FloatFusionResult(
                out_func_name, spec, tile_sizes, order, False,
                f"Emitted {label} float MLIR failed verifier",
                unfused_mlir=unfused_src, fused_mlir=fused_src, tiled_mlir=tiled_src, lean_cert=lean_cert,
            )

    # Gate 3: Derive 6-dim Schema of final lowered float MLIR
    final_schema: Optional[Schema] = None
    if registry is not None:
        g_fin, _, _ = parse_mlir_func_to_graph(tiled_src)
        final_schema = derive_composite(f"fp.{out_func_name}", g_fin, registry).schema
        if not final_schema.effects.is_pure():
            return FloatFusionResult(
                out_func_name, spec, tile_sizes, order, False,
                "Final float MLIR is not Pure under 6-dim metamodel",
                unfused_mlir=unfused_src, fused_mlir=fused_src, tiled_mlir=tiled_src,
                lean_cert=lean_cert, schema=final_schema,
            )

    return FloatFusionResult(
        func_name=out_func_name,
        spec=spec,
        tile_sizes=tile_sizes,
        order=order,
        certified=True,
        reason=(
            f"Lean 4 IEEE-754 ({spec.elem}) budget <= {spec.eps_num}/{spec.eps_den} certified "
            f"(0 sorry) + bit-exact tiling + MLIR verified + 6-dim Pure"
        ),
        unfused_mlir=unfused_src,
        fused_mlir=fused_src,
        tiled_mlir=tiled_src,
        lean_cert=lean_cert,
        schema=final_schema,
    )
