"""Verified Multi-Stage MLIR Compilation Pipeline (`Rewrite -> 3D Tile -> Atomic Lean 4 Certificate`).

Chains heterogeneous compiler transformations into ONE auditable, machine-checked
end-to-end equivalence proof:
  Stage 0: Original MLIR `linalg` program (parsed + 6-dim `Schema` verified `Pure`).
  Stage 1: Certified algebraic graph rewrite (`rewrite.py`, e.g., fusion + transpose elim).
  Stage 2: In-context 3D `(M, N, K)` or `(N, M, K)` loop tiling (`tiling.py`).
  Stage 3: Single standalone Lean 4 transitivity certificate proving
           `evalStage0 = evalStage1 = evalStage2` for ALL bitwidths & ALL dims (0 `sorryAx`).
"""
from __future__ import annotations

from dataclasses import dataclass
from typing import List, Optional, Sequence, Tuple

from .derive import derive_composite
from .ir_bridge import emit_mlir_linalg_func, parse_mlir_func_to_graph, verify_mlir_src
from .lean_export import export_linalg_pipeline_proof, find_lean_bin, verify_lean_code
from .rewrite import RewriteRule, apply_rules
from .schema import Registry, Schema
from .tiling import emit_mlir_linalg_func_tiled


@dataclass(frozen=True)
class PipelineResult:
    name: str
    certified: bool
    reason: str
    applied_rules: Tuple[str, ...] = ()
    tile_sizes: Tuple[int, int, int] = (0, 0, 0)
    tile_order: str = "MNK"
    stage0_mlir: str = ""
    stage1_mlir: str = ""
    stage2_mlir: str = ""
    lean_cert: str = ""
    stage2_schema: Optional[Schema] = None


def compile_verified_linalg_pipeline(
    mlir_src: str,
    out_func_name: str,
    *,
    rewrite_rules: Sequence[RewriteRule],
    tile_sizes: Tuple[int, int, int],
    tile_order: str = "MNK",
    registry: Registry,
    lean_bin: Optional[str] = None,
) -> PipelineResult:
    """Run Stage 0 -> Stage 1 (algebraic rewrite) -> Stage 2 (3D tiling) -> Stage 3 (atomic Lean 4 cert)."""
    # Gate 0: Refuse any uncertified rewrite rule immediately
    for r in rewrite_rules:
        if not r.certified:
            return PipelineResult(
                out_func_name, False,
                f"Refused uncertified rewrite rule {r.name!r}: {r.reason}",
                tile_sizes=tile_sizes, tile_order=tile_order, stage0_mlir=mlir_src,
            )

    # Stage 0: Parse & 6-dim verify original MLIR
    if not verify_mlir_src(mlir_src):
        return PipelineResult(
            out_func_name, False, "Stage 0 MLIR failed MLIR verifier",
            tile_sizes=tile_sizes, tile_order=tile_order, stage0_mlir=mlir_src,
        )
    g0, in_types, _ = parse_mlir_func_to_graph(mlir_src)
    s0 = derive_composite(f"pipe.s0.{out_func_name}", g0, registry).schema
    if not s0.effects.is_pure():
        return PipelineResult(
            out_func_name, False, "Stage 0 MLIR is not Pure under 6-dim metamodel",
            tile_sizes=tile_sizes, tile_order=tile_order, stage0_mlir=mlir_src,
        )

    # Stage 1: Certified algebraic graph rewrite
    g1, applied = apply_rules(g0, rewrite_rules, require_certified=True)
    stage1_mlir = emit_mlir_linalg_func(g1, f"{out_func_name}_s1", in_types)
    if not verify_mlir_src(stage1_mlir):
        return PipelineResult(
            out_func_name, False, "Stage 1 rewritten MLIR failed MLIR verifier",
            applied_rules=tuple(applied), tile_sizes=tile_sizes, tile_order=tile_order,
            stage0_mlir=mlir_src, stage1_mlir=stage1_mlir,
        )
    s1 = derive_composite(f"pipe.s1.{out_func_name}", g1, registry).schema
    if not s1.effects.is_pure():
        return PipelineResult(
            out_func_name, False, "Stage 1 MLIR is not Pure under 6-dim metamodel",
            applied_rules=tuple(applied), tile_sizes=tile_sizes, tile_order=tile_order,
            stage0_mlir=mlir_src, stage1_mlir=stage1_mlir,
        )

    # Stage 3a (Verify-Before-Emit): Machine-check single atomic composed Lean 4 transitivity proof
    try:
        lean_cert = export_linalg_pipeline_proof(out_func_name, g0, g1, tile_sizes, order=tile_order)
    except Exception as e:
        return PipelineResult(
            out_func_name, False, f"Pipeline Lean 4 export failed: {e}",
            applied_rules=tuple(applied), tile_sizes=tile_sizes, tile_order=tile_order,
            stage0_mlir=mlir_src, stage1_mlir=stage1_mlir,
        )

    exe = lean_bin or find_lean_bin()
    if exe is None:
        return PipelineResult(
            out_func_name, False, "Lean 4 binary not found",
            applied_rules=tuple(applied), tile_sizes=tile_sizes, tile_order=tile_order,
            stage0_mlir=mlir_src, stage1_mlir=stage1_mlir, lean_cert=lean_cert,
        )

    ok, out = verify_lean_code(lean_cert, lean_bin=exe)
    if not ok:
        return PipelineResult(
            out_func_name, False, f"Lean 4 rejected composed pipeline certificate: {out}",
            applied_rules=tuple(applied), tile_sizes=tile_sizes, tile_order=tile_order,
            stage0_mlir=mlir_src, stage1_mlir=stage1_mlir, lean_cert=lean_cert,
        )

    # Stage 2: Emit in-context 3D tiled MLIR, verify with MLIR Verifier + 6-dim metamodel
    stage2_mlir = emit_mlir_linalg_func_tiled(g1, out_func_name, in_types, tile_sizes, order=tile_order)
    if not verify_mlir_src(stage2_mlir):
        return PipelineResult(
            out_func_name, False, "Stage 2 tiled MLIR failed MLIR verifier",
            applied_rules=tuple(applied), tile_sizes=tile_sizes, tile_order=tile_order,
            stage0_mlir=mlir_src, stage1_mlir=stage1_mlir, stage2_mlir=stage2_mlir, lean_cert=lean_cert,
        )
    g2, _, _ = parse_mlir_func_to_graph(stage2_mlir)
    s2 = derive_composite(f"pipe.s2.{out_func_name}", g2, registry).schema
    if not s2.effects.is_pure():
        return PipelineResult(
            out_func_name, False, "Stage 2 tiled MLIR is not Pure under 6-dim metamodel",
            applied_rules=tuple(applied), tile_sizes=tile_sizes, tile_order=tile_order,
            stage0_mlir=mlir_src, stage1_mlir=stage1_mlir, stage2_mlir=stage2_mlir,
            lean_cert=lean_cert, stage2_schema=s2,
        )

    return PipelineResult(
        name=out_func_name,
        certified=True,
        reason="Atomic Lean 4 transitivity certified (Stage0=Stage1=Stage2, 0 sorry) + MLIR verified + 6-dim Pure",
        applied_rules=tuple(applied),
        tile_sizes=tile_sizes,
        tile_order=tile_order,
        stage0_mlir=mlir_src,
        stage1_mlir=stage1_mlir,
        stage2_mlir=stage2_mlir,
        lean_cert=lean_cert,
        stage2_schema=s2,
    )
