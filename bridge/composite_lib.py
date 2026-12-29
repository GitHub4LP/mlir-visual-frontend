"""Thin Multi-Level Composite Op Library & Hygienic Inliner backed by Lean 4 Essence.

Provides a clean, zero-solver-duplication consumption layer over `EssenceKernel`:
  - `OpDef` registry storing native MLIR `OpSchema`s and user/AI-defined
    multi-level composite ops (`OpDef = ⟨OpSchema, Option CompositeDef⟩`) on the
    exact same footing.
  - Certified registration: every composite op is derived and validated by the
    machine-checked Lean 4 kernel (`deriveComposite`, `diagnoseCompositeWF`, and
    optional `checkSchemaRefinement`).
  - Design-time port connectability across arbitrary mixes of native and composite
    ops (`can_connect` -> Lean 4 `checkPortConnectable`).
  - Hygienic recursive inlining (`inline_to_native`) that expands nested composite
    nodes down to pure native MLIR IR suitable for `composite_to_mlir_generic` and
    upstream MLIR C++ `Operation.verify()`.
"""

from __future__ import annotations

import copy
from dataclasses import dataclass
from typing import Any, Dict, List, Optional, Tuple

from mlir_ir_bridge import composite_to_mlir_generic, parse_mlir_func
from ods_to_essence import EssenceKernel


@dataclass
class OpDef:
    """Schema and optional definition, with instance evidence separate from the schema."""

    schema: Dict[str, Any]
    impl: Optional[Dict[str, Any]] = None
    derived_report: Optional[Dict[str, Any]] = None
    value_types: Optional[Dict[str, Dict[str, Any]]] = None


class CompositeError(ValueError):
    """Structured error carrying Lean 4 WF diagnostics or refinement violations."""

    def __init__(self, message: str, details: Any = None) -> None:
        super().__init__(message)
        self.details = details


class CompositeLibrary:
    """Authoritative registry of native MLIR ops and multi-level composite ops.

    All constraint solving, well-formedness checking, mechanism synthesis,
    refinement checking, and port connectability are delegated exclusively to
    the machine-checked Lean 4 `EssenceKernel`.
    """

    def __init__(
        self,
        native_schemas: Dict[str, Dict[str, Any]],
        kernel: Optional[EssenceKernel] = None,
    ) -> None:
        self.kernel = kernel or EssenceKernel()
        self.ops: Dict[str, OpDef] = {
            name: OpDef(schema=schema, impl=None)
            for name, schema in native_schemas.items()
        }

    def schema_map(self) -> Dict[str, Dict[str, Any]]:
        """Return `{full_op_name: OpSchema}` covering BOTH native and composite ops."""
        return {name: od.schema for name, od in self.ops.items()}

    def get(self, full_name: str) -> OpDef:
        if full_name not in self.ops:
            raise KeyError(f"Unknown op {full_name!r}")
        return self.ops[full_name]

    def define_composite(
        self,
        comp: Dict[str, Any],
        *,
        value_types: Optional[Dict[str, Dict[str, Any]]] = None,
        claimed_schema: Optional[Dict[str, Any]] = None,
        rounds: int = 8,
    ) -> OpDef:
        """Derive, validate, and register a composite op via Lean 4 `deriveComposite`."""
        derived = self.kernel.derive(comp, rounds=rounds)
        if not derived["wellFormed"]:
            raise CompositeError(
                f"Composite '{comp['dialect']}.{comp['name']}' failed Lean 4 well-formedness",
                details=derived.get("wfDiagnostics", []),
            )
        if derived["unsat"]:
            raise CompositeError(
                f"Composite '{comp['dialect']}.{comp['name']}' has unsatisfiable constraints",
                details=derived,
            )
        schema = derived["schema"]
        if claimed_schema is not None:
            ref = self.kernel.refine(claimed_schema, schema)
            if not ref["refines"]:
                raise CompositeError(
                    f"Claimed schema for '{comp['dialect']}.{comp['name']}' does not refine derived schema",
                    details=ref["violations"],
                )
        full = f"{schema['dialect']}.{schema['name']}" if schema["dialect"] else schema["name"]
        od = OpDef(schema=schema, impl=copy.deepcopy(comp), derived_report=derived,
                   value_types=copy.deepcopy(value_types))
        self.ops[full] = od
        return od

    def define_from_mlir(
        self,
        mlir_text: str,
        *,
        dialect: str = "custom",
        claimed_schema: Optional[Dict[str, Any]] = None,
        rounds: int = 8,
    ) -> OpDef:
        """Parse a real `.mlir` function into a polymorphic composite op and register it."""
        comp, types = parse_mlir_func(mlir_text, self.schema_map())
        comp["dialect"] = dialect
        return self.define_composite(comp, value_types=types, claimed_schema=claimed_schema, rounds=rounds)

    def can_connect(
        self,
        src_op: str,
        src_idx: int,
        dst_op: str,
        dst_idx: int,
    ) -> Dict[str, Any]:
        """Query Lean 4 `checkPortConnectable` between any native or composite ops."""
        return self.kernel.connectable(
            self.get(src_op).schema, src_idx, self.get(dst_op).schema, dst_idx
        )

    # -----------------------------------------------------------------------
    # Hygienic Recursive Inlining to Pure Native MLIR IR
    # -----------------------------------------------------------------------

    def inline_report(
        self,
        comp: Dict[str, Any],
        val_types: Optional[Dict[str, Dict[str, Any]]] = None,
    ) -> Dict[str, Any]:
        """Expand through Lean. Omit types for a symbolic graph, supply them for emission."""
        definitions = [
            (op.impl, list((op.value_types or {}).items()))
            for op in self.ops.values() if op.impl is not None
        ]
        branch = self.ops.get("cf.br")
        return self.kernel.inline(comp, definitions, branch.schema if branch else None, val_types)

    def inline_to_native(
        self,
        comp: Dict[str, Any],
        val_types: Optional[Dict[str, Dict[str, Any]]] = None,
    ) -> Tuple[Dict[str, Any], Dict[str, Dict[str, Any]]]:
        """Expand registered definitions, preserving the original graph on failure."""
        report = self.inline_report(comp, val_types)
        if "error" in report:
            raise CompositeError(report["error"], details=report)
        return report["host"], dict(report["valueTypes"])

    def emit_native_mlir(
        self,
        comp: Dict[str, Any],
        val_types: Dict[str, Dict[str, Any]],
    ) -> str:
        """Inline all nested composite ops and emit verifiable native MLIR generic assembly."""
        inlined, updated_types = self.inline_to_native(comp, val_types)
        return composite_to_mlir_generic(inlined, updated_types)

    def apply_certified_rewrite(
        self,
        host: Dict[str, Any],
        *,
        lhs: Dict[str, Any],
        rhs: Dict[str, Any],
        block_idx: int,
        start_idx: int,
        end_idx: int,
        operand_vals: List[str],
        result_vals: List[str],
        val_types: Optional[Dict[str, Dict[str, Any]]] = None,
        name: str = "rewrite",
    ) -> Tuple[Dict[str, Any], Dict[str, Dict[str, Any]]]:
        """Delegate certified in-context subgraph rewriting directly to pure Lean 4 `applyGraphRewrite`."""
        rep = self.kernel.apply_rewrite(
            host,
            lhs,
            rhs,
            block_idx=block_idx,
            start_idx=start_idx,
            end_idx=end_idx,
            operand_vals=operand_vals,
            result_vals=result_vals,
            name=name,
            value_types=val_types,
        )
        if not rep["applied"] or rep["rewrittenHost"] is None:
            details = rep["rewriteReport"]["refinement"]["violations"]
            if not details and rep.get("wfReport"):
                details = rep["wfReport"]["diagnostics"]
            raise CompositeError(
                rep.get("error") or f"Graph rewrite '{name}' rejected by Lean 4 kernel",
                details=details,
            )
        return rep["rewrittenHost"], dict(rep["valueTypes"])
