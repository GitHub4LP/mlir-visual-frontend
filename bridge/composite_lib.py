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
    """Exact mirror of Lean 4 `Essence.OpDef = ⟨OpSchema, Option CompositeDef⟩`."""

    schema: Dict[str, Any]
    impl: Optional[Dict[str, Any]] = None
    derived_report: Optional[Dict[str, Any]] = None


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
        od = OpDef(schema=schema, impl=copy.deepcopy(comp), derived_report=derived)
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
        comp, _ = parse_mlir_func(mlir_text, self.schema_map())
        comp["dialect"] = dialect
        return self.define_composite(comp, claimed_schema=claimed_schema, rounds=rounds)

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

    def inline_to_native(
        self,
        comp: Dict[str, Any],
        val_types: Optional[Dict[str, Dict[str, Any]]] = None,
    ) -> Tuple[Dict[str, Any], Dict[str, Dict[str, Any]]]:
        """Recursively inline every composite `IRNode` inside `comp` down to pure native ops.

        Preserves exact SSA value wiring, renames internal values/node IDs hygienically,
        and strips internal `ReturnLike` terminators of inlined single-block composites.
        Returns `(inlined_comp, updated_val_types)`.
        """
        counter = [0]
        vtypes = copy.deepcopy(val_types) if val_types is not None else {}

        def fresh_prefix() -> str:
            counter[0] += 1
            return f"inl{counter[0]}"

        def rename_val(vid: str, vmap: Dict[str, str], pfx: str) -> str:
            if vid in vmap:
                return vmap[vid]
            new_v = f"%{pfx}_{vid.lstrip('%')}"
            vmap[vid] = new_v
            return new_v

        def remap_region(reg: Dict[str, Any], vmap: Dict[str, str], pfx: str) -> Dict[str, Any]:
            out_blocks = []
            for blk in reg["blocks"]:
                new_args = [rename_val(a, vmap, pfx) for a in blk["args"]]
                new_nodes = []
                for nd in blk["nodes"]:
                    nd_copy = copy.deepcopy(nd)
                    nd_copy["id"] = f"{pfx}_{nd['id']}"
                    nd_copy["operandVals"] = [
                        [rename_val(v, vmap, pfx) for v in grp] for grp in nd["operandVals"]
                    ]
                    nd_copy["resultVals"] = [
                        [rename_val(v, vmap, pfx) for v in grp] for grp in nd["resultVals"]
                    ]
                    nd_copy["regions"] = [remap_region(r, vmap, pfx) for r in nd.get("regions", [])]
                    nd_copy["successors"] = [
                        {
                            "blockId": f"{pfx}_{s['blockId']}",
                            "args": [rename_val(v, vmap, pfx) for v in s["args"]],
                        }
                        for s in nd.get("successors", [])
                    ]
                    new_nodes.append(nd_copy)
                out_blocks.append({
                    "id": f"{pfx}_{blk['id']}",
                    "args": new_args,
                    "nodes": new_nodes,
                })
            return {"id": f"{pfx}_{reg['id']}", "kind": reg["kind"], "blocks": out_blocks}

        def inline_region(reg: Dict[str, Any]) -> Dict[str, Any]:
            out_blocks = []
            for blk in reg["blocks"]:
                new_nodes: List[Dict[str, Any]] = []
                for nd in blk["nodes"]:
                    sc = nd["schema"]
                    full = f"{sc['dialect']}.{sc['name']}" if sc["dialect"] else sc["name"]
                    od = self.ops.get(full)
                    if od is not None and od.impl is not None:
                        # Recursively inline the callee's implementation first!
                        callee_inlined, _ = self.inline_to_native(od.impl)
                        if len(callee_inlined["body"]["blocks"]) != 1:
                            raise CompositeError(
                                f"Inlining multi-block composite '{full}' into a single block is not supported yet"
                            )
                        pfx = fresh_prefix()
                        vmap: Dict[str, str] = {}
                        # Bind callee boundary operands -> call-site operand SSA values
                        for b_op, call_vals in zip(
                            callee_inlined["boundary"]["operands"], nd["operandVals"]
                        ):
                            for inner_v, outer_v in zip(b_op["vals"], call_vals):
                                vmap[inner_v] = outer_v
                        # Bind callee boundary results -> call-site result SSA values
                        for b_res, call_vals in zip(
                            callee_inlined["boundary"]["results"], nd["resultVals"]
                        ):
                            for inner_v, outer_v in zip(b_res["vals"], call_vals):
                                vmap[inner_v] = outer_v
                        remapped = remap_region(callee_inlined["body"], vmap, pfx)
                        # Propagate concrete types for internal values from call-site operand types
                        # when SameOperandsAndResultType or uniform scalar types apply.
                        sample_ty = None
                        for grp in nd["operandVals"]:
                            for ov in grp:
                                if ov in vtypes:
                                    sample_ty = vtypes[ov]
                                    break
                        for inner_nd in remapped["blocks"][0]["nodes"]:
                            if inner_nd["schema"]["mechanisms"]["placement"].get("returnLike"):
                                continue
                            if sample_ty is not None:
                                for grp in inner_nd["resultVals"]:
                                    for rv in grp:
                                        vtypes.setdefault(rv, sample_ty)
                            new_nodes.append(inner_nd)
                    else:
                        nd_copy = copy.deepcopy(nd)
                        nd_copy["regions"] = [inline_region(r) for r in nd.get("regions", [])]
                        new_nodes.append(nd_copy)
                out_blocks.append({
                    "id": blk["id"],
                    "args": list(blk["args"]),
                    "nodes": new_nodes,
                })
            return {"id": reg["id"], "kind": reg["kind"], "blocks": out_blocks}

        inlined = copy.deepcopy(comp)
        inlined["body"] = inline_region(comp["body"])
        return inlined, vtypes

    def emit_native_mlir(
        self,
        comp: Dict[str, Any],
        val_types: Dict[str, Dict[str, Any]],
    ) -> str:
        """Inline all nested composite ops and emit verifiable native MLIR generic assembly."""
        inlined, updated_types = self.inline_to_native(comp, val_types)
        return composite_to_mlir_generic(inlined, updated_types)
