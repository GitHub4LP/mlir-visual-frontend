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
                cur_id = blk["id"]
                cur_args = list(blk["args"])
                cur_nodes: List[Dict[str, Any]] = []
                for nd in blk["nodes"]:
                    sc = nd["schema"]
                    full = f"{sc['dialect']}.{sc['name']}" if sc["dialect"] else sc["name"]
                    od = self.ops.get(full)
                    if od is not None and od.impl is not None:
                        # Recursively inline the callee's implementation first!
                        callee_inlined, _ = self.inline_to_native(od.impl)
                        pfx = fresh_prefix()
                        vmap: Dict[str, str] = {}
                        sample_ty = None
                        for grp in nd["operandVals"]:
                            for ov in grp:
                                if ov in vtypes:
                                    sample_ty = vtypes[ov]
                                    break

                        if len(callee_inlined["body"]["blocks"]) == 1:
                            # Single-block callee: splice directly into current block
                            for b_op, call_vals in zip(
                                callee_inlined["boundary"]["operands"], nd["operandVals"]
                            ):
                                for inner_v, outer_v in zip(b_op["vals"], call_vals):
                                    vmap[inner_v] = outer_v
                            for b_res, call_vals in zip(
                                callee_inlined["boundary"]["results"], nd["resultVals"]
                            ):
                                for inner_v, outer_v in zip(b_res["vals"], call_vals):
                                    vmap[inner_v] = outer_v
                            remapped = remap_region(callee_inlined["body"], vmap, pfx)
                            for inner_nd in remapped["blocks"][0]["nodes"]:
                                if inner_nd["schema"]["mechanisms"]["placement"].get("returnLike"):
                                    continue
                                if sample_ty is not None:
                                    for grp in inner_nd["resultVals"]:
                                        for rv in grp:
                                            vtypes.setdefault(rv, sample_ty)
                                cur_nodes.append(inner_nd)
                        else:
                            # Multi-block CFG callee: split host block into
                            # [current block -> cf.br ^callee_entry] + [callee CFG blocks -> cf.br ^cont] + [^cont(res)]
                            if "cf.br" not in self.ops:
                                raise CompositeError("Multi-block CFG inlining requires 'cf.br' schema")
                            cf_br_schema = self.ops["cf.br"].schema
                            for b_op, call_vals in zip(
                                callee_inlined["boundary"]["operands"], nd["operandVals"]
                            ):
                                for inner_v, outer_v in zip(b_op["vals"], call_vals):
                                    vmap[inner_v] = outer_v
                            remapped = remap_region(callee_inlined["body"], vmap, pfx)
                            entry_blk = remapped["blocks"][0]
                            entry_blk["args"] = []  # entry args substituted directly via vmap
                            cont_id = f"{pfx}_cont"
                            call_res_flat = [v for grp in nd["resultVals"] for v in grp]
                            # Terminate current host block with `cf.br ^callee_entry`
                            cur_nodes.append({
                                "id": f"{pfx}_enter",
                                "schema": cf_br_schema,
                                "operandVals": [[]],
                                "resultVals": [],
                                "propTerms": [],
                                "regions": [],
                                "successors": [{"blockId": entry_blk["id"], "args": []}],
                            })
                            out_blocks.append({
                                "id": cur_id,
                                "args": cur_args,
                                "nodes": cur_nodes,
                            })
                            # Rewrite every `returnLike` in callee blocks into `cf.br ^cont(ret_vals)`
                            for cblk in remapped["blocks"]:
                                rewritten_nodes = []
                                for cnd in cblk["nodes"]:
                                    if cnd["schema"]["mechanisms"]["placement"].get("returnLike"):
                                        ret_vals = [v for grp in cnd["operandVals"] for v in grp]
                                        rewritten_nodes.append({
                                            "id": f"{cnd['id']}_br",
                                            "schema": cf_br_schema,
                                            "operandVals": [ret_vals],
                                            "resultVals": [],
                                            "propTerms": [],
                                            "regions": [],
                                            "successors": [{"blockId": cont_id, "args": ret_vals}],
                                        })
                                    else:
                                        if sample_ty is not None:
                                            for grp in cnd["resultVals"]:
                                                for rv in grp:
                                                    vtypes.setdefault(rv, sample_ty)
                                        rewritten_nodes.append(cnd)
                                for ba in cblk["args"]:
                                    if sample_ty is not None:
                                        vtypes.setdefault(ba, sample_ty)
                                out_blocks.append({
                                    "id": cblk["id"],
                                    "args": cblk["args"],
                                    "nodes": rewritten_nodes,
                                })
                            # Start continuation block carrying the call-site result values as block args
                            cur_id = cont_id
                            cur_args = call_res_flat
                            cur_nodes = []
                    else:
                        nd_copy = copy.deepcopy(nd)
                        nd_copy["regions"] = [inline_region(r) for r in nd.get("regions", [])]
                        cur_nodes.append(nd_copy)
                out_blocks.append({
                    "id": cur_id,
                    "args": cur_args,
                    "nodes": cur_nodes,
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
        )
        if not rep["applied"] or rep["rewrittenHost"] is None:
            details = rep["rewriteReport"]["refinement"]["violations"]
            if not details and rep.get("wfReport"):
                details = rep["wfReport"]["diagnostics"]
            raise CompositeError(
                rep.get("error") or f"Graph rewrite '{name}' rejected by Lean 4 kernel",
                details=details,
            )
        new_host = rep["rewrittenHost"]
        vtypes = copy.deepcopy(val_types) if val_types is not None else {}
        sample_ty = next((vtypes[v] for v in operand_vals if v in vtypes), None)
        if sample_ty is not None:
            for nd in new_host["body"]["blocks"][block_idx]["nodes"]:
                for grp in nd["resultVals"]:
                    for rv in grp:
                        vtypes.setdefault(rv, sample_ty)
        return new_host, vtypes
