"""Thin Declarative Facade & CLI over the Pure Lean 4 MLIR Essence Kernel.

STRICT GUARDRAIL (`spec/REQUIREMENTS.md`):
  Zero solving, constraint, or verification logic lives here. Every derivation,
  well-formedness check, refinement check, port connectability query, greedy
  rewrite/DCE pass, and dialect conversion pass delegates 100% to the compiled
  Lean 4 `essence_cli` binary, with optional differential verification via
  upstream LLVM MLIR C++ (`mlir.ir.Module.parse` + `Operation.verify()`).

Example usage:
    from essence_session import EssenceSession

    s = EssenceSession()                          # loads upstream MLIR dialects
    rep = s.derive(mlir_func_text)                # principal signature + all 7 mechanism families
    s.define_op(fma_mlir, dialect="custom")       # register & certify composite op
    out_mlir, rw_rep = s.rewrite(host_mlir, [     # certify + execute greedy rewrite & DCE
        ("elim_buf", lhs_mlir, rhs_mlir),
    ])
    conv_mlir, conv_rep = s.convert(              # certify + execute dialect conversion + cast cancel
        host_mlir,
        target={"illegalOps": ["arith.subi"], "legalDialects": ["arith", "func"]},
        morphisms=[("sub_to_add", lhs_sub, rhs_add, [1, 1], [1])],
    )
"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path
from typing import Any, Callable, Dict, Iterable, List, Optional, Sequence, Tuple

from mlir import ir

from composite_lib import CompositeLibrary, OpDef
from mlir_ir_bridge import (
    composite_to_mlir_generic,
    parse_mlir_func,
    parse_mlir_module,
)
from ods_to_essence import (
    HIGH_LEVEL_UPSTREAM_DIALECTS,
    EssenceKernel,
    audit_schemas_import,
    load_upstream_dialects,
    merge_dialect_schemas,
    term_atom,
    term_ctor,
)

DEFAULT_SESSION_DIALECTS: Tuple[str, ...] = (
    "builtin", "arith", "tensor", "scf", "memref",
    "func", "cf", "affine", "linalg", "vector",
)


def verify_mlir_cpp(mlir_text: str) -> None:
    """Verify MLIR assembly using real upstream LLVM MLIR C++ `Operation.verify()`."""
    with ir.Context():
        mod = ir.Module.parse(mlir_text)
        if not mod.operation.verify():
            raise ValueError(f"LLVM MLIR C++ verifier rejected IR:\n{mlir_text}")


def tensor_to_memref_type(term: Dict[str, Any]) -> Dict[str, Any]:
    """Declarative concrete MLIR type mapper `tensor<S x E> -> memref<S x E>` for
    emission of structurally converted SSA values reported by Lean 4 `convertedValues`."""
    if (
        term.get("kind") == "ctor"
        and term.get("dialect") == "builtin"
        and term.get("name") == "tensor"
        and len(term.get("params", [])) >= 2
    ):
        shape, elem = term["params"][0], term["params"][1]
        return term_ctor(
            "builtin", "memref", [shape, elem, term_atom("unit"), term_atom("int", value=0)]
        )
    return term


class EssenceSession:
    """Unified, zero-solver-duplication facade for composing, deriving, rewriting,
    and converting real MLIR IR backed exclusively by the Lean 4 Essence kernel."""

    def __init__(
        self,
        dialects: Iterable[str] = DEFAULT_SESSION_DIALECTS,
        *,
        all_high_level_dialects: bool = False,
        extra_td_paths: Sequence[str] = (),
        kernel: Optional[EssenceKernel] = None,
    ) -> None:
        selected = list(HIGH_LEVEL_UPSTREAM_DIALECTS if all_high_level_dialects else dialects)
        selected.extend(extra_td_paths)
        self.kernel = kernel or EssenceKernel()
        self.native_schemas = load_upstream_dialects(selected)
        self.library = CompositeLibrary(self.native_schemas, kernel=self.kernel)

    def load_td(self, td_path: str) -> Dict[str, Dict[str, Any]]:
        """Zero-code ingest an additional `.td` file into the live session registry."""
        added = load_upstream_dialects([td_path])
        merge_dialect_schemas(self.native_schemas, added)
        for name, schema in added.items():
            self.library.ops[name] = OpDef(schema=schema, impl=None)
        return added

    def import_status(self) -> Dict[str, Any]:
        """Return unified ODS import fidelity status across all loaded native schemas."""
        return audit_schemas_import(self.native_schemas)

    # ------------------------------------------------------------------
    # 1. Principal Signature & 7-Family Property Derivation
    # ------------------------------------------------------------------

    def derive(
        self,
        mlir_text: str,
        *,
        is_module: bool = False,
        preserve_concrete_types: bool = False,
        rounds: int = 8,
    ) -> Dict[str, Any]:
        """Parse a real `.mlir` function or module and run Lean 4 `deriveComposite`."""
        schemas = self.library.schema_map()
        if is_module:
            comp, _ = parse_mlir_module(mlir_text, schemas)
        else:
            comp, _ = parse_mlir_func(
                mlir_text, schemas, preserve_concrete_types=preserve_concrete_types
            )
        return self.kernel.derive(comp, rounds=rounds)

    def check_wf(self, mlir_text: str, *, is_module: bool = False) -> Dict[str, Any]:
        """Run Lean 4 deep recursive structural WF diagnostics (L1–L7 + Interface)."""
        schemas = self.library.schema_map()
        comp, _ = (
            parse_mlir_module(mlir_text, schemas)
            if is_module
            else parse_mlir_func(mlir_text, schemas)
        )
        return self.kernel.diagnose_wf(comp)

    # ------------------------------------------------------------------
    # 2. Multi-Level Composite Op Definition, Connectability & Inlining
    # ------------------------------------------------------------------

    def define_op(
        self,
        mlir_text: str,
        *,
        dialect: str = "custom",
        claimed_schema: Optional[Dict[str, Any]] = None,
        rounds: int = 8,
    ) -> OpDef:
        """Derive, validate, and register a polymorphic composite op from `.mlir`."""
        return self.library.define_from_mlir(
            mlir_text, dialect=dialect, claimed_schema=claimed_schema, rounds=rounds
        )

    def can_connect(self, src_op: str, src_idx: int, dst_op: str, dst_idx: int) -> Dict[str, Any]:
        """Query Lean 4 `checkPortConnectable` across native and/or composite ops."""
        return self.library.can_connect(src_op, src_idx, dst_op, dst_idx)

    def inline_to_mlir(
        self,
        comp: Dict[str, Any],
        val_types: Dict[str, Dict[str, Any]],
        *,
        verify_cpp: bool = True,
    ) -> str:
        """Hygienically inline nested composite ops to native MLIR and optionally C++ verify."""
        inlined, inlined_types = self.library.inline_to_native(comp, val_types)
        mlir_out = composite_to_mlir_generic(inlined, inlined_types)
        if verify_cpp:
            verify_mlir_cpp(mlir_out)
        return mlir_out

    # ------------------------------------------------------------------
    # 3. Certified `Graph ⟹ Graph` Rewriting + DCE
    # ------------------------------------------------------------------

    def check_rewrite(self, lhs_mlir: str, rhs_mlir: str, *, name: str = "rewrite") -> Dict[str, Any]:
        """Certify a `Graph₁ ⟹ Graph₂` rewrite rule via Lean 4 `checkGraphRewrite`."""
        schemas = self.library.schema_map()
        lhs, _ = parse_mlir_func(lhs_mlir, schemas)
        rhs, _ = parse_mlir_func(rhs_mlir, schemas)
        return self.kernel.check_rewrite(lhs, rhs, name=name)

    def rewrite(
        self,
        host_mlir: str,
        rules: Sequence[Any],
        *,
        is_module: bool = False,
        enable_dce: bool = True,
        max_steps: int = 16,
        verify_cpp: bool = True,
    ) -> Tuple[str, Dict[str, Any]]:
        """Certify candidate rules, run Lean 4 nested-region DAG greedy rewriter + DCE,
        emit rewritten MLIR, and optionally verify with real LLVM MLIR C++.

        Rules returned by drr_to_essence.load_drr can be mixed with `(name, lhs_mlir, rhs_mlir)` or a dict
        `{"name", "lhs", "rhs", "propTransforms": [...]}`."""
        schemas = self.library.schema_map()
        host, vtypes = (
            parse_mlir_module(host_mlir, schemas)
            if is_module
            else parse_mlir_func(host_mlir, schemas)
        )
        rule_objs = []
        referenced = set()
        rhs_type_maps: Dict[str, Dict[str, Dict[str, Any]]] = {}
        for item in rules:
            if isinstance(item, dict) and "sourcePattern" in item:
                rule_objs.append(item)
                for dag in [item["sourcePattern"], *item["resultPatterns"]]:
                    referenced.update(n["op"] for n in dag if n["kind"] == "op")
                continue
            if isinstance(item, dict):
                rname = item["name"]
                lhs_mlir = item["lhs"]
                rhs_mlir = item["rhs"]
                prop_transforms = item.get("propTransforms", [])
            else:
                rname, lhs_mlir, rhs_mlir = item
                prop_transforms = []
            lhs, _ = parse_mlir_func(lhs_mlir, schemas)
            rhs, r_vtypes = parse_mlir_func(rhs_mlir, schemas)
            rule_obj: Dict[str, Any] = {"name": rname, "lhs": lhs, "rhs": rhs}
            if prop_transforms:
                rule_obj["propTransforms"] = prop_transforms
            rule_objs.append(rule_obj)
            rhs_type_maps[rname] = r_vtypes
        rep = self.kernel.greedy_rewrite(
            host, rule_objs, enable_dce=enable_dce, max_steps=max_steps,
            schemas=[schemas[k] for k in sorted(referenced) if k in schemas],
            value_types=vtypes,
        )
        # Preserve syntactic MLIR types for any hygienically renamed internal RHS SSA values
        merged_vtypes = dict(vtypes)
        merged_vtypes.update(rep["generatedTypes"])
        for step_idx, applied_name in enumerate(rep.get("appliedRules", [])):
            if applied_name in rhs_type_maps:
                pfx = f"%g{step_idx}_{applied_name}_"
                for rv, rty in rhs_type_maps[applied_name].items():
                    bare = rv[1:] if rv.startswith("%") else rv
                    merged_vtypes.setdefault(pfx + bare, rty)
        mlir_out = composite_to_mlir_generic(rep["host"], merged_vtypes)
        if verify_cpp:
            verify_mlir_cpp(mlir_out)
        return mlir_out, rep

    # ------------------------------------------------------------------
    # 4. Certified `Graph ⟹_τ Graph` Dialect & Type Conversion
    # ------------------------------------------------------------------

    def convert(
        self,
        host_mlir: str,
        target: Dict[str, Any],
        morphisms: Sequence[Any],
        *,
        is_module: bool = False,
        max_steps: int = 16,
        verify_cpp: bool = True,
        emit_partial_mlir: bool = True,
        type_map: Optional[Callable[[Dict[str, Any]], Dict[str, Any]]] = None,
    ) -> Tuple[Optional[str], Dict[str, Any]]:
        """Certify `1:1` (same- or cross-type), `1:N`, and `0:1` morphisms and run Lean 4
        `runDialectConversion` (value-domain inference for `DynamicallyLegal`, universal
        function/module/region-op/CFG signature conversion, property transforms, Full/Partial
        modes, atomic transactional rollback, automatic cast materialization, and inverse
        cast cancellation).

        Set `is_module=True` to convert an entire multi-function `builtin.module` (`func.func`
        + `func.call` co-conversion).

        Each entry in `morphisms` may be either:
        - a 5-tuple `(name, lhs_mlir, rhs_mlir, operand_arities, result_arities)`, or
        - a dict `{"name", "lhs", "rhs", "operandArities", "resultArities", ...}` with
          optional `changesTypes`, `operandCastMask`, `resultCastMask`, `targetOpDomains`,
          `targetResDomains`, `allowedAddedEffects`, `allowWeakerSpec`, `propTransforms`.

        When `target` specifies `typeConversions` (e.g. `builtin.tensor ↦ builtin.memref`),
        supply `type_map` (e.g. `tensor_to_memref_type`) to map concrete MLIR types for the
        structurally converted SSA values reported in `report["convertedValues"]`.

        Returns `(mlir_out_or_none, report)`. Returns `None` for `mlir_out` when an atomic
        conversion rolls back (`report["rolledBack"] == True`). Otherwise emits valid MLIR
        (and verifies via real LLVM MLIR C++ `Operation.verify()` when `verify_cpp=True`).
        """
        schemas = self.library.schema_map()
        host, vtypes = (
            parse_mlir_module(host_mlir, schemas)
            if is_module
            else parse_mlir_func(host_mlir, schemas)
        )
        morph_objs = []
        rhs_meta: Dict[str, Tuple[List[str], List[str], Dict[str, Dict[str, Any]]]] = {}
        for item in morphisms:
            prop_transforms = []
            if isinstance(item, dict):
                mname = item["name"]
                lhs_mlir = item["lhs"]
                rhs_mlir = item["rhs"]
                prop_transforms = item.get("propTransforms", [])
                boundary: Dict[str, Any] = {
                    "operandArities": item.get("operandArities", []),
                    "resultArities": item.get("resultArities", []),
                }
                for opt_k in (
                    "changesTypes",
                    "operandCastMask",
                    "resultCastMask",
                    "targetOpDomains",
                    "targetResDomains",
                    "allowedAddedEffects",
                    "allowWeakerSpec",
                ):
                    if opt_k in item and item[opt_k] is not None:
                        boundary[opt_k] = item[opt_k]
                type_converter = item.get("typeConverter")
            else:
                mname, lhs_mlir, rhs_mlir, op_arities, res_arities = item
                boundary = {
                    "operandArities": op_arities,
                    "resultArities": res_arities,
                }
                type_converter = None
            lhs, _ = parse_mlir_func(lhs_mlir, schemas)
            rhs, r_vtypes = parse_mlir_func(rhs_mlir, schemas)
            rhs_op_flat = [v for o in rhs["boundary"]["operands"] for v in o["vals"]]
            rhs_res_flat = [v for r in rhs["boundary"]["results"] for v in r["vals"]]
            rhs_meta[mname] = (rhs_op_flat, rhs_res_flat, r_vtypes)
            mobj: Dict[str, Any] = {
                "name": mname,
                "lhs": lhs,
                "rhs": rhs,
                "boundary": boundary,
            }
            if type_converter is not None:
                mobj["typeConverter"] = type_converter
            if prop_transforms:
                mobj["propTransforms"] = prop_transforms
            morph_objs.append(mobj)
        cast_schema = schemas["builtin.unrealized_conversion_cast"]
        rep = self.kernel.dialect_convert(
            host, target, morph_objs, cast_schema, max_steps=max_steps, value_types=vtypes
        )
        # Preserve syntactic MLIR types for materialized cast SSA values, internal RHS values,
        # and structurally converted SSA values reported by Lean 4 `convertedValues`.
        merged_vtypes = dict(vtypes)
        # Lean 4 `dialectConvLoop` step index `step` excludes initial `structural:func_sig` /
        # `structural:module_sig` steps run inside `initConversionState`.
        loop_step = 0
        for mname in rep.get("appliedMorphisms", []):
            if mname in ("structural:func_sig", "structural:module_sig"):
                continue
            if mname in rhs_meta:
                rhs_op_flat, rhs_res_flat, r_vtypes = rhs_meta[mname]
                pfx = f"%c{loop_step}_{mname}"
                for i, rv in enumerate(rhs_op_flat):
                    if rv in r_vtypes:
                        merged_vtypes.setdefault(f"{pfx}_sc_{i}", r_vtypes[rv])
                for j, rv in enumerate(rhs_res_flat):
                    if rv in r_vtypes:
                        merged_vtypes.setdefault(f"{pfx}_tc_{j}", r_vtypes[rv])
                for rv, rty in r_vtypes.items():
                    bare = rv[1:] if rv.startswith("%") else rv
                    merged_vtypes.setdefault(f"{pfx}_{bare}", rty)
            loop_step += 1
        if type_map is not None:
            # Resolve transitive convertedValues chains (1:1 or 1:N unpacking where
            # `type_map` may return either a single Term dict or a list of Term dicts).
            unpack_counts: Dict[str, int] = {}
            changed = True
            while changed:
                changed = False
                for entry in rep.get("convertedValues", []):
                    new_v, orig_v = entry["newVal"], entry["origVal"]
                    if new_v not in merged_vtypes and orig_v in merged_vtypes:
                        mapped = type_map(merged_vtypes[orig_v])
                        if isinstance(mapped, list):
                            idx = unpack_counts.get(orig_v, 0)
                            merged_vtypes[new_v] = mapped[idx % len(mapped)]
                            unpack_counts[orig_v] = idx + 1
                        else:
                            merged_vtypes[new_v] = mapped
                        changed = True
        mlir_out: Optional[str] = None
        if not rep.get("rolledBack", False) and (
            rep["castFree"] or (emit_partial_mlir and rep["converted"])
        ):
            mlir_out = composite_to_mlir_generic(rep["host"], merged_vtypes)
            if verify_cpp:
                verify_mlir_cpp(mlir_out)
        return mlir_out, rep


def _cli_main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        prog="essence_session",
        description="Thin declarative CLI over the pure Lean 4 MLIR Essence kernel.",
    )
    parser.add_argument(
        "--all-dialects",
        action="store_true",
        help="Load all 25 high/mid-level upstream MLIR dialects (687 ops).",
    )
    parser.add_argument(
        "--td",
        action="append",
        default=[],
        help="Additional external `.td` file path to ingest.",
    )
    sub = parser.add_subparsers(dest="cmd", required=True)

    p_der = sub.add_parser("derive", help="Derive principal signature & 7-family mechanisms for an `.mlir` file.")
    p_der.add_argument("mlir_file", type=Path)
    p_der.add_argument("--module", action="store_true", help="Treat input as a `builtin.module`.")
    p_der.add_argument("--concrete", action="store_true", help="Pin concrete MLIR types.")

    p_wf = sub.add_parser("check-wf", help="Run deep recursive L1-L7 + Interface WF diagnostics.")
    p_wf.add_argument("mlir_file", type=Path)
    p_wf.add_argument("--module", action="store_true")

    args = parser.parse_args(argv)
    sess = EssenceSession(all_high_level_dialects=args.all_dialects, extra_td_paths=args.td)
    text = args.mlir_file.read_text(encoding="utf-8")

    if args.cmd == "derive":
        rep = sess.derive(text, is_module=args.module, preserve_concrete_types=args.concrete)
        print(json.dumps(rep, indent=2))
        return 0 if rep["wellFormed"] and not rep["unsat"] else 1
    if args.cmd == "check-wf":
        rep = sess.check_wf(text, is_module=args.module)
        print(json.dumps(rep, indent=2))
        return 0 if rep["wellFormed"] else 1
    return 2


if __name__ == "__main__":
    sys.exit(_cli_main())
