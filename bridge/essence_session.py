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
from typing import Any, Dict, Iterable, List, Optional, Sequence, Tuple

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
    load_upstream_dialects,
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
        for name, schema in added.items():
            self.native_schemas[name] = schema
            self.library.ops[name] = OpDef(schema=schema, impl=None)
        return added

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
        rules: Sequence[Tuple[str, str, str]],
        *,
        enable_dce: bool = True,
        max_steps: int = 16,
        verify_cpp: bool = True,
    ) -> Tuple[str, Dict[str, Any]]:
        """Certify candidate rules, run Lean 4 nested-region DAG greedy rewriter + DCE,
        emit rewritten MLIR, and optionally verify with real LLVM MLIR C++."""
        schemas = self.library.schema_map()
        host, vtypes = parse_mlir_func(host_mlir, schemas)
        rule_objs = []
        for rname, lhs_mlir, rhs_mlir in rules:
            lhs, _ = parse_mlir_func(lhs_mlir, schemas)
            rhs, _ = parse_mlir_func(rhs_mlir, schemas)
            rule_objs.append({"name": rname, "lhs": lhs, "rhs": rhs})
        rep = self.kernel.greedy_rewrite(
            host, rule_objs, enable_dce=enable_dce, max_steps=max_steps
        )
        mlir_out = composite_to_mlir_generic(rep["host"], vtypes)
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
        morphisms: Sequence[Tuple[str, str, str, List[int], List[int]]],
        *,
        max_steps: int = 16,
        verify_cpp: bool = True,
    ) -> Tuple[Optional[str], Dict[str, Any]]:
        """Certify `1:1`/`1:N`/`0:1` morphisms and run Lean 4 `runDialectConversion`
        (automatic cast materialization + pairwise inverse cast cancellation).

        Returns `(mlir_out_or_none, report)`. When `castFree` is True and `verify_cpp`
        is True, emits standard MLIR and verifies it with LLVM MLIR C++ `Operation.verify()`.
        """
        schemas = self.library.schema_map()
        host, vtypes = parse_mlir_func(host_mlir, schemas)
        morph_objs = []
        for mname, lhs_mlir, rhs_mlir, op_arities, res_arities in morphisms:
            lhs, _ = parse_mlir_func(lhs_mlir, schemas)
            rhs, _ = parse_mlir_func(rhs_mlir, schemas)
            morph_objs.append({
                "name": mname,
                "lhs": lhs,
                "rhs": rhs,
                "boundary": {
                    "operandArities": op_arities,
                    "resultArities": res_arities,
                },
            })
        cast_schema = schemas["builtin.unrealized_conversion_cast"]
        rep = self.kernel.dialect_convert(
            host, target, morph_objs, cast_schema, max_steps=max_steps
        )
        mlir_out: Optional[str] = None
        if rep["castFree"]:
            mlir_out = composite_to_mlir_generic(rep["host"], vtypes)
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
