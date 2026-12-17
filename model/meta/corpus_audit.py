"""Batch corpus auditor for `model/meta` against real MLIR `.mlir` files.

Extracts `func.func` definitions from MLIR test files, parses them into
`GraphImpl`, derives composite 6-dim `Schema`s using real ODS-imported MLIR
dialects, and audits:
  1. Soundness on the original valid MLIR function types (must NEVER reject).
  2. Mutation differential checks against the real MLIR verifier (0 false
     accept, 0 false reject).
"""
from __future__ import annotations

import argparse
import os
import sys
from dataclasses import dataclass
from typing import Dict, List, Sequence, Tuple

from .check import check_instance
from .derive import derive_composite
from .ir_bridge import mlir_func_to_graph
from .ods_adapter import import_dialect
from .schema import Registry


def extract_func_blocks(text: str) -> List[str]:
    """Extract top-level `func.func ... { ... }` blocks from an MLIR file."""
    funcs: List[str] = []
    cur: List[str] = []
    depth = 0
    in_fn = False
    for line in text.splitlines():
        s = line.strip()
        if not in_fn and s.startswith("func.func ") and "{" in s:
            in_fn = True
            cur = [line]
            depth = line.count("{") - line.count("}")
            if depth <= 0:
                funcs.append("\n".join(cur))
                in_fn = False
        elif in_fn:
            cur.append(line)
            depth += line.count("{") - line.count("}")
            if depth <= 0:
                funcs.append("\n".join(cur))
                in_fn = False
    return funcs


@dataclass
class AuditSummary:
    label: str
    total_funcs: int = 0
    parsed_funcs: int = 0
    skipped_unregistered: int = 0
    skipped_empty: int = 0
    derived_ok: int = 0
    derived_err: int = 0
    orig_accept: int = 0
    orig_unknown: int = 0
    orig_reject: int = 0
    mut_checked: int = 0
    mut_false_accept: int = 0
    mut_false_reject: int = 0
    errors: List[Tuple[str, str, str]] = None  # type: ignore[assignment]

    def __post_init__(self) -> None:
        if self.errors is None:
            self.errors = []


_MUTATION_TYPES = ("i1", "i32", "i64", "f32", "f64", "index", "tensor<4xi32>", "tensor<4xf32>")


def _mutate_and_diff(
    op: Any,
    comp: Any,
    in_t: Dict[str, str],
    out_t: Dict[str, str],
    summary: AuditSummary,
    fname: str,
) -> None:
    """Mutate single-op / simple pure functions by replacing a port type and diff against MLIR verifier."""
    from mlir import ir

    if comp.traits.opaque or not in_t or not out_t:
        return
    # Only mutate functions where all body ops have no regions (clean textual type substitution)
    blk = op.regions[0].blocks[0]
    body_ops = [o for o in blk.operations if o.operation.name != "func.return"]
    if len(body_ops) != 1 or body_ops[0].regions:
        return
    inner = body_ops[0]
    opname = inner.operation.name
    if inner.attributes:
        return
    # Build generic-form MLIR with mutated types for each port
    in_names = list(in_t.keys())
    out_names = list(out_t.keys())
    if len(in_names) != len(inner.operands) or len(out_names) != len(inner.results):
        return

    for mt in _MUTATION_TYPES:
        mut_in = dict(in_t)
        mut_in[in_names[0]] = mt
        v = check_instance(comp, mut_in, out_t)
        arg_sig = ", ".join(f"%a{i}: {mut_in[k]}" for i, k in enumerate(in_names))
        use_sig = ", ".join(f"%a{i}" for i in range(len(in_names)))
        in_ty = ", ".join(mut_in[k] for k in in_names)
        out_ty = ", ".join(out_t[k] for k in out_names)
        res_bind = "%r" if len(out_names) == 1 else f"%r:{len(out_names)}"
        ret_vals = "%r" if len(out_names) == 1 else ", ".join(f"%r#{i}" for i in range(len(out_names)))
        src = (
            f'func.func @m({arg_sig}) -> ({out_ty}) {{\n'
            f'  {res_bind} = "{opname}"({use_sig}) : ({in_ty}) -> ({out_ty})\n'
            f'  return {ret_vals} : {out_ty}\n}}'
        )
        mlir_ok = True
        with ir.Context() as ctx:
            try:
                mod = ir.Module.parse(src, ctx)
                mod.operation.verify()
            except Exception:
                mlir_ok = False
        summary.mut_checked += 1
        if v.status == "accept" and not mlir_ok:
            summary.mut_false_accept += 1
            if len(summary.errors) < 15:
                summary.errors.append(("MUT_FALSE_ACCEPT", fname, f"in={mut_in} out={out_t}"))
        elif v.status == "reject" and mlir_ok:
            summary.mut_false_reject += 1
            if len(summary.errors) < 15:
                summary.errors.append(("MUT_FALSE_REJECT", fname, f"in={mut_in} out={out_t} | {v.reasons}"))


def audit_mlir_file(path: str, reg: Registry, label: str, max_funcs: int = 200, mutate: bool = False) -> AuditSummary:
    from mlir import ir

    summary = AuditSummary(label=label)
    known_ops = set(reg.names())
    with open(path, "r", encoding="utf-8", errors="ignore") as f:
        func_blocks = extract_func_blocks(f.read())
    summary.total_funcs = len(func_blocks)

    for idx, fsrc in enumerate(func_blocks[:max_funcs]):
        with ir.Context() as ctx:
            ctx.allow_unregistered_dialects = False
            try:
                mod = ir.Module.parse(fsrc, ctx)
                mod.operation.verify()
            except Exception:
                continue
            for op in mod.body.operations:
                if op.operation.name != "func.func" or len(op.regions[0].blocks) != 1:
                    continue
                summary.parsed_funcs += 1
                fname = str(op.attributes["sym_name"]) if "sym_name" in op.attributes else f"fn{idx}"
                g, in_t, out_t = mlir_func_to_graph(op)
                if not g.body.blocks[0].nodes:
                    summary.skipped_empty += 1
                    continue
                ops_used = {n.op for n in g.all_nodes()}
                if not ops_used.issubset(known_ops):
                    summary.skipped_unregistered += 1
                    continue
                try:
                    comp = derive_composite(f"corpus.{label}.{idx}", g, reg).schema
                except Exception as e:
                    summary.derived_err += 1
                    if len(summary.errors) < 15:
                        summary.errors.append(("DERIVE_ERR", fname, str(e)))
                    continue
                summary.derived_ok += 1
                v = check_instance(comp, in_t, out_t)
                if v.status == "accept":
                    summary.orig_accept += 1
                    if mutate:
                        _mutate_and_diff(op, comp, in_t, out_t, summary, fname)
                elif v.status == "unknown":
                    summary.orig_unknown += 1
                else:
                    summary.orig_reject += 1
                    if len(summary.errors) < 15:
                        summary.errors.append(("FALSE_REJECT", fname, f"{v.reasons} | in={in_t} out={out_t}"))
    return summary


def main(argv: Sequence[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Audit model/meta against real MLIR corpus files.")
    ap.add_argument("files", nargs="+", help="Paths to .mlir files")
    ap.add_argument("--dialects", default="arith,scf,func,memref,tensor,vector,linalg,affine")
    ap.add_argument("--max-funcs", type=int, default=200)
    ap.add_argument("--mutate", action="store_true", help="Run mutation differential checks against MLIR verifier")
    args = ap.parse_args(argv)

    reg = Registry()
    for d in [x.strip() for x in args.dialects.split(",") if x.strip()]:
        import_dialect(d, reg)

    total_rejects = 0
    for path in args.files:
        label = os.path.basename(os.path.dirname(path)) + "/" + os.path.basename(path)
        s = audit_mlir_file(path, reg, label, max_funcs=args.max_funcs, mutate=args.mutate)
        total_rejects += s.orig_reject + s.mut_false_accept + s.mut_false_reject
        mut_str = f" | mut: {s.mut_checked} (FA={s.mut_false_accept}, FR={s.mut_false_reject})" if args.mutate else ""
        print(
            f"[{s.label}] funcs={s.total_funcs} parsed={s.parsed_funcs} "
            f"skipped_unreg={s.skipped_unregistered} derived_ok={s.derived_ok} "
            f"derived_err={s.derived_err} | orig: accept={s.orig_accept} "
            f"unknown={s.orig_unknown} FALSE_REJECT={s.orig_reject}{mut_str}"
        )
        for kind, fn, msg in s.errors:
            print(f"  {kind} {fn}: {msg}")
    return 1 if total_rejects > 0 else 0


if __name__ == "__main__":
    raise SystemExit(main())
