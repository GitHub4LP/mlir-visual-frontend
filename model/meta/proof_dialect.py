"""Native MLIR IRDL `@proof` Dialect & Bidirectional `MLIR <-> Lean 4 MlirCore` Generic Bridge.

1. **First-Class Native MLIR `@proof` Dialect (via MLIR IRDL)**:
   Registers `irdl.dialect @proof` into any `mlir.ir.Context` with
   `allow_unregistered_dialects = False` (strict verification mode!):
   - `proof.assert_eq(lhs: T, rhs: T)` — native MLIR Verifier enforces `type(lhs) == type(rhs)`.
   - `proof.equiv {lhs = @f, rhs = @g}` — module-level equivalence obligation.
   - `proof.budget {eps_num, eps_den, u_den, steps, factor}` — quantitative IEEE-754 Higham
     error-budget ghost op, discharged in O(1) via Bernoulli-Nat theorem `budget_cert_of_nat`.
   Also registers `@proof` ops into the 6-dim unified metamodel `Registry` as `Pure` + `Speculatable`.

2. **Single-Source-of-Truth Nested-Region `mlir.ir <-> Lean 4 MlirCore / MlirMemCore` Bridge**:
   - Precompiles `formal/MlirCore.lean` and `formal/MlirMemCore.lean` once to content-hashed
     `.olean` caches so bridge invocations import them in milliseconds (`LEAN_PATH=<cache>`).
   - Parses real `mlir.ir.Module`s — including arbitrarily nested `scf.if` and iterative
     `scf.for` (`iter_args`) regions, `arith.cmpi`/`arith.select`, stateful `memref.alloc` /
     `memref.load` / `memref.store`, intra-function `@proof.assert_eq` & `@proof.budget`
     inside branches/loops, and module-level `@proof.equiv` — directly into Lean 4 ASTs.
   - Gate A: Discharges ALL path- & iteration-sensitive `@proof.assert_eq` and quantitative
     `@proof.budget` (or module-level `@proof.equiv`) obligations universally over ALL bitwidths
     `w : Nat` (0 `sorryAx`).
   - Gate B: Runs Lean 4's universally-proved compiler pass (`compileVerifiedDCE`,
     `compileVerifiedPipeline` with certified `scf.if → arith.select` lowering, or
     `compileVerifiedState` with `@proof.*` erasure + effect-aware recursive DCE +
     certified loop-invariant code motion (LICM) across stateful `memref` loops).
   - Re-emits the Lean-produced AST back to real MLIR, verifies it with the native
     MLIR Verifier (`allow_unregistered_dialects = False`), ready for LLVM JIT.
"""
from __future__ import annotations

import hashlib
import json
import os
import re
import subprocess
import tempfile
from dataclasses import dataclass
from typing import Dict, List, Optional, Tuple

from .constraints import Eq
from .lean_export import find_lean_bin
from .schema import (
    AttrSpec,
    EffectsSpec,
    Op,
    PortGroup,
    PrimitiveImpl,
    Registry,
    Schema,
    TraitsSpec,
)
from .types import TVar

PROOF_IRDL_MLIR = """
irdl.dialect @proof {
  irdl.operation @assert_eq {
    %0 = irdl.any
    irdl.operands(lhs: %0, rhs: %0)
  }
  irdl.operation @equiv {
    %0 = irdl.any
    %1 = irdl.any
    irdl.attributes {
      "lhs" = %0,
      "rhs" = %1
    }
  }
  irdl.operation @budget {
    %0 = irdl.any
    %1 = irdl.any
    %2 = irdl.any
    %3 = irdl.any
    %4 = irdl.any
    irdl.attributes {
      "eps_num" = %0,
      "eps_den" = %1,
      "u_den" = %2,
      "steps" = %3,
      "factor" = %4
    }
  }
}
"""

_CMPI_ENUM_TO_STR: Dict[int, str] = {
    0: "eq",
    1: "ne",
    2: "slt",
    3: "sle",
    4: "sgt",
    5: "sge",
    6: "ult",
    7: "ule",
    8: "ugt",
    9: "uge",
}


def load_proof_dialect(ctx) -> None:
    """Register the native `@proof` dialect into an `mlir.ir.Context` via MLIR IRDL.

    Works with `ctx.allow_unregistered_dialects = False` so native MLIR Verifier
    enforces `@proof` op operand/attribute constraints.
    """
    from mlir import ir
    from mlir.dialects import irdl

    m_irdl = ir.Module.parse(PROOF_IRDL_MLIR, ctx)
    m_irdl.operation.verify()
    irdl.load_dialects(m_irdl)


def register_proof_dialect_in_metamodel(reg: Registry) -> None:
    """Register `@proof.*` ghost ops into the 6-dim unified metamodel `Registry` as `Pure`."""
    reg.register(
        Op(
            schema=Schema(
                name="proof.assert_eq",
                inputs=(PortGroup("lhs", "one"), PortGroup("rhs", "one")),
                outputs=(),
                attrs=(),
                constraints=(Eq(TVar("lhs"), TVar("rhs")),),
                effects=EffectsSpec(),
                traits=TraitsSpec(derived=frozenset({"Pure", "Speculatable"})),
            ),
            impl=PrimitiveImpl("proof", "assert_eq"),
        )
    )
    reg.register(
        Op(
            schema=Schema(
                name="proof.equiv",
                inputs=(),
                outputs=(),
                attrs=(
                    AttrSpec("lhs"),
                    AttrSpec("rhs"),
                ),
                constraints=(),
                effects=EffectsSpec(),
                traits=TraitsSpec(derived=frozenset({"Pure", "Speculatable"})),
            ),
            impl=PrimitiveImpl("proof", "equiv"),
        )
    )
    reg.register(
        Op(
            schema=Schema(
                name="proof.budget",
                inputs=(),
                outputs=(),
                attrs=(
                    AttrSpec("eps_num"),
                    AttrSpec("eps_den"),
                    AttrSpec("u_den"),
                    AttrSpec("steps"),
                    AttrSpec("factor"),
                ),
                constraints=(),
                effects=EffectsSpec(),
                traits=TraitsSpec(derived=frozenset({"Pure", "Speculatable"})),
            ),
            impl=PrimitiveImpl("proof", "budget"),
        )
    )


def verify_mlir_with_proof_dialect(mlir_src: str) -> bool:
    """Parse and verify an MLIR module with native IRDL `@proof` dialect loaded
    (and `allow_unregistered_dialects = False`)."""
    from mlir import ir

    try:
        with ir.Context() as ctx:
            load_proof_dialect(ctx)
            mod = ir.Module.parse(mlir_src, ctx)
            return bool(mod.operation.verify())
    except Exception:
        return False


def _ensure_mlir_core_olean(exe: str) -> str:
    """Precompile `formal/MlirCore.lean` once into a content-hashed `.olean` cache directory."""
    here = os.path.dirname(os.path.abspath(__file__))
    core_path = os.path.normpath(os.path.join(here, "..", "..", "formal", "MlirCore.lean"))
    with open(core_path, "rb") as f:
        digest = hashlib.sha256(f.read()).hexdigest()[:16]
    cache_dir = os.path.join(tempfile.gettempdir(), f"mlir_vf_olean_{digest}")
    olean_path = os.path.join(cache_dir, "MlirCore.olean")
    if os.path.exists(olean_path):
        return cache_dir
    os.makedirs(cache_dir, exist_ok=True)
    tmp_olean = os.path.join(cache_dir, f"MlirCore.olean.tmp.{os.getpid()}")
    proc = subprocess.run(
        [exe, "-o", tmp_olean, core_path],
        capture_output=True,
        text=True,
        timeout=120,
    )
    if proc.returncode != 0:
        if os.path.exists(tmp_olean):
            os.unlink(tmp_olean)
        raise RuntimeError(
            f"Failed to compile MlirCore.olean:\n{proc.stdout}\n{proc.stderr}"
        )
    os.replace(tmp_olean, olean_path)
    return cache_dir


def _ensure_mlir_mem_core_olean(exe: str) -> Tuple[str, str]:
    """Precompile `formal/MlirCore.lean` and `formal/MlirMemCore.lean` into content-hashed
    `.olean` cache directories. Returns `(mem_cache_dir, core_cache_dir)`."""
    core_dir = _ensure_mlir_core_olean(exe)
    here = os.path.dirname(os.path.abspath(__file__))
    core_path = os.path.normpath(os.path.join(here, "..", "..", "formal", "MlirCore.lean"))
    mem_path = os.path.normpath(os.path.join(here, "..", "..", "formal", "MlirMemCore.lean"))
    h = hashlib.sha256()
    with open(core_path, "rb") as f:
        h.update(f.read())
    with open(mem_path, "rb") as f:
        h.update(f.read())
    digest = h.hexdigest()[:16]
    mem_dir = os.path.join(tempfile.gettempdir(), f"mlir_vf_mem_olean_{digest}")
    olean_path = os.path.join(mem_dir, "MlirMemCore.olean")
    if os.path.exists(olean_path):
        return mem_dir, core_dir
    os.makedirs(mem_dir, exist_ok=True)
    tmp_olean = os.path.join(mem_dir, f"MlirMemCore.olean.tmp.{os.getpid()}")
    env = dict(os.environ)
    prev_lp = env.get("LEAN_PATH", "")
    env["LEAN_PATH"] = f"{core_dir}:{prev_lp}" if prev_lp else core_dir
    proc = subprocess.run(
        [exe, "-o", tmp_olean, mem_path],
        capture_output=True,
        text=True,
        timeout=180,
        env=env,
    )
    if proc.returncode != 0:
        if os.path.exists(tmp_olean):
            os.unlink(tmp_olean)
        raise RuntimeError(
            f"Failed to compile MlirMemCore.olean:\n{proc.stdout}\n{proc.stderr}"
        )
    os.replace(tmp_olean, olean_path)
    return mem_dir, core_dir


@dataclass(frozen=True)
class GenericRegionIR:
    ops: Tuple["GenericOpIR", ...]
    yields: Tuple[str, ...]
    args: Tuple[Tuple[str, str], ...] = ()


@dataclass(frozen=True)
class GenericOpIR:
    name: str
    operands: Tuple[str, ...]
    results: Tuple[Tuple[str, str], ...]
    int_attrs: Tuple[Tuple[str, int], ...] = ()
    str_attrs: Tuple[Tuple[str, str], ...] = ()
    regions: Tuple[GenericRegionIR, ...] = ()


@dataclass(frozen=True)
class GenericFuncIR:
    sym_name: str
    args: Tuple[Tuple[str, str], ...]
    ret_type: str
    ops: Tuple[GenericOpIR, ...]
    ret_val: str


@dataclass(frozen=True)
class EquivObligIR:
    lhs_sym: str
    rhs_sym: str


@dataclass(frozen=True)
class GenericModuleIR:
    funcs: Tuple[GenericFuncIR, ...]
    equivs: Tuple[EquivObligIR, ...] = ()


def _parse_block_ops(
    blk,
    val_names: Dict,
    counter: List[int],
    terminator_name: str,
) -> Tuple[Tuple[GenericOpIR, ...], Tuple[str, ...], Tuple[str, ...]]:
    ops: List[GenericOpIR] = []
    term_vals: Tuple[str, ...] = ()
    term_types: Tuple[str, ...] = ()
    for op in blk.operations:
        op_name = op.operation.name
        if op_name == terminator_name:
            term_vals = tuple(val_names[o] for o in op.operands)
            term_types = tuple(str(o.type) for o in op.operands)
            continue
        operands = tuple(val_names[o] for o in op.operands)
        results: List[Tuple[str, str]] = []
        for r in op.results:
            rname = f"v{counter[0]}"
            counter[0] += 1
            val_names[r] = rname
            results.append((rname, str(r.type)))
        int_attrs: List[Tuple[str, int]] = []
        str_attrs: List[Tuple[str, str]] = []
        if op_name == "arith.constant" and "value" in op.attributes:
            raw_attr = str(op.attributes["value"])
            val_str = raw_attr.split(":")[0].strip()
            if val_str == "true":
                int_attrs.append(("value", 1))
            elif val_str == "false":
                int_attrs.append(("value", 0))
            else:
                int_attrs.append(("value", int(val_str)))
        elif op_name == "arith.cmpi" and "predicate" in op.attributes:
            raw_pred = str(op.attributes["predicate"]).split(":")[0].strip()
            pred_str = _CMPI_ENUM_TO_STR[int(raw_pred)]
            str_attrs.append(("predicate", pred_str))
        elif op_name == "proof.budget":
            for k in ("eps_num", "eps_den", "u_den", "steps", "factor"):
                if k in op.attributes:
                    val_str = str(op.attributes[k]).split(":")[0].strip()
                    int_attrs.append((k, int(val_str)))
        elif op_name == "memref.alloc" and results:
            m_sz = re.fullmatch(r"memref<(\d+)x.+>", results[0][1])
            if m_sz:
                int_attrs.append(("size", int(m_sz.group(1))))
        regions: List[GenericRegionIR] = []
        for reg in op.regions:
            if len(reg.blocks) == 0:
                continue
            rblk = reg.blocks[0]
            # Regions inherit enclosing SSA scope and bind block arguments (e.g. scf.for iv, iter_args).
            reg_val_names = dict(val_names)
            rargs: List[Tuple[str, str]] = []
            for barg in rblk.arguments:
                bname = f"b{counter[0]}"
                counter[0] += 1
                reg_val_names[barg] = bname
                rargs.append((bname, str(barg.type)))
            rops, ryields, _ = _parse_block_ops(rblk, reg_val_names, counter, "scf.yield")
            regions.append(GenericRegionIR(ops=rops, yields=ryields, args=tuple(rargs)))
        ops.append(
            GenericOpIR(
                name=op_name,
                operands=operands,
                results=tuple(results),
                int_attrs=tuple(int_attrs),
                str_attrs=tuple(str_attrs),
                regions=tuple(regions),
            )
        )
    return tuple(ops), term_vals, term_types


def parse_mlir_to_generic_module(mlir_src: str) -> GenericModuleIR:
    """Parse a real MLIR module (with native IRDL `@proof` dialect & nested `scf.if` regions)."""
    from mlir import ir

    with ir.Context() as ctx:
        load_proof_dialect(ctx)
        mod = ir.Module.parse(mlir_src, ctx)
        mod.operation.verify()

        funcs: List[GenericFuncIR] = []
        equivs: List[EquivObligIR] = []

        for op in mod.body.operations:
            oname = op.operation.name
            if oname == "func.func":
                sname = str(op.attributes["sym_name"]).strip('"')
                blk = op.regions[0].blocks[0]
                val_names: Dict = {}
                args: List[Tuple[str, str]] = []
                for idx, arg in enumerate(blk.arguments):
                    vname = f"arg{idx}"
                    val_names[arg] = vname
                    args.append((vname, str(arg.type)))
                counter = [0]
                ops, ret_vals, ret_types = _parse_block_ops(blk, val_names, counter, "func.return")
                if len(ret_vals) != 1:
                    raise ValueError(f"GenericFuncIR expects single-return func.return in @{sname}")
                funcs.append(
                    GenericFuncIR(
                        sym_name=sname,
                        args=tuple(args),
                        ret_type=ret_types[0],
                        ops=ops,
                        ret_val=ret_vals[0],
                    )
                )
            elif oname == "proof.equiv":
                lhs = str(op.attributes["lhs"]).strip().lstrip("@").strip('"')
                rhs = str(op.attributes["rhs"]).strip().lstrip("@").strip('"')
                equivs.append(EquivObligIR(lhs_sym=lhs, rhs_sym=rhs))

        return GenericModuleIR(funcs=tuple(funcs), equivs=tuple(equivs))


def parse_mlir_to_generic_func(mlir_src: str, func_name: Optional[str] = None) -> GenericFuncIR:
    """Parse a real MLIR module (with native IRDL `@proof` dialect) into `GenericFuncIR`."""
    gmod = parse_mlir_to_generic_module(mlir_src)
    for fn in gmod.funcs:
        if func_name is None or fn.sym_name == func_name:
            return fn
    raise ValueError(f"func.func {func_name!r} not found in MLIR module")


def _lean_type_expr(ty_str: str) -> str:
    if ty_str.startswith("i") and ty_str[1:].isdigit():
        return f"MlirType.int {ty_str[1:]}"
    if ty_str == "index":
        return "MlirType.index"
    if ty_str.startswith("f") and ty_str[1:].isdigit():
        return f"MlirType.float {ty_str[1:]}"
    return f'MlirType.opaque "{ty_str}"'


def _generic_region_to_lean_expr(reg: GenericRegionIR) -> str:
    args_s = ", ".join(f'("{v}", {_lean_type_expr(t)})' for v, t in reg.args)
    ops_s = ", ".join(_generic_op_to_lean_expr(o) for o in reg.ops)
    yields_s = ", ".join(f'"{y}"' for y in reg.yields)
    return f"MlirRegion.mk [{args_s}] [{ops_s}] [{yields_s}]"


def _generic_op_to_lean_expr(op: GenericOpIR) -> str:
    ops_in = ", ".join(f'"{x}"' for x in op.operands)
    ops_out = ", ".join(f'("{r}", {_lean_type_expr(t)})' for r, t in op.results)
    attr_parts: List[str] = [f'("{k}", MlirAttr.int ({v}))' for k, v in op.int_attrs]
    attr_parts.extend(f'("{k}", MlirAttr.str "{v}")' for k, v in op.str_attrs)
    attrs_s = ", ".join(attr_parts)
    regs_s = ", ".join(_generic_region_to_lean_expr(r) for r in op.regions)
    return f'MlirOp.mk "{op.name}" [{ops_in}] [{ops_out}] [{attrs_s}] [{regs_s}]'


def _generic_func_to_lean_expr(fn: GenericFuncIR) -> str:
    args_s = ", ".join(f'("{v}", {_lean_type_expr(t)})' for v, t in fn.args)
    ops_s = ", ".join(_generic_op_to_lean_expr(op) for op in fn.ops)
    return (
        f'{{ symName := "{fn.sym_name}", args := [{args_s}], '
        f'retType := {_lean_type_expr(fn.ret_type)}, '
        f'ops := [{ops_s}], retVal := "{fn.ret_val}" }}'
    )


def _emit_generic_ops_mlir(
    ops: Tuple[GenericOpIR, ...],
    val_types: Dict[str, str],
    indent: str,
) -> List[str]:
    lines: List[str] = []
    for op in ops:
        if op.name == "arith.constant":
            r, ty = op.results[0]
            val = dict(op.int_attrs)["value"]
            val_types[r] = ty
            if ty == "i1":
                lit = "true" if val != 0 else "false"
                lines.append(f"{indent}%{r} = arith.constant {lit}")
            else:
                lines.append(f"{indent}%{r} = arith.constant {val} : {ty}")
        elif op.name == "arith.cmpi":
            r, ty = op.results[0]
            pred = dict(op.str_attrs)["predicate"]
            op_ty = val_types[op.operands[0]]
            val_types[r] = ty
            lines.append(
                f"{indent}%{r} = arith.cmpi {pred}, %{op.operands[0]}, %{op.operands[1]} : {op_ty}"
            )
        elif op.name == "arith.select":
            r, ty = op.results[0]
            val_types[r] = ty
            lines.append(
                f"{indent}%{r} = arith.select %{op.operands[0]}, %{op.operands[1]}, %{op.operands[2]} : {ty}"
            )
        elif op.name.startswith("arith.") and len(op.operands) == 2 and len(op.results) == 1:
            r, ty = op.results[0]
            val_types[r] = ty
            lines.append(f"{indent}%{r} = {op.name} %{op.operands[0]}, %{op.operands[1]} : {ty}")
        elif op.name == "memref.alloc":
            r, ty = op.results[0]
            val_types[r] = ty
            lines.append(f"{indent}%{r} = memref.alloc() : {ty}")
        elif op.name == "memref.load":
            r, ty = op.results[0]
            val_types[r] = ty
            buf, idx = op.operands[0], op.operands[1]
            lines.append(f"{indent}%{r} = memref.load %{buf}[%{idx}] : {val_types[buf]}")
        elif op.name == "memref.store":
            val, buf, idx = op.operands[0], op.operands[1], op.operands[2]
            lines.append(f"{indent}memref.store %{val}, %{buf}[%{idx}] : {val_types[buf]}")
        elif op.name == "scf.if":
            cond = op.operands[0]
            if len(op.results) == 1:
                r, rty = op.results[0]
                val_types[r] = rty
                lines.append(f"{indent}%{r} = scf.if %{cond} -> ({rty}) {{")
            elif len(op.results) > 1:
                rs = ", ".join(f"%{r}" for r, _ in op.results)
                rtys = ", ".join(rty for _, rty in op.results)
                for r, rty in op.results:
                    val_types[r] = rty
                lines.append(f"{indent}{rs} = scf.if %{cond} -> ({rtys}) {{")
            else:
                lines.append(f"{indent}scf.if %{cond} {{")
            then_reg = op.regions[0]
            then_types = dict(val_types)
            lines.extend(_emit_generic_ops_mlir(then_reg.ops, then_types, indent + "  "))
            if then_reg.yields:
                ys = ", ".join(f"%{y}" for y in then_reg.yields)
                yts = ", ".join(then_types[y] for y in then_reg.yields)
                lines.append(f"{indent}  scf.yield {ys} : {yts}")
            if len(op.regions) >= 2:
                lines.append(f"{indent}}} else {{")
                else_reg = op.regions[1]
                else_types = dict(val_types)
                lines.extend(_emit_generic_ops_mlir(else_reg.ops, else_types, indent + "  "))
                if else_reg.yields:
                    ys = ", ".join(f"%{y}" for y in else_reg.yields)
                    yts = ", ".join(else_types[y] for y in else_reg.yields)
                    lines.append(f"{indent}  scf.yield {ys} : {yts}")
            lines.append(f"{indent}}}")
        elif op.name == "scf.for":
            lb, ub, step = op.operands[0], op.operands[1], op.operands[2]
            inits = op.operands[3:]
            body_reg = op.regions[0]
            iv_name, iv_ty = body_reg.args[0]
            iter_bargs = body_reg.args[1:]
            body_types = dict(val_types)
            body_types[iv_name] = iv_ty
            for bname, bty in iter_bargs:
                body_types[bname] = bty
            res_prefix = ""
            res_suffix = ""
            if op.results:
                for r, rty in op.results:
                    val_types[r] = rty
                res_prefix = ", ".join(f"%{r}" for r, _ in op.results) + " = "
                res_suffix = " -> (" + ", ".join(rty for _, rty in op.results) + ")"
            iter_clause = ""
            if iter_bargs:
                pairs = ", ".join(
                    f"%{bname} = %{init_v}"
                    for (bname, _), init_v in zip(iter_bargs, inits)
                )
                iter_clause = f" iter_args({pairs})"
            lines.append(
                f"{indent}{res_prefix}scf.for %{iv_name} = %{lb} to %{ub} step %{step}{iter_clause}{res_suffix} {{"
            )
            lines.extend(_emit_generic_ops_mlir(body_reg.ops, body_types, indent + "  "))
            if body_reg.yields:
                ys = ", ".join(f"%{y}" for y in body_reg.yields)
                yts = ", ".join(body_types[y] for y in body_reg.yields)
                lines.append(f"{indent}  scf.yield {ys} : {yts}")
            lines.append(f"{indent}}}")
        elif op.name.startswith("proof."):
            ops_s = ", ".join(f"%{x}" for x in op.operands)
            tys_s = ", ".join(val_types[x] for x in op.operands)
            attr_parts = [f"{k} = {v}" for k, v in op.int_attrs] + [
                f'{k} = "{v}"' for k, v in op.str_attrs
            ]
            attr_s = f" {{{', '.join(attr_parts)}}}" if attr_parts else ""
            lines.append(f'{indent}"{op.name}"({ops_s}){attr_s} : ({tys_s}) -> ()')
        else:
            raise ValueError(f"Unsupported op in GenericFuncIR MLIR emission: {op.name!r}")
    return lines


def _emit_generic_func_mlir(fn: GenericFuncIR, emit_c_interface: bool = False) -> str:
    args_sig = ", ".join(f"%{v}: {t}" for v, t in fn.args)
    attr_s = " attributes { llvm.emit_c_interface }" if emit_c_interface else ""
    val_types: Dict[str, str] = {v: t for v, t in fn.args}
    lines = [f"func.func @{fn.sym_name}({args_sig}) -> {fn.ret_type}{attr_s} {{"]
    lines.extend(_emit_generic_ops_mlir(fn.ops, val_types, "  "))
    lines.append(f"  return %{fn.ret_val} : {fn.ret_type}")
    lines.append("}")
    return "\n".join(lines)


def _json_to_generic_op(o: dict) -> GenericOpIR:
    return GenericOpIR(
        name=o["name"],
        operands=tuple(o["operands"]),
        results=tuple((r[0], r[1]) for r in o["results"]),
        int_attrs=tuple((a[0], int(a[1])) for a in o.get("int_attrs", [])),
        str_attrs=tuple((a[0], str(a[1])) for a in o.get("str_attrs", [])),
        regions=tuple(
            GenericRegionIR(
                ops=tuple(_json_to_generic_op(ro) for ro in reg["ops"]),
                yields=tuple(reg["yields"]),
                args=tuple((a[0], a[1]) for a in reg.get("args", [])),
            )
            for reg in o.get("regions", [])
        ),
    )


def _build_args_rcases(
    n_args: int,
    fn_ident: str,
    indent: str = "  ",
    *,
    match_fn: str = "argsMatchTypes",
    dialect_fn: str = "arithScfDialect",
    extra_simps: str = "",
) -> str:
    """Build Lean 4 tactic prefix destructuring `args` and ruling out ill-typed value variants."""
    if n_args == 0:
        return (
            "rcases args with _ | _\n"
            f"{indent}all_goals try (simp [{fn_ident}, {match_fn}] at hty; done)"
        )
    pat = "_ | _"
    for i in range(n_args - 1, -1, -1):
        pat = f"_ | ⟨x{i}, {pat}⟩"
    lines = [
        f"rcases args with {pat}",
        f"{indent}all_goals try (simp [{fn_ident}, {match_fn}] at hty; done)",
    ]
    for i in range(n_args):
        lines.append(
            f"{indent}cases x{i} <;> try (simp [{fn_ident}, {match_fn}, {dialect_fn}{extra_simps}] at hty; done)"
        )
    return "\n".join(lines)


_LEAN_JSON_SERIALIZER = """
def qstr (s : String) : String := "\\"" ++ s ++ "\\""

def typeToJson : MlirType → String
  | MlirType.int w => "i" ++ toString w
  | MlirType.index => "index"
  | MlirType.float b => "f" ++ toString b
  | MlirType.opaque s => s
  | MlirType.tensor _ _ => "tensor"

def intAttrsToJson : List (String × MlirAttr) → List String
  | [] => []
  | (k, MlirAttr.int v) :: rest => ("[" ++ qstr k ++ ", " ++ toString v ++ "]") :: intAttrsToJson rest
  | _ :: rest => intAttrsToJson rest

def strAttrsToJson : List (String × MlirAttr) → List String
  | [] => []
  | (k, MlirAttr.str s) :: rest => ("[" ++ qstr k ++ ", " ++ qstr s ++ "]") :: strAttrsToJson rest
  | _ :: rest => strAttrsToJson rest

mutual
  def opToJson : MlirOp → String
    | .mk name operands results attrs regions =>
        let ops := String.intercalate ", " (operands.map qstr)
        let res := String.intercalate ", " (results.map (fun r => "[" ++ qstr r.1 ++ ", " ++ qstr (typeToJson r.2) ++ "]"))
        let ias := String.intercalate ", " (intAttrsToJson attrs)
        let sas := String.intercalate ", " (strAttrsToJson attrs)
        let regs := String.intercalate ", " (regionsToJson regions)
        "{" ++ qstr "name" ++ ": " ++ qstr name
            ++ ", " ++ qstr "operands" ++ ": [" ++ ops ++ "]"
            ++ ", " ++ qstr "results" ++ ": [" ++ res ++ "]"
            ++ ", " ++ qstr "int_attrs" ++ ": [" ++ ias ++ "]"
            ++ ", " ++ qstr "str_attrs" ++ ": [" ++ sas ++ "]"
            ++ ", " ++ qstr "regions" ++ ": [" ++ regs ++ "]}"

  def opsToJson : List MlirOp → List String
    | [] => []
    | o :: os => opToJson o :: opsToJson os

  def regionToJson : MlirRegion → String
    | .mk args ops yields =>
        let as_ := String.intercalate ", " (args.map (fun a => "[" ++ qstr a.1 ++ ", " ++ qstr (typeToJson a.2) ++ "]"))
        let os := String.intercalate ", " (opsToJson ops)
        let ys := String.intercalate ", " (yields.map qstr)
        "{" ++ qstr "args" ++ ": [" ++ as_ ++ "], " ++ qstr "ops" ++ ": [" ++ os ++ "], " ++ qstr "yields" ++ ": [" ++ ys ++ "]}"

  def regionsToJson : List MlirRegion → List String
    | [] => []
    | r :: rs => regionToJson r :: regionsToJson rs
end

def funcToJson (f : MlirFunc) : String :=
  let args := String.intercalate ", " (f.args.map (fun a => "[" ++ qstr a.1 ++ ", " ++ qstr (typeToJson a.2) ++ "]"))
  let ops := String.intercalate ", " (opsToJson f.ops)
  "{" ++ qstr "sym_name" ++ ": " ++ qstr f.symName
       ++ ", " ++ qstr "args" ++ ": [" ++ args ++ "]"
       ++ ", " ++ qstr "ret_type" ++ ": " ++ qstr (typeToJson f.retType)
       ++ ", " ++ qstr "ops" ++ ": [" ++ ops ++ "]"
       ++ ", " ++ qstr "ret_val" ++ ": " ++ qstr f.retVal ++ "}"
"""


@dataclass(frozen=True)
class LeanCompileBridgeResult:
    certified: bool
    reason: str
    compiled_mlir: str = ""
    lean_output: str = ""


def compile_mlir_via_lean_core(
    mlir_src: str,
    *,
    func_name: Optional[str] = None,
    out_func_name: Optional[str] = None,
    fuel: int = 8,
    enable_lowering: bool = False,
    emit_c_interface: bool = False,
    lean_bin: Optional[str] = None,
) -> LeanCompileBridgeResult:
    """End-to-end Zero-Semantic-Gap Nested-Region Bridge:
    1. Parse real MLIR (including native IRDL `@proof.*` ghost ops, nested `scf.if`, and
       iterative `scf.for` regions) into `GenericFuncIR`.
    2. Import precompiled `MlirCore.olean` and discharge ALL path- & iteration-sensitive
       `@proof.assert_eq` and quantitative Higham `@proof.budget` obligations universally
       for ALL bitwidths `w : Nat` (0 `sorryAx`).
    3. Execute Lean 4's universally-proved compiler pass:
       - `enable_lowering=False`: `compileVerifiedDCE` (canonicalization + `@proof.*` erasure + DCE).
       - `enable_lowering=True`: `compileVerifiedPipeline` (+ SSA-scoped cross-dialect
         `scf.if → arith.select` lowering).
    4. Re-emit the Lean-produced nested-region AST back to real MLIR and verify with the
       native MLIR Verifier (`allow_unregistered_dialects = False`).
    """
    fn = parse_mlir_to_generic_func(mlir_src, func_name=func_name)
    exe = lean_bin or find_lean_bin()
    if exe is None:
        return LeanCompileBridgeResult(False, "Lean 4 binary not found")

    olean_dir = _ensure_mlir_core_olean(exe)
    fn_lean = _generic_func_to_lean_expr(fn)
    args_destruct = _build_args_rcases(len(fn.args), "inputFn")

    if enable_lowering:
        compile_expr = (
            f"compileVerifiedPipeline arithScfIsPure arithScfCanonRules ruleScfIfToSelect {fuel} inputFn"
        )
        sound_proof = f"arithScfLoweringCompiler_sound w {fuel} inputFn args v"
    else:
        compile_expr = f"compileVerifiedDCE arithScfIsPure arithScfCanonRules {fuel} inputFn"
        sound_proof = f"arithScfCompiler_sound w {fuel} inputFn args v"

    driver = f"""import MlirCore
set_option linter.unusedSimpArgs false

namespace BridgeDriver
open MlirCore

def inputFn : MlirFunc := {fn_lean}
def outputFn : MlirFunc := {compile_expr}

-- Gate A: Discharge every `@proof.assert_eq` & `@proof.budget` across nested `scf.if` / `scf.for`, ∀ w : Nat!
-- Note: `scf.for` loop obligations are discharged symbolically via `runLoopObligs_of_invariant`
-- (works even for runtime-symbolic bounds `%lb .. %ub` without unrolling!).
theorem proof_obligations_verified (w : Nat) :
    funcObligationsHold (arithScfDialect w) inputFn := by
  intro args env0 hty hbind
  {args_destruct}
  simp only [inputFn, bindResults, Option.some.injEq] at hbind
  subst hbind
  simp (config := {{ decide := true }}) [
    inputFn, evalObligations_nil_eq, evalObligations_cons_eq,
    evalOps_nil_eq, evalOps_cons_eq_bind,
    evalSingleOblig_arithFlat, evalSingleOblig_scfIf, evalSingleOblig_scfFor,
    evalSingleOp_arithFlat, evalSingleOp_scfIf, evalSingleOp_scfFor,
    budgetOblig, option_bind_ite, optHold, optHold_ite, Option.bind_some, Option.bind_none,
    evalArithOp, evalCmpi, MlirRegion.args, MlirRegion.ops, MlirRegion.yields,
    MlirOp.isProofOp, MlirOp.name, MlirOp.getIntAttr, MlirOp.getStrAttr,
    MlirOp.attrs, List.find?, lookupAll, bindResults, Env.set, Env.empty,
    Option.map]
  repeat (
    any_goals (
      first
      | trivial
      | apply And.intro
      | (refine runLoopObligs_of_invariant _ _ _ _ _ (fun _ => True) ?_ _ _ trivial
         intro iv acc envB _ hbd_lp
         refine ⟨?_, fun _ _ _ _ => trivial⟩
         rcases acc with _ | ⟨a0, _ | ⟨a1, _ | _⟩⟩
         all_goals try (simp [bindResults] at hbd_lp; done)
         all_goals try cases iv
         all_goals try cases a0
         all_goals try cases a1
         all_goals (simp only [bindResults, Option.some.injEq] at hbd_lp; subst hbd_lp))
      | simp (config := {{ decide := true }}) [
          evalObligations_nil_eq, evalObligations_cons_eq,
          evalOps_nil_eq, evalOps_cons_eq_bind,
          evalSingleOblig_arithFlat, evalSingleOblig_scfIf, evalSingleOblig_scfFor,
          evalSingleOp_arithFlat, evalSingleOp_scfIf, evalSingleOp_scfFor,
          budgetOblig, option_bind_ite, optHold, optHold_ite, Option.bind_some, Option.bind_none,
          evalArithOp, evalCmpi, MlirRegion.args, MlirRegion.ops, MlirRegion.yields,
          MlirOp.isProofOp, MlirOp.name, MlirOp.getIntAttr, MlirOp.getStrAttr,
          MlirOp.attrs, List.find?, lookupAll, bindResults, Env.set, Env.empty,
          Option.map]
      | split))
  all_goals try (apply budget_cert_of_nat <;> decide)
  all_goals try (simp only [
    BitVec.add_comm, BitVec.add_assoc, BitVec.mul_comm, BitVec.mul_assoc,
    BitVec.add_mul, BitVec.mul_add, BitVec.xor_comm, BitVec.xor_assoc,
    BitVec.and_comm, BitVec.and_assoc, BitVec.or_comm, BitVec.or_assoc,
    BitVec.add_zero, BitVec.zero_add, BitVec.mul_one, BitVec.one_mul,
    BitVec.mul_zero, BitVec.zero_mul])
  all_goals try grind

-- Gate B: Universal nested-region compiler refinement (0 sorryAx), ∀ w : Nat!
theorem bridge_instance_sound (w : Nat) (args : List (ArithVal w)) (v : ArithVal w) :
    evalFunc (arithScfDialect w) inputFn args = some v →
    evalFunc (arithScfDialect w) outputFn args = some v :=
  {sound_proof}
{_LEAN_JSON_SERIALIZER}
#eval IO.println (funcToJson outputFn)
#print axioms proof_obligations_verified
#print axioms bridge_instance_sound

end BridgeDriver
"""
    env = dict(os.environ)
    prev_lp = env.get("LEAN_PATH", "")
    env["LEAN_PATH"] = f"{olean_dir}:{prev_lp}" if prev_lp else olean_dir

    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False, encoding="utf-8") as tf:
        tf.write(driver)
        tmp_path = tf.name
    try:
        proc = subprocess.run([exe, tmp_path], capture_output=True, text=True, timeout=60, env=env)
        combined = (proc.stdout or "") + (proc.stderr or "")
        if proc.returncode != 0 or "sorryAx" in combined:
            return LeanCompileBridgeResult(
                False, f"Lean 4 MlirCore bridge failed: {combined}", lean_output=combined
            )
        json_line = ""
        for line in proc.stdout.splitlines():
            line_s = line.strip()
            if line_s.startswith("{") and line_s.endswith("}"):
                json_line = line_s
                break
        if not json_line:
            return LeanCompileBridgeResult(
                False, f"Missing JSON output from Lean 4: {combined}", lean_output=combined
            )
        data = json.loads(json_line)
        out_fn = GenericFuncIR(
            sym_name=out_func_name or data["sym_name"],
            args=tuple((a[0], a[1]) for a in data["args"]),
            ret_type=data["ret_type"],
            ops=tuple(_json_to_generic_op(o) for o in data["ops"]),
            ret_val=data["ret_val"],
        )
        compiled_mlir = _emit_generic_func_mlir(out_fn, emit_c_interface=emit_c_interface)
        if not verify_mlir_with_proof_dialect(compiled_mlir):
            return LeanCompileBridgeResult(
                False,
                "Re-emitted MLIR failed native MLIR Verifier",
                compiled_mlir=compiled_mlir,
                lean_output=combined,
            )
        return LeanCompileBridgeResult(
            certified=True,
            reason="Compiled by Lean 4 MlirCore (nested-region, universally proved, 0 sorryAx) + MLIR verified",
            compiled_mlir=compiled_mlir,
            lean_output=combined,
        )
    finally:
        if os.path.exists(tmp_path):
            os.unlink(tmp_path)


def compile_stateful_mlir_via_lean_core(
    mlir_src: str,
    *,
    func_name: Optional[str] = None,
    out_func_name: Optional[str] = None,
    emit_c_interface: bool = False,
    lean_bin: Optional[str] = None,
) -> LeanCompileBridgeResult:
    """End-to-end Stateful Memory (`memref` + `scf.for` + `arith` + `@proof`) Bridge:
    1. Parse real MLIR (including `memref.alloc`, `memref.load`, `memref.store`, `scf.for`,
       `scf.if`, and native IRDL `@proof.*` ghost ops) into `GenericFuncIR`.
    2. Import precompiled `MlirCore.olean` + `MlirMemCore.olean` and discharge ALL stateful
       path- & iteration-sensitive `@proof.*` obligations universally over ALL bitwidths
       `w : Nat` (0 `sorryAx`).
    3. Execute Lean 4's universally-proved stateful compiler pipeline (`compileVerifiedState`:
       `@proof.*` erasure → effect-aware recursive DCE → certified loop-invariant code motion
       (LICM) hoisting pure loop-invariant `arith.*` ops out of `scf.for` even on 0-trip loops!).
    4. Re-emit the Lean-produced AST back to real MLIR and verify with the native MLIR Verifier.
    """
    fn = parse_mlir_to_generic_func(mlir_src, func_name=func_name)
    exe = lean_bin or find_lean_bin()
    if exe is None:
        return LeanCompileBridgeResult(False, "Lean 4 binary not found")

    mem_dir, core_dir = _ensure_mlir_mem_core_olean(exe)
    fn_lean = _generic_func_to_lean_expr(fn)
    args_destruct = _build_args_rcases(
        len(fn.args),
        "inputFn",
        match_fn="argsMatchTypesS",
        dialect_fn="memArithDialect",
        extra_simps=", memArithValHasType",
    )

    driver = f"""import MlirCore
import MlirMemCore
set_option linter.unusedSimpArgs false

namespace StatefulBridgeDriver
open MlirCore MlirMemCore

def inputFn : MlirFunc := {fn_lean}
def outputFn : MlirFunc := compileVerifiedState memArithIsPure memArithIsHoistableTyped inputFn

-- Gate A: Discharge every stateful `@proof.assert_eq` & `@proof.budget` across `memref` + `scf.for`/`scf.if`, ∀ w : Nat!
theorem proof_obligations_verified (w : Nat) :
    funcObligationsHoldS (memArithDialect w) inputFn := by
  intro args env0 hty hbind
  {args_destruct}
  simp only [inputFn, bindResults, Option.some.injEq] at hbind
  subst hbind
  simp (config := {{ decide := true }}) [
    inputFn, evalObligationsS_nil_eq, evalObligationsS_cons_eq,
    evalOpsS_nil_eq, evalOpsS_cons_eq_bind,
    evalSingleObligS_memFlat, evalSingleObligS_scfIf, evalSingleObligS_scfFor,
    evalSingleOpS_memFlat, evalSingleOpS_scfIf, evalSingleOpS_scfFor,
    budgetOblig, option_bind_ite, optHold, optHold_ite, optHold_true, optHold_bind, optHold_map,
    Option.bind_some, Option.bind_none,
    evalMemArithOp, isMemrefType, evalCmpi,
    MlirRegion.args, MlirRegion.ops, MlirRegion.yields,
    MlirOp.isProofOp, MlirOp.name, MlirOp.getIntAttr, MlirOp.getStrAttr,
    MlirOp.attrs, MlirOp.results, List.find?, lookupAll, bindResults, Env.set, Env.empty,
    Option.map]
  repeat (
    any_goals (
      first
      | trivial
      | apply And.intro
      | (refine runLoopObligsS_of_invariant _ _ _ _ _ (fun _ _ => True) ?_ _ _ _ trivial
         intro iv acc m_lp envB _ hbd_lp
         refine ⟨?_, fun _ _ _ _ _ => trivial⟩
         rcases acc with _ | ⟨a0, _ | ⟨a1, _ | _⟩⟩
         all_goals try (simp [bindResults] at hbd_lp; done)
         all_goals try cases iv
         all_goals try cases a0
         all_goals try cases a1
         all_goals (simp only [bindResults, Option.some.injEq] at hbd_lp; subst hbd_lp))
      | simp (config := {{ decide := true }}) [
          evalObligationsS_nil_eq, evalObligationsS_cons_eq,
          evalOpsS_nil_eq, evalOpsS_cons_eq_bind,
          evalSingleObligS_memFlat, evalSingleObligS_scfIf, evalSingleObligS_scfFor,
          evalSingleOpS_memFlat, evalSingleOpS_scfIf, evalSingleOpS_scfFor,
          budgetOblig, option_bind_ite, optHold, optHold_ite, optHold_true, optHold_bind, optHold_map,
          Option.bind_some, Option.bind_none,
          evalMemArithOp, isMemrefType, evalCmpi,
          MlirRegion.args, MlirRegion.ops, MlirRegion.yields,
          MlirOp.isProofOp, MlirOp.name, MlirOp.getIntAttr, MlirOp.getStrAttr,
          MlirOp.attrs, MlirOp.results, List.find?, lookupAll, bindResults, Env.set, Env.empty,
          Option.map]
      | split))
  all_goals try (apply budget_cert_of_nat <;> decide)
  all_goals try (simp only [
    BitVec.add_comm, BitVec.add_assoc, BitVec.mul_comm, BitVec.mul_assoc,
    BitVec.add_mul, BitVec.mul_add, BitVec.xor_comm, BitVec.xor_assoc,
    BitVec.and_comm, BitVec.and_assoc, BitVec.or_comm, BitVec.or_assoc,
    BitVec.add_zero, BitVec.zero_add, BitVec.mul_one, BitVec.one_mul,
    BitVec.mul_zero, BitVec.zero_mul])
  all_goals try grind

-- Gate B: Universal stateful compiler refinement (Proof Erasure + Effect-Aware DCE + Certified LICM), ∀ w : Nat!
theorem bridge_instance_sound (w : Nat) (args : List (MemVal w)) (v : MemVal w)
    (hty : argsMatchTypesS (memArithDialect w) inputFn.args args) :
    evalFuncS (memArithDialect w) inputFn args = some v →
    evalFuncS (memArithDialect w) outputFn args = some v :=
  memArithCompiler_sound w inputFn args v hty
{_LEAN_JSON_SERIALIZER}
#eval IO.println (funcToJson outputFn)
#print axioms proof_obligations_verified
#print axioms bridge_instance_sound

end StatefulBridgeDriver
"""
    env = dict(os.environ)
    prev_lp = env.get("LEAN_PATH", "")
    env["LEAN_PATH"] = f"{mem_dir}:{core_dir}:{prev_lp}" if prev_lp else f"{mem_dir}:{core_dir}"

    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False, encoding="utf-8") as tf:
        tf.write(driver)
        tmp_path = tf.name
    try:
        proc = subprocess.run([exe, tmp_path], capture_output=True, text=True, timeout=90, env=env)
        combined = (proc.stdout or "") + (proc.stderr or "")
        if proc.returncode != 0 or "sorryAx" in combined:
            return LeanCompileBridgeResult(
                False, f"Lean 4 MlirMemCore bridge failed: {combined}", lean_output=combined
            )
        json_line = ""
        for line in proc.stdout.splitlines():
            line_s = line.strip()
            if line_s.startswith("{") and line_s.endswith("}"):
                json_line = line_s
                break
        if not json_line:
            return LeanCompileBridgeResult(
                False, f"Missing JSON output from Lean 4: {combined}", lean_output=combined
            )
        data = json.loads(json_line)
        out_fn = GenericFuncIR(
            sym_name=out_func_name or data["sym_name"],
            args=tuple((a[0], a[1]) for a in data["args"]),
            ret_type=data["ret_type"],
            ops=tuple(_json_to_generic_op(o) for o in data["ops"]),
            ret_val=data["ret_val"],
        )
        compiled_mlir = _emit_generic_func_mlir(out_fn, emit_c_interface=emit_c_interface)
        if not verify_mlir_with_proof_dialect(compiled_mlir):
            return LeanCompileBridgeResult(
                False,
                "Re-emitted stateful MLIR failed native MLIR Verifier",
                compiled_mlir=compiled_mlir,
                lean_output=combined,
            )
        return LeanCompileBridgeResult(
            certified=True,
            reason=(
                "Compiled by Lean 4 MlirMemCore (stateful memref + effect-aware DCE + "
                "certified LICM, universally proved, 0 sorryAx) + MLIR verified"
            ),
            compiled_mlir=compiled_mlir,
            lean_output=combined,
        )
    finally:
        if os.path.exists(tmp_path):
            os.unlink(tmp_path)


@dataclass(frozen=True)
class LeanEquivBridgeResult:
    certified: bool
    reason: str
    equiv_pairs: Tuple[Tuple[str, str], ...] = ()
    lean_output: str = ""


def verify_module_equiv_via_lean_core(
    mlir_src: str,
    *,
    lean_bin: Optional[str] = None,
) -> LeanEquivBridgeResult:
    """Parse a real MLIR module containing multiple `func.func`s and module-level
    `"proof.equiv"() {lhs = @f, rhs = @g}` ops, and discharge `MlirCore.moduleEquivsHold`
    in Lean 4 universally over ALL bitwidths `w : Nat` and ALL well-typed inputs!"""
    gmod = parse_mlir_to_generic_module(mlir_src)
    if not gmod.equivs:
        return LeanEquivBridgeResult(False, "No proof.equiv ops found in MLIR module")

    exe = lean_bin or find_lean_bin()
    if exe is None:
        return LeanEquivBridgeResult(False, "Lean 4 binary not found")

    olean_dir = _ensure_mlir_core_olean(exe)
    func_map: Dict[str, Tuple[str, GenericFuncIR]] = {}
    func_defs: List[str] = []
    func_idents: List[str] = []
    for idx, fn in enumerate(gmod.funcs):
        ident = f"fn_{idx}"
        func_map[fn.sym_name] = (ident, fn)
        func_idents.append(ident)
        func_defs.append(f"def {ident} : MlirFunc := {_generic_func_to_lean_expr(fn)}")

    for ob in gmod.equivs:
        if ob.lhs_sym not in func_map or ob.rhs_sym not in func_map:
            return LeanEquivBridgeResult(
                False,
                f"proof.equiv references missing function: @{ob.lhs_sym} / @{ob.rhs_sym}",
            )

    equiv_exprs = ", ".join(
        f'{{ lhsSym := "{ob.lhs_sym}", rhsSym := "{ob.rhs_sym}" }}' for ob in gmod.equivs
    )
    funcs_list_expr = ", ".join(func_idents)

    rcases_pat = " | ".join(["rfl"] * len(gmod.equivs))
    branch_proofs: List[str] = []
    for ob in gmod.equivs:
        lhs_id, lhs_fn = func_map[ob.lhs_sym]
        rhs_id, _ = func_map[ob.rhs_sym]
        args_destruct = _build_args_rcases(len(lhs_fn.args), lhs_id, indent="    ")
        branch_proofs.append(
            f"""  · refine ⟨{lhs_id}, {rhs_id}, rfl, rfl, rfl, ?_⟩
    intro args hty
    {args_destruct}
    simp (config := {{ decide := true }}) [
      {lhs_id}, {rhs_id}, evalFunc_eq_bind, evalOps_nil_eq, evalOps_cons_eq_bind,
      evalSingleOp_arithFlat, evalSingleOp_scfIf, evalSingleOp_scfFor,
      indexRange, indexRangeGo, runLoop,
      option_bind_ite, Option.bind_some, Option.bind_none,
      evalArithOp, evalCmpi, MlirRegion.args, MlirRegion.ops, MlirRegion.yields,
      MlirOp.isProofOp, MlirOp.name, MlirOp.getIntAttr, MlirOp.getStrAttr,
      MlirOp.attrs, List.find?, lookupAll, bindResults, Env.set, Env.empty,
      Option.map]
    repeat (
      split <;>
      simp (config := {{ decide := true }}) [
        evalOps_nil_eq, evalOps_cons_eq_bind,
        evalSingleOp_arithFlat, evalSingleOp_scfIf, evalSingleOp_scfFor,
        indexRange, indexRangeGo, runLoop,
        option_bind_ite, Option.bind_some, Option.bind_none,
        evalArithOp, evalCmpi, MlirRegion.args, MlirRegion.ops, MlirRegion.yields,
        MlirOp.isProofOp, MlirOp.name, MlirOp.getIntAttr, MlirOp.getStrAttr,
        MlirOp.attrs, List.find?, lookupAll, bindResults, Env.set, Env.empty,
        Option.map])
    all_goals try (simp only [
      BitVec.add_comm, BitVec.add_assoc, BitVec.mul_comm, BitVec.mul_assoc,
      BitVec.add_mul, BitVec.mul_add, BitVec.xor_comm, BitVec.xor_assoc,
      BitVec.and_comm, BitVec.and_assoc, BitVec.or_comm, BitVec.or_assoc,
      BitVec.add_zero, BitVec.zero_add, BitVec.mul_one, BitVec.one_mul,
      BitVec.mul_zero, BitVec.zero_mul])
    all_goals try grind"""
        )

    branches_code = "\n".join(branch_proofs)
    func_defs_code = "\n".join(func_defs)

    driver = f"""import MlirCore
set_option linter.unusedSimpArgs false

namespace EquivDriver
open MlirCore

{func_defs_code}

def inputMod : MlirModule := {{
  funcs := [{funcs_list_expr}]
  equivs := [{equiv_exprs}]
}}

theorem module_equivs_verified (w : Nat) :
    moduleEquivsHold (arithScfDialect w) inputMod := by
  intro ob hob
  simp only [inputMod, List.mem_cons, List.not_mem_nil, or_false] at hob
  rcases hob with {rcases_pat}
{branches_code}

#print axioms module_equivs_verified

end EquivDriver
"""
    env = dict(os.environ)
    prev_lp = env.get("LEAN_PATH", "")
    env["LEAN_PATH"] = f"{olean_dir}:{prev_lp}" if prev_lp else olean_dir

    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False, encoding="utf-8") as tf:
        tf.write(driver)
        tmp_path = tf.name
    try:
        proc = subprocess.run([exe, tmp_path], capture_output=True, text=True, timeout=60, env=env)
        combined = (proc.stdout or "") + (proc.stderr or "")
        pairs = tuple((ob.lhs_sym, ob.rhs_sym) for ob in gmod.equivs)
        if proc.returncode != 0 or "sorryAx" in combined:
            return LeanEquivBridgeResult(
                False,
                f"Lean 4 module @proof.equiv verification failed: {combined}",
                equiv_pairs=pairs,
                lean_output=combined,
            )
        return LeanEquivBridgeResult(
            certified=True,
            reason=f"Verified {len(pairs)} module-level @proof.equiv obligation(s) ∀ w : Nat (0 sorryAx)",
            equiv_pairs=pairs,
            lean_output=combined,
        )
    finally:
        if os.path.exists(tmp_path):
            os.unlink(tmp_path)
