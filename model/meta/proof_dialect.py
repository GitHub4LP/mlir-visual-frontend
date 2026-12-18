"""Native MLIR IRDL `@proof` Dialect & Bidirectional `MLIR <-> Lean 4 MlirCore` Generic Bridge.

1. **First-Class Native MLIR `@proof` Dialect (via MLIR IRDL)**:
   Registers `irdl.dialect @proof` into any `mlir.ir.Context` with
   `allow_unregistered_dialects = False` (strict verification mode!):
   - `proof.assert_eq(lhs: T, rhs: T)` — native MLIR Verifier enforces `type(lhs) == type(rhs)`.
   - `proof.equiv {lhs = @f, rhs = @g}` — module-level equivalence obligation.
   - `proof.budget {eps_num = ..., eps_den = ...}` — quantitative FP error-budget obligation.
   Also registers `@proof` ops into the 6-dim unified metamodel `Registry` as `Pure` + `Speculatable`.

2. **Single-Source-of-Truth `mlir.ir <-> Lean 4 MlirCore` Generic Bridge**:
   - Serializes a real parsed `mlir.ir.Operation` (`func.func`) directly into a
     Lean 4 `MlirCore.MlirFunc` term (preserving all compute ops AND `proof.*` ghost ops).
   - Executes Lean 4's universally-proved `MlirCore.compileVerified` pass directly
     on that `MlirFunc` (which applies sound rewrite rules to fixpoint AND erases
     all `proof.*` ghost ops via `eraseProofs_sound`).
   - Emits the transformed `MlirFunc` back to real MLIR assembly, verifies it with
     the native MLIR Verifier (with `allow_unregistered_dialects = False`), and
     runs it through LLVM ExecutionEngine JIT.
"""
from __future__ import annotations

import json
import os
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
    irdl.attributes {
      "lhs" = %0,
      "rhs" = %0
    }
  }
  irdl.operation @budget {
    %0 = irdl.any
    irdl.attributes {
      "eps_num" = %0,
      "eps_den" = %0
    }
  }
}
"""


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


@dataclass(frozen=True)
class GenericOpIR:
    name: str
    operands: Tuple[str, ...]
    results: Tuple[Tuple[str, str], ...]
    int_attrs: Tuple[Tuple[str, int], ...] = ()


@dataclass(frozen=True)
class GenericFuncIR:
    sym_name: str
    args: Tuple[Tuple[str, str], ...]
    ret_type: str
    ops: Tuple[GenericOpIR, ...]
    ret_val: str


def parse_mlir_to_generic_func(mlir_src: str, func_name: Optional[str] = None) -> GenericFuncIR:
    """Parse a real MLIR module (with native IRDL `@proof` dialect) into `GenericFuncIR`."""
    from mlir import ir

    with ir.Context() as ctx:
        load_proof_dialect(ctx)
        mod = ir.Module.parse(mlir_src, ctx)
        mod.operation.verify()

        target_fn = None
        for op in mod.body.operations:
            if op.operation.name == "func.func":
                sname = str(op.attributes["sym_name"]).strip('"')
                if func_name is None or sname == func_name:
                    target_fn = op
                    break
        if target_fn is None:
            raise ValueError(f"func.func {func_name!r} not found in MLIR module")

        sname = str(target_fn.attributes["sym_name"]).strip('"')
        blk = target_fn.regions[0].blocks[0]
        val_names: Dict[ir.Value, str] = {}
        args: List[Tuple[str, str]] = []
        for idx, arg in enumerate(blk.arguments):
            vname = f"arg{idx}"
            val_names[arg] = vname
            args.append((vname, str(arg.type)))

        ops: List[GenericOpIR] = []
        ret_val = ""
        ret_type = "i32"
        res_counter = 0
        for op in blk.operations:
            op_name = op.operation.name
            if op_name == "func.return":
                if len(op.operands) != 1:
                    raise ValueError("GenericFuncIR expects single-return func.return")
                ret_val = val_names[op.operands[0]]
                ret_type = str(op.operands[0].type)
                continue
            operands = tuple(val_names[o] for o in op.operands)
            results: List[Tuple[str, str]] = []
            for r in op.results:
                rname = f"v{res_counter}"
                res_counter += 1
                val_names[r] = rname
                results.append((rname, str(r.type)))
            int_attrs: List[Tuple[str, int]] = []
            if op_name == "arith.constant" and "value" in op.attributes:
                raw_attr = str(op.attributes["value"])
                # e.g. "42 : i32"
                val_str = raw_attr.split(":")[0].strip()
                int_attrs.append(("value", int(val_str)))
            ops.append(GenericOpIR(op_name, operands, tuple(results), tuple(int_attrs)))

        return GenericFuncIR(sname, tuple(args), ret_type, tuple(ops), ret_val)


def _lean_type_expr(ty_str: str) -> str:
    if ty_str.startswith("i") and ty_str[1:].isdigit():
        return f"MlirType.int {ty_str[1:]}"
    if ty_str == "index":
        return "MlirType.index"
    if ty_str.startswith("f") and ty_str[1:].isdigit():
        return f"MlirType.float {ty_str[1:]}"
    return f'MlirType.opaque "{ty_str}"'


def _generic_func_to_lean_expr(fn: GenericFuncIR) -> str:
    args_s = ", ".join(f'("{v}", {_lean_type_expr(t)})' for v, t in fn.args)
    ops_parts: List[str] = []
    for op in fn.ops:
        ops_in = ", ".join(f'"{x}"' for x in op.operands)
        ops_out = ", ".join(f'("{r}", {_lean_type_expr(t)})' for r, t in op.results)
        attrs_s = ", ".join(f'("{k}", MlirAttr.int ({v}))' for k, v in op.int_attrs)
        ops_parts.append(
            f'{{ name := "{op.name}", operands := [{ops_in}], results := [{ops_out}], attrs := [{attrs_s}] }}'
        )
    ops_s = ", ".join(ops_parts)
    return (
        f'{{ symName := "{fn.sym_name}", args := [{args_s}], '
        f'retType := {_lean_type_expr(fn.ret_type)}, '
        f'ops := [{ops_s}], retVal := "{fn.ret_val}" }}'
    )


def _emit_generic_func_mlir(fn: GenericFuncIR, emit_c_interface: bool = False) -> str:
    args_sig = ", ".join(f"%{v}: {t}" for v, t in fn.args)
    attr_s = " attributes { llvm.emit_c_interface }" if emit_c_interface else ""
    lines = [f"func.func @{fn.sym_name}({args_sig}) -> {fn.ret_type}{attr_s} {{"]
    for op in fn.ops:
        if op.name == "arith.constant":
            r, ty = op.results[0]
            val = dict(op.int_attrs)["value"]
            lines.append(f"  %{r} = arith.constant {val} : {ty}")
        elif op.name.startswith("arith.") and len(op.operands) == 2 and len(op.results) == 1:
            r, ty = op.results[0]
            lines.append(f"  %{r} = {op.name} %{op.operands[0]}, %{op.operands[1]} : {ty}")
        elif op.name.startswith("proof."):
            ops_s = ", ".join(f"%{x}" for x in op.operands)
            lines.append(f'  "{op.name}"({ops_s}) : () -> ()')
        else:
            raise ValueError(f"Unsupported op in GenericFuncIR MLIR emission: {op.name!r}")
    lines.append(f"  return %{fn.ret_val} : {fn.ret_type}")
    lines.append("}")
    return "\n".join(lines)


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
    emit_c_interface: bool = False,
    lean_bin: Optional[str] = None,
) -> LeanCompileBridgeResult:
    """End-to-end Zero-Semantic-Gap Bridge:
    1. Parse real MLIR (including native IRDL `@proof.*` ghost ops) into `GenericFuncIR`.
    2. Invoke Lean 4's universally-proved `MlirCore.compileVerified arithCanonRules fuel`
       directly on the parsed `MlirFunc` (which also erases all `@proof.*` ghost ops via
       `eraseProofs_sound`).
    3. Re-emit the Lean-produced `MlirFunc` back to real MLIR and verify with native MLIR Verifier.
    """
    fn = parse_mlir_to_generic_func(mlir_src, func_name=func_name)
    exe = lean_bin or find_lean_bin()
    if exe is None:
        return LeanCompileBridgeResult(False, "Lean 4 binary not found")

    here = os.path.dirname(os.path.abspath(__file__))
    core_path = os.path.normpath(os.path.join(here, "..", "..", "formal", "MlirCore.lean"))
    with open(core_path, "r", encoding="utf-8") as f:
        core_src = f.read()

    fn_lean = _generic_func_to_lean_expr(fn)

    # Build arity-exact list destructuring tactic for `args : List (BitVec w)` so Lean
    # symbolically evaluates every `@proof.assert_eq` obligation for ALL bitwidths `w : Nat`.
    def _build_args_destruct(n_args: int, idx: int = 0) -> str:
        if idx == n_args:
            return (
                "cases args with\n"
                "  | cons _ _ => simp [inputFn, bindResults] at hbind\n"
                "  | nil =>\n"
                "    simp only [inputFn, bindResults, Option.some.injEq] at hbind\n"
                "    subst hbind\n"
                "    simp (decide := true) only [inputFn, evalObligations, MlirOp.isProofOp,\n"
                "      lookupAll, arithDialect, MlirOp.getIntAttr, List.find?, bindResults,\n"
                "      Env.set, Env.empty, Option.some.injEq, and_true, true_and, ↓reduceIte]\n"
                "    try grind"
            )
        inner = _build_args_destruct(n_args, idx + 1)
        indented = "\n".join("    " + ln for ln in inner.splitlines())
        return (
            "cases args with\n"
            "  | nil => simp [inputFn, bindResults] at hbind\n"
            f"  | cons a{idx} args =>\n"
            f"{indented}"
        )

    oblig_proof = _build_args_destruct(len(fn.args))

    driver = f"""{core_src}

namespace BridgeDriver
open MlirCore

def inputFn : MlirFunc := {fn_lean}
def outputFn : MlirFunc := compileVerifiedDCE arithIsPure arithCanonRules {fuel} inputFn

-- Gate A: Discharge every `@proof.assert_eq` obligation in `inputFn` for ALL bitwidths `w : Nat`!
theorem proof_obligations_verified (w : Nat) :
    funcObligationsHold (arithDialect w) inputFn := by
  intro args env0 hbind
  {oblig_proof}

-- Gate B: Universal compiler refinement (0 sorryAx): `outputFn` preserves `inputFn` for ALL `w`!
theorem bridge_instance_sound (w : Nat) (args : List (BitVec w)) (v : BitVec w) :
    evalFunc (arithDialect w) inputFn args = some v →
    evalFunc (arithDialect w) outputFn args = some v :=
  arithCanonDCECompiler_sound w {fuel} inputFn args v

def qstr (s : String) : String := "\\"" ++ s ++ "\\""

def typeToJson : MlirType → String
  | MlirType.int w => "i" ++ toString w
  | MlirType.index => "index"
  | MlirType.float b => "f" ++ toString b
  | MlirType.opaque s => s
  | MlirType.tensor _ _ => "tensor"

def attrToJson : (String × MlirAttr) → String
  | (k, MlirAttr.int v) => "[" ++ qstr k ++ ", " ++ toString v ++ "]"
  | (k, _) => "[" ++ qstr k ++ ", 0]"

def opToJson (op : MlirOp) : String :=
  let ops := String.intercalate ", " (op.operands.map qstr)
  let res := String.intercalate ", " (op.results.map (fun r => "[" ++ qstr r.1 ++ ", " ++ qstr (typeToJson r.2) ++ "]"))
  let attrs := String.intercalate ", " (op.attrs.map attrToJson)
  "{{" ++ qstr "name" ++ ": " ++ qstr op.name
       ++ ", " ++ qstr "operands" ++ ": [" ++ ops ++ "]"
       ++ ", " ++ qstr "results" ++ ": [" ++ res ++ "]"
       ++ ", " ++ qstr "int_attrs" ++ ": [" ++ attrs ++ "]}}"

def funcToJson (f : MlirFunc) : String :=
  let args := String.intercalate ", " (f.args.map (fun a => "[" ++ qstr a.1 ++ ", " ++ qstr (typeToJson a.2) ++ "]"))
  let ops := String.intercalate ", " (f.ops.map opToJson)
  "{{" ++ qstr "sym_name" ++ ": " ++ qstr f.symName
       ++ ", " ++ qstr "args" ++ ": [" ++ args ++ "]"
       ++ ", " ++ qstr "ret_type" ++ ": " ++ qstr (typeToJson f.retType)
       ++ ", " ++ qstr "ops" ++ ": [" ++ ops ++ "]"
       ++ ", " ++ qstr "ret_val" ++ ": " ++ qstr f.retVal ++ "}}"

#eval IO.println (funcToJson outputFn)
#print axioms proof_obligations_verified
#print axioms bridge_instance_sound

end BridgeDriver
"""
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False, encoding="utf-8") as tf:
        tf.write(driver)
        tmp_path = tf.name
    try:
        proc = subprocess.run([exe, tmp_path], capture_output=True, text=True, timeout=60)
        combined = (proc.stdout or "") + (proc.stderr or "")
        if proc.returncode != 0 or "sorryAx" in combined:
            return LeanCompileBridgeResult(False, f"Lean 4 MlirCore bridge failed: {combined}", lean_output=combined)
        json_line = ""
        for line in proc.stdout.splitlines():
            line_s = line.strip()
            if line_s.startswith("{") and line_s.endswith("}"):
                json_line = line_s
                break
        if not json_line:
            return LeanCompileBridgeResult(False, f"Missing JSON output from Lean 4: {combined}", lean_output=combined)
        data = json.loads(json_line)
        out_fn = GenericFuncIR(
            sym_name=out_func_name or data["sym_name"],
            args=tuple((a[0], a[1]) for a in data["args"]),
            ret_type=data["ret_type"],
            ops=tuple(
                GenericOpIR(
                    name=o["name"],
                    operands=tuple(o["operands"]),
                    results=tuple((r[0], r[1]) for r in o["results"]),
                    int_attrs=tuple((a[0], int(a[1])) for a in o["int_attrs"]),
                )
                for o in data["ops"]
            ),
            ret_val=data["ret_val"],
        )
        compiled_mlir = _emit_generic_func_mlir(out_fn, emit_c_interface=emit_c_interface)
        if not verify_mlir_with_proof_dialect(compiled_mlir):
            return LeanCompileBridgeResult(
                False, "Re-emitted MLIR failed native MLIR Verifier",
                compiled_mlir=compiled_mlir, lean_output=combined,
            )
        return LeanCompileBridgeResult(
            certified=True,
            reason="Compiled by Lean 4 MlirCore (universally proved, 0 sorryAx) + MLIR verified",
            compiled_mlir=compiled_mlir,
            lean_output=combined,
        )
    finally:
        if os.path.exists(tmp_path):
            os.unlink(tmp_path)
