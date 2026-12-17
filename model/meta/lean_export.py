"""Export `model/meta` composite Op proof obligations to Lean 4 and machine-check them.

Bridges the executable Python metamodel (`derive_composite`) to Lean 4 (`lean`):
  - `export_pure_effect_proof(op, raw_effects, local_allocs)`:
      Emits a standalone Lean 4 theorem proving that eliminating all effects
      targeting non-escaping `local_allocs` yields `[]` (Pure), machine-checked
      by Lean 4's kernel with zero `sorry`.
  - `verify_lean_code(code)`:
      Invokes `lean` to machine-check generated Lean 4 source.
"""
from __future__ import annotations

import os
import re
import shutil
import subprocess
import tempfile
from typing import Iterable, List, Optional, Sequence, Tuple

from .schema import Effect, GraphImpl, Op, Registry


def _ident(name: str) -> str:
    return re.sub(r"[^A-Za-z0-9_]", "_", name)


def collect_graph_effects(
    graph: GraphImpl,
    registry: Registry,
) -> Tuple[List[Effect], List[str]]:
    """Collect raw port-bound effects and non-escaping local allocation SSA names."""
    ext_ports = set(graph.inputs) | set(graph.outputs)
    raw_effs: List[Effect] = []
    local_allocs: List[str] = []

    for n in graph.all_nodes():
        callee = registry.get(n.op).schema
        in_names = [p.name for p in callee.inputs]
        out_names = [p.name for p in callee.outputs]
        port_map: dict[str, str] = {}
        for pname, val in zip(in_names, n.inputs):
            port_map[pname] = val
        for pname, val in zip(out_names, n.outputs):
            port_map[pname] = val
        for e in callee.effects.effects:
            tgt = port_map.get(e.target) if e.target else None
            raw_effs.append(Effect(e.kind, e.resource, tgt))
            if e.kind == "Alloc" and tgt is not None and tgt not in ext_ports and tgt not in local_allocs:
                local_allocs.append(tgt)
    return raw_effs, local_allocs


def export_pure_effect_proof(
    op: Op,
    registry: Registry,
) -> str:
    """Emit a self-contained Lean 4 proof certifying that `op` is Pure via local effect elimination."""
    if not isinstance(op.impl, GraphImpl):
        raise ValueError(f"{op.schema.name}: expected GraphImpl")
    raw_effs, local_allocs = collect_graph_effects(op.impl, registry)
    ns = _ident(op.schema.name)

    local_list = ", ".join(f'"{v}"' for v in local_allocs)
    eff_items = []
    for e in raw_effs:
        tgt_str = f'some "{e.target}"' if e.target is not None else "none"
        eff_items.append(f"  ⟨.{e.kind}, {tgt_str}⟩")
    eff_block = ",\n".join(eff_items)

    return f"""-- Auto-generated Lean 4 proof obligation for composite op `{op.schema.name}`
namespace {ns}_Proof

inductive EffectKind where
  | Read | Write | Alloc | Free
  deriving DecidableEq, Repr

structure Effect where
  kind   : EffectKind
  target : Option String
  deriving DecidableEq, Repr

def locals : List String := [{local_list}]

def isLocal (v : String) : Bool := locals.contains v

def elimLocalEffects (effs : List Effect) : List Effect :=
  effs.filter fun e =>
    match e.target with
    | none   => true
    | some v => !isLocal v

def rawEffects : List Effect := [
{eff_block}
]

/-- Machine-checked certificate: `{op.schema.name}` has zero externally observable memory effects (Pure). -/
theorem derived_pure_certified : elimLocalEffects rawEffects = [] := by
  decide

end {ns}_Proof
"""


def find_lean_bin() -> Optional[str]:
    cand = os.environ.get("LEAN") or shutil.which("lean")
    if cand and os.path.isfile(cand):
        return cand
    home_cand = os.path.expanduser("~/.elan/bin/lean")
    if os.path.isfile(home_cand):
        return home_cand
    return None


def verify_lean_code(code: str, lean_bin: Optional[str] = None) -> Tuple[bool, str]:
    """Run Lean 4 kernel on `code`. Returns (ok, output)."""
    exe = lean_bin or find_lean_bin()
    if not exe:
        return False, "lean binary not found"
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False, encoding="utf-8") as f:
        f.write(code)
        path = f.name
    try:
        proc = subprocess.run([exe, path], capture_output=True, text=True, timeout=60)
        out = (proc.stdout + "\n" + proc.stderr).strip()
        if proc.returncode != 0 or "sorryAx" in out:
            return False, out
        return True, out
    finally:
        try:
            os.unlink(path)
        except OSError:
            pass


# ---------------------------------------------------------------------------
# Width-polymorphic BitVec w equivalence certificates for pure arith rewrites
# ---------------------------------------------------------------------------

_ARITH_BINOP_LEAN = {
    "arith.addi": "+",
    "arith.subi": "-",
    "arith.muli": "*",
    "arith.andi": "&&&",
    "arith.ori": "|||",
    "arith.xori": "^^^",
}


def _graph_to_lean_bitvec_body(graph: GraphImpl, param_names: Sequence[str]) -> str:
    """Lower a single-block pure integer arith GraphImpl into a Lean 4 BitVec w expression."""
    if len(graph.body.blocks) != 1:
        raise ValueError("BitVec export requires a single-block GraphImpl")
    if len(graph.inputs) != len(param_names):
        raise ValueError("Input arity mismatch")
    env = {g_in: p for g_in, p in zip(graph.inputs, param_names)}
    lines: List[str] = []
    for n in graph.body.blocks[0].nodes:
        if n.op in _ARITH_BINOP_LEAN:
            if len(n.inputs) != 2 or len(n.outputs) != 1:
                raise ValueError(f"Unexpected arity on {n.op}")
            lhs = env[n.inputs[0]]
            rhs = env[n.inputs[1]]
            out = _ident(n.outputs[0])
            op_sym = _ARITH_BINOP_LEAN[n.op]
            lines.append(f"  let {out} : BitVec w := {lhs} {op_sym} {rhs}")
            env[n.outputs[0]] = out
        elif n.op == "arith.constant":
            val = n.prop_dict().get("value")
            if not isinstance(val, int):
                raise ValueError(f"Unsupported constant value for BitVec export: {val!r}")
            out = _ident(n.outputs[0])
            lines.append(f"  let {out} : BitVec w := BitVec.ofInt w ({val})")
            env[n.outputs[0]] = out
        else:
            raise ValueError(f"Unsupported op for BitVec equivalence export: {n.op!r}")
    if len(graph.outputs) == 1:
        ret = env[graph.outputs[0]]
    else:
        ret = "(" + ", ".join(env[o] for o in graph.outputs) + ")"
    lines.append(f"  {ret}")
    return "\n".join(lines)


def export_arith_equiv_proof(
    name: str,
    src_graph: GraphImpl,
    dst_graph: GraphImpl,
) -> str:
    """Emit a width-polymorphic (`∀ w : Nat, BitVec w`) Lean 4 rewrite equivalence proof.

    Certifies that two pure integer MLIR `GraphImpl`s compute identical two's-complement
    results for every bitwidth `w` and all inputs (zero `sorry`).
    """
    if len(src_graph.inputs) != len(dst_graph.inputs) or len(src_graph.outputs) != len(dst_graph.outputs):
        raise ValueError("Source and target graphs must have matching input/output arities")
    ns = _ident(name)
    params = [f"x{i}" for i in range(len(src_graph.inputs))]
    param_sig = " ".join(f"({p} : BitVec w)" for p in params)
    param_call = " ".join(params)
    ret_ty = "BitVec w" if len(src_graph.outputs) == 1 else " × ".join("BitVec w" for _ in src_graph.outputs)

    src_body = _graph_to_lean_bitvec_body(src_graph, params)
    dst_body = _graph_to_lean_bitvec_body(dst_graph, params)

    return f"""-- Auto-generated width-polymorphic Lean 4 equivalence certificate `{name}`
namespace {ns}_Equiv

def evalSrc (w : Nat) {param_sig} : {ret_ty} :=
{src_body}

def evalDst (w : Nat) {param_sig} : {ret_ty} :=
{dst_body}

/-- Machine-checked equivalence for ALL bitwidths `w : Nat` (MLIR signless integer semantics). -/
theorem rewrite_equiv_certified (w : Nat) {param_sig} :
    evalSrc w {param_call} = evalDst w {param_call} := by
  unfold evalSrc evalDst
  grind

#print axioms rewrite_equiv_certified

end {ns}_Equiv
"""
