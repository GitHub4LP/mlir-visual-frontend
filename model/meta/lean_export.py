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
        return proc.returncode == 0, out
    finally:
        try:
            os.unlink(path)
        except OSError:
            pass
