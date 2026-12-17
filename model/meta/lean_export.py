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

_CMPI_PRED_MAP = {
    0: "eq", "eq": "eq",
    1: "ne", "ne": "ne",
    2: "slt", "slt": "slt",
    3: "sle", "sle": "sle",
    4: "sgt", "sgt": "sgt",
    5: "sge", "sge": "sge",
    6: "ult", "ult": "ult",
    7: "ule", "ule": "ule",
    8: "ugt", "ugt": "ugt",
    9: "uge", "uge": "uge",
}


def _infer_bool_inputs(graph: GraphImpl) -> set[str]:
    """Identify graph inputs used as boolean conditions (`arith.select` / `scf.if`)."""
    bool_vals: set[str] = set()
    for n in graph.all_nodes():
        if n.op in ("arith.select", "scf.if") and n.inputs:
            bool_vals.add(n.inputs[0])
    return bool_vals & set(graph.inputs)


def _cmpi_lean_expr(pred: object, lhs: str, rhs: str) -> str:
    p = _CMPI_PRED_MAP.get(pred)  # type: ignore[arg-type]
    if p is None:
        raise ValueError(f"Unsupported arith.cmpi predicate: {pred!r}")
    if p == "eq":
        return f"({lhs} == {rhs})"
    if p == "ne":
        return f"({lhs} != {rhs})"
    if p == "slt":
        return f"BitVec.slt {lhs} {rhs}"
    if p == "sle":
        return f"BitVec.sle {lhs} {rhs}"
    if p == "sgt":
        return f"BitVec.slt {rhs} {lhs}"
    if p == "sge":
        return f"BitVec.sle {rhs} {lhs}"
    if p == "ult":
        return f"BitVec.ult {lhs} {rhs}"
    if p == "ule":
        return f"BitVec.ule {lhs} {rhs}"
    if p == "ugt":
        return f"BitVec.ult {rhs} {lhs}"
    return f"BitVec.ule {rhs} {lhs}"


def _emit_block_lean(
    nodes: Sequence,
    env: dict[str, str],
    ret_vals: Sequence[str],
    indent: str = "  ",
) -> str:
    lines: List[str] = []
    local_env = dict(env)
    for n in nodes:
        if n.op == "scf.yield":
            continue
        if n.op in _ARITH_BINOP_LEAN:
            if len(n.inputs) != 2 or len(n.outputs) != 1:
                raise ValueError(f"Unexpected arity on {n.op}")
            lhs = local_env[n.inputs[0]]
            rhs = local_env[n.inputs[1]]
            out = _ident(n.outputs[0])
            op_sym = _ARITH_BINOP_LEAN[n.op]
            lines.append(f"{indent}let {out} : BitVec w := {lhs} {op_sym} {rhs}")
            local_env[n.outputs[0]] = out
        elif n.op == "arith.constant":
            val = n.prop_dict().get("value")
            if isinstance(val, bool):
                out = _ident(n.outputs[0])
                lines.append(f"{indent}let {out} : Bool := {'true' if val else 'false'}")
                local_env[n.outputs[0]] = out
            elif isinstance(val, int):
                out = _ident(n.outputs[0])
                expr = f"BitVec.ofNat w {val}" if val >= 0 else f"-(BitVec.ofNat w {-val})"
                lines.append(f"{indent}let {out} : BitVec w := {expr}")
                local_env[n.outputs[0]] = out
            else:
                raise ValueError(f"Unsupported constant value for BitVec export: {val!r}")
        elif n.op == "arith.cmpi":
            if len(n.inputs) != 2 or len(n.outputs) != 1:
                raise ValueError("Unexpected arity on arith.cmpi")
            lhs = local_env[n.inputs[0]]
            rhs = local_env[n.inputs[1]]
            out = _ident(n.outputs[0])
            pred = n.prop_dict().get("predicate")
            lines.append(f"{indent}let {out} : Bool := {_cmpi_lean_expr(pred, lhs, rhs)}")
            local_env[n.outputs[0]] = out
        elif n.op == "arith.select":
            if len(n.inputs) != 3 or len(n.outputs) != 1:
                raise ValueError("Unexpected arity on arith.select")
            c, t, f = local_env[n.inputs[0]], local_env[n.inputs[1]], local_env[n.inputs[2]]
            out = _ident(n.outputs[0])
            lines.append(f"{indent}let {out} : BitVec w := if {c} then {t} else {f}")
            local_env[n.outputs[0]] = out
        elif n.op == "scf.if":
            if len(n.inputs) != 1 or len(n.outputs) != 1 or len(n.regions) != 2:
                raise ValueError("Only single-result two-branch scf.if is supported for Lean export")
            cond = local_env[n.inputs[0]]
            out = _ident(n.outputs[0])
            t_blk = n.regions[0].blocks[0]
            e_blk = n.regions[1].blocks[0]
            t_yield = t_blk.nodes[-1].inputs
            e_yield = e_blk.nodes[-1].inputs
            t_body = _emit_block_lean(t_blk.nodes, local_env, t_yield, indent + "    ")
            e_body = _emit_block_lean(e_blk.nodes, local_env, e_yield, indent + "    ")
            lines.append(f"{indent}let {out} : BitVec w := if {cond} then")
            lines.append(f"{indent}  (\n{t_body}\n{indent}  )")
            lines.append(f"{indent}else")
            lines.append(f"{indent}  (\n{e_body}\n{indent}  )")
            local_env[n.outputs[0]] = out
        else:
            raise ValueError(f"Unsupported op for BitVec equivalence export: {n.op!r}")

    if len(ret_vals) == 1:
        ret = local_env[ret_vals[0]]
    else:
        ret = "(" + ", ".join(local_env[o] for o in ret_vals) + ")"
    lines.append(f"{indent}{ret}")
    return "\n".join(lines)


def _graph_to_lean_bitvec_body(graph: GraphImpl, param_names: Sequence[str]) -> str:
    """Lower a single-block pure integer/control-flow GraphImpl into a Lean 4 BitVec w body."""
    if len(graph.body.blocks) != 1:
        raise ValueError("BitVec export requires a single-block GraphImpl")
    if len(graph.inputs) != len(param_names):
        raise ValueError("Input arity mismatch")
    env = {g_in: p for g_in, p in zip(graph.inputs, param_names)}
    return _emit_block_lean(graph.body.blocks[0].nodes, env, graph.outputs, indent="  ")


def export_arith_equiv_proof(
    name: str,
    src_graph: GraphImpl,
    dst_graph: GraphImpl,
) -> str:
    """Emit a width-polymorphic (`∀ w : Nat, BitVec w`) Lean 4 rewrite equivalence proof.

    Supports pure integer `arith` ops (`addi`/`subi`/`muli`/`andi`/`ori`/`xori`/
    `constant`/`cmpi`/`select`) and structured `scf.if` + `scf.yield`.
    Certifies exact two's-complement equivalence for every bitwidth `w` (zero `sorry`).
    """
    if len(src_graph.inputs) != len(dst_graph.inputs) or len(src_graph.outputs) != len(dst_graph.outputs):
        raise ValueError("Source and target graphs must have matching input/output arities")
    ns = _ident(name)
    params = [f"x{i}" for i in range(len(src_graph.inputs))]
    src_bools = _infer_bool_inputs(src_graph)
    dst_bools = _infer_bool_inputs(dst_graph)
    bool_idx = {
        i for i, (si, di) in enumerate(zip(src_graph.inputs, dst_graph.inputs))
        if si in src_bools or di in dst_bools
    }
    param_sig = " ".join(
        f"({p} : Bool)" if i in bool_idx else f"({p} : BitVec w)"
        for i, p in enumerate(params)
    )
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


# ---------------------------------------------------------------------------
# Dimension- & bitwidth-polymorphic Linalg tensor equivalence certificates
# ---------------------------------------------------------------------------

def _linalg_sem_prelude() -> str:
    """Load `formal/LinalgSem.lean` so generated certificates are standalone."""
    root = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
    path = os.path.join(root, "formal", "LinalgSem.lean")
    with open(path, "r", encoding="utf-8") as f:
        return f.read()


def export_linalg_equiv_proof(
    name: str,
    dim_vars: Sequence[str],
    param_decls: Sequence[Tuple[str, str, str]],  # (name, rows_dim, cols_dim)
    lhs_expr: str,
    rhs_expr: str,
) -> str:
    """Emit a standalone Lean 4 certificate proving `lhs_expr = rhs_expr` for ALL dims & bitwidths.

    `lhs_expr` / `rhs_expr` use `LinalgSem.{matZero, matMul, matAdd, matTrans}`
    over `Mat r c (BitVec w)`. Proved using the verified `LinalgSem` algebraic
    laws + `grind` (0 `sorryAx`).
    """
    ns = _ident(name)
    dims_sig = " ".join(f"({d} : Nat)" for d in dim_vars)
    params_sig = " ".join(f"({p} : Mat {r} {c} (BitVec w))" for p, r, c in param_decls)
    return f"""{_linalg_sem_prelude()}

namespace {ns}_LinalgEquiv
open LinalgSem

theorem linalg_equiv_certified (w : Nat) {dims_sig} {params_sig} :
    {lhs_expr} = {rhs_expr} := by
  try simp only [
    matAdd_zero_left, matAdd_zero_right, matMul_zero_left, matMul_zero_right,
    matTrans_zero, matMul_assoc, matMul_add_left, matMul_add_right,
    matTrans_matMul, matTrans_matAdd, matTrans_involutive
  ]
  try (funext i j; simp only [matAdd, matZero]; grind)

#print axioms linalg_equiv_certified

end {ns}_LinalgEquiv
"""


class _DimUF:
    def __init__(self) -> None:
        self._parent: dict[str, str] = {}
        self._idx = 0

    def fresh(self) -> str:
        name = f"d{self._idx}"
        self._idx += 1
        self._parent[name] = name
        return name

    def find(self, x: str) -> str:
        while self._parent[x] != x:
            self._parent[x] = self._parent[self._parent[x]]
            x = self._parent[x]
        return x

    def union(self, a: str, b: str) -> None:
        ra, rb = self.find(a), self.find(b)
        if ra != rb:
            # Keep lexicographically smaller canonical dim name for determinism
            if ra < rb:
                self._parent[rb] = ra
            else:
                self._parent[ra] = rb


def _lower_linalg_graph(
    graph: GraphImpl,
    uf: _DimUF,
    in_shapes: Sequence[Tuple[str, str]],
    params: Sequence[str],
) -> Tuple[str, Tuple[str, str]]:
    """Translate a single-block pure tensor `linalg` GraphImpl into a `LinalgSem` expression."""
    if len(graph.body.blocks) != 1:
        raise ValueError("LinalgSem export requires a single-block GraphImpl")
    if len(graph.outputs) != 1:
        raise ValueError("LinalgSem export requires a single-output GraphImpl")

    exprs: dict[str, str] = {}
    shapes: dict[str, Tuple[str, str]] = {}
    scalars: dict[str, int] = {}

    for g_in, p, sh in zip(graph.inputs, params, in_shapes):
        exprs[g_in] = p
        shapes[g_in] = sh

    def require_init(v: str, ctx: str) -> str:
        if v not in exprs or exprs[v] == "__EMPTY__":
            raise ValueError(f"Uninitialized tensor {v!r} read by {ctx}")
        return exprs[v]

    for n in graph.body.blocks[0].nodes:
        if n.op == "arith.constant":
            val = n.prop_dict().get("value")
            if isinstance(val, bool) or not isinstance(val, int):
                raise ValueError(f"Unsupported scalar constant in LinalgSem export: {val!r}")
            scalars[n.outputs[0]] = val
        elif n.op == "tensor.empty":
            if len(n.outputs) != 1:
                raise ValueError("Unexpected arity on tensor.empty")
            shapes[n.outputs[0]] = (uf.fresh(), uf.fresh())
            exprs[n.outputs[0]] = "__EMPTY__"
        elif n.op == "linalg.fill":
            if len(n.inputs) != 2 or len(n.outputs) != 1:
                raise ValueError("Unexpected arity on linalg.fill")
            if scalars.get(n.inputs[0]) != 0:
                raise ValueError("Only zero-fill (`arith.constant 0`) is supported in LinalgSem export")
            dst = n.inputs[1]
            shapes[n.outputs[0]] = shapes[dst]
            exprs[n.outputs[0]] = "matZero"
        elif n.op == "linalg.add":
            if len(n.inputs) != 3 or len(n.outputs) != 1:
                raise ValueError("Unexpected arity on linalg.add")
            lhs, rhs, dst = n.inputs
            le = require_init(lhs, "linalg.add")
            re_ = require_init(rhs, "linalg.add")
            rl, cl = shapes[lhs]
            rr, cr = shapes[rhs]
            rd, cd = shapes[dst]
            uf.union(rl, rr)
            uf.union(cl, cr)
            uf.union(rl, rd)
            uf.union(cl, cd)
            shapes[n.outputs[0]] = (rl, cl)
            exprs[n.outputs[0]] = f"(matAdd {le} {re_})"
        elif n.op == "linalg.transpose":
            if len(n.inputs) != 2 or len(n.outputs) != 1:
                raise ValueError("Unexpected arity on linalg.transpose")
            perm = n.prop_dict().get("permutation")
            if tuple(perm) != (1, 0) if isinstance(perm, (tuple, list)) else True:
                raise ValueError(f"Only 2D transpose permutation (1, 0) is supported, got {perm!r}")
            src, dst = n.inputs
            se = require_init(src, "linalg.transpose")
            rs, cs = shapes[src]
            rd, cd = shapes[dst]
            uf.union(rd, cs)
            uf.union(cd, rs)
            shapes[n.outputs[0]] = (cs, rs)
            exprs[n.outputs[0]] = f"(matTrans {se})"
        elif n.op == "linalg.matmul":
            if len(n.inputs) != 3 or len(n.outputs) != 1:
                raise ValueError("Unexpected arity on linalg.matmul")
            a, b, c = n.inputs
            ae = require_init(a, "linalg.matmul lhs")
            be = require_init(b, "linalg.matmul rhs")
            # MLIR linalg.matmul accumulates into outs(c): C + A*B!
            ce = require_init(c, "linalg.matmul outs accumulator")
            ra, ca = shapes[a]
            rb, cb = shapes[b]
            rc, cc = shapes[c]
            uf.union(ca, rb)
            uf.union(rc, ra)
            uf.union(cc, cb)
            shapes[n.outputs[0]] = (ra, cb)
            exprs[n.outputs[0]] = f"(matAdd {ce} (matMul {ae} {be}))"
        else:
            raise ValueError(f"Unsupported op for LinalgSem export: {n.op!r}")

    out_v = graph.outputs[0]
    out_expr = require_init(out_v, "graph output")
    return out_expr, shapes[out_v]


def export_linalg_graph_equiv_proof(
    name: str,
    src_graph: GraphImpl,
    dst_graph: GraphImpl,
) -> str:
    """Emit a dimension- & bitwidth-polymorphic Lean 4 proof directly from two `linalg` GraphImpls.

    Automatically infers symbolic matrix dimensions via union-find across
    `linalg.{matmul, add, transpose, fill}` and faithfully models MLIR's
    destination-passing accumulation (`linalg.matmul ins(A,B) outs(C)` = `C + A*B`).
    """
    if len(src_graph.inputs) != len(dst_graph.inputs) or len(src_graph.outputs) != len(dst_graph.outputs):
        raise ValueError("Source and target graphs must have matching input/output arities")
    uf = _DimUF()
    params = [f"x{i}" for i in range(len(src_graph.inputs))]
    in_shapes = [(uf.fresh(), uf.fresh()) for _ in params]

    lhs_expr, (lr, lc) = _lower_linalg_graph(src_graph, uf, in_shapes, params)
    rhs_expr, (rr, rc) = _lower_linalg_graph(dst_graph, uf, in_shapes, params)
    # Reject mismatched output shapes that would silently constrain independent dims
    # unless both graphs agree on output dimensions via unification
    uf.union(lr, rr)
    uf.union(lc, rc)

    param_decls: List[Tuple[str, str, str]] = []
    used_dims: List[str] = []
    for p, (r, c) in zip(params, in_shapes):
        rr_c, cc_c = uf.find(r), uf.find(c)
        param_decls.append((p, rr_c, cc_c))
        for d in (rr_c, cc_c):
            if d not in used_dims:
                used_dims.append(d)

    return export_linalg_equiv_proof(name, used_dims, param_decls, lhs_expr, rhs_expr)


# ---------------------------------------------------------------------------
# 3D (M, N, K) / (N, M, K) Loop Tiling & Interchange Lean 4 Certificates
# ---------------------------------------------------------------------------

def _tiling_sem_prelude() -> str:
    """Load `formal/TilingSem.lean` so generated tiling certificates are standalone."""
    root = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
    path = os.path.join(root, "formal", "TilingSem.lean")
    with open(path, "r", encoding="utf-8") as f:
        return f.read()


def export_matmul_tiling_proof(
    name: str,
    tm: int,
    tn: int,
    tk: int,
    order: str = "MNK",
) -> str:
    """Emit a standalone Lean 4 certificate proving 3D tiling soundness for `(tm, tn, tk)`.

    Proves for ALL bitwidths `w : Nat` and ALL matrix dimensions `m, k, n : Nat`
    (including non-dividing tail tiles) that the 3-level `scf.for` +
    `tensor.extract_slice` + `linalg.matmul` + `tensor.insert_slice` tiled kernel
    equals `matAdd C (matMul A B)` (0 `sorryAx`). Invalid tile sizes (`<= 0`)
    fail Lean 4 kernel type-checking.
    """
    if order not in ("MNK", "NMK"):
        raise ValueError(f"Unsupported tiling loop order: {order!r} (expected 'MNK' or 'NMK')")
    if tm < 0 or tn < 0 or tk < 0:
        raise ValueError(f"Tile sizes must be non-negative Nat literals, got {(tm, tn, tk)}")
    ns = _ident(name)
    fn_name = "tiledMatMulMNK" if order == "MNK" else "tiledMatMulNMK"
    thm_name = "tiledMatMulMNK_eq" if order == "MNK" else "tiledMatMulNMK_eq"
    return f"""{_tiling_sem_prelude()}

namespace {ns}_TilingCert
open TilingSem

theorem matmul_tiling_certified (w m k n : Nat)
    (A : Mat m k (BitVec w)) (B : Mat k n (BitVec w)) (C : Mat m n (BitVec w)) :
    {fn_name} {tm} {tn} {tk} (by decide) (by decide) (by decide) A B C = matAdd C (matMul A B) :=
  {thm_name} {tm} {tn} {tk} (by decide) (by decide) (by decide) A B C

#print axioms matmul_tiling_certified

end {ns}_TilingCert
"""
