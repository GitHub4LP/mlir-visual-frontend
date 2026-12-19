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
        if n.op in ("scf.yield", "linalg.yield"):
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
    *,
    tiled_matmul: Optional[Tuple[int, int, int, str]] = None,
) -> Tuple[str, Tuple[str, str]]:
    """Translate a single-block pure tensor `linalg` GraphImpl into a `LinalgSem` (or tiled `TilingSem`) expr."""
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
            if tiled_matmul is None:
                exprs[n.outputs[0]] = f"(matAdd {ce} (matMul {ae} {be}))"
            else:
                tm, tn, tk, order = tiled_matmul
                fn = "TilingSem.tiledMatMulMNK" if order == "MNK" else "TilingSem.tiledMatMulNMK"
                exprs[n.outputs[0]] = f"({fn} {tm} {tn} {tk} (by decide) (by decide) (by decide) {ae} {be} {ce})"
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
# Arbitrary-rank `linalg.generic` (affine indexing_maps + parallel/reduction
# + arith/scf payload regions) Lean 4 equivalence certificates
# ---------------------------------------------------------------------------

def _lean_nd_tensor_type(dims: Sequence[str]) -> str:
    if not dims:
        return "BitVec w"
    return " → ".join(f"Fin {d}" for d in dims) + " → BitVec w"


def _lean_apply_indices(expr: str, idx_vars: Sequence[str]) -> str:
    if not idx_vars:
        return expr
    return "(" + expr + " " + " ".join(idx_vars) + ")"


def _infer_generic_shapes(
    src_graph: GraphImpl,
    dst_graph: GraphImpl,
) -> Tuple[_DimUF, List[Tuple[str, ...]], dict[str, Tuple[str, ...]], dict[str, Tuple[str, ...]], Tuple[str, ...]]:
    """Two-graph arbitrary-rank symbolic shape inference via union-find."""
    uf = _DimUF()
    n_in = len(src_graph.inputs)
    in_shapes: List[Optional[Tuple[str, ...]]] = [None] * n_in
    src_shapes: dict[str, Tuple[str, ...]] = {}
    dst_shapes: dict[str, Tuple[str, ...]] = {}

    def unify_shapes(a: Tuple[str, ...], b: Tuple[str, ...], ctx: str) -> None:
        if len(a) != len(b):
            raise ValueError(f"Rank mismatch in {ctx}: {len(a)} vs {len(b)}")
        for da, db in zip(a, b):
            uf.union(da, db)

    def ensure_sh(sh_map: dict[str, Tuple[str, ...]], v: str, rank: int, ctx: str) -> Tuple[str, ...]:
        if v not in sh_map:
            sh_map[v] = tuple(uf.fresh() for _ in range(rank))
        elif len(sh_map[v]) != rank:
            raise ValueError(f"Rank mismatch on {v!r} in {ctx}: {len(sh_map[v])} vs {rank}")
        return sh_map[v]

    def sync_inputs() -> None:
        for i in range(n_in):
            si, di = src_graph.inputs[i], dst_graph.inputs[i]
            cur = in_shapes[i]
            for m, k in ((src_shapes, si), (dst_shapes, di)):
                if k in m:
                    if cur is None:
                        cur = m[k]
                    else:
                        unify_shapes(cur, m[k], f"input {i}")
            if cur is not None:
                in_shapes[i] = cur
                src_shapes[si] = cur
                dst_shapes[di] = cur

    def step_graph(graph: GraphImpl, sh_map: dict[str, Tuple[str, ...]]) -> bool:
        before = len(sh_map)
        for n in graph.body.blocks[0].nodes:
            if n.op == "arith.constant":
                continue
            elif n.op == "tensor.empty":
                continue
            elif n.op == "linalg.fill":
                _, dst = n.inputs
                out = n.outputs[0]
                if out in sh_map and dst not in sh_map:
                    sh_map[dst] = sh_map[out]
                elif dst in sh_map and out not in sh_map:
                    sh_map[out] = sh_map[dst]
                elif out in sh_map and dst in sh_map:
                    unify_shapes(sh_map[out], sh_map[dst], "linalg.fill")
            elif n.op == "linalg.add":
                x, y, dst = n.inputs
                out = n.outputs[0]
                known = next((sh_map[v] for v in (x, y, dst, out) if v in sh_map), None)
                if known is not None:
                    for v in (x, y, dst, out):
                        s = ensure_sh(sh_map, v, len(known), "linalg.add")
                        unify_shapes(s, known, "linalg.add")
            elif n.op == "linalg.transpose":
                src, dst = n.inputs
                out = n.outputs[0]
                perm = n.prop_dict().get("permutation")
                if not isinstance(perm, (tuple, list)):
                    raise ValueError(f"linalg.transpose missing permutation: {perm!r}")
                rank = len(perm)
                ss = ensure_sh(sh_map, src, rank, "linalg.transpose src")
                sd = ensure_sh(sh_map, dst, rank, "linalg.transpose dst")
                so = ensure_sh(sh_map, out, rank, "linalg.transpose out")
                for q, p in enumerate(perm):
                    uf.union(sd[q], ss[p])
                    uf.union(so[q], ss[p])
            elif n.op == "linalg.matmul":
                a, b, c = n.inputs
                out = n.outputs[0]
                sa = ensure_sh(sh_map, a, 2, "linalg.matmul A")
                sb = ensure_sh(sh_map, b, 2, "linalg.matmul B")
                sc = ensure_sh(sh_map, c, 2, "linalg.matmul C")
                so = ensure_sh(sh_map, out, 2, "linalg.matmul out")
                uf.union(sa[1], sb[0])
                uf.union(sc[0], sa[0])
                uf.union(sc[1], sb[1])
                uf.union(so[0], sa[0])
                uf.union(so[1], sb[1])
            elif n.op == "linalg.generic":
                props = n.prop_dict()
                imaps = props.get("indexing_maps")
                itypes = props.get("iterator_types")
                if not isinstance(imaps, (tuple, list)) or not isinstance(itypes, (tuple, list)):
                    raise ValueError("linalg.generic missing indexing_maps or iterator_types")
                if len(imaps) != len(n.inputs) or len(n.outputs) != 1:
                    raise ValueError("Only single-output linalg.generic is supported")
                n_loops = len(itypes)
                loop_dims = [uf.fresh() for _ in range(n_loops)]
                for op_v, m in zip(n.inputs, imaps):
                    if not isinstance(m, (tuple, list)) or any(not isinstance(p, int) or p < 0 or p >= n_loops for p in m):
                        raise ValueError(f"Unsupported affine indexing map in linalg.generic: {m!r}")
                    sh = ensure_sh(sh_map, op_v, len(m), "linalg.generic operand")
                    for q, p in enumerate(m):
                        uf.union(sh[q], loop_dims[p])
                out_map = imaps[-1]
                so = ensure_sh(sh_map, n.outputs[0], len(out_map), "linalg.generic result")
                for q, p in enumerate(out_map):
                    uf.union(so[q], loop_dims[p])
            else:
                raise ValueError(f"Unsupported op for linalg.generic Lean export: {n.op!r}")
        return len(sh_map) != before

    max_iters = len(src_graph.body.blocks[0].nodes) + len(dst_graph.body.blocks[0].nodes) + 4
    for _ in range(max_iters):
        c1 = step_graph(src_graph, src_shapes)
        c2 = step_graph(dst_graph, dst_shapes)
        sync_inputs()
        so_k = src_graph.outputs[0]
        do_k = dst_graph.outputs[0]
        if so_k in src_shapes and do_k in dst_shapes:
            unify_shapes(src_shapes[so_k], dst_shapes[do_k], "graph outputs")
        elif so_k in src_shapes:
            dst_shapes[do_k] = src_shapes[so_k]
            c2 = True
        elif do_k in dst_shapes:
            src_shapes[so_k] = dst_shapes[do_k]
            c1 = True
        if not (c1 or c2):
            break

    # Resolve canonical dim names everywhere
    final_in: List[Tuple[str, ...]] = []
    for i in range(n_in):
        sh = in_shapes[i]
        if sh is None:
            # Unused input: default to 0D scalar BitVec w
            sh = ()
        final_in.append(tuple(uf.find(d) for d in sh))

    final_src = {k: tuple(uf.find(d) for d in v) for k, v in src_shapes.items()}
    final_dst = {k: tuple(uf.find(d) for d in v) for k, v in dst_shapes.items()}
    out_sh = final_src[src_graph.outputs[0]]
    return uf, final_in, final_src, final_dst, out_sh


def _lower_generic_graph(
    graph: GraphImpl,
    params: Sequence[str],
    sh_map: dict[str, Tuple[str, ...]],
) -> str:
    """Lower a single-block mixed `linalg.generic` + named `linalg` GraphImpl to Lean 4."""
    exprs: dict[str, str] = {g_in: p for g_in, p in zip(graph.inputs, params)}
    scalars: dict[str, int] = {}
    uid = [0]

    def fresh_idx(prefix: str) -> str:
        uid[0] += 1
        return f"{prefix}_{uid[0]}"

    def require_init(v: str, ctx: str) -> str:
        if v not in exprs or exprs[v] == "__EMPTY__":
            raise ValueError(f"Uninitialized tensor {v!r} read by {ctx}")
        return exprs[v]

    for n in graph.body.blocks[0].nodes:
        if n.op == "arith.constant":
            val = n.prop_dict().get("value")
            if isinstance(val, bool) or not isinstance(val, int):
                raise ValueError(f"Unsupported constant in linalg.generic export: {val!r}")
            scalars[n.outputs[0]] = val
        elif n.op == "tensor.empty":
            exprs[n.outputs[0]] = "__EMPTY__"
        elif n.op == "linalg.fill":
            val_v, _ = n.inputs
            if scalars.get(val_v) != 0:
                raise ValueError("Only zero-fill (`arith.constant 0`) is supported in linalg.generic export")
            out = n.outputs[0]
            dims = sh_map[out]
            if not dims:
                exprs[out] = "(0#w)"
            else:
                binders = " ".join(f"(_ : Fin {d})" for d in dims)
                exprs[out] = f"(fun {binders} => (0#w))"
        elif n.op == "linalg.add":
            x, y, _ = n.inputs
            out = n.outputs[0]
            xe = require_init(x, "linalg.add")
            ye = require_init(y, "linalg.add")
            dims = sh_map[out]
            idxs = [fresh_idx("i") for _ in dims]
            if not dims:
                exprs[out] = f"({xe} + {ye})"
            else:
                binders = " ".join(f"({iv} : Fin {d})" for iv, d in zip(idxs, dims))
                exprs[out] = f"(fun {binders} => ({_lean_apply_indices(xe, idxs)} + {_lean_apply_indices(ye, idxs)}))"
        elif n.op == "linalg.transpose":
            src, _ = n.inputs
            out = n.outputs[0]
            se = require_init(src, "linalg.transpose")
            perm = n.prop_dict()["permutation"]
            out_dims = sh_map[out]
            o_idxs = [fresh_idx("i") for _ in out_dims]
            # Inverse perm: output dim q corresponds to input dim perm[q]
            src_idxs = [""] * len(perm)
            for q, p in enumerate(perm):
                src_idxs[p] = o_idxs[q]
            binders = " ".join(f"({iv} : Fin {d})" for iv, d in zip(o_idxs, out_dims))
            exprs[out] = f"(fun {binders} => {_lean_apply_indices(se, src_idxs)})"
        elif n.op == "linalg.matmul":
            a, b, c = n.inputs
            out = n.outputs[0]
            ae = require_init(a, "linalg.matmul lhs")
            be = require_init(b, "linalg.matmul rhs")
            ce = require_init(c, "linalg.matmul outs")
            m_d, k_d = sh_map[a]
            _, n_d = sh_map[b]
            i_v, j_v, r_v = fresh_idx("i"), fresh_idx("j"), fresh_idx("r")
            exprs[out] = (
                f"(fun ({i_v} : Fin {m_d}) ({j_v} : Fin {n_d}) => "
                f"({_lean_apply_indices(ce, (i_v, j_v))} + "
                f"sumFin (fun ({r_v} : Fin {k_d}) => "
                f"{_lean_apply_indices(ae, (i_v, r_v))} * {_lean_apply_indices(be, (r_v, j_v))})))"
            )
        elif n.op == "linalg.generic":
            props = n.prop_dict()
            imaps = props["indexing_maps"]
            itypes = props["iterator_types"]
            n_loops = len(itypes)
            out = n.outputs[0]
            blk = n.regions[0].blocks[0]
            if not blk.nodes or blk.nodes[-1].op != "linalg.yield" or len(blk.nodes[-1].inputs) != 1:
                raise ValueError("linalg.generic region must end with single-value linalg.yield")
            yield_v = blk.nodes[-1].inputs[0]
            out_arg = blk.args[-1]
            out_init_v = n.inputs[-1]
            out_map = imaps[-1]

            # Determine canonical dim for each loop axis from operands
            loop_dims: List[Optional[str]] = [None] * n_loops
            for op_v, m in zip(n.inputs, imaps):
                sh = sh_map[op_v]
                for q, p in enumerate(m):
                    loop_dims[p] = sh[q]
            if any(d is None for d in loop_dims):
                raise ValueError("Unbound loop dimension in linalg.generic")
            loop_dims_ok = [d for d in loop_dims if d is not None]

            # Check if out_arg is read anywhere in the payload body
            out_arg_uses = sum(1 for bn in blk.nodes for iv in bn.inputs if iv == out_arg)
            if out_arg_uses > 0:
                require_init(out_init_v, "linalg.generic outs accumulator")

            red_axes = [idx for idx, it in enumerate(itypes) if it == "reduction"]
            par_axes = [idx for idx, it in enumerate(itypes) if it == "parallel"]
            if len(red_axes) + len(par_axes) != n_loops:
                raise ValueError(f"Unsupported iterator_types in linalg.generic: {itypes!r}")

            if len(red_axes) == 0:
                # All-parallel linalg.generic
                if sorted(out_map) != list(range(n_loops)):
                    raise ValueError(f"Output map must be a bijection over parallel dims, got {out_map!r}")
                o_idxs = [fresh_idx("o") for _ in out_map]
                loop_idx_var: dict[int, str] = {p: o_idxs[q] for q, p in enumerate(out_map)}
                body_env: dict[str, str] = {}
                for k_i, (op_v, m) in enumerate(zip(n.inputs[:-1], imaps[:-1])):
                    oe = require_init(op_v, f"linalg.generic input {k_i}")
                    body_env[blk.args[k_i]] = _lean_apply_indices(oe, [loop_idx_var[p] for p in m])
                if out_arg_uses > 0:
                    oe = require_init(out_init_v, "linalg.generic outs")
                    body_env[out_arg] = _lean_apply_indices(oe, [loop_idx_var[p] for p in out_map])
                body_lean = _emit_block_lean(blk.nodes[:-1], body_env, (yield_v,), indent="    ")
                if not out_map:
                    exprs[out] = f"(\n{body_lean}\n  )"
                else:
                    binders = " ".join(f"({iv} : Fin {loop_dims_ok[p]})" for iv, p in zip(o_idxs, out_map))
                    exprs[out] = f"(fun {binders} =>\n{body_lean}\n  )"
            elif len(red_axes) == 1:
                # Single-reduction additive linalg.generic: yield = out_arg + term(inputs)
                r_axis = red_axes[0]
                if sorted(out_map) != par_axes:
                    raise ValueError(f"Reduction output map must biject parallel dims, got {out_map!r}")
                if out_arg_uses != 1:
                    raise ValueError("Reduction linalg.generic must use output accumulator exactly once")
                # Locate the accumulating arith.addi producing yield_v
                acc_node = None
                acc_idx = -1
                for bi, bn in enumerate(blk.nodes[:-1]):
                    if bn.outputs and bn.outputs[0] == yield_v:
                        acc_node = bn
                        acc_idx = bi
                        break
                if acc_node is None or acc_node.op != "arith.addi" or out_arg not in acc_node.inputs:
                    raise ValueError("Only additive (`arith.addi`) single-reduction linalg.generic is supported")
                term_v = acc_node.inputs[1] if acc_node.inputs[0] == out_arg else acc_node.inputs[0]
                o_idxs = [fresh_idx("o") for _ in out_map]
                r_idx = fresh_idx("r")
                loop_idx_var = {p: o_idxs[q] for q, p in enumerate(out_map)}
                loop_idx_var[r_axis] = r_idx
                body_env = {}
                for k_i, (op_v, m) in enumerate(zip(n.inputs[:-1], imaps[:-1])):
                    oe = require_init(op_v, f"linalg.generic input {k_i}")
                    body_env[blk.args[k_i]] = _lean_apply_indices(oe, [loop_idx_var[p] for p in m])
                init_e = require_init(out_init_v, "linalg.generic reduction outs")
                init_indexed = _lean_apply_indices(init_e, [loop_idx_var[p] for p in out_map])
                term_nodes = [bn for bi, bn in enumerate(blk.nodes[:-1]) if bi != acc_idx]
                term_lean = _emit_block_lean(term_nodes, body_env, (term_v,), indent="      ")
                red_expr = f"({init_indexed} + sumFin (fun ({r_idx} : Fin {loop_dims_ok[r_axis]}) =>\n{term_lean}\n    ))"
                if not out_map:
                    exprs[out] = red_expr
                else:
                    binders = " ".join(f"({iv} : Fin {loop_dims_ok[p]})" for iv, p in zip(o_idxs, out_map))
                    exprs[out] = f"(fun {binders} => {red_expr})"
            else:
                raise ValueError(f"Only 0 or 1 reduction dimensions are supported, got {len(red_axes)}")
        else:
            raise ValueError(f"Unsupported op for linalg.generic Lean export: {n.op!r}")

    return require_init(graph.outputs[0], "graph output")


def export_linalg_generic_equiv_proof(
    name: str,
    src_graph: GraphImpl,
    dst_graph: GraphImpl,
) -> str:
    """Emit a rank-, dimension-, & bitwidth-polymorphic Lean 4 proof for `linalg.generic` graphs.

    Supports mixed-rank `0D/1D/2D/3D/...` tensors, arbitrary affine projection /
    transpose / broadcast `indexing_maps`, `arith` + `scf.if` payload bodies,
    parallel & single-reduction iterators, and interop with named `linalg` ops
    (`fill`, `add`, `transpose`, `matmul`). Zero `sorryAx`.
    """
    if len(src_graph.inputs) != len(dst_graph.inputs) or len(src_graph.outputs) != len(dst_graph.outputs):
        raise ValueError("Source and target graphs must have matching input/output arities")
    if len(src_graph.body.blocks) != 1 or len(dst_graph.body.blocks) != 1 or len(src_graph.outputs) != 1:
        raise ValueError("linalg.generic export requires single-block, single-output graphs")

    _, in_shapes, src_shapes, dst_shapes, out_shape = _infer_generic_shapes(src_graph, dst_graph)
    params = [f"x{i}" for i in range(len(src_graph.inputs))]
    lhs_expr = _lower_generic_graph(src_graph, params, src_shapes)
    rhs_expr = _lower_generic_graph(dst_graph, params, dst_shapes)

    used_dims: List[str] = []
    for sh in (*in_shapes, out_shape):
        for d in sh:
            if d not in used_dims:
                used_dims.append(d)

    ns = _ident(name)
    dims_sig = " ".join(f"({d} : Nat)" for d in used_dims)
    params_sig = " ".join(f"({p} : {_lean_nd_tensor_type(sh)})" for p, sh in zip(params, in_shapes))
    param_call = " ".join(params)
    dims_call = " ".join(used_dims)
    ret_ty = _lean_nd_tensor_type(out_shape)
    funext_line = (
        "  funext " + " ".join(f"_o{i}" for i in range(len(out_shape)))
        if out_shape
        else ""
    )

    return f"""{_linalg_sem_prelude()}

namespace {ns}_GenericEquiv
open LinalgSem

def evalSrc (w : Nat) {dims_sig} {params_sig} : {ret_ty} :=
  {lhs_expr}

def evalDst (w : Nat) {dims_sig} {params_sig} : {ret_ty} :=
  {rhs_expr}

/-- Machine-checked rank-, dimension-, and bitwidth-polymorphic `linalg.generic` equivalence. -/
theorem generic_equiv_certified (w : Nat) {dims_sig} {params_sig} :
    evalSrc w {dims_call} {param_call} = evalDst w {dims_call} {param_call} := by
  unfold evalSrc evalDst
{funext_line}
  dsimp only
  try simp only [bv_mul_add, bv_add_mul, sumFin_add, sumFin_mul_left, sumFin_mul_right, sumFin_zero]
  try grind

#print axioms generic_equiv_certified

end {ns}_GenericEquiv
"""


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


def export_linalg_pipeline_proof(
    name: str,
    stage0_graph: GraphImpl,
    stage1_graph: GraphImpl,
    tile_sizes: Tuple[int, int, int],
    order: str = "MNK",
) -> str:
    """Emit ONE standalone composed Lean 4 transitivity certificate proving:
        `evalStage0 (original) = evalStage1 (algebraically rewritten) = evalStage2 (3D loop-tiled)`
    for ALL bitwidths `w : Nat` and ALL matrix dimensions (zero `sorryAx`).
    """
    tm, tn, tk = tile_sizes
    if order not in ("MNK", "NMK"):
        raise ValueError(f"Unsupported tiling loop order: {order!r}")
    if tm < 0 or tn < 0 or tk < 0:
        raise ValueError(f"Tile sizes must be non-negative Nat literals, got {tile_sizes}")
    if len(stage0_graph.inputs) != len(stage1_graph.inputs) or len(stage0_graph.outputs) != len(stage1_graph.outputs):
        raise ValueError("Stage 0 and Stage 1 graphs must have matching input/output arities")

    uf = _DimUF()
    params = [f"x{i}" for i in range(len(stage0_graph.inputs))]
    in_shapes = [(uf.fresh(), uf.fresh()) for _ in params]

    s0_expr, (r0, c0) = _lower_linalg_graph(stage0_graph, uf, in_shapes, params)
    s1_expr, (r1, c1) = _lower_linalg_graph(stage1_graph, uf, in_shapes, params)
    s2_expr, (r2, c2) = _lower_linalg_graph(
        stage1_graph, uf, in_shapes, params, tiled_matmul=(tm, tn, tk, order)
    )
    uf.union(r0, r1)
    uf.union(c0, c1)
    uf.union(r1, r2)
    uf.union(c1, c2)

    out_r, out_c = uf.find(r0), uf.find(c0)
    used_dims: List[str] = []
    param_decls: List[Tuple[str, str, str]] = []
    for p, (r, c) in zip(params, in_shapes):
        rc, cc = uf.find(r), uf.find(c)
        param_decls.append((p, rc, cc))
        for d in (rc, cc):
            if d not in used_dims:
                used_dims.append(d)
    for d in (out_r, out_c):
        if d not in used_dims:
            used_dims.append(d)

    ns = _ident(name)
    dims_sig = " ".join(f"({d} : Nat)" for d in used_dims)
    dims_call = " ".join(used_dims)
    params_sig = " ".join(f"({p} : Mat {r} {c} (BitVec w))" for p, r, c in param_decls)
    param_call = " ".join(params)
    tiling_eq_thm = "TilingSem.tiledMatMulMNK_eq" if order == "MNK" else "TilingSem.tiledMatMulNMK_eq"

    return f"""{_linalg_sem_prelude()}

{_tiling_sem_prelude()}

namespace {ns}_PipelineCert
open LinalgSem

private theorem tiling_sumFin_eq {{w k : Nat}} (f : Fin k → BitVec w) :
    TilingSem.sumFin f = LinalgSem.sumFin f := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [TilingSem.sumFin, LinalgSem.sumFin, ih]

private theorem tiling_matAdd_mul_eq {{w m k n : Nat}}
    (A : Mat m k (BitVec w)) (B : Mat k n (BitVec w)) (C : Mat m n (BitVec w)) :
    TilingSem.matAdd C (TilingSem.matMul A B) = LinalgSem.matAdd C (LinalgSem.matMul A B) := by
  funext i j
  simp only [TilingSem.matAdd, LinalgSem.matAdd, TilingSem.matMul, LinalgSem.matMul, tiling_sumFin_eq]

def evalStage0 (w : Nat) {dims_sig} {params_sig} : Mat {out_r} {out_c} (BitVec w) :=
  {s0_expr}

def evalStage1 (w : Nat) {dims_sig} {params_sig} : Mat {out_r} {out_c} (BitVec w) :=
  {s1_expr}

def evalStage2 (w : Nat) {dims_sig} {params_sig} : Mat {out_r} {out_c} (BitVec w) :=
  {s2_expr}

theorem stage0_eq_stage1 (w : Nat) {dims_sig} {params_sig} :
    evalStage0 w {dims_call} {param_call} = evalStage1 w {dims_call} {param_call} := by
  unfold evalStage0 evalStage1
  try simp only [
    matAdd_zero_left, matAdd_zero_right, matMul_zero_left, matMul_zero_right,
    matTrans_zero, matMul_assoc, matMul_add_left, matMul_add_right,
    matTrans_matMul, matTrans_matAdd, matTrans_involutive
  ]
  try (funext i j; simp only [matAdd, matZero]; grind)

theorem stage1_eq_stage2 (w : Nat) {dims_sig} {params_sig} :
    evalStage1 w {dims_call} {param_call} = evalStage2 w {dims_call} {param_call} := by
  unfold evalStage1 evalStage2
  simp only [{tiling_eq_thm}, tiling_matAdd_mul_eq]

/-- Atomic End-to-End Multi-Stage Compilation Certificate:
    Original MLIR = Algebraically Rewritten MLIR = 3D Loop-Tiled MLIR (all dims & bitwidths). -/
theorem pipeline_equiv_certified (w : Nat) {dims_sig} {params_sig} :
    evalStage0 w {dims_call} {param_call} = evalStage2 w {dims_call} {param_call} := by
  rw [stage0_eq_stage1, stage1_eq_stage2]

#print axioms pipeline_equiv_certified

end {ns}_PipelineCert
"""


# ---------------------------------------------------------------------------
# Strided Multi-Channel 2D Convolution (`conv2d = im2col + [3D Tiled] matmul`)
# ---------------------------------------------------------------------------

def _conv_sem_prelude() -> str:
    """Load `formal/ConvSem.lean` so generated convolution certificates are standalone."""
    root = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
    path = os.path.join(root, "formal", "ConvSem.lean")
    with open(path, "r", encoding="utf-8") as f:
        return f.read()


def export_conv2d_im2col_proof(
    name: str,
    ih: int,
    iw: int,
    oh: int,
    ow: int,
    kh: int,
    kw: int,
    ic: int,
    oc: int,
    sh: int = 1,
    sw: int = 1,
    tile_sizes: Optional[Tuple[int, int, int]] = None,
    order: str = "MNK",
) -> str:
    """Emit a standalone Lean 4 certificate proving strided multi-channel 2D convolution
    equals `im2col + matmul` (or atomically `im2col + 3D tiled matmul` when `tile_sizes`
    is provided) for ALL bitwidths `w : Nat` (0 `sorryAx`).

    Out-of-bounds spatial dimensions (`(OH-1)*sh + KH > IH`) or non-positive tile
    sizes (`<= 0`) fail Lean 4 kernel type-checking.
    """
    if order not in ("MNK", "NMK"):
        raise ValueError(f"Unsupported tiling loop order: {order!r}")
    if any(x < 0 for x in (ih, iw, oh, ow, kh, kw, ic, oc, sh, sw)):
        raise ValueError("Convolution dimensions and strides must be non-negative")
    ns = _ident(name)

    if tile_sizes is None:
        return f"""{_conv_sem_prelude()}

namespace {ns}_ConvCert
open ConvSem

private theorem bounds_h (oh_i : Fin {oh}) (kh_i : Fin {kh}) : oh_i.val * {sh} + kh_i.val < {ih} := by
  omega

private theorem bounds_w (ow_i : Fin {ow}) (kw_i : Fin {kw}) : ow_i.val * {sw} + kw_i.val < {iw} := by
  omega

theorem conv2d_im2col_certified (w : Nat)
    (Img : Ten3 {ih} {iw} {ic} (BitVec w))
    (Ker : Ten4 {kh} {kw} {ic} {oc} (BitVec w))
    (Init : Ten3 {oh} {ow} {oc} (BitVec w)) :
    expandOut (matAdd (collapseInit Init) (matMul (im2colHWC {sh} {sw} bounds_h bounds_w Img) (collapseKer Ker))) =
    conv2dHWC {sh} {sw} bounds_h bounds_w Img Ker Init :=
  conv2dHWC_eq_im2col_matmul {sh} {sw} bounds_h bounds_w Img Ker Init

#print axioms conv2d_im2col_certified

end {ns}_ConvCert
"""

    tm, tn, tk = tile_sizes
    if tm < 0 or tn < 0 or tk < 0:
        raise ValueError(f"Tile sizes must be non-negative Nat literals, got {tile_sizes}")
    fn_name = "TilingSem.tiledMatMulMNK" if order == "MNK" else "TilingSem.tiledMatMulNMK"
    eq_thm = "TilingSem.tiledMatMulMNK_eq" if order == "MNK" else "TilingSem.tiledMatMulNMK_eq"

    return f"""{_conv_sem_prelude()}

{_tiling_sem_prelude()}

namespace {ns}_ConvTiledCert
open ConvSem

private theorem bounds_h (oh_i : Fin {oh}) (kh_i : Fin {kh}) : oh_i.val * {sh} + kh_i.val < {ih} := by
  omega

private theorem bounds_w (ow_i : Fin {ow}) (kw_i : Fin {kw}) : ow_i.val * {sw} + kw_i.val < {iw} := by
  omega

private theorem tiling_conv_sumFin_eq {{w k : Nat}} (f : Fin k → BitVec w) :
    TilingSem.sumFin f = ConvSem.sumFin f := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [TilingSem.sumFin, ConvSem.sumFin, ih]

private theorem tiling_conv_matAdd_mul_eq {{w m k n : Nat}}
    (A : Mat m k (BitVec w)) (B : Mat k n (BitVec w)) (C : Mat m n (BitVec w)) :
    TilingSem.matAdd C (TilingSem.matMul A B) = ConvSem.matAdd C (ConvSem.matMul A B) := by
  funext i j
  simp only [TilingSem.matAdd, ConvSem.matAdd, TilingSem.matMul, ConvSem.matMul, tiling_conv_sumFin_eq]

/-- Atomic End-to-End Certificate:
    Strided Multi-Channel 2D Convolution = `im2col + 3D Non-Dividing Tiled Matmul` (all bitwidths `w`). -/
theorem conv2d_tiled_im2col_certified (w : Nat)
    (Img : Ten3 {ih} {iw} {ic} (BitVec w))
    (Ker : Ten4 {kh} {kw} {ic} {oc} (BitVec w))
    (Init : Ten3 {oh} {ow} {oc} (BitVec w)) :
    expandOut ({fn_name} {tm} {tn} {tk} (by decide) (by decide) (by decide)
      (im2colHWC {sh} {sw} bounds_h bounds_w Img) (collapseKer Ker) (collapseInit Init)) =
    conv2dHWC {sh} {sw} bounds_h bounds_w Img Ker Init := by
  rw [{eq_thm}, tiling_conv_matAdd_mul_eq]
  exact conv2dHWC_eq_im2col_matmul {sh} {sw} bounds_h bounds_w Img Ker Init

#print axioms conv2d_tiled_im2col_certified

end {ns}_ConvTiledCert
"""


def _float_sem_prelude() -> str:
    here = os.path.dirname(os.path.abspath(__file__))
    lean_path = os.path.normpath(os.path.join(here, "..", "..", "formal", "FloatSem.lean"))
    with open(lean_path, "r", encoding="utf-8") as f:
        return f.read()


_FLOAT_PREC_DEN = {
    "bf16": 256,
    "f16": 2048,
    "f32": 16777216,
    "f64": 9007199254740992,
}


def export_float_fusion_budget_proof(
    name: str,
    m: int,
    k: int,
    n: int,
    *,
    elem: str = "f32",
    eps_num: int = 1,
    eps_den: int = 100000,
    tile_sizes: Optional[Tuple[int, int, int]] = None,
    order: str = "MNK",
) -> str:
    """Emit a standalone Lean 4 IEEE-754 certificate proving:

    1. Quantitative Higham forward error budget for floating-point distributivity fusion:
       `|fl(A * fl(B + C))[i,j] - fl(fl(A * B) + fl(A * C))[i,j]|
          ≤ (eps_num / eps_den) * ((|A|*|B|)[i,j] + (|A|*|C|)[i,j])`
       for ALL IEEE-754 rounding models `FloatModel (1 / D)` (`bf16`/`f16`/`f32`/`f64`),
       checked in O(1) time via `mul_gamma_le_of_nat` + `omega`.
       If the user's budget `eps_num / eps_den` is tighter than `2 * (k+2)*u / (1 - (k+2)*u)`,
       Lean 4's kernel (`omega`) **machine-rejects** the fusion!
    2. When `tile_sizes` is provided, atomically composes with strict bit-exact 3D
       non-dividing in-place tiling (`genTiledMatMulMNK_exact` / `genTiledMatMulNMK_exact`)
       valid for ANY non-associative, non-commutative `(fadd, fmul)` — proving the tiled
       fused kernel preserves the EXACT same IEEE-754 error budget with **zero additional
       rounding error from tiling** (0 `sorryAx`).
    """
    if elem not in _FLOAT_PREC_DEN:
        raise ValueError(f"Unsupported IEEE-754 float element type: {elem!r}")
    if order not in ("MNK", "NMK"):
        raise ValueError(f"Unsupported tiling loop order: {order!r}")
    if m < 0 or k < 0 or n < 0 or eps_num < 0 or eps_den <= 0:
        raise ValueError("Invalid dimensions or error budget parameters")
    D = _FLOAT_PREC_DEN[elem]
    ns = _ident(name)

    if tile_sizes is None:
        return f"""{_float_sem_prelude()}

namespace {ns}_FloatFusionCert
open FloatSem

/-- Machine-checked IEEE-754 (`{elem}`, `u = 1/{D}`) Higham error-budget certificate:
    `fl(A * fl(B + C))` differs from `fl(fl(A * B) + fl(A * C))` by at most
    `({eps_num}/{eps_den}) * (|A|*|B| + |A|*|C|)` entrywise. -/
theorem float_fusion_within_budget
    (M : FloatModel ((1 : Rat) / ({D} : Rat)))
    (A : RMat {m} {k}) (B C : RMat {k} {n})
    (i : Fin {m}) (j : Fin {n}) :
    (flMatMul M A (flMatAdd M B C) (rMatZero {m} {n}) i j
      - flMatAdd M (flMatMul M A B (rMatZero {m} {n})) (flMatMul M A C (rMatZero {m} {n})) i j).abs
      ≤ (({eps_num} : Rat) / ({eps_den} : Rat)) * (rMatAbsMul A B i j + rMatAbsMul A C i j) := by
  have hbud : (2 : Rat) * gamma ((1 : Rat) / ({D} : Rat)) ({k} + 2) ≤ ({eps_num} : Rat) / ({eps_den} : Rat) :=
    mul_gamma_le_of_nat 2 {D} ({k} + 2) {eps_num} {eps_den} (by omega) (by omega) (by omega) (by omega)
  exact flMatMul_distrib_fusion_within_budget M hbud A B C i j

#print axioms float_fusion_within_budget

end {ns}_FloatFusionCert
"""

    tm, tn, tk = tile_sizes
    if tm < 0 or tn < 0 or tk < 0:
        raise ValueError(f"Tile sizes must be non-negative Nat literals, got {tile_sizes}")
    tiled_fn = "genTiledMatMulMNK" if order == "MNK" else "genTiledMatMulNMK"
    tiled_thm = "genTiledMatMulMNK_exact" if order == "MNK" else "genTiledMatMulNMK_exact"

    return f"""{_float_sem_prelude()}

namespace {ns}_FloatFusionTiledCert
open FloatSem

/-- Strict bit-exactness of 3D non-dividing `{order}({tm},{tn},{tk})` in-place tiling
    for ANY non-associative, non-commutative `(fadd, fmul)` (zero extra FP error). -/
theorem float_tiling_bit_exact {{α : Type}} (fadd fmul : α → α → α)
    (A : GMat α {m} {k}) (B : GMat α {k} {n}) (C : GMat α {m} {n}) :
    {tiled_fn} fadd fmul A B C {tm} {tn} {tk} (by decide) (by decide) (by decide)
      = genMatMul fadd fmul A B C :=
  {tiled_thm} fadd fmul A B C {tm} {tn} {tk} (by decide) (by decide) (by decide)

/-- Atomic End-to-End IEEE-754 (`{elem}`, `u = 1/{D}`) Certificate:
    3D `{order}({tm},{tn},{tk})`-tiled fused `fl(A * fl(B + C))` differs from unfused
    `fl(fl(A * B) + fl(A * C))` by at most `({eps_num}/{eps_den}) * (|A|*|B| + |A|*|C|)`
    (with ZERO additional rounding error introduced by 3D tiling). -/
theorem float_fusion_tiled_within_budget
    (M : FloatModel ((1 : Rat) / ({D} : Rat)))
    (A : RMat {m} {k}) (B C : RMat {k} {n})
    (i : Fin {m}) (j : Fin {n}) :
    ({tiled_fn} M.fadd M.fmul A (flMatAdd M B C) (rMatZero {m} {n}) {tm} {tn} {tk} (by decide) (by decide) (by decide) i j
      - flMatAdd M (flMatMul M A B (rMatZero {m} {n})) (flMatMul M A C (rMatZero {m} {n})) i j).abs
      ≤ (({eps_num} : Rat) / ({eps_den} : Rat)) * (rMatAbsMul A B i j + rMatAbsMul A C i j) := by
  have ht := float_tiling_bit_exact M.fadd M.fmul A (flMatAdd M B C) (rMatZero {m} {n})
  have hpt :
      {tiled_fn} M.fadd M.fmul A (flMatAdd M B C) (rMatZero {m} {n}) {tm} {tn} {tk} (by decide) (by decide) (by decide) i j
      = flMatMul M A (flMatAdd M B C) (rMatZero {m} {n}) i j := by
    rw [ht]; rfl
  rw [hpt]
  have hbud : (2 : Rat) * gamma ((1 : Rat) / ({D} : Rat)) ({k} + 2) ≤ ({eps_num} : Rat) / ({eps_den} : Rat) :=
    mul_gamma_le_of_nat 2 {D} ({k} + 2) {eps_num} {eps_den} (by omega) (by omega) (by omega) (by omega)
  exact flMatMul_distrib_fusion_within_budget M hbud A B C i j

#print axioms float_fusion_tiled_within_budget

end {ns}_FloatFusionTiledCert
"""


def export_float_splitk_budget_proof(
    name: str,
    k1: int,
    k2: int,
    *,
    elem: str = "f32",
    eps_num: int = 1,
    eps_den: int = 100000,
) -> str:
    """Emit a Lean 4 certificate proving two-way Split-K (`k1 + k2`) floating-point
    reduction stays within `eps_num / eps_den * (|a|·|b|)` of sequential `flDotAcc`."""
    if elem not in _FLOAT_PREC_DEN:
        raise ValueError(f"Unsupported IEEE-754 float element type: {elem!r}")
    if k1 < 0 or k2 < 0 or eps_num < 0 or eps_den <= 0:
        raise ValueError("Invalid Split-K dimensions or budget parameters")
    D = _FLOAT_PREC_DEN[elem]
    ns = _ident(name)
    steps = k1 + k2 + 2

    return f"""{_float_sem_prelude()}

namespace {ns}_FloatSplitKCert
open FloatSem

theorem float_splitk_within_budget
    (M : FloatModel ((1 : Rat) / ({D} : Rat)))
    (a b : Fin ({k1} + {k2}) → Rat) :
    (M.fadd
        (flDotAcc M 0 (fun i : Fin {k1} => a ⟨i.val, by omega⟩) (fun i : Fin {k1} => b ⟨i.val, by omega⟩))
        (flDotAcc M 0 (fun j : Fin {k2} => a ⟨{k1} + j.val, by omega⟩) (fun j : Fin {k2} => b ⟨{k1} + j.val, by omega⟩))
      - flDotAcc M 0 a b).abs
      ≤ (({eps_num} : Rat) / ({eps_den} : Rat)) * rAbsDot a b := by
  have hbud : (2 : Rat) * gamma ((1 : Rat) / ({D} : Rat)) ({k1} + {k2} + 2) ≤ ({eps_num} : Rat) / ({eps_den} : Rat) :=
    mul_gamma_le_of_nat 2 {D} ({k1} + {k2} + 2) {eps_num} {eps_den} (by omega) (by omega) (by omega) (by omega)
  exact flSplitK_within_budget M hbud a b

#print axioms float_splitk_within_budget

end {ns}_FloatSplitKCert
"""

