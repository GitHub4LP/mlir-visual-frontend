"""Thin Python I/O client for the machine-checked Lean 4 executable kernel.

All core algebraic simplification, 6-dim composite derivation, and total
incremental edit verification run inside `formal/.lake/build/bin/metamodel-kernel`
(built from `formal/MetaModel.lean`, `formal/KernelCore.lean`, and
`formal/KernelMain.lean` with 0 sorry, 0 warnings).

Any dialect-specific or C++ opaque constraint outside the frozen core algebra
is routed through parameterized `ExtConstraint(tag, deps)` so the formal
metamodel core remains permanently closed.
"""

from __future__ import annotations

import atexit
import json
import os
import subprocess
import threading
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

from .constraints import (
    And,
    Bitwidth,
    BroadcastTail,
    Concat,
    Constraint,
    ContainerEq,
    DynDimCountEq,
    ElemEq,
    ElemKindIn,
    Eq,
    IndexingMap,
    IsStatic,
    KindIn,
    LayoutCompat,
    NumelEq,
    Opaque,
    Or,
    Permute,
    RankCmp,
    RankEq,
    RankReduce,
    ReshapeGroup,
    ShapeCompat,
    ShapeEq,
    Signless,
    SliceShape,
    WidthOrder,
)
from .schema import Effect, GraphImpl, Registry, Schema
from .types import (
    AttrVal,
    ComplexT,
    DynDim,
    ExtT,
    FloatT,
    FnT,
    IndexT,
    IntT,
    NoneT,
    Ranked,
    ShapedT,
    StaticDim,
    TVar,
    TypeTerm,
    Unranked,
)


def _repo_root() -> Path:
    return Path(__file__).resolve().parents[2]


def kernel_binary_path() -> Path:
    env_bin = os.environ.get("METAMODEL_KERNEL_BIN")
    if env_bin:
        return Path(env_bin)
    return _repo_root() / "formal" / ".lake" / "build" / "bin" / "metamodel-kernel"


def kernel_available() -> bool:
    p = kernel_binary_path()
    return p.is_file() and os.access(p, os.X_OK)


class _KernelSession:
    """Persistent `--serve` line-delimited JSON-RPC session to `metamodel-kernel`."""

    def __init__(self) -> None:
        self._lock = threading.Lock()
        self._proc: Optional[subprocess.Popen[str]] = None
        self._bin_path: Optional[Path] = None

    def close(self) -> None:
        proc = self._proc
        self._proc = None
        self._bin_path = None
        if proc is not None:
            try:
                if proc.stdin is not None:
                    proc.stdin.close()
                proc.terminate()
                proc.wait(timeout=2.0)
            except Exception:
                try:
                    proc.kill()
                except Exception:
                    pass

    def _ensure_proc(self, bin_path: Path) -> subprocess.Popen[str]:
        if (
            self._proc is not None
            and self._proc.poll() is None
            and self._bin_path == bin_path
        ):
            return self._proc
        self.close()
        self._proc = subprocess.Popen(
            [str(bin_path), "--serve"],
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            bufsize=1,
        )
        self._bin_path = bin_path
        return self._proc

    def call(self, payload: Dict[str, Any]) -> Dict[str, Any]:
        bin_path = kernel_binary_path()
        if not kernel_available():
            raise FileNotFoundError(
                f"Lean 4 metamodel kernel binary not found at {bin_path}. "
                "Build it with `cd formal && lake build`."
            )
        line_in = json.dumps(payload, separators=(",", ":")) + "\n"
        with self._lock:
            proc = self._ensure_proc(bin_path)
            assert proc.stdin is not None and proc.stdout is not None
            try:
                proc.stdin.write(line_in)
                proc.stdin.flush()
                line_out = proc.stdout.readline()
            except BrokenPipeError:
                self.close()
                proc = self._ensure_proc(bin_path)
                assert proc.stdin is not None and proc.stdout is not None
                proc.stdin.write(line_in)
                proc.stdin.flush()
                line_out = proc.stdout.readline()
            if not line_out:
                err_txt = ""
                if proc.stderr is not None:
                    try:
                        err_txt = proc.stderr.read().strip()
                    except Exception:
                        pass
                self.close()
                raise RuntimeError(
                    f"metamodel-kernel closed stream unexpectedly: {err_txt}"
                )
        resp = json.loads(line_out)
        if not resp.get("ok"):
            raise RuntimeError(f"metamodel-kernel error: {resp.get('error', resp)}")
        return resp


_SESSION = _KernelSession()
atexit.register(_SESSION.close)


def _call_kernel(payload: Dict[str, Any], timeout: float = 15.0) -> Dict[str, Any]:
    del timeout  # persistent session serves in sub-millisecond latency
    return _SESSION.call(payload)


# ---------------------------------------------------------------------------
# Marshaling: Python model/meta types <-> Closed Lean 4 Kernel JSON
# ---------------------------------------------------------------------------

_FLOAT_FMT_WIDTH = {
    "f4E2M1FN": 4,
    "f6E2M3FN": 6,
    "f6E3M2FN": 6,
    "f8E5M2": 8,
    "f8E4M3": 8,
    "f8E4M3FN": 8,
    "f8E5M2FNUZ": 8,
    "f8E4M3FNUZ": 8,
    "f8E4M3B11FNUZ": 8,
    "f8E3M4": 8,
    "f8E8M0FNU": 8,
    "f16": 16,
    "bf16": 16,
    "tf32": 32,
    "f32": 32,
    "f64": 64,
    "f80": 80,
    "f128": 128,
}


def _scalar_to_json(ty: Any) -> Dict[str, Any]:
    if isinstance(ty, IntT):
        sign_map = {"": "signless", "s": "signed", "u": "unsigned"}
        w = int(ty.width) if isinstance(ty.width, int) else 32
        return {"kind": "int", "width": w, "sign": sign_map.get(ty.signedness, "signless")}
    if isinstance(ty, FloatT):
        return {"kind": "float", "width": _FLOAT_FMT_WIDTH.get(ty.fmt, 32)}
    if isinstance(ty, IndexT):
        return {"kind": "index"}
    if isinstance(ty, ComplexT):
        if isinstance(ty.elem, FloatT):
            w = _FLOAT_FMT_WIDTH.get(ty.elem.fmt, 32)
        elif isinstance(ty.elem, IntT) and isinstance(ty.elem.width, int):
            w = int(ty.elem.width)
        else:
            w = 32
        return {"kind": "complex", "width": int(w)}
    if isinstance(ty, NoneT):
        return {"kind": "none"}
    return {"kind": "none"}


def _mlir_ty_to_json(ty: Any) -> Dict[str, Any]:
    if isinstance(ty, (IntT, FloatT, IndexT, ComplexT, NoneT)):
        return {"tag": "scalar", "scalar": _scalar_to_json(ty)}
    if isinstance(ty, ShapedT):
        if isinstance(ty.shape, Unranked):
            shape: Any = "*"
        elif isinstance(ty.shape, Ranked):
            shape = [
                int(d.val) if isinstance(d, StaticDim) else "?"
                for d in ty.shape.dims
            ]
        else:
            shape = "*"
        return {
            "tag": "shaped",
            "container": str(ty.container),
            "shape": shape,
            "elem": _scalar_to_json(ty.elem),
        }
    if isinstance(ty, FnT):
        return {
            "tag": "fn",
            "inputs": [_mlir_ty_to_json(t) for t in ty.inputs],
            "outputs": [_mlir_ty_to_json(t) for t in ty.outputs],
        }
    if isinstance(ty, ExtT):
        return {"tag": "ext", "name": str(ty.name)}
    return {"tag": "ext", "name": str(ty)}


def _term_to_json(term: TypeTerm) -> Dict[str, Any]:
    if isinstance(term, TVar):
        return {"var": term.name}
    return {"concrete": _mlir_ty_to_json(term)}


def _constraint_to_kernel(
    c: Constraint,
) -> Tuple[Optional[Dict[str, Any]], Optional[Dict[str, Any]]]:
    """Return `(core_json, None)` for closed-core primitives, or `(None, ext_json)`
    for dialect/opaque extensions routed through `ExtConstraint`."""
    if isinstance(c, Opaque):
        return (None, {"tag": c.id, "deps": list(c.dep_ports())})
    if isinstance(c, Eq):
        return ({"op": "eq", "a": _term_to_json(c.lhs), "b": _term_to_json(c.rhs)}, None)
    if isinstance(c, KindIn):
        return ({"op": "kindIn", "a": _term_to_json(c.t), "kinds": sorted(c.kinds)}, None)
    if isinstance(c, ElemKindIn):
        return ({"op": "elemKindIn", "a": _term_to_json(c.t), "kinds": sorted(c.kinds)}, None)
    if isinstance(c, ElemEq):
        return ({"op": "elemEq", "a": _term_to_json(c.a), "b": _term_to_json(c.b)}, None)
    if isinstance(c, Bitwidth) and isinstance(c.val, int) and c.op in ("==", "!=", "<", "<=", ">", ">="):
        return ({"op": "bitwidthCmp", "a": _term_to_json(c.t), "cmp": c.op, "n": int(c.val)}, None)
    if isinstance(c, WidthOrder):
        return (
            {"op": "widthOrder", "a": _term_to_json(c.a), "cmp": c.op, "b": _term_to_json(c.b)},
            None,
        )
    if isinstance(c, Signless):
        return ({"op": "signless", "a": _term_to_json(c.t)}, None)
    if isinstance(c, ContainerEq):
        return ({"op": "containerEq", "a": _term_to_json(c.a), "b": _term_to_json(c.b)}, None)
    if isinstance(c, RankEq):
        return ({"op": "rankEq", "a": _term_to_json(c.a), "b": _term_to_json(c.b)}, None)
    if isinstance(c, RankCmp) and isinstance(c.val, int) and c.op in ("==", "!=", "<", "<=", ">", ">="):
        return ({"op": "rankCmp", "a": _term_to_json(c.t), "cmp": c.op, "n": int(c.val)}, None)
    if isinstance(c, ShapeEq):
        return ({"op": "shapeEq", "a": _term_to_json(c.a), "b": _term_to_json(c.b)}, None)
    if isinstance(c, ShapeCompat):
        return ({"op": "shapeCompat", "a": _term_to_json(c.a), "b": _term_to_json(c.b)}, None)
    if isinstance(c, IsStatic):
        return ({"op": "isStatic", "a": _term_to_json(c.t)}, None)
    if isinstance(c, Permute) and isinstance(c.perm, AttrVal) and isinstance(c.perm.value, (list, tuple)):
        return (
            {
                "op": "permute",
                "a": _term_to_json(c.src),
                "b": _term_to_json(c.dst),
                "perm": [int(i) for i in c.perm.value],
            },
            None,
        )
    if isinstance(c, BroadcastTail):
        return (
            {
                "op": "broadcastTail",
                "a": _term_to_json(c.a),
                "b": _term_to_json(c.b),
                "c": _term_to_json(c.out),
            },
            None,
        )
    if isinstance(c, RankReduce):
        return ({"op": "rankReduce", "a": _term_to_json(c.src), "b": _term_to_json(c.dst)}, None)
    if (
        isinstance(c, ReshapeGroup)
        and isinstance(c.reassociation, AttrVal)
        and isinstance(c.reassociation.value, (list, tuple))
    ):
        return (
            {
                "op": "reshapeGroup",
                "a": _term_to_json(c.src),
                "b": _term_to_json(c.dst),
                "groups": [[int(i) for i in g] for g in c.reassociation.value],
            },
            None,
        )
    if isinstance(c, NumelEq):
        return ({"op": "numelEq", "a": _term_to_json(c.a), "b": _term_to_json(c.b)}, None)
    if (
        isinstance(c, SliceShape)
        and isinstance(c.offsets, AttrVal)
        and isinstance(c.sizes, AttrVal)
        and isinstance(c.strides, AttrVal)
    ):
        return (
            {
                "op": "sliceShape",
                "a": _term_to_json(c.src),
                "b": _term_to_json(c.dst),
                "offsets": [None if x is None else int(x) for x in c.offsets.value],
                "sizes": [None if x is None else int(x) for x in c.sizes.value],
                "strides": [None if x is None else int(x) for x in c.strides.value],
            },
            None,
        )
    if isinstance(c, IndexingMap) and isinstance(c.maps_attr, AttrVal):
        raw_maps = c.maps_attr.value
        if isinstance(raw_maps, (list, tuple)) and all(
            isinstance(m, (list, tuple)) for m in raw_maps
        ):
            return (
                {
                    "op": "indexingMap",
                    "maps": [
                        [None if d is None else int(d) for d in m] for m in raw_maps
                    ],
                    "ports": [_term_to_json(p) for p in c.ports],
                },
                None,
            )
    if isinstance(c, LayoutCompat):
        return ({"op": "layoutCompat", "a": _term_to_json(c.a), "b": _term_to_json(c.b)}, None)
    if isinstance(c, And):
        parts = [_constraint_to_kernel(x) for x in c.clauses]
        if all(core is not None for core, _ in parts) and parts:
            acc = parts[0][0]
            for core, _ in parts[1:]:
                acc = {"op": "and", "left": acc, "right": core}
            return (acc, None)
    if isinstance(c, Or):
        parts = [_constraint_to_kernel(x) for x in c.branches]
        if all(core is not None for core, _ in parts) and parts:
            acc = parts[0][0]
            for core, _ in parts[1:]:
                acc = {"op": "or", "left": acc, "right": core}
            return (acc, None)
    # Any dialect-specific constraint outside the frozen core (e.g. Concat, DynDimCountEq)
    # is routed through the closed `ExtConstraint` boundary.
    return (None, {"tag": f"ext:{type(c).__name__}", "deps": sorted(c.free_tvars())})


def _pack_formula(
    constraints: Sequence[Constraint], opaques: Sequence[Opaque] = ()
) -> Dict[str, Any]:
    core: List[Dict[str, Any]] = []
    ext: List[Dict[str, Any]] = []
    for c in constraints:
        cj, ej = _constraint_to_kernel(c)
        if cj is not None:
            core.append(cj)
        if ej is not None:
            ext.append(ej)
    for o in opaques:
        ext.append({"tag": o.id, "deps": list(o.dep_ports())})
    return {"core": core, "ext": ext}


def _effect_to_json(e: Effect) -> Dict[str, Any]:
    kind_map = {"Read": "read", "Write": "write", "Alloc": "alloc", "Free": "free"}
    return {
        "kind": kind_map.get(str(e.kind), str(e.kind).lower()),
        "target": e.target,
    }


def _lookup_schema(registry: Registry | Dict[str, Schema], op_name: str) -> Optional[Schema]:
    if isinstance(registry, Registry):
        return registry.get(op_name).schema if op_name in registry else None
    item = registry.get(op_name)
    if item is None:
        return None
    return item.schema if hasattr(item, "schema") else item


def _attr_domain_to_json(domain: Optional[Tuple[str, Any]]) -> Dict[str, Any]:
    if domain is None:
        return {"kind": "any"}
    dk, sp = domain
    if dk == "enum":
        return {"kind": "enum", "values": [str(x) for x in sorted(sp)]}
    if dk == "int_range" and isinstance(sp, tuple) and len(sp) == 2:
        lo, hi = sp
        return {
            "kind": "int_range",
            "lo": None if lo is None else int(lo),
            "hi": None if hi is None else int(hi),
        }
    if dk == "bool":
        return {"kind": "bool", "allowed": None if sp is None else bool(sp)}
    return {"kind": "any"}


def _region_endpoint_vars(
    endpoint: str, node: Any, schema: Schema, port_map: Dict[str, str]
) -> List[str]:
    parts = endpoint.split(":")
    if len(parts) == 2 and parts[0] in ("in", "out"):
        key = parts[1]
        if parts[0] == "in":
            # Check if `key` names a variadic/optional port group (e.g. `initArgs`)
            for idx, pg in enumerate(schema.inputs):
                if pg.name == key:
                    if pg.arity in ("var", "opt"):
                        return list(node.inputs[idx:])
                    return [node.inputs[idx]] if idx < len(node.inputs) else []
        else:
            for idx, pg in enumerate(schema.outputs):
                if pg.name == key:
                    if pg.arity in ("var", "opt"):
                        return list(node.outputs[idx:])
                    return [node.outputs[idx]] if idx < len(node.outputs) else []
        if key in port_map:
            return [port_map[key]]
        if key.isdigit():
            idx = int(key)
            seq = node.inputs if parts[0] == "in" else node.outputs
            if 0 <= idx < len(seq):
                return [seq[idx]]
        return []
    if len(parts) == 4 and parts[0] == "region" and parts[1].isdigit():
        r_idx = int(parts[1])
        is_slice = parts[3].endswith("+")
        k_str = parts[3][:-1] if is_slice else parts[3]
        if not k_str.isdigit():
            return []
        k_idx = int(k_str)
        if 0 <= r_idx < len(node.regions):
            reg = node.regions[r_idx]
            if not reg.blocks:
                return []
            if parts[2] == "arg":
                entry_blk = reg.blocks[0]
                if is_slice:
                    return list(entry_blk.args[k_idx:])
                return [entry_blk.args[k_idx]] if 0 <= k_idx < len(entry_blk.args) else []
            elif parts[2] == "term":
                term_blk = reg.blocks[-1]
                if term_blk.nodes:
                    term = term_blk.nodes[-1]
                    if is_slice:
                        return list(term.inputs[k_idx:])
                    return [term.inputs[k_idx]] if 0 <= k_idx < len(term.inputs) else []
    return []


def _sym_table_to_json(sym_table: Optional[Any]) -> List[Dict[str, Any]]:
    if sym_table is None:
        return []
    entries: List[Dict[str, Any]] = []
    raw_items = sym_table.values() if isinstance(sym_table, dict) else sym_table
    for item in raw_items:
        if isinstance(item, dict):
            entries.append(item)
            continue
        # Support `symbols.SymInfo` or similar dataclass
        name = getattr(item, "name", None)
        vis = getattr(item, "visibility", "public")
        sig = getattr(item, "sig", None)
        if name is not None and isinstance(sig, FnT):
            entries.append(
                {
                    "name": str(name),
                    "visibility": str(vis),
                    "inTypes": [_mlir_ty_to_json(t) for t in sig.inputs],
                    "outTypes": [_mlir_ty_to_json(t) for t in sig.outputs],
                }
            )
    return entries


def _graph_to_kernel_json(
    graph: GraphImpl,
    registry: Registry | Dict[str, Schema],
    *,
    lift_attrs: Optional[Dict[Tuple[str, str], str]] = None,
    sym_table: Optional[Any] = None,
    cross_table_syms: bool = False,
) -> Dict[str, Any]:
    nodes_json: List[Dict[str, Any]] = []
    edges_json: List[List[str]] = []
    local_ports: List[str] = []
    defined: set[str] = set(graph.inputs)
    lift_map = lift_attrs or {}

    for blk in graph.body.blocks:
        defined.update(blk.args)
    for node in graph.all_nodes():
        for reg in node.regions:
            for blk in reg.blocks:
                defined.update(blk.args)

    for node in graph.all_nodes():
        schema = _lookup_schema(registry, node.op)
        if schema is None:
            nodes_json.append(
                {
                    "id": node.id,
                    "constraints": [],
                    "ext": [{"tag": f"unknown_op:{node.op}", "deps": []}],
                    "captures": [],
                    "freeSyms": [],
                    "effects": [],
                    "mayUb": False,
                    "regionFlows": [],
                    "liftedAttrs": [],
                    "symUses": [],
                }
            )
            for v in node.outputs:
                defined.add(v)
            continue

        # Map schema port names -> actual SSA value names bound on this node
        port_map: Dict[str, str] = {}
        for pg, ssa in zip(schema.inputs, node.inputs):
            port_map[pg.name] = ssa
        for pg, ssa in zip(schema.outputs, node.outputs):
            port_map[pg.name] = ssa
        for pg in list(schema.inputs) + list(schema.outputs):
            port_map.setdefault(pg.name, f"{node.id}.{pg.name}")

        formula = _pack_formula(schema.constraints, schema.traits.opaque)

        def _rename_term(t: Dict[str, Any]) -> Dict[str, Any]:
            if "var" in t and t["var"] in port_map:
                return {"var": port_map[t["var"]]}
            return t

        def _rename_c(cj: Dict[str, Any]) -> Dict[str, Any]:
            out = dict(cj)
            for k in ("a", "b", "c"):
                if k in out and isinstance(out[k], dict):
                    out[k] = _rename_term(out[k])
            if "ports" in out:
                out["ports"] = [_rename_term(p) for p in out["ports"]]
            for k in ("left", "right"):
                if k in out and isinstance(out[k], dict):
                    out[k] = _rename_c(out[k])
            return out

        renamed_core = [_rename_c(c) for c in formula["core"]]
        renamed_ext = [
            {
                "tag": e["tag"],
                "deps": [port_map.get(d, d) for d in e["deps"]],
            }
            for e in formula["ext"]
        ]

        # Dim 3: RegionFlow edges coupling parent ports <-> region block args & terminators
        rflows_json: List[Dict[str, Any]] = []
        for rf in schema.structure.flows:
            svs = _region_endpoint_vars(rf.src, node, schema, port_map)
            dvs = _region_endpoint_vars(rf.dst, node, schema, port_map)
            for sv, dv in zip(svs, dvs):
                rflows_json.append(
                    {"src": sv, "dst": dv, "compat": (rf.compat == "shape_compat")}
                )

        # Dim 2: Lifted semantic Properties (discardable metadata is strictly ignored)
        lifted_json: List[Dict[str, Any]] = []
        attr_by_name = {a.name: a for a in schema.attrs}
        for (nid, aname), pub_name in lift_map.items():
            if nid == node.id and aname in attr_by_name:
                lifted_json.append(
                    {
                        "name": pub_name,
                        "domain": _attr_domain_to_json(attr_by_name[aname].domain),
                    }
                )

        # Dim 4: Symbol user references -> call-site signature back-propagation
        sym_uses_json: List[Dict[str, Any]] = []
        props = node.prop_dict()
        for srole in schema.symbols:
            if srole.kind.lower() == "user" and srole.ref_attr and srole.ref_attr in props:
                ref_val = props[srole.ref_attr]
                ref_name = ref_val.value if isinstance(ref_val, AttrVal) else str(ref_val)
                ref_name = str(ref_name).lstrip("@")
                sym_uses_json.append(
                    {
                        "symName": ref_name,
                        "crossTable": bool(cross_table_syms),
                        "argPorts": list(node.inputs),
                        "resPorts": list(node.outputs),
                    }
                )

        captures = [v for v in node.inputs if v not in defined]
        effs = []
        for eff in schema.effects.effects:
            tgt = port_map.get(eff.target, eff.target) if eff.target else None
            effs.append(_effect_to_json(Effect(eff.kind, eff.resource, tgt)))
            if eff.kind == "Alloc" and tgt is not None:
                local_ports.append(tgt)
        for v in node.outputs:
            defined.add(v)

        nodes_json.append(
            {
                "id": node.id,
                "constraints": renamed_core,
                "ext": renamed_ext,
                "captures": captures,
                "freeSyms": [],
                "effects": effs,
                "mayUb": bool(schema.effects.may_ub),
                "regionFlows": rflows_json,
                "liftedAttrs": lifted_json,
                "symUses": sym_uses_json,
            }
        )

    return {
        "inputs": list(graph.inputs),
        "outputs": list(graph.outputs),
        "nodes": nodes_json,
        "edges": edges_json,
        "localPorts": sorted(set(local_ports)),
        "regionFlows": [],
        "symTable": _sym_table_to_json(sym_table),
    }


# ---------------------------------------------------------------------------
# Public Kernel Entrypoints (Executed inside Machine-Checked Lean 4 Binary)
# ---------------------------------------------------------------------------

def kernel_simplify(
    constraints: Sequence[Constraint], opaques: Sequence[Opaque] = ()
) -> Dict[str, Any]:
    """Run the machine-checked `KernelCore.simplifyFormula` in Lean 4."""
    resp = _call_kernel(
        {"cmd": "simplify", "formula": _pack_formula(constraints, opaques)}
    )
    return resp["result"]


def kernel_project_schema(
    constraints: Sequence[Constraint],
    ports: Sequence[str],
    opaques: Sequence[Opaque] = (),
) -> Dict[str, Any]:
    """Run machine-checked `simplifyFormula` + `projectPortLattice` +
    `projectWidthLtPairs` in Lean 4 over ANY native or composite Schema."""
    return _call_kernel(
        {
            "cmd": "project_schema",
            "formula": _pack_formula(constraints, opaques),
            "ports": list(ports),
        }
    )


def kernel_derive_composite(
    graph: GraphImpl,
    registry: Registry | Dict[str, Schema],
    *,
    lift_attrs: Optional[Dict[Tuple[str, str], str]] = None,
    sym_table: Optional[Any] = None,
    cross_table_syms: bool = False,
) -> Dict[str, Any]:
    """Run the machine-checked 6-dim `KernelCore.deriveComposite` in Lean 4."""
    resp = _call_kernel(
        {
            "cmd": "derive",
            "graph": _graph_to_kernel_json(
                graph,
                registry,
                lift_attrs=lift_attrs,
                sym_table=sym_table,
                cross_table_syms=cross_table_syms,
            ),
        }
    )
    return resp["schema"]


def kernel_derive_nested(
    sub_graph: GraphImpl,
    outer_graph: GraphImpl,
    registry: Registry | Dict[str, Schema],
    call_id: str,
    bindings: Sequence[Tuple[str, str]],
) -> Dict[str, Any]:
    """Derive a composite Op inside Lean 4, re-instantiate it via `schemaAsNodeInst`
    as an isomorphic node in `outer_graph`, and derive the outer composite Op."""
    return _call_kernel(
        {
            "cmd": "derive_nested",
            "subGraph": _graph_to_kernel_json(sub_graph, registry),
            "outerGraph": _graph_to_kernel_json(outer_graph, registry),
            "callId": call_id,
            "bindings": [[a, b] for a, b in bindings],
        }
    )


def kernel_bind_ports(
    groups: Sequence[Tuple[str, str]],
    segs: Sequence[int],
    actuals: Sequence[str],
) -> Dict[str, Any]:
    """Run machine-checked `CrossDim.bindPortGroups` (Attr -> Ports) in Lean 4."""
    return _call_kernel(
        {
            "cmd": "bind_ports",
            "groups": [{"name": n, "arity": a} for n, a in groups],
            "segs": [int(s) for s in segs],
            "actuals": list(actuals),
        }
    )


def kernel_check_dominance(
    kind: str,
    num_blocks: int,
    entry: int,
    succs: Sequence[Sequence[int]],
    doms: Sequence[Sequence[int]],
    uses: Sequence[Tuple[str, int, int]],
) -> bool:
    """Run machine-checked `CrossDim.checkRegionDominance` in Lean 4."""
    resp = _call_kernel(
        {
            "cmd": "check_dominance",
            "kind": kind,
            "numBlocks": int(num_blocks),
            "entry": int(entry),
            "succs": [[int(w) for w in row] for row in succs],
            "doms": [[int(d) for d in row] for row in doms],
            "uses": [
                {"val": v, "defBlock": int(db), "useBlock": int(ub)}
                for v, db, ub in uses
            ],
        }
    )
    return bool(resp["valid"])


def kernel_edit_incremental(
    ops: Dict[str, GraphImpl],
    registry: Registry | Dict[str, Schema],
    edit: Dict[str, Any],
) -> Dict[str, Any]:
    """Run the machine-checked `KernelCore.applyEdit` + `verifyIncremental` in Lean 4."""
    ops_json = [
        {"name": name, "graph": _graph_to_kernel_json(g, registry)}
        for name, g in ops.items()
    ]
    return _call_kernel({"cmd": "edit_incremental", "ops": ops_json, "edit": edit})
