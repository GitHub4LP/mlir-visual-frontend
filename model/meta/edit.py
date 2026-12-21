"""Total edit algebra with typed holes & Merkle-fingerprinted incremental workspace (spec/edit.md).

Provides the frontend editing layer over `model/meta` (`Op = <Schema, Impl>`):
  - First-class `edit.hole` op (unwired ports are explicit typed holes so every partial graph has a Schema).
  - 7 total edit operations: `insert_node`, `delete_node`, `rewire`, `disconnect`, `fill_hole`,
    `set_prop`, `set_op` — delete never fails (broken uses become fresh typed holes).
  - `hole_candidates`: computes dominating, type-compatible SSA value candidates for any hole using
    the exact same `dominance` + `simplify` constraints as full derivation.
  - `IncrementalWorkspace`: Merkle-keyed memoization with canonical schema fingerprint backdating
    (L21: incremental derivation == full cold derivation, skipping dependent re-derivation when
    a callee's canonical 6-dim Schema fingerprint is unchanged).
"""
from __future__ import annotations

import hashlib
import json
from dataclasses import dataclass, replace
from typing import Any, Dict, List, Mapping, Optional, Sequence, Set, Tuple

from .check import check_instance
from .derive import derive_composite
from .dominance import compute_dominators, dominates
from .ir_bridge import (
    Diagnostic,
    FuncDef,
    ModuleIR,
    VerifyResult,
    emit_func_mlir,
    emit_module_mlir,
    verify_mlir_with_diagnostics,
    verify_module_ir,
)
from .schema import (
    Block,
    Effect,
    EffectsSpec,
    GraphImpl,
    Node,
    Op,
    PortGroup,
    PrimitiveImpl,
    Region,
    Registry,
    Schema,
    StructureSpec,
    TraitsSpec,
)
from .simplify import UnsatError
from .types import AttrVar, TVar


EDIT_HOLE_OP = "edit.hole"


def make_hole_op() -> Op:
    """First-class typed hole op: zero inputs, one unconstrained polymorphic output."""
    schema = Schema(
        name=EDIT_HOLE_OP,
        inputs=(),
        outputs=(PortGroup("out", "one"),),
        attrs=(),
        constraints=(),
        structure=StructureSpec(isolated_from_above=True),
        effects=EffectsSpec(),
        traits=TraitsSpec(derived=frozenset({"Pure", "Speculatable", "IsolatedFromAbove", "OneResult"})),
    )
    return Op(schema=schema, impl=PrimitiveImpl("edit", "hole"))


def ensure_hole_registered(registry: Registry) -> None:
    if EDIT_HOLE_OP not in registry:
        registry.register(make_hole_op())


# ---------------------------------------------------------------------------
# Helpers over GraphImpl (immutable structural rewrites)
# ---------------------------------------------------------------------------

def _all_value_names(graph: GraphImpl) -> Set[str]:
    names: Set[str] = set(graph.inputs) | set(graph.outputs)

    def walk(reg: Region) -> None:
        for blk in reg.blocks:
            names.update(blk.args)
            for n in blk.nodes:
                names.update(n.inputs)
                names.update(n.outputs)
                for sr in n.regions:
                    walk(sr)

    walk(graph.body)
    return names


def _all_node_ids(graph: GraphImpl) -> Set[str]:
    return {n.id for n in graph.all_nodes()}


def _fresh_name(existing: Set[str], prefix: str) -> str:
    idx = 0
    while f"{prefix}{idx}" in existing:
        idx += 1
    nm = f"{prefix}{idx}"
    existing.add(nm)
    return nm


def _map_region_nodes(reg: Region, fn) -> Region:
    new_blocks: List[Block] = []
    for blk in reg.blocks:
        new_nodes: List[Node] = []
        for n in blk.nodes:
            sub_regs = tuple(_map_region_nodes(sr, fn) for sr in n.regions)
            n2 = replace(n, regions=sub_regs)
            res = fn(blk.name, n2)
            if isinstance(res, list):
                new_nodes.extend(res)
            elif res is not None:
                new_nodes.append(res)
        new_blocks.append(Block(blk.name, blk.args, tuple(new_nodes)))
    return Region(tuple(new_blocks), kind=reg.kind)


def _replace_value_uses(graph: GraphImpl, old_val: str, new_val: str) -> GraphImpl:
    def rewrite_node(_bname: str, n: Node) -> Node:
        if old_val in n.inputs:
            return replace(n, inputs=tuple(new_val if x == old_val else x for x in n.inputs))
        return n

    new_body = _map_region_nodes(graph.body, rewrite_node)
    new_outs = tuple(new_val if o == old_val else o for o in graph.outputs)
    return GraphImpl(graph.inputs, new_outs, new_body)


# ---------------------------------------------------------------------------
# 7 Total Edit Operations (spec/edit.md §1)
# ---------------------------------------------------------------------------

def _insert_into_region(
    reg: Region,
    node: Node,
    block_name: Optional[str],
    position: Optional[int],
) -> Region:
    if not reg.blocks:
        raise ValueError("Target region has no blocks")
    target = block_name or reg.blocks[0].name
    new_blocks: List[Block] = []
    inserted = False
    for blk in reg.blocks:
        if blk.name == target:
            ns = list(blk.nodes)
            idx = len(ns) if position is None else max(0, min(position, len(ns)))
            ns.insert(idx, node)
            new_blocks.append(Block(blk.name, blk.args, tuple(ns)))
            inserted = True
        else:
            new_blocks.append(blk)
    if not inserted:
        raise ValueError(f"Unknown block {target!r}")
    return Region(tuple(new_blocks), kind=reg.kind)


def insert_node(
    graph: GraphImpl,
    node: Node,
    block_name: Optional[str] = None,
    position: Optional[int] = None,
    parent_node_id: Optional[str] = None,
    region_index: int = 0,
) -> GraphImpl:
    """Insert `node` into top-level `block_name` or into nested region `parent_node_id.regions[region_index]`."""
    if parent_node_id is None:
        new_body = _insert_into_region(graph.body, node, block_name, position)
        return GraphImpl(graph.inputs, graph.outputs, new_body)

    found = [False]

    def rewrite_parent(_bname: str, n: Node) -> Node:
        if n.id != parent_node_id:
            return n
        if region_index < 0 or region_index >= len(n.regions):
            raise IndexError(f"Node {parent_node_id} has {len(n.regions)} regions, got index {region_index}")
        found[0] = True
        regs = list(n.regions)
        regs[region_index] = _insert_into_region(regs[region_index], node, block_name, position)
        return replace(n, regions=tuple(regs))

    new_body = _map_region_nodes(graph.body, rewrite_parent)
    if not found[0]:
        raise KeyError(f"Parent node {parent_node_id!r} not found")
    return GraphImpl(graph.inputs, graph.outputs, new_body)


def delete_node(graph: GraphImpl, node_id: str) -> Tuple[GraphImpl, Tuple[str, ...]]:
    """Total delete: removes `node_id` and replaces every output still used with a fresh `edit.hole`.

    Returns `(new_graph, created_hole_ids)`.
    """
    existing_vals = _all_value_names(graph)
    existing_ids = _all_node_ids(graph)
    created_holes: List[str] = []

    def replace_fn(_bname: str, n: Node):
        if n.id != node_id:
            return n
        holes: List[Node] = []
        for out_v in n.outputs:
            hid = _fresh_name(existing_ids, "hole_")
            created_holes.append(hid)
            holes.append(Node(hid, EDIT_HOLE_OP, (), (out_v,)))
        return holes

    new_body = _map_region_nodes(graph.body, replace_fn)
    return GraphImpl(graph.inputs, graph.outputs, new_body), tuple(created_holes)


def rewire(graph: GraphImpl, node_id: str, input_index: int, new_value: str) -> GraphImpl:
    """Rewire operand `input_index` of `node_id` to `new_value`."""
    def fn(_bname: str, n: Node) -> Node:
        if n.id != node_id:
            return n
        if input_index < 0 or input_index >= len(n.inputs):
            raise IndexError(f"Node {node_id} has {len(n.inputs)} inputs, got index {input_index}")
        ins = list(n.inputs)
        ins[input_index] = new_value
        return replace(n, inputs=tuple(ins))

    return GraphImpl(graph.inputs, graph.outputs, _map_region_nodes(graph.body, fn))


def disconnect(graph: GraphImpl, node_id: str, input_index: int) -> Tuple[GraphImpl, str]:
    """Disconnect operand `input_index` of `node_id` by wiring it to a fresh `edit.hole` placed right before it.

    Returns `(new_graph, hole_node_id)`.
    """
    existing_vals = _all_value_names(graph)
    existing_ids = _all_node_ids(graph)
    hid = _fresh_name(existing_ids, "hole_")
    hval = _fresh_name(existing_vals, "hval_")

    def fn(_bname: str, n: Node):
        if n.id != node_id:
            return n
        if input_index < 0 or input_index >= len(n.inputs):
            raise IndexError(f"Node {node_id} has {len(n.inputs)} inputs, got index {input_index}")
        ins = list(n.inputs)
        ins[input_index] = hval
        hole = Node(hid, EDIT_HOLE_OP, (), (hval,))
        return [hole, replace(n, inputs=tuple(ins))]

    return GraphImpl(graph.inputs, graph.outputs, _map_region_nodes(graph.body, fn)), hid


def fill_hole(graph: GraphImpl, hole_node_id: str, value: str) -> GraphImpl:
    """Fill `edit.hole` node `hole_node_id` with an existing SSA `value` and remove the hole node."""
    hole_val: Optional[str] = None
    for n in graph.all_nodes():
        if n.id == hole_node_id:
            if n.op != EDIT_HOLE_OP:
                raise ValueError(f"Node {hole_node_id} is {n.op!r}, not {EDIT_HOLE_OP!r}")
            hole_val = n.outputs[0]
            break
    if hole_val is None:
        raise KeyError(f"Hole node {hole_node_id!r} not found")

    def drop_hole(_bname: str, n: Node):
        return None if n.id == hole_node_id else n

    g_no_hole = GraphImpl(graph.inputs, graph.outputs, _map_region_nodes(graph.body, drop_hole))
    return _replace_value_uses(g_no_hole, hole_val, value)


def set_prop(graph: GraphImpl, node_id: str, prop_name: str, value: Any) -> GraphImpl:
    """Set or update semantic property `prop_name` on `node_id`."""
    def fn(_bname: str, n: Node) -> Node:
        if n.id != node_id:
            return n
        pd = n.prop_dict()
        pd[prop_name] = value
        return Node(n.id, n.op, n.inputs, n.outputs, props=pd, metadata=n.metadata, regions=n.regions, successors=n.successors)

    return GraphImpl(graph.inputs, graph.outputs, _map_region_nodes(graph.body, fn))


def set_op(graph: GraphImpl, node_id: str, new_op: str) -> GraphImpl:
    """Change the operation name of `node_id` to `new_op`."""
    def fn(_bname: str, n: Node) -> Node:
        if n.id != node_id:
            return n
        return replace(n, op=new_op)

    return GraphImpl(graph.inputs, graph.outputs, _map_region_nodes(graph.body, fn))


# ---------------------------------------------------------------------------
# Hole Completion Query (dominating + constraint-satisfiable candidates)
# ---------------------------------------------------------------------------

def _locate_hole_chain(
    reg: Region,
    hole_node_id: str,
    host_node: Optional[Node] = None,
) -> Optional[List[Tuple[Region, Optional[Node], str, int, str]]]:
    """Return outermost->innermost chain of `(region, host_node, block_name, node_pos, hole_val)`."""
    for blk in reg.blocks:
        for idx, n in enumerate(blk.nodes):
            if n.id == hole_node_id and n.op == EDIT_HOLE_OP:
                return [(reg, host_node, blk.name, idx, n.outputs[0])]
            for sr in n.regions:
                sub = _locate_hole_chain(sr, hole_node_id, host_node=n)
                if sub is not None:
                    return [(reg, host_node, blk.name, idx, sub[-1][4])] + sub
    return None


def hole_candidates(
    graph: GraphImpl,
    hole_node_id: str,
    registry: Registry,
    name: str = "__completion__",
) -> Tuple[str, ...]:
    """Return all SSA values in `graph` (including enclosing non-isolated regions) that dominate the hole
    and keep the graph satisfiable when filled."""
    ensure_hole_registered(registry)
    chain = _locate_hole_chain(graph.body, hole_node_id, host_node=None)
    if not chain:
        return ()

    hole_val = chain[-1][4]
    visible: List[str] = []
    seen_vals: Set[str] = set()

    def add_val(v: str) -> None:
        if v != hole_val and v not in seen_vals:
            seen_vals.add(v)
            visible.append(v)

    # Walk innermost -> outermost, stopping at any IsolatedFromAbove boundary
    reached_top = True
    for reg, host_node, target_blk, target_pos, _ in reversed(chain):
        doms = compute_dominators(reg)
        for blk in reg.blocks:
            if not dominates(doms, blk.name, target_blk):
                continue
            for a in blk.args:
                add_val(a)
            for idx, n in enumerate(blk.nodes):
                if blk.name == target_blk and idx >= target_pos:
                    break
                if n.op == EDIT_HOLE_OP:
                    continue
                for o in n.outputs:
                    add_val(o)
        if host_node is not None:
            isolated = False
            if host_node.op in registry:
                isolated = registry.get(host_node.op).schema.structure.isolated_from_above
            if isolated:
                reached_top = False
                break

    if reached_top:
        for inp in graph.inputs:
            add_val(inp)

    ok_cands: List[str] = []
    for cand in visible:
        try:
            g_filled = fill_hole(graph, hole_node_id, cand)
            derive_composite(name, g_filled, registry)
            ok_cands.append(cand)
        except (UnsatError, ValueError):
            continue
    return tuple(ok_cands)


# ---------------------------------------------------------------------------
# Canonical Schema Fingerprint & Merkle Incremental Workspace (L21)
# ---------------------------------------------------------------------------

def schema_fingerprint(schema: Schema) -> str:
    """Alpha-canonical, presentation-independent SHA-256 fingerprint of a 6-dim Schema (L21 backdating).

    Positionally renames input/output port groups (`__in_0`, `__out_0`, ...), lifted attrs (`__a_0`, ...),
    and any residual existential type variables (`__ex_0`, ...) before hashing so dead-code edits or
    alpha-equivalent port renamings produce the exact same fingerprint and early-cutoff dependents.
    """
    tmap: Dict[str, TVar] = {}
    name_map: Dict[str, str] = {}
    for idx, p in enumerate(schema.inputs):
        cname = f"__in_{idx}"
        tmap[p.name] = TVar(cname)
        name_map[p.name] = cname
    for idx, p in enumerate(schema.outputs):
        cname = f"__out_{idx}"
        tmap[p.name] = TVar(cname)
        name_map[p.name] = cname

    amap: Dict[str, AttrVar] = {}
    aname_map: Dict[str, str] = {}
    for idx, a in enumerate(schema.attrs):
        anm = f"__a_{idx}"
        amap[a.name] = AttrVar(anm)
        aname_map[a.name] = anm

    # Collect any residual existential type vars in deterministic order
    ex_vars: List[str] = []
    for c in schema.constraints:
        for tv in sorted(c.free_tvars()):
            if tv not in tmap and tv not in ex_vars:
                ex_vars.append(tv)
    for idx, tv in enumerate(ex_vars):
        cname = f"__ex_{idx}"
        tmap[tv] = TVar(cname)
        name_map[tv] = cname

    c_inputs = tuple(replace(p, name=name_map[p.name]) for p in schema.inputs)
    c_outputs = tuple(replace(p, name=name_map[p.name]) for p in schema.outputs)
    c_attrs = tuple(
        replace(a, name=aname_map[a.name])
        for a in schema.attrs
    )
    c_constraints = tuple(c.subst(tmap, amap) for c in schema.constraints)
    c_effects = replace(
        schema.effects,
        effects=tuple(
            Effect(e.kind, e.resource, name_map.get(e.target, e.target) if e.target is not None else None)
            for e in schema.effects.effects
        ),
    )
    c_opaques = tuple(c.subst(tmap, amap) for c in schema.traits.opaque)
    c_traits = replace(
        schema.traits,
        opaque=c_opaques,  # type: ignore[arg-type]
    )
    canon = Schema(
        name="__canon__",
        inputs=c_inputs,
        outputs=c_outputs,
        attrs=c_attrs,
        constraints=c_constraints,
        structure=schema.structure,
        symbols=schema.symbols,
        effects=c_effects,
        traits=c_traits,
    )
    payload = canon.to_dict()
    payload.pop("name", None)
    # Canonicalize constraint & opaque ordering so permutation-equivalent schemas match
    payload["constraints"] = sorted(
        payload["constraints"],
        key=lambda d: json.dumps(d, sort_keys=True, separators=(",", ":")),
    )
    payload["traits"]["opaque"] = sorted(
        payload["traits"]["opaque"],
        key=lambda d: json.dumps(d, sort_keys=True, separators=(",", ":")),
    )
    blob = json.dumps(payload, sort_keys=True, separators=(",", ":"))
    return hashlib.sha256(blob.encode("utf-8")).hexdigest()


def _graph_canonical_blob(graph: GraphImpl, lift_attrs: Mapping[Tuple[str, str], str]) -> str:
    def ser_node(n: Node) -> dict[str, Any]:
        return {
            "id": n.id,
            "op": n.op,
            "inputs": list(n.inputs),
            "outputs": list(n.outputs),
            "props": [[k, repr(v)] for k, v in n.props],
            "successors": list(n.successors),
            "regions": [ser_reg(r) for r in n.regions],
        }

    def ser_reg(r: Region) -> dict[str, Any]:
        return {
            "kind": r.kind,
            "blocks": [
                {"name": b.name, "args": list(b.args), "nodes": [ser_node(n) for n in b.nodes]}
                for b in r.blocks
            ],
        }

    obj = {
        "inputs": list(graph.inputs),
        "outputs": list(graph.outputs),
        "body": ser_reg(graph.body),
        "lift": sorted([[k[0], k[1], v] for k, v in lift_attrs.items()]),
    }
    return json.dumps(obj, sort_keys=True, separators=(",", ":"))


@dataclass
class _DefEntry:
    name: str
    graph: GraphImpl
    lift_attrs: Dict[Tuple[str, str], str]
    merkle_key: Optional[str] = None
    op: Optional[Op] = None
    fingerprint: Optional[str] = None


class IncrementalWorkspace:
    """Merkle-keyed incremental derivation workspace with fingerprint early-cutoff (spec/edit.md §2 L21).

    Guarantee: for every sequence of edits, `ws.derive(name)` returns a Schema strictly equal
    to cold full derivation (`ws.derive_cold(name)`), while avoiding redundant re-derivation
    of dependent composite ops whenever a callee's canonical Schema fingerprint is unchanged.
    """

    def __init__(self, base_registry: Registry) -> None:
        self._base = base_registry
        ensure_hole_registered(self._base)
        self._defs: Dict[str, _DefEntry] = {}
        self.recompute_count: int = 0
        self.cache_hits: int = 0
        self.early_cutoffs: int = 0

    def define(
        self,
        name: str,
        graph: GraphImpl,
        lift_attrs: Optional[Mapping[Tuple[str, str], str]] = None,
    ) -> None:
        prev = self._defs.get(name)
        la = dict(lift_attrs or {})
        if prev is None:
            self._defs[name] = _DefEntry(name=name, graph=graph, lift_attrs=la)
        else:
            prev.graph = graph
            prev.lift_attrs = la

    def get_graph(self, name: str) -> GraphImpl:
        return self._defs[name].graph

    def _callees_of(self, graph: GraphImpl) -> Tuple[str, ...]:
        return tuple(sorted({n.op for n in graph.all_nodes() if n.op in self._defs}))

    def _effective_registry(self, resolved: Mapping[str, Op]) -> Registry:
        reg = Registry()
        for nm in self._base.names():
            reg.register(self._base.get(nm))
        for op in resolved.values():
            reg.register(op)
        return reg

    def derive(self, name: str, _visiting: Optional[Set[str]] = None) -> Op:
        """Incrementally derive `name` using Merkle keys + callee fingerprint early-cutoff."""
        if name not in self._defs:
            return self._base.get(name)
        vis = _visiting if _visiting is not None else set()
        if name in vis:
            raise ValueError(f"Cyclic composite definition involving {name!r}")
        vis.add(name)

        ent = self._defs[name]
        callees = self._callees_of(ent.graph)
        resolved: Dict[str, Op] = {}
        callee_fps: List[Tuple[str, str]] = []
        for c in callees:
            cop = self.derive(c, vis)
            resolved[c] = cop
            callee_fps.append((c, self._defs[c].fingerprint or schema_fingerprint(cop.schema)))
        vis.remove(name)

        body_blob = _graph_canonical_blob(ent.graph, ent.lift_attrs)
        key_src = json.dumps({"name": name, "body": body_blob, "callees": callee_fps}, sort_keys=True)
        mkey = hashlib.sha256(key_src.encode("utf-8")).hexdigest()

        if ent.merkle_key == mkey and ent.op is not None:
            self.cache_hits += 1
            return ent.op

        old_fp = ent.fingerprint
        reg = self._effective_registry(resolved)
        op = derive_composite(name, ent.graph, reg, lift_attrs=ent.lift_attrs)
        new_fp = schema_fingerprint(op.schema)
        if old_fp is not None and new_fp == old_fp:
            self.early_cutoffs += 1
        ent.merkle_key = mkey
        ent.op = op
        ent.fingerprint = new_fp
        self.recompute_count += 1
        return op

    def derive_cold(self, name: str) -> Op:
        """Cold full re-derivation with zero caching (ground-truth oracle for L21 equivalence)."""
        callees = self._callees_of(self._defs[name].graph)
        resolved: Dict[str, Op] = {c: self.derive_cold(c) for c in callees}
        reg = self._effective_registry(resolved)
        ent = self._defs[name]
        return derive_composite(name, ent.graph, reg, lift_attrs=ent.lift_attrs)


# ---------------------------------------------------------------------------
# ModuleIR-level L45 Incremental Isolated-Unit Verifier (spec/edit.md §2 L45)
# ---------------------------------------------------------------------------

_SYM_REF_ATTRS = ("callee", "value", "name")


def _referenced_symbols(func: FuncDef) -> Tuple[str, ...]:
    if func.graph is None:
        return ()
    refs: Set[str] = set()
    for n in func.graph.all_nodes():
        pd = n.prop_dict()
        for k in _SYM_REF_ATTRS:
            v = pd.get(k)
            if isinstance(v, str) and v:
                sym = v.lstrip("@")
                if "::" in sym:
                    sym = sym.split("::", 1)[0]
                if sym:
                    refs.add(sym)
    return tuple(sorted(refs))


def _decl_stub(func: FuncDef) -> FuncDef:
    """Private external declaration stub capturing a function's symbol signature fingerprint."""
    return FuncDef(
        name=func.name,
        graph=None,
        in_types=func.in_types,
        out_types=func.out_types,
        value_types=(),
        visibility="private",
    )


def _func_sig_fingerprint(func: FuncDef) -> str:
    obj = {
        "name": func.name,
        "visibility": func.visibility,
        "is_decl": func.is_declaration,
        "in_types": list(func.in_types),
        "out_types": list(func.out_types),
    }
    return hashlib.sha256(json.dumps(obj, sort_keys=True).encode("utf-8")).hexdigest()


@dataclass
class _UnitCache:
    unit_key: str
    result: VerifyResult


class IncrementalModuleVerifier:
    """Isolated-unit incremental MLIR verifier with L45 invalidation (`dirty ∪ signature-changed callers`).

    For any sequence of function edits (`update_func`, `remove_func`), `verify_incremental()` verifies
    only isolated units whose body or referenced callee declarations changed, and matches whole-module
    `verify_module_ir(module)` validity (`ok` equivalence).
    """

    def __init__(self, module: Optional[ModuleIR] = None) -> None:
        self._funcs: Dict[str, FuncDef] = {}
        self._sym_name: Optional[str] = module.sym_name if module is not None else None
        self._cache: Dict[str, _UnitCache] = {}
        self._sig_fps: Dict[str, str] = {}
        self.total_reverified: int = 0
        self.total_cache_hits: int = 0
        self.last_reverified: Tuple[str, ...] = ()
        self.last_cached: Tuple[str, ...] = ()
        if module is not None:
            for f in module.funcs:
                self._funcs[f.name] = f
                self._sig_fps[f.name] = _func_sig_fingerprint(f)

    def module(self) -> ModuleIR:
        return ModuleIR(funcs=tuple(self._funcs.values()), sym_name=self._sym_name)

    def update_func(self, func: FuncDef) -> Set[str]:
        """Insert or update `func`; returns the L45 invalidated unit names."""
        old_sig = self._sig_fps.get(func.name)
        new_sig = _func_sig_fingerprint(func)
        self._funcs[func.name] = func
        self._sig_fps[func.name] = new_sig

        invalidated: Set[str] = {func.name}
        self._cache.pop(func.name, None)
        if old_sig != new_sig:
            for fname, fdef in self._funcs.items():
                if fname != func.name and func.name in _referenced_symbols(fdef):
                    invalidated.add(fname)
                    self._cache.pop(fname, None)
        return invalidated

    def remove_func(self, name: str) -> Set[str]:
        """Remove `name` from the module; returns invalidated dependent unit names."""
        self._funcs.pop(name, None)
        self._sig_fps.pop(name, None)
        self._cache.pop(name, None)
        invalidated: Set[str] = set()
        for fname, fdef in self._funcs.items():
            if name in _referenced_symbols(fdef):
                invalidated.add(fname)
                self._cache.pop(fname, None)
        return invalidated

    def _isolated_unit_mlir(self, func: FuncDef) -> str:
        refs = _referenced_symbols(func)
        stubs: List[FuncDef] = []
        for sym in refs:
            if sym == func.name:
                continue
            target = self._funcs.get(sym)
            if target is not None:
                stubs.append(_decl_stub(target))
        unit_mod = ModuleIR(funcs=tuple(stubs) + (func,), sym_name=self._sym_name)
        return emit_module_mlir(unit_mod, emit_locs=True)

    def verify_incremental(self) -> VerifyResult:
        """Incrementally verify all units, reusing cached isolated-unit results when keys match."""
        reverified: List[str] = []
        cached: List[str] = []
        all_diags: List[Diagnostic] = []
        all_ok = True

        for fname, fdef in self._funcs.items():
            mlir_src = self._isolated_unit_mlir(fdef)
            ukey = hashlib.sha256(mlir_src.encode("utf-8")).hexdigest()
            ent = self._cache.get(fname)
            if ent is not None and ent.unit_key == ukey:
                res = ent.result
                cached.append(fname)
                self.total_cache_hits += 1
            else:
                res = verify_mlir_with_diagnostics(mlir_src)
                self._cache[fname] = _UnitCache(unit_key=ukey, result=res)
                reverified.append(fname)
                self.total_reverified += 1
            if not res.ok:
                all_ok = False
                all_diags.extend(res.diagnostics)

        self.last_reverified = tuple(reverified)
        self.last_cached = tuple(cached)
        return VerifyResult(ok=all_ok, diagnostics=tuple(all_diags))

    def verify_cold(self) -> VerifyResult:
        """Full whole-module MLIR verifier oracle (for L45 soundness comparison)."""
        return verify_module_ir(self.module())
