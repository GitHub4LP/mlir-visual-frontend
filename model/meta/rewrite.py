"""Verify-Before-Rewrite engine over `model/meta` GraphImpl + Lean 4.

Every graph rewrite rule `(pattern -> replacement)` must pass two gates before
application:
  1. 6-dim Metamodel Safety: both sides derive valid Schemas via
     `derive_composite`, and `replacement` introduces no new memory effects or UB.
  2. Lean 4 Formal Certification: `export_arith_equiv_proof` + Lean 4 kernel
     certify width-polymorphic equivalence (`∀ w : Nat, BitVec w`) with zero `sorry`.
"""
from __future__ import annotations

from dataclasses import dataclass, replace
from typing import Dict, List, Optional, Sequence, Set, Tuple

from .derive import derive_composite
from .lean_export import (
    export_arith_equiv_proof,
    export_linalg_generic_equiv_proof,
    export_linalg_graph_equiv_proof,
    find_lean_bin,
    verify_lean_code,
)
from .schema import Block, GraphImpl, Node, Region, Registry

_PURE_PAYLOAD_REGION_OPS = frozenset({
    "linalg.matmul",
    "linalg.add",
    "linalg.fill",
    "linalg.transpose",
    "linalg.generic",
})

_STRUCTURAL_NULLARY_OPS = frozenset({
    "arith.constant",
    "tensor.empty",
})


@dataclass(frozen=True)
class RewriteRule:
    name: str
    pattern: GraphImpl
    replacement: GraphImpl
    certified: bool = False
    reason: str = ""
    lean_code: str = ""


def certify_rule(rule: RewriteRule, registry: Registry, lean_bin: Optional[str] = None) -> RewriteRule:
    """Certify `rule` via 6-dim metamodel derivation + Lean 4 kernel proof."""
    if len(rule.pattern.inputs) != len(rule.replacement.inputs):
        return replace(rule, certified=False, reason="Input arity mismatch")
    if len(rule.pattern.outputs) != len(rule.replacement.outputs):
        return replace(rule, certified=False, reason="Output arity mismatch")

    try:
        s_pat = derive_composite(f"rw.pat.{rule.name}", rule.pattern, registry).schema
        s_rep = derive_composite(f"rw.rep.{rule.name}", rule.replacement, registry).schema
    except Exception as e:
        return replace(rule, certified=False, reason=f"Schema derivation failed: {e}")

    # Effect safety: replacement must not add memory effects or UB beyond pattern
    if s_pat.effects.is_pure() and not s_rep.effects.is_pure():
        return replace(rule, certified=False, reason="Replacement introduces memory effects")
    if not s_pat.effects.may_ub and s_rep.effects.may_ub:
        return replace(rule, certified=False, reason="Replacement introduces potential UB")

    try:
        all_nodes = (*rule.pattern.all_nodes(), *rule.replacement.all_nodes())
        uses_generic = any(n.op == "linalg.generic" for n in all_nodes)
        uses_linalg = any(n.op.startswith("linalg.") for n in all_nodes)
        if uses_generic:
            lean_code = export_linalg_generic_equiv_proof(rule.name, rule.pattern, rule.replacement)
        elif uses_linalg:
            lean_code = export_linalg_graph_equiv_proof(rule.name, rule.pattern, rule.replacement)
        else:
            lean_code = export_arith_equiv_proof(rule.name, rule.pattern, rule.replacement)
    except Exception as e:
        return replace(rule, certified=False, reason=f"Lean export failed: {e}")

    exe = lean_bin or find_lean_bin()
    if exe is None:
        return replace(rule, certified=False, reason="Lean 4 binary not found", lean_code=lean_code)

    ok, out = verify_lean_code(lean_code, lean_bin=exe)
    if not ok:
        return replace(rule, certified=False, reason=f"Lean 4 rejected equivalence: {out}", lean_code=lean_code)
    return replace(rule, certified=True, reason="Lean 4 certified (0 sorry)", lean_code=lean_code)


def _node_props_match(pat_node: Node, tgt_node: Node) -> bool:
    """Check key semantic properties (value, predicate, permutation, indexing_maps, iterator_types)."""
    pp = pat_node.prop_dict()
    tp = tgt_node.prop_dict()
    for k in ("value", "predicate", "permutation", "indexing_maps", "iterator_types"):
        if k in pp and pp[k] != tp.get(k):
            return False
    return True


def _regions_iso_match(r1: Region, r2: Region) -> bool:
    """Check alpha-equivalent structural match of two single-block payload regions."""
    if len(r1.blocks) != 1 or len(r2.blocks) != 1:
        return False
    b1, b2 = r1.blocks[0], r2.blocks[0]
    if len(b1.args) != len(b2.args) or len(b1.nodes) != len(b2.nodes):
        return False
    vmap: Dict[str, str] = {a1: a2 for a1, a2 in zip(b1.args, b2.args)}
    for n1, n2 in zip(b1.nodes, b2.nodes):
        if n1.op != n2.op or len(n1.inputs) != len(n2.inputs) or len(n1.outputs) != len(n2.outputs):
            return False
        if n1.regions or n2.regions or not _node_props_match(n1, n2):
            return False
        for i1, i2 in zip(n1.inputs, n2.inputs):
            if vmap.get(i1) != i2:
                return False
        for o1, o2 in zip(n1.outputs, n2.outputs):
            vmap[o1] = o2
    return True


def _match_single_output_pattern(
    graph_nodes: Sequence[Node],
    root_idx: int,
    pattern: GraphImpl,
) -> Optional[Dict[str, str]]:
    """Match a single-block, single-output `pattern` rooted at `graph_nodes[root_idx]`.

    Returns mapping `{pattern_ssa_var -> graph_ssa_var}` on match, else None.
    """
    if len(pattern.body.blocks) != 1 or len(pattern.outputs) != 1:
        return None
    pat_nodes = pattern.body.blocks[0].nodes
    if not pat_nodes:
        return None

    pat_def: Dict[str, Node] = {n.outputs[0]: n for n in pat_nodes if len(n.outputs) == 1}
    tgt_def: Dict[str, Node] = {n.outputs[0]: n for n in graph_nodes if len(n.outputs) == 1}
    pat_inputs = set(pattern.inputs)

    pat_root_out = pattern.outputs[0]
    if pat_root_out not in pat_def:
        return None
    tgt_root = graph_nodes[root_idx]
    if len(tgt_root.outputs) != 1:
        return None

    binding: Dict[str, str] = {}

    def match_val(p_val: str, t_val: str) -> bool:
        if p_val in binding:
            if binding[p_val] == t_val:
                return True
            # Structural nullary pure ops (arith.constant, tensor.empty) match by value/op
            pn_prev = pat_def.get(p_val)
            tn_cur = tgt_def.get(t_val)
            if (
                pn_prev is not None
                and tn_cur is not None
                and pn_prev.op in _STRUCTURAL_NULLARY_OPS
                and pn_prev.op == tn_cur.op
                and not pn_prev.inputs
                and not tn_cur.inputs
                and _node_props_match(pn_prev, tn_cur)
            ):
                return True
            return False
        if p_val in pat_inputs:
            binding[p_val] = t_val
            return True
        pn = pat_def.get(p_val)
        tn = tgt_def.get(t_val)
        if pn is None or tn is None:
            return False
        if pn.op != tn.op or len(pn.inputs) != len(tn.inputs):
            return False
        if (pn.regions or tn.regions) and pn.op not in _PURE_PAYLOAD_REGION_OPS:
            return False
        if pn.op == "linalg.generic":
            if len(pn.regions) != 1 or len(tn.regions) != 1 or not _regions_iso_match(pn.regions[0], tn.regions[0]):
                return False
        if not _node_props_match(pn, tn):
            return False
        binding[p_val] = t_val
        for pi, ti in zip(pn.inputs, tn.inputs):
            if not match_val(pi, ti):
                return False
        return True

    if not match_val(pat_root_out, tgt_root.outputs[0]):
        return None
    return binding


def _dce(nodes: Sequence[Node], outputs: Sequence[str]) -> Tuple[Node, ...]:
    """Prune unused pure single-block nodes not reachable from `outputs`."""
    live: Set[str] = set(outputs)
    kept: List[Node] = []
    for n in reversed(nodes):
        if any(o in live for o in n.outputs) or (n.regions and n.op not in _PURE_PAYLOAD_REGION_OPS) or n.successors:
            kept.append(n)
            live.update(n.inputs)
    kept.reverse()
    return tuple(kept)


def apply_rule(
    graph: GraphImpl,
    rule: RewriteRule,
    *,
    require_certified: bool = True,
) -> Tuple[GraphImpl, bool]:
    """Apply `rule` once to a single-block `GraphImpl`. Returns `(new_graph, changed)`."""
    if require_certified and not rule.certified:
        raise ValueError(f"Refusing to apply uncertified rewrite rule {rule.name!r}: {rule.reason}")
    if len(graph.body.blocks) != 1 or len(rule.replacement.body.blocks) != 1:
        return graph, False

    blk = graph.body.blocks[0]
    nodes = list(blk.nodes)
    used_names: Set[str] = set(graph.inputs) | set(graph.outputs)
    for n in nodes:
        used_names.update(n.inputs)
        used_names.update(n.outputs)
    counter = [0]

    def fresh(prefix: str) -> str:
        while True:
            counter[0] += 1
            cand = f"{prefix}_{counter[0]}"
            if cand not in used_names:
                used_names.add(cand)
                return cand

    for idx in range(len(nodes)):
        binding = _match_single_output_pattern(nodes, idx, rule.pattern)
        if binding is None:
            continue
        old_out = nodes[idx].outputs[0]

        # Map replacement inputs -> matched graph SSA values
        rep_env: Dict[str, str] = {
            rep_in: binding[pat_in]
            for pat_in, rep_in in zip(rule.pattern.inputs, rule.replacement.inputs)
        }
        new_nodes: List[Node] = []
        for rn in rule.replacement.body.blocks[0].nodes:
            r_ins = tuple(rep_env[v] for v in rn.inputs)
            r_outs = tuple(fresh("rw") for _ in rn.outputs)
            for orig_o, fresh_o in zip(rn.outputs, r_outs):
                rep_env[orig_o] = fresh_o
            new_nodes.append(
                Node(
                    id=fresh(f"rw_{rule.name}"),
                    op=rn.op,
                    inputs=r_ins,
                    outputs=r_outs,
                    props=rn.props,
                    metadata=rn.metadata,
                    regions=rn.regions,
                    successors=rn.successors,
                )
            )
        new_out = rep_env[rule.replacement.outputs[0]]

        # Splice replacement nodes at idx and rewire downstream uses of old_out -> new_out
        spliced: List[Node] = []
        for i, n in enumerate(nodes):
            if i == idx:
                spliced.extend(new_nodes)
                continue
            rewired_ins = tuple(new_out if v == old_out else v for v in n.inputs)
            spliced.append(replace(n, inputs=rewired_ins))

        new_graph_outs = tuple(new_out if o == old_out else o for o in graph.outputs)
        cleaned = _dce(spliced, new_graph_outs)
        new_graph = GraphImpl(
            inputs=graph.inputs,
            outputs=new_graph_outs,
            body=Region((Block(blk.name, blk.args, cleaned),), kind=graph.body.kind),
        )
        return new_graph, True

    return graph, False


def apply_rules(
    graph: GraphImpl,
    rules: Sequence[RewriteRule],
    *,
    max_steps: int = 16,
    require_certified: bool = True,
) -> Tuple[GraphImpl, List[str]]:
    """Iteratively apply certified rewrite rules until fixpoint or `max_steps`."""
    cur = graph
    applied: List[str] = []
    for _ in range(max_steps):
        progressed = False
        for r in rules:
            nxt, changed = apply_rule(cur, r, require_certified=require_certified)
            if changed:
                cur = nxt
                applied.append(r.name)
                progressed = True
                break
        if not progressed:
            break
    return cur, applied
