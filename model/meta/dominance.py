"""MLIR SSA Dominance, Multi-Block CFG, and Region Isolation Verification.

Implements MLIR's core IR structural invariants (IR/Dominance.cpp, IR/Verifier.cpp):
  1. Single static assignment (SSA): every value name is defined at most once within a region scope.
  2. SSACFG Region dominance:
     - Entry block (blocks[0]) has no predecessors requirement and dominates all reachable blocks.
     - Cooper-Harvey-Kennedy iterative dominator tree over CFG successors.
     - For every use of `%v` in node `N` at block `B`:
       * If `%v` is defined in the same block `B`, its definition must strictly precede `N`
         (or be a block argument of `B`).
       * If `%v` is defined in another block `B_def` of the same region, `B_def` must dominate `B`.
       * If `%v` is defined in an ancestor region, the ancestor op containing this region must be
         properly dominated (i.e., `%v` is in scope at the parent op) AND no intervening op may
         have `IsolatedFromAbove`.
  3. Graph Region (`kind == "Graph"`):
     - No dominance requirement among ops within the same Graph region (cyclic def-use allowed),
       only that every referenced value is defined somewhere in the region or an enclosing scope
       (still respecting `IsolatedFromAbove`).
  4. CFG & Terminator invariants:
     - Every successor target must name an existing block in the same region.
     - If a `Registry` is provided, ops with `Terminator` trait must only appear as the last op
       of a block, and in multi-block SSACFG regions every block must end with a terminator.
"""
from __future__ import annotations

from dataclasses import dataclass
from typing import Dict, Iterable, List, Mapping, Optional, Sequence, Set, Tuple

from .schema import Block, GraphImpl, Node, Region, Registry


@dataclass(frozen=True)
class DominanceError:
    kind: str  # "duplicate_def" | "undefined_use" | "not_dominated" | "isolated_capture" | "invalid_successor" | "terminator_position" | "missing_terminator"
    message: str
    block: str = ""
    node_id: str = ""
    value: str = ""


@dataclass(frozen=True)
class DominanceReport:
    ok: bool
    errors: Tuple[DominanceError, ...] = ()
    idom: Mapping[str, Optional[str]] = None  # type: ignore[assignment]

    def __post_init__(self) -> None:
        if self.idom is None:
            object.__setattr__(self, "idom", {})


def compute_dominators(region: Region) -> Tuple[Dict[str, Optional[str]], Set[str]]:
    """Compute immediate dominators (idom) and reachable blocks for an SSACFG region.

    Returns `(idom, reachable)` where `idom[entry] = entry` and for every other reachable
    block `b`, `idom[b]` is its immediate dominator block name.
    """
    if not region.blocks:
        return {}, set()

    blocks = region.blocks
    block_names = [b.name for b in blocks]
    block_set = set(block_names)
    entry = block_names[0]

    succs: Dict[str, List[str]] = {b.name: [] for b in blocks}
    preds: Dict[str, List[str]] = {b.name: [] for b in blocks}
    for b in blocks:
        if b.nodes:
            last = b.nodes[-1]
            for s in last.successors:
                if s in block_set:
                    succs[b.name].append(s)
                    preds[s].append(b.name)

    # Compute reverse postorder (RPO) from entry
    visited: Set[str] = set()
    postorder: List[str] = []

    def dfs(u: str) -> None:
        visited.add(u)
        for v in succs[u]:
            if v not in visited:
                dfs(v)
        postorder.append(u)

    dfs(entry)
    rpo = list(reversed(postorder))
    rpo_index = {b: i for i, b in enumerate(rpo)}
    reachable = set(rpo)

    idom: Dict[str, Optional[str]] = {entry: entry}

    def intersect(b1: str, b2: str) -> str:
        f1, f2 = b1, b2
        while f1 != f2:
            while rpo_index[f1] > rpo_index[f2]:
                nxt = idom[f1]
                assert nxt is not None
                f1 = nxt
            while rpo_index[f2] > rpo_index[f1]:
                nxt = idom[f2]
                assert nxt is not None
                f2 = nxt
        return f1

    changed = True
    while changed:
        changed = False
        for b in rpo:
            if b == entry:
                continue
            processed_preds = [p for p in preds[b] if p in idom]
            if not processed_preds:
                continue
            new_idom = processed_preds[0]
            for p in processed_preds[1:]:
                new_idom = intersect(p, new_idom)
            if idom.get(b) != new_idom:
                idom[b] = new_idom
                changed = True

    return idom, reachable


def dominates(idom: Mapping[str, Optional[str]], a: str, b: str) -> bool:
    """Return True iff block `a` dominates block `b` according to `idom`."""
    if a == b:
        return True
    cur = b
    seen: Set[str] = set()
    while cur in idom and cur not in seen:
        seen.add(cur)
        parent = idom[cur]
        if parent is None:
            return False
        if parent == a:
            return True
        if parent == cur:
            return False
        cur = parent
    return False


def _op_is_isolated(op_name: str, registry: Optional[Registry]) -> bool:
    if registry is None or op_name not in registry:
        return False
    return registry.get(op_name).schema.structure.isolated_from_above


def _op_is_terminator(op_name: str, registry: Optional[Registry]) -> bool:
    if registry is None or op_name not in registry:
        return False
    traits = registry.get(op_name).schema.traits
    all_t = traits.derived | traits.parametric
    return "Terminator" in all_t or "IsTerminator" in all_t


def verify_region_dominance(
    region: Region,
    outer_in_scope: Iterable[str] = (),
    registry: Optional[Registry] = None,
    isolated: bool = False,
) -> DominanceReport:
    """Verify SSA dominance, CFG successors, terminators, and IsolatedFromAbove for a Region."""
    errors: List[DominanceError] = []
    outer_set: Set[str] = set() if isolated else set(outer_in_scope)
    blocked_outer: Set[str] = set(outer_in_scope) if isolated else set()

    if not region.blocks:
        return DominanceReport(ok=True, errors=(), idom={})

    block_names = {b.name for b in region.blocks}
    idom, reachable = compute_dominators(region) if region.kind == "SSACFG" else ({}, set(block_names))

    # 1. Collect all definitions in this region & check duplicate defs, successors, terminators.
    # def_loc[val] = (block_name, op_index) where op_index == -1 means block argument.
    def_loc: Dict[str, Tuple[str, int]] = {}
    for blk in region.blocks:
        for arg in blk.args:
            if arg in def_loc:
                errors.append(
                    DominanceError(
                        kind="duplicate_def",
                        message=f"Duplicate SSA definition of %{arg} in block ^{blk.name}",
                        block=blk.name,
                        value=arg,
                    )
                )
            else:
                def_loc[arg] = (blk.name, -1)

        n_nodes = len(blk.nodes)
        for idx, node in enumerate(blk.nodes):
            # Terminator position check
            is_term = _op_is_terminator(node.op, registry)
            if is_term and idx != n_nodes - 1:
                errors.append(
                    DominanceError(
                        kind="terminator_position",
                        message=f"Terminator op {node.op} (node {node.id}) must be the last op in block ^{blk.name}",
                        block=blk.name,
                        node_id=node.id,
                    )
                )
            if node.successors and idx != n_nodes - 1:
                errors.append(
                    DominanceError(
                        kind="terminator_position",
                        message=f"Op {node.op} (node {node.id}) with successors must be the last op in block ^{blk.name}",
                        block=blk.name,
                        node_id=node.id,
                    )
                )
            for succ in node.successors:
                if succ not in block_names:
                    errors.append(
                        DominanceError(
                            kind="invalid_successor",
                            message=f"Successor ^{succ} of node {node.id} does not exist in region",
                            block=blk.name,
                            node_id=node.id,
                        )
                    )
            for out_v in node.outputs:
                if out_v in def_loc:
                    errors.append(
                        DominanceError(
                            kind="duplicate_def",
                            message=f"Duplicate SSA definition of %{out_v} at node {node.id} in block ^{blk.name}",
                            block=blk.name,
                            node_id=node.id,
                            value=out_v,
                        )
                    )
                else:
                    def_loc[out_v] = (blk.name, idx)

        # In multi-block SSACFG regions, every block must end with a terminator (when registry is given)
        if region.kind == "SSACFG" and len(region.blocks) > 1 and registry is not None:
            if not blk.nodes or not (_op_is_terminator(blk.nodes[-1].op, registry) or blk.nodes[-1].successors):
                errors.append(
                    DominanceError(
                        kind="missing_terminator",
                        message=f"Block ^{blk.name} in multi-block SSACFG region must end with a terminator",
                        block=blk.name,
                    )
                )

    # 2. Check all uses in each block & recursively verify nested regions.
    for blk in region.blocks:
        # Values visible at the start of `blk` (for passing down to nested regions)
        if region.kind == "Graph":
            # In Graph regions, all defs in the region are mutually visible.
            visible_at_node_base = outer_set | set(def_loc.keys())
        else:
            visible_at_node_base = set(outer_set)

        for idx, node in enumerate(blk.nodes):
            for inp in node.inputs:
                if inp in def_loc:
                    if region.kind == "SSACFG" and blk.name in reachable:
                        def_blk, def_idx = def_loc[inp]
                        if def_blk == blk.name:
                            if def_idx >= idx:
                                errors.append(
                                    DominanceError(
                                        kind="not_dominated",
                                        message=(
                                            f"Use of %{inp} at node {node.id} (index {idx}) in ^{blk.name} "
                                            f"is not dominated by its definition at index {def_idx}"
                                        ),
                                        block=blk.name,
                                        node_id=node.id,
                                        value=inp,
                                    )
                                )
                        else:
                            if not dominates(idom, def_blk, blk.name):
                                errors.append(
                                    DominanceError(
                                        kind="not_dominated",
                                        message=(
                                            f"Use of %{inp} at node {node.id} in ^{blk.name} "
                                            f"is not dominated by defining block ^{def_blk}"
                                        ),
                                        block=blk.name,
                                        node_id=node.id,
                                        value=inp,
                                    )
                                )
                elif inp in outer_set:
                    pass  # valid capture from dominating outer scope
                elif inp in blocked_outer:
                    errors.append(
                        DominanceError(
                            kind="isolated_capture",
                            message=(
                                f"Op {node.op} (node {node.id}) captures outer value %{inp} "
                                f"across an IsolatedFromAbove boundary"
                            ),
                            block=blk.name,
                            node_id=node.id,
                            value=inp,
                        )
                    )
                else:
                    errors.append(
                        DominanceError(
                            kind="undefined_use",
                            message=f"Use of undefined SSA value %{inp} at node {node.id} in ^{blk.name}",
                            block=blk.name,
                            node_id=node.id,
                            value=inp,
                        )
                    )

            # Recursively verify nested regions of `node`
            if node.regions:
                if region.kind == "Graph":
                    child_scope = visible_at_node_base
                else:
                    child_scope = set(outer_set)
                    for val, (d_blk, d_idx) in def_loc.items():
                        if d_blk == blk.name:
                            if d_idx < idx:
                                child_scope.add(val)
                        elif blk.name in reachable and dominates(idom, d_blk, blk.name):
                            child_scope.add(val)
                child_isolated = _op_is_isolated(node.op, registry)
                for sub_reg in node.regions:
                    sub_rep = verify_region_dominance(
                        sub_reg,
                        outer_in_scope=child_scope,
                        registry=registry,
                        isolated=child_isolated,
                    )
                    errors.extend(sub_rep.errors)

    return DominanceReport(ok=(len(errors) == 0), errors=tuple(errors), idom=idom)


def verify_graph_dominance(
    graph: GraphImpl,
    registry: Optional[Registry] = None,
) -> DominanceReport:
    """Verify SSA dominance and CFG invariants for a GraphImpl composite op."""
    return verify_region_dominance(
        graph.body,
        outer_in_scope=graph.inputs,
        registry=registry,
        isolated=False,
    )
