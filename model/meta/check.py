"""Uniform 3-valued instance checking & graph inlining equivalence utilities.

Both native and composite ops are checked through the exact same `check_instance(schema, ...)`.
"""
from __future__ import annotations

from dataclasses import dataclass
from typing import Any, Dict, Iterable, List, Mapping, Optional, Sequence, Tuple

from .constraints import AttrDomain, AttrEq, Constraint, Eq, Opaque, SymSig
from .kernel_client import kernel_available, kernel_simplify
from .schema import Block, GraphImpl, Node, Op, Region, Registry, Schema
from .simplify import UnsatError, simplify
from .types import AttrTerm, AttrVal, AttrVar, TVar, TypeTerm, parse_type


@dataclass(frozen=True)
class Verdict:
    status: str  # "accept" | "reject" | "unknown"
    reasons: Tuple[str, ...] = ()
    residual: Tuple[Constraint, ...] = ()
    opaques: Tuple[Opaque, ...] = ()


def check_instance(
    schema: Schema,
    inputs: Mapping[str, TypeTerm | str],
    outputs: Mapping[str, TypeTerm | str],
    attrs: Mapping[str, Any] = (),  # type: ignore[assignment]
    sym_table: Optional[Mapping[str, TypeTerm | str]] = None,
) -> Verdict:
    """Check a concrete (or partial) instantiation against a unified Schema.

    Returns:
      - "reject"  if any algebraic/domain/symbol constraint is violated
      - "accept"  if all constraints & opaques simplify to empty (proved valid)
      - "unknown" if consistent algebraically, but residual symbolic/nonlinear/Opaque constraints remain
    """
    amap: Dict[str, AttrTerm] = {}
    extra: List[Constraint] = []
    attr_dict = dict(attrs or {})

    for aspec in schema.attrs:
        if aspec.name in attr_dict:
            v = attr_dict[aspec.name]
            at = v if isinstance(v, AttrTerm) else AttrVal(v)
        elif not aspec.required:
            at = AttrVal(aspec.default)
        else:
            return Verdict("reject", (f"Missing required property: {aspec.name}",))
        amap[aspec.name] = at
        if aspec.domain is not None and not (isinstance(at, AttrVal) and at.value is None and not aspec.required):
            extra.append(AttrDomain(at, aspec.domain[0], aspec.domain[1]))

    tmap: Dict[str, TypeTerm] = {}
    for p in schema.inputs:
        if p.name in inputs:
            t = inputs[p.name]
            tmap[p.name] = parse_type(t) if isinstance(t, str) else t
    for p in schema.outputs:
        if p.name in outputs:
            t = outputs[p.name]
            tmap[p.name] = parse_type(t) if isinstance(t, str) else t

    # Instantiate schema constraints
    inst_cons: List[Constraint] = list(extra)
    for c in schema.constraints:
        c_sub = c.subst(tmap, amap)
        if isinstance(c_sub, SymSig):
            if sym_table is not None and isinstance(c_sub.ref_attr, AttrVal) and isinstance(c_sub.ref_attr.value, str):
                ref_name = c_sub.ref_attr.value
                if ref_name not in sym_table:
                    return Verdict("reject", (f"Unresolved symbol reference: @{ref_name}",))
                actual = sym_table[ref_name]
                actual_t = parse_type(actual) if isinstance(actual, str) else actual
                inst_cons.append(Eq(actual_t, c_sub.expected_sig))
                continue
        inst_cons.append(c_sub)

    # Also check free_syms if sym_table is supplied
    if sym_table is not None:
        for ref_name, exp_sig in schema.free_syms:
            if ref_name.startswith("$") and ref_name[1:] in amap:
                av = amap[ref_name[1:]]
                if isinstance(av, AttrVal) and isinstance(av.value, str):
                    ref_name = av.value
            if ref_name not in sym_table:
                return Verdict("reject", (f"Unresolved free symbol: @{ref_name}",))
            if exp_sig is not None:
                actual = sym_table[ref_name]
                actual_t = parse_type(actual) if isinstance(actual, str) else actual
                inst_cons.append(Eq(actual_t, exp_sig.subst(tmap, amap)))

    inst_opaques = tuple(
        Opaque(
            o.id,
            tuple(t.subst(tmap, amap) if isinstance(t, TypeTerm) else t.subst(amap) for t in o.dep_terms),
            o.summary,
        )
        for o in schema.traits.opaque
    )

    if kernel_available() and inst_cons:
        kres = kernel_simplify(inst_cons, inst_opaques)
        if kres.get("status") == "unsat":
            return Verdict("reject", ("Lean 4 kernel proved instance constraints unsatisfiable",))
        if kres.get("status") == "taut" and not kres.get("ext"):
            return Verdict("accept")

    try:
        res = simplify(inst_cons, external_tvars=(), external_avars=(), opaque=inst_opaques)
    except UnsatError as e:
        return Verdict("reject", (str(e),))

    # Strip SymSig if no symbol table was provided (keeps it as residual -> unknown)
    if res.constraints or res.opaque:
        return Verdict("unknown", (), res.constraints, res.opaque)
    return Verdict("accept")


def inline_graph(
    graph: GraphImpl,
    registry: Registry,
    lift_attrs: Optional[Mapping[Tuple[str, str], str]] = None,
) -> Tuple[GraphImpl, Dict[Tuple[str, str], str]]:
    """Inline all GraphImpl nodes inside `graph` one level (for testing nested == inlined)."""
    lift = dict(lift_attrs or {})
    new_lift: Dict[Tuple[str, str], str] = {}

    def inline_region(reg: Region, prefix: str = "") -> Region:
        new_blocks: List[Block] = []
        for blk in reg.blocks:
            new_nodes: List[Node] = []
            for n in blk.nodes:
                op = registry.get(n.op)
                if isinstance(op.impl, GraphImpl):
                    sub = op.impl
                    if len(sub.body.blocks) != 1:
                        raise ValueError("inline_graph currently supports single-block composite bodies")
                    # Map sub's inputs/outputs/internal SSA values to outer SSA values
                    vmap: Dict[str, str] = {}
                    for pi, actual in zip(sub.inputs, n.inputs):
                        vmap[pi] = actual
                    for po, actual in zip(sub.outputs, n.outputs):
                        vmap[po] = actual
                    n_props = n.prop_dict()

                    def rn_val(v: str) -> str:
                        if v in vmap:
                            return vmap[v]
                        nv = f"{prefix}{n.id}__{v}"
                        vmap[v] = nv
                        return nv

                    def rn_region(r: Region) -> Region:
                        rbs = []
                        for sb in r.blocks:
                            sargs = tuple(rn_val(a) for a in sb.args)
                            sns = []
                            for sn in sb.nodes:
                                sid = f"{prefix}{n.id}__{sn.id}"
                                # Remap properties: if sub node used AttrVar referencing a lifted attr of `op`,
                                # resolve it from outer node's props or outer lift_attrs.
                                sprops: Dict[str, Any] = {}
                                for pk, pv in sn.props:
                                    if isinstance(pv, AttrVar):
                                        outer_lifted = lift.get((n.id, pv.name))
                                        if outer_lifted is not None:
                                            new_lift[(sid, pk)] = outer_lifted
                                        elif pv.name in n_props:
                                            sprops[pk] = n_props[pv.name]
                                        else:
                                            sprops[pk] = pv
                                    else:
                                        sprops[pk] = pv
                                sns.append(
                                    Node(
                                        id=sid,
                                        op=sn.op,
                                        inputs=tuple(rn_val(x) for x in sn.inputs),
                                        outputs=tuple(rn_val(x) for x in sn.outputs),
                                        props=tuple(sorted(sprops.items())),
                                        metadata=sn.metadata,
                                        regions=tuple(rn_region(sr) for sr in sn.regions),
                                        successors=sn.successors,
                                    )
                                )
                            rbs.append(Block(sb.name, sargs, tuple(sns)))
                        return Region(tuple(rbs), r.kind)

                    inlined_body = rn_region(sub.body)
                    new_nodes.extend(inlined_body.blocks[0].nodes)
                else:
                    # Keep native node & preserve lift entries
                    for (nid, aname), ext_a in lift.items():
                        if nid == n.id:
                            new_lift[(f"{prefix}{nid}", aname)] = ext_a
                    new_nodes.append(
                        Node(
                            id=f"{prefix}{n.id}",
                            op=n.op,
                            inputs=n.inputs,
                            outputs=n.outputs,
                            props=n.props,
                            metadata=n.metadata,
                            regions=tuple(inline_region(r, prefix) for r in n.regions),
                            successors=n.successors,
                        )
                    )
            new_blocks.append(Block(blk.name, blk.args, tuple(new_nodes)))
        return Region(tuple(new_blocks), reg.kind)

    return GraphImpl(graph.inputs, graph.outputs, inline_region(graph.body)), new_lift
