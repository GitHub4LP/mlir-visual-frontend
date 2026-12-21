"""Six-dimensional automatic derivation for composite ops (spec/unified-metamodel.md §4).

Given a GraphImpl over any registered ops (native or already-derived composite ops),
derives a unified Schema with:
  1. Algebraic type/shape/attribute constraint simplification & variable elimination
  2. Explicit attribute lifting (lift_attrs) & Metadata exclusion
  3. Unified RegionFlow constraint generation, capture & allocation-scope analysis
  4. Free symbol propagation & SymSig coupling
  5. Sound local-allocation effect elimination & Pure/Speculatable derivation
  6. Automatic Derived Trait/Interface assignment & Opaque dependency propagation
"""
from __future__ import annotations

from typing import Any, Dict, Iterable, List, Mapping, Optional, Sequence, Set, Tuple

from .constraints import (
    AttrDomain,
    AttrEq,
    Constraint,
    ElemEq,
    Eq,
    Opaque,
    ShapeCompat,
    ShapeEq,
    SymSig,
)
from .dominance import verify_graph_dominance
from .interfaces import (
    expand_dialect_op_constraints,
    expand_dps_constraints,
    expand_indexing_map_constraints,
    expand_offset_size_stride_checks,
)
from .schema import (
    AttrSpec,
    Block,
    Effect,
    EffectsSpec,
    GraphImpl,
    Node,
    Op,
    PortGroup,
    Region,
    RegionFlow,
    RegionSpec,
    Registry,
    Schema,
    StructureSpec,
    SymbolRole,
    TraitsSpec,
)
from .simplify import SimplifyResult, UnsatError, simplify
from .kernel_client import kernel_available, kernel_simplify
from .types import AttrTerm, AttrVal, AttrVar, FnT, TVar, TypeTerm


def _bind_port_groups(
    groups: Tuple[PortGroup, ...],
    values: Tuple[str, ...],
    seg_sizes: Optional[Sequence[int]] = None,
    op_name: str = "",
) -> Dict[str, Tuple[str, ...]]:
    """Bind flat SSA value names on a node to the callee's PortGroups."""
    if seg_sizes is not None:
        if len(seg_sizes) != len(groups):
            raise ValueError(f"{op_name}: segment sizes {seg_sizes} do not match {len(groups)} port groups")
        if sum(seg_sizes) != len(values):
            raise ValueError(f"{op_name}: sum(segment sizes)={sum(seg_sizes)} != {len(values)} values")
        out: Dict[str, Tuple[str, ...]] = {}
        k = 0
        for g, c in zip(groups, seg_sizes):
            if g.arity == "one" and c != 1:
                raise ValueError(f"{op_name}: port {g.name} has arity 'one' but segment size {c}")
            if g.arity == "opt" and c not in (0, 1):
                raise ValueError(f"{op_name}: port {g.name} has arity 'opt' but segment size {c}")
            out[g.name] = values[k : k + c]
            k += c
        return out

    non_one = [g for g in groups if g.arity != "one"]
    fixed = sum(1 for g in groups if g.arity == "one")
    if not non_one:
        if len(values) != fixed:
            raise ValueError(f"{op_name}: expected {fixed} ports, got {len(values)}")
        return {g.name: (v,) for g, v in zip(groups, values)}

    if len(non_one) > 1:
        raise ValueError(f"{op_name}: multiple opt/var port groups require segment sizes")

    rest = len(values) - fixed
    if rest < 0:
        raise ValueError(f"{op_name}: expected at least {fixed} ports, got {len(values)}")
    if non_one[0].arity == "opt" and rest > 1:
        raise ValueError(f"{op_name}: optional port {non_one[0].name} got {rest} values")

    out = {}
    k = 0
    for g in groups:
        c = 1 if g.arity == "one" else rest
        out[g.name] = values[k : k + c]
        k += c
    return out


def _resolve_flow_endpoints(
    ep: str,
    in_groups: Mapping[str, Tuple[str, ...]],
    out_groups: Mapping[str, Tuple[str, ...]],
    node: Node,
) -> List[Tuple[str, ...]]:
    """Resolve a RegionFlow endpoint specification to one or more SSA value tuples.

    For single-entry endpoints (ports, block args), returns a 1-element list.
    For `region:<r>:term:<k>[+]` in multi-block regions (e.g. `scf.execute_region`,
    `memref.alloca_scope`), returns one tuple per exit block (blocks whose terminator
    has no CFG successors).
    """
    parts = ep.split(":")
    head = parts[0]
    if head == "in":
        vals = in_groups[parts[1]]
        return [(vals[int(parts[2])],) if len(parts) == 3 else vals]
    if head == "out":
        vals = out_groups[parts[1]]
        return [(vals[int(parts[2])],) if len(parts) == 3 else vals]
    if head == "region":
        r_idx = int(parts[1])
        kind = parts[2]
        spec = parts[3]
        reg = node.regions[r_idx]
        if not reg.blocks:
            return [()]
        if kind == "arg":
            blk = reg.blocks[0]
            if spec.endswith("+"):
                return [blk.args[int(spec[:-1]) :]]
            if int(spec) >= len(blk.args):
                return [()]
            return [(blk.args[int(spec)],)]
        if kind == "term":
            exit_tuples: List[Tuple[str, ...]] = []
            for blk in reg.blocks:
                if not blk.nodes:
                    continue
                term = blk.nodes[-1]
                # Skip internal CFG branches (blocks that transfer to another block in the same region)
                if term.successors:
                    continue
                if spec.endswith("+"):
                    exit_tuples.append(term.inputs[int(spec[:-1]) :])
                elif int(spec) < len(term.inputs):
                    exit_tuples.append((term.inputs[int(spec)],))
                else:
                    exit_tuples.append(())
            return exit_tuples if exit_tuples else [()]
    raise ValueError(f"Unknown RegionFlow endpoint: {ep!r}")


def _collect_cfg_branch_constraints(
    graph: GraphImpl,
    name: str,
) -> List[Constraint]:
    """Enforce BranchOpInterface operand -> successor block argument type flow in multi-block regions."""
    out: List[Constraint] = []

    def walk(reg: Region) -> None:
        blk_map = {b.name: b for b in reg.blocks}
        for blk in reg.blocks:
            for n in blk.nodes:
                if n.successors:
                    for sname in n.successors:
                        if sname not in blk_map:
                            raise UnsatError(f"{name}: node {n.id} ({n.op}) references unknown successor block {sname!r}")
                    props = n.prop_dict()
                    seg = props.get("operandSegmentSizes")
                    if len(n.successors) == 1 and seg is None:
                        target_args = blk_map[n.successors[0]].args
                        if len(n.inputs) != len(target_args):
                            raise UnsatError(
                                f"{name}: node {n.id} ({n.op}) branch arity mismatch {len(n.inputs)} -> {n.successors[0]}({len(target_args)})"
                            )
                        for iv, ba in zip(n.inputs, target_args):
                            out.append(Eq(TVar(iv), TVar(ba)))
                    elif isinstance(seg, tuple) and len(seg) >= len(n.successors):
                        # Trailing segments correspond to successor operands (e.g. cf.cond_br: (1, k_true, k_false))
                        succ_segs = seg[-len(n.successors) :]
                        offset = sum(seg[: -len(n.successors)])
                        for sname, k in zip(n.successors, succ_segs):
                            s_vals = n.inputs[offset : offset + k]
                            offset += k
                            target_args = blk_map[sname].args
                            if len(s_vals) != len(target_args):
                                raise UnsatError(
                                    f"{name}: node {n.id} ({n.op}) branch arity mismatch {len(s_vals)} -> {sname}({len(target_args)})"
                                )
                            for iv, ba in zip(s_vals, target_args):
                                out.append(Eq(TVar(iv), TVar(ba)))
                    # WeightedBranchOpInterface: optional branch_weights must match len(successors) and not be all zero
                    bw = props.get("branch_weights")
                    if bw is not None:
                        if not isinstance(bw, tuple) or len(bw) != len(n.successors):
                            raise UnsatError(
                                f"{name}: node {n.id} ({n.op}) branch_weights length mismatch (expected {len(n.successors)}, got {bw!r})"
                            )
                        if all(isinstance(w, int) and w == 0 for w in bw):
                            raise UnsatError(
                                f"{name}: node {n.id} ({n.op}) branch_weights cannot be all zero"
                            )
                for sr in n.regions:
                    walk(sr)

    walk(graph.body)
    return out


def _collect_structure_and_captures(
    graph: GraphImpl,
    registry: Registry,
) -> Tuple[Tuple[str, ...], bool, bool, Set[str]]:
    """Walk lexical scopes to compute captures, needs_ssacfg, alloc_scope, and local_allocs."""
    captures: List[str] = []
    cap_seen: Set[str] = set()
    needs_ssacfg = len(graph.body.blocks) > 1
    alloc_scope = False
    auto_alloc_vals: Set[str] = set()

    def walk_region(reg: Region, outer_scope: Set[str]) -> None:
        nonlocal needs_ssacfg, alloc_scope
        if len(reg.blocks) > 1:
            needs_ssacfg = True
        for blk in reg.blocks:
            scope = set(outer_scope) | set(blk.args)
            for n in blk.nodes:
                callee = registry.get(n.op).schema
                if callee.structure.needs_ssacfg or callee.structure.has_successors:
                    needs_ssacfg = True
                if callee.structure.alloc_scope:
                    alloc_scope = True
                # Check captures on operands
                for v in n.inputs:
                    if v not in scope and v not in cap_seen:
                        cap_seen.add(v)
                        captures.append(v)
                # Track automatic allocation scope values
                in_g = _bind_port_groups(callee.inputs, n.inputs, n.prop_dict().get("operandSegmentSizes"), n.op)
                out_g = _bind_port_groups(callee.outputs, n.outputs, n.prop_dict().get("resultSegmentSizes"), n.op)
                port_map = {**in_g, **out_g}
                for eff in callee.effects.effects:
                    if eff.kind == "Alloc" and eff.resource == "AutomaticAllocationScope":
                        alloc_scope = True
                        if eff.target and eff.target in port_map:
                            auto_alloc_vals.update(port_map[eff.target])
                # Walk child regions
                for r_idx, child_reg in enumerate(n.regions):
                    child_outer = set() if callee.structure.isolated_from_above else set(scope)
                    walk_region(child_reg, child_outer)
                # Define node outputs in current block
                scope.update(n.outputs)

    walk_region(graph.body, set(graph.inputs))
    return tuple(captures), needs_ssacfg, alloc_scope, auto_alloc_vals


def _compute_derived_traits(
    inputs: Tuple[PortGroup, ...],
    outputs: Tuple[PortGroup, ...],
    sim: SimplifyResult,
    structure: StructureSpec,
    effects: EffectsSpec,
) -> frozenset[str]:
    """Derive Traits/Interfaces from dimensions 1-5 (spec/unified-metamodel.md §4.1 step 5)."""
    derived: Set[str] = set()

    if effects.is_pure():
        derived.add("Pure")
    if effects.is_speculatable():
        derived.add("Speculatable")
    if structure.isolated_from_above:
        derived.add("IsolatedFromAbove")
    if not outputs:
        derived.add("ZeroResults")
    elif len(outputs) == 1 and outputs[0].arity == "one":
        derived.add("OneResult")

    # Build equivalence classes from simplified constraints
    def equiv_classes(cls_types: Tuple[type, ...]) -> Dict[str, Set[str]]:
        adj: Dict[str, Set[str]] = {}
        for c in sim.constraints:
            if isinstance(c, cls_types):
                a = c.lhs if isinstance(c, Eq) else c.a
                b = c.rhs if isinstance(c, Eq) else c.b
                if isinstance(a, TVar) and isinstance(b, TVar):
                    adj.setdefault(a.name, set()).add(b.name)
                    adj.setdefault(b.name, set()).add(a.name)
        return adj

    def all_connected(names: Sequence[str], adj: Dict[str, Set[str]]) -> bool:
        if len(names) <= 1:
            return True
        seen = {names[0]}
        stack = [names[0]]
        while stack:
            cur = stack.pop()
            for nb in adj.get(cur, ()):
                if nb not in seen:
                    seen.add(nb)
                    stack.append(nb)
        return all(n in seen for n in names)

    in_names = [p.name for p in inputs]
    out_names = [p.name for p in outputs]
    all_ports = in_names + out_names

    if len(all_ports) >= 2:
        eq_adj = equiv_classes((Eq,))
        if all_connected(all_ports, eq_adj):
            derived.add("SameOperandsAndResultType")
            derived.add("AllElementTypesMatch")
            derived.add("AllShapesMatch")
        else:
            if all_connected(all_ports, equiv_classes((Eq, ElemEq))):
                derived.add("AllElementTypesMatch")
            if all_connected(all_ports, equiv_classes((Eq, ShapeEq))):
                derived.add("AllShapesMatch")

    # InferTypeOpInterface: every output port is uniquely determined by inputs & attrs
    if out_names:
        in_set = set(in_names)
        # Collect directed equalities for outputs
        determined: Set[str] = set(in_set)
        changed = True
        while changed:
            changed = False
            for c in sim.constraints:
                if not isinstance(c, Eq):
                    continue
                if isinstance(c.lhs, TVar) and c.lhs.name not in determined:
                    if c.rhs.free_tvars() <= determined:
                        determined.add(c.lhs.name)
                        changed = True
                if isinstance(c.rhs, TVar) and c.rhs.name not in determined:
                    if c.lhs.free_tvars() <= determined:
                        determined.add(c.rhs.name)
                        changed = True
        if all(o in determined for o in out_names):
            derived.add("InferTypeOpInterface")

    return frozenset(derived)


def derive_composite(
    name: str,
    graph: GraphImpl,
    registry: Registry,
    lift_attrs: Optional[Mapping[Tuple[str, str], str]] = None,
    user_constraints: Iterable[Constraint] = (),
    check_dominance: bool = True,
) -> Op:
    """Derive a complete 6-dim Op=<Schema, GraphImpl> from an implementation graph."""
    lift = dict(lift_attrs or {})
    ext_in = tuple(graph.inputs)
    ext_out = tuple(graph.outputs)
    if len(set(ext_in)) != len(ext_in) or len(set(ext_out)) != len(ext_out):
        raise ValueError(f"{name}: duplicate external port names in graph")
    if check_dominance:
        dom_rep = verify_graph_dominance(graph, registry=registry)
        structural_errs = [
            e for e in dom_rep.errors
            if e.kind in ("duplicate_def", "not_dominated", "isolated_capture", "invalid_successor", "terminator_position")
        ]
        if structural_errs:
            raise UnsatError(f"{name}: SSA/CFG dominance error: {structural_errs[0].message}")
    ext_ports = set(ext_in) | set(ext_out)

    # Track lifted attribute specs (merged across all lift sites)
    lifted_specs: Dict[str, List[AttrSpec]] = {}
    constraints: List[Constraint] = list(user_constraints) + _collect_cfg_branch_constraints(graph, name)
    opaques: List[Opaque] = []
    raw_effects: List[Tuple[str, Effect, Optional[str]]] = []  # (node_id, effect, ssa_target)
    may_ub = False
    may_not_terminate = False
    unknown_effects = False
    free_syms: List[Tuple[str, Optional[TypeTerm]]] = []

    all_nodes = graph.all_nodes()
    node_uses: Dict[str, Set[str]] = {}  # ssa_val -> set of node_ids using it
    for n in all_nodes:
        for v in n.inputs:
            node_uses.setdefault(v, set()).add(n.id)

    # Track which nodes have unknown_effects or opaque external calls on values
    opaque_effect_vals: Set[str] = set()

    # Top-level func.return operands must match graph.outputs (arity + elementwise Eq)
    for blk in graph.body.blocks:
        if blk.nodes and blk.nodes[-1].op == "func.return":
            ret_ins = blk.nodes[-1].inputs
            if len(ret_ins) != len(ext_out):
                raise UnsatError(
                    f"{name}: func.return operand count ({len(ret_ins)}) != graph outputs ({len(ext_out)})"
                )
            for rv, ov in zip(ret_ins, ext_out):
                if rv != ov:
                    constraints.append(Eq(TVar(rv), TVar(ov)))

    for n in all_nodes:
        callee = registry.get(n.op).schema
        props = n.prop_dict()

        # 1. Bind attributes (concrete vs lifted)
        amap: Dict[str, AttrTerm] = {}
        for aspec in callee.attrs:
            lifted_name = lift.get((n.id, aspec.name))
            if lifted_name is not None:
                av = AttrVar(lifted_name)
                amap[aspec.name] = av
                lifted_specs.setdefault(lifted_name, []).append(aspec)
                if aspec.domain is not None:
                    constraints.append(AttrDomain(av, aspec.domain[0], aspec.domain[1]))
            else:
                if aspec.name in props:
                    raw_val = props[aspec.name]
                    aterm = raw_val if isinstance(raw_val, AttrTerm) else AttrVal(raw_val)
                elif not aspec.required:
                    aterm = AttrVal(aspec.default)
                else:
                    raise ValueError(f"{name}: node {n.id} ({n.op}) missing required property {aspec.name!r}")
                amap[aspec.name] = aterm
                if aspec.domain is not None and not (isinstance(aterm, AttrVal) and aterm.value is None and not aspec.required):
                    constraints.append(AttrDomain(aterm, aspec.domain[0], aspec.domain[1]))

        # 2. Bind ports (supports segment sizes via props)
        in_g = _bind_port_groups(callee.inputs, n.inputs, props.get("operandSegmentSizes"), n.op)
        out_g = _bind_port_groups(callee.outputs, n.outputs, props.get("resultSegmentSizes"), n.op)

        tmap: Dict[str, TypeTerm] = {}
        for gname, vals in {**in_g, **out_g}.items():
            if len(vals) == 1:
                tmap[gname] = TVar(vals[0])
            else:
                for idx, v in enumerate(vals):
                    tmap[f"{gname}[{idx}]"] = TVar(v)

        # Alpha-rename callee's existential type variables so repeated calls never collide!
        for ex in callee.existentials:
            tmap[ex] = TVar(f"__ex_{n.id}_{ex}")

        # 3. Instantiate callee's type/attr constraints (expanding variadic/optional groups to bound ports;
        # dropping constraints targeting empty 0-arity opt/var port groups!)
        bound_groups = {**in_g, **out_g}
        empty_groups = {gname for gname, vals in bound_groups.items() if len(vals) == 0}
        var_groups = {gname: vals for gname, vals in bound_groups.items() if len(vals) > 1}
        for c in callee.constraints:
            ftvs = c.free_tvars()
            if ftvs & empty_groups:
                continue
            hit_vars = [g for g in var_groups if g in ftvs]
            if len(hit_vars) == 1:
                g = hit_vars[0]
                for v in var_groups[g]:
                    sub_t = dict(tmap)
                    sub_t[g] = TVar(v)
                    constraints.append(c.subst(sub_t, amap))
            else:
                constraints.append(c.subst(tmap, amap))

        # 3b. Expand parametric DestinationStyleOpInterface, OffsetSizeAndStrideOpInterface,
        # IndexingMapOpInterface, and func.call_indirect
        if "DestinationStyleOpInterface" in callee.traits.parametric:
            try:
                dps_cs, dps_opqs = expand_dps_constraints(
                    callee.name, callee.inputs, callee.outputs, in_g, out_g
                )
            except ValueError as e:
                raise UnsatError(f"{name}: node {n.id} ({e})") from e
            constraints.extend(dps_cs)
            opaques.extend(dps_opqs)
        try:
            expand_offset_size_stride_checks(callee.name, in_g, props)
            constraints.extend(expand_indexing_map_constraints(callee.name, in_g, props))
            constraints.extend(expand_dialect_op_constraints(callee.name, in_g, out_g, props, node=n))
        except ValueError as e:
            raise UnsatError(f"{name}: node {n.id} ({e})") from e
        if callee.name == "func.call_indirect":
            callee_v = in_g.get("callee", ())
            call_args = in_g.get("callee_operands", ())
            call_res = out_g.get("results", ())
            if len(callee_v) == 1:
                constraints.append(Eq(
                    TVar(callee_v[0]),
                    FnT(tuple(TVar(v) for v in call_args), tuple(TVar(v) for v in call_res)),
                ))

        # 4. Instantiate RegionFlow constraints (unified region type flow, incl. multi-block exits)
        for rf in callee.structure.flows:
            src_list = _resolve_flow_endpoints(rf.src, in_g, out_g, n)
            dst_list = _resolve_flow_endpoints(rf.dst, in_g, out_g, n)
            for srcs in src_list:
                for dsts in dst_list:
                    if len(srcs) != len(dsts):
                        raise UnsatError(
                            f"{name}: node {n.id} ({n.op}) RegionFlow arity mismatch {rf.src} ({len(srcs)}) -> {rf.dst} ({len(dsts)})"
                        )
                    for sv, dv in zip(srcs, dsts):
                        if rf.compat == "eq":
                            constraints.append(Eq(TVar(sv), TVar(dv)))
                        elif rf.compat == "shape_compat":
                            constraints.append(ShapeCompat(TVar(sv), TVar(dv)))
                        else:
                            raise ValueError(f"Unknown RegionFlow compat mode: {rf.compat!r}")

        # 5. Instantiate Opaque constraints
        for o in callee.traits.opaque:
            sub_terms = tuple(
                t.subst(tmap, amap) if isinstance(t, TypeTerm) else t.subst(amap)
                for t in o.dep_terms
            )
            opaques.append(Opaque(o.id, sub_terms, o.summary))

        # 6. Collect Symbols (User roles + callee's free_syms)
        for srole in callee.symbols:
            if srole.kind == "user" and srole.ref_attr:
                ref_term = amap.get(srole.ref_attr)
                ref_key = (
                    ref_term.value if isinstance(ref_term, AttrVal) and isinstance(ref_term.value, str)
                    else (f"${ref_term.name}" if isinstance(ref_term, AttrVar) else str(ref_term))
                )
                exp_sig = srole.expected_sig.subst(tmap, amap) if srole.expected_sig is not None else None
                if exp_sig is None and n.op == "func.call":
                    exp_sig = FnT(
                        tuple(TVar(v) for v in n.inputs),
                        tuple(TVar(v) for v in n.outputs),
                    )
                free_syms.append((ref_key, exp_sig))
                if ref_term is not None and exp_sig is not None:
                    constraints.append(SymSig(ref_term, exp_sig))
        for rname, rsig in callee.free_syms:
            sub_sig = rsig.subst(tmap, amap) if rsig is not None else None
            free_syms.append((rname, sub_sig))

        # 7. Collect Effects
        if callee.effects.may_ub:
            may_ub = True
        if callee.effects.may_not_terminate:
            may_not_terminate = True
        if callee.effects.unknown_effects:
            unknown_effects = True
            opaque_effect_vals.update(n.inputs)
            opaque_effect_vals.update(n.outputs)

        port_vals = {**in_g, **out_g}
        for eff in callee.effects.effects:
            if eff.target is None:
                raw_effects.append((n.id, eff, None))
                # Unknown-target effect may alias values passed into this node
                opaque_effect_vals.update(n.inputs)
            elif eff.target in port_vals:
                for v in port_vals[eff.target]:
                    raw_effects.append((n.id, eff, v))
            else:
                raw_effects.append((n.id, eff, None))

    # Build external lifted AttrSpecs
    ext_attr_names = sorted(lifted_specs)
    ext_attrs: List[AttrSpec] = []
    for aname in ext_attr_names:
        specs = lifted_specs[aname]
        req = any(s.required for s in specs)
        dflt = specs[0].default if not req else None
        # Domain constraints are already added to `constraints` and will be intersected by simplify()
        dom = specs[0].domain if len(specs) == 1 else None
        ext_attrs.append(AttrSpec(name=aname, required=req, default=dflt, domain=dom))

    # 0. Machine-checked Lean 4 closed-core pre-check on all pure core constraints:
    # runs `KernelCore.simplifyFormula` (back-substitution + exact ground evaluation +
    # maximal port-lattice emptiness + transitive strict width-order cycle detection).
    # Soundness theorems (`simplifyFormula_unsat_sound`, `isResidualUnsat_sound`) guarantee
    # 0 false rejects!
    if kernel_available() and constraints:
        kres = kernel_simplify(constraints, opaques)
        if kres.get("status") == "unsat":
            raise UnsatError(
                f"{name}: Lean 4 kernel proved core constraints unsatisfiable"
            )

    # Run algebraic simplification & variable elimination (handling Attr/Dim/ShapeVar/etc.)
    sim = simplify(
        constraints=constraints,
        external_tvars=ext_ports,
        external_avars=ext_attr_names,
        opaque=opaques,
    )

    # Update lifted AttrSpec domains from simplified AttrDomain constraints if tightened
    dom_by_attr: Dict[str, Tuple[str, Any]] = {}
    for c in sim.constraints:
        if isinstance(c, AttrDomain) and isinstance(c.attr, AttrVar):
            dom_by_attr[c.attr.name] = (c.domain, c.spec)
    final_attrs = tuple(
        AttrSpec(a.name, a.required, a.default, dom_by_attr.get(a.name, a.domain), a.summary)
        for a in ext_attrs
    )

    # Substitute simplified types into free_syms
    tmap_final = dict(sim.type_subst)
    amap_final = dict(sim.attr_subst)
    dedup_syms: List[Tuple[str, Optional[TypeTerm]]] = []
    seen_syms: Set[Tuple[str, Optional[TypeTerm]]] = set()
    for rname, rsig in free_syms:
        if rname.startswith("$") and rname[1:] in amap_final:
            av = amap_final[rname[1:]]
            if isinstance(av, AttrVal) and isinstance(av.value, str):
                rname = av.value
        sub_sig = rsig.subst(tmap_final, amap_final) if rsig is not None else None
        item = (rname, sub_sig)
        if item not in seen_syms:
            seen_syms.add(item)
            dedup_syms.append(item)

    # Structure, captures, allocation scope
    captures, needs_ssacfg, alloc_scope, auto_alloc_vals = _collect_structure_and_captures(graph, registry)
    escaping_allocs = tuple(sorted(v for v in auto_alloc_vals if v in ext_out))

    # Sound local-allocation effect elimination:
    # An internal value v is purely local iff:
    #   - v is allocated inside G (has an Alloc effect on v)
    #   - v is NOT an external input/output and NOT a capture
    #   - v never enters an unknown-effect / global-effect node
    #   - every node using v ONLY references v via targeted effects on v (never escapes into a non-effecting output / view)
    alloc_vals: Set[str] = {v for _, eff, v in raw_effects if eff.kind == "Alloc" and v is not None}
    # Check escape: a value escapes if it is in ext_ports, captures, opaque_effect_vals, or passed to a node that produces an output/view without being purely a Read/Write/Free sink
    escaped: Set[str] = set(ext_ports) | set(captures) | set(opaque_effect_vals)
    # Conservative check: if any node takes v as input and produces ANY output that is not a scalar/primitive, or takes v without having an explicit effect on v, treat v as potentially escaping via aliasing
    targeted_by_node: Dict[Tuple[str, str], Set[str]] = {}
    for nid, eff, v in raw_effects:
        if v is not None:
            targeted_by_node.setdefault((nid, v), set()).add(eff.kind)
    for n in all_nodes:
        callee = registry.get(n.op).schema
        for v in n.inputs:
            if v in alloc_vals:
                kinds = targeted_by_node.get((n.id, v), set())
                # Only Read/Write/Free directly on v (e.g. memref.load/store/dealloc) keep v non-escaping;
                # passing v to a pure view op (subview/cast) or unknown op could alias v to its outputs.
                if not kinds or not (kinds <= {"Read", "Write", "Free"}):
                    escaped.add(v)
                elif callee.symbols:  # e.g. call passing pointer out
                    escaped.add(v)

    local_non_escaping = alloc_vals - escaped

    # Filter & remap effects to composite external ports
    final_effects: List[Effect] = []
    seen_eff: Set[Effect] = set()
    for _, eff, v in raw_effects:
        if v is not None and v in local_non_escaping:
            continue  # Eliminated purely local scratch allocation/access!
        if v is None:
            mapped = Effect(eff.kind, eff.resource, None)
        elif v in ext_ports:
            mapped = Effect(eff.kind, eff.resource, v)
        else:
            # Effect on an internal non-local value (e.g. view of an input): conservatively keep resource with target=None
            mapped = Effect(eff.kind, eff.resource, None)
        if mapped not in seen_eff:
            seen_eff.add(mapped)
            final_effects.append(mapped)

    effects_spec = EffectsSpec(
        effects=tuple(sorted(final_effects, key=lambda e: e.pretty())),
        may_ub=may_ub,
        may_not_terminate=may_not_terminate,
        unknown_effects=unknown_effects,
    )

    in_groups = tuple(PortGroup(p, "one") for p in ext_in)
    out_groups = tuple(PortGroup(p, "one") for p in ext_out)

    structure = StructureSpec(
        regions=(),
        flows=(),
        isolated_from_above=(len(captures) == 0),
        alloc_scope=alloc_scope,
        has_successors=False,
        captures=captures,
        needs_ssacfg=needs_ssacfg,
        escaping_allocs=escaping_allocs,
    )

    derived_traits = _compute_derived_traits(in_groups, out_groups, sim, structure, effects_spec)
    traits = TraitsSpec(derived=derived_traits, parametric=frozenset(), opaque=sim.opaque)

    schema = Schema(
        name=name,
        inputs=in_groups,
        outputs=out_groups,
        attrs=final_attrs,
        constraints=sim.constraints,
        structure=structure,
        symbols=(),
        effects=effects_spec,
        traits=traits,
        free_syms=tuple(dedup_syms),
        existentials=sim.existentials,
    )
    return Op(schema=schema, impl=graph)
