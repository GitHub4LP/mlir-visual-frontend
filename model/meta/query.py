"""Frontend and AI query layer over the unified 6-dim Schema.

Provides fast algebraic queries that treat native MLIR ops and derived
composite ops identically:
  - port_summary(schema, port)
  - connectable(src, src_port, dst, dst_port) / type_connectable(ty, dst, dst_port)
  - suggest_ops(registry, source)
  - ai_spec(schema)
"""
from __future__ import annotations

from dataclasses import dataclass
from typing import Any, Dict, List, Optional, Tuple, Union

from .check import Verdict
from .constraints import (
    Bitwidth,
    Constraint,
    ContainerEq,
    ElemEq,
    ElemKindIn,
    Eq,
    KindIn,
    Opaque,
    ShapeEq,
    Signless,
    WidthOrder,
)
from .kernel_client import kernel_available, kernel_project_schema, kernel_simplify
from .schema import Registry, Schema
from .simplify import UnsatError, simplify
from .types import AttrTerm, AttrVar, TVar, TypeTerm


@dataclass(frozen=True)
class PortSummary:
    port: str
    direction: str  # "in" | "out" | "unknown"
    arity: str      # "one" | "opt" | "var" | "unknown"
    kinds: Optional[Tuple[str, ...]] = None
    elem_kinds: Optional[Tuple[str, ...]] = None
    signless: bool = False
    bitwidths: Tuple[Tuple[str, int], ...] = ()
    relations: Tuple[str, ...] = ()
    opaques: Tuple[str, ...] = ()

    def to_dict(self) -> Dict[str, Any]:
        d: Dict[str, Any] = {
            "port": self.port,
            "direction": self.direction,
            "arity": self.arity,
        }
        if self.kinds is not None:
            d["kinds"] = list(self.kinds)
        if self.elem_kinds is not None:
            d["elem_kinds"] = list(self.elem_kinds)
        if self.signless:
            d["signless"] = True
        if self.bitwidths:
            d["bitwidths"] = [f"{op}{w}" for op, w in self.bitwidths]
        if self.relations:
            d["relations"] = list(self.relations)
        if self.opaques:
            d["opaques"] = list(self.opaques)
        return d


def port_summary(schema: Schema, port: str) -> PortSummary:
    direction = "unknown"
    arity = "unknown"
    for p in schema.inputs:
        if p.name == port:
            direction, arity = "in", p.arity
            break
    if direction == "unknown":
        for p in schema.outputs:
            if p.name == port:
                direction, arity = "out", p.arity
                break

    kinds: Optional[frozenset[str]] = None
    elem_kinds: Optional[frozenset[str]] = None
    signless = False
    bitwidths: List[Tuple[str, int]] = []
    relations: List[str] = []

    def _other(a: TypeTerm, b: TypeTerm) -> Optional[str]:
        if isinstance(a, TVar) and a.name == port:
            return b.pretty() if not isinstance(b, TVar) else b.name
        if isinstance(b, TVar) and b.name == port:
            return a.pretty() if not isinstance(a, TVar) else a.name
        return None

    for c in schema.constraints:
        if isinstance(c, KindIn) and isinstance(c.t, TVar) and c.t.name == port:
            kinds = c.kinds if kinds is None else (kinds & c.kinds)
        elif isinstance(c, ElemKindIn) and isinstance(c.t, TVar) and c.t.name == port:
            elem_kinds = c.kinds if elem_kinds is None else (elem_kinds & c.kinds)
        elif isinstance(c, Signless) and isinstance(c.t, TVar) and c.t.name == port:
            signless = True
        elif isinstance(c, Bitwidth) and isinstance(c.t, TVar) and c.t.name == port:
            bitwidths.append((c.op, c.val))
        elif isinstance(c, Eq):
            o = _other(c.lhs, c.rhs)
            if o is not None and o != port:
                relations.append(f"eq:{o}")
        elif isinstance(c, ShapeEq):
            o = _other(c.a, c.b)
            if o is not None and o != port:
                relations.append(f"shape_eq:{o}")
        elif isinstance(c, ElemEq):
            o = _other(c.a, c.b)
            if o is not None and o != port:
                relations.append(f"elem_eq:{o}")
        elif isinstance(c, ContainerEq):
            o = _other(c.a, c.b)
            if o is not None and o != port:
                relations.append(f"container_eq:{o}")
        elif isinstance(c, WidthOrder):
            if isinstance(c.a, TVar) and c.a.name == port:
                bname = c.b.name if isinstance(c.b, TVar) else c.b.pretty()
                relations.append(f"width{c.op}{bname}")
            elif isinstance(c.b, TVar) and c.b.name == port:
                aname = c.a.name if isinstance(c.a, TVar) else c.a.pretty()
                inv = {"<": ">", ">": "<", "<=": ">=", ">=": "<=", "==": "=="}[c.op]
                relations.append(f"width{inv}{aname}")

    # Enrich with machine-checked Lean 4 maximal PortLattice + transitive inter-port relations
    # (captures domains propagated across Eq chains and hidden internal existentials!).
    if kernel_available() and schema.constraints:
        all_ports = list(schema.port_names())
        if port not in all_ports:
            all_ports.append(port)
        proj = kernel_project_schema(schema.constraints, all_ports, schema.traits.opaque)
        pl_by_port = {pl["port"]: pl for pl in proj.get("portLattices", ())}
        pl = pl_by_port.get(port)
        if pl is not None:
            if pl.get("allowedKinds") is not None:
                kset = frozenset(pl["allowedKinds"])
                kinds = kset if kinds is None else (kinds & kset)
            if pl.get("allowedElemKinds") is not None:
                ekset = frozenset(pl["allowedElemKinds"])
                elem_kinds = ekset if elem_kinds is None else (elem_kinds & ekset)
            if pl.get("signless"):
                signless = True
            for peer in pl.get("eqPorts", ()):
                relations.append(f"eq:{peer}")
            for peer in pl.get("shapeEqPorts", ()):
                relations.append(f"shape_eq:{peer}")
            for peer in pl.get("elemEqPorts", ()):
                relations.append(f"elem_eq:{peer}")
            for peer in pl.get("containerEqPorts", ()):
                relations.append(f"container_eq:{peer}")
        for a, b in proj.get("widthLtPairs", ()):
            if a == port:
                relations.append(f"width<{b}")
            elif b == port:
                relations.append(f"width>{a}")

    opaques = tuple(
        o.id for o in schema.traits.opaque
        if not o.dep_terms or port in o.dep_ports()
    )
    return PortSummary(
        port=port,
        direction=direction,
        arity=arity,
        kinds=tuple(sorted(kinds)) if kinds is not None else None,
        elem_kinds=tuple(sorted(elem_kinds)) if elem_kinds is not None else None,
        signless=signless,
        bitwidths=tuple(bitwidths),
        relations=tuple(dict.fromkeys(relations)),
        opaques=opaques,
    )


def _prefix_constraints(schema: Schema, prefix: str) -> List[Constraint]:
    tmap: Dict[str, TypeTerm] = {}
    amap: Dict[str, AttrTerm] = {}
    for c in schema.constraints:
        for v in c.free_tvars():
            tmap[v] = TVar(f"{prefix}{v}")
        for a in c.free_avars():
            amap[a] = AttrVar(f"{prefix}{a}")
    return [c.subst(tmap, amap) for c in schema.constraints]


def _relevant_opaques(schema: Schema, port: str) -> List[Opaque]:
    return [o for o in schema.traits.opaque if not o.dep_terms or port in o.dep_ports()]


def connectable(
    src: Schema,
    src_port: str,
    dst: Schema,
    dst_port: str,
    *,
    src_type: Optional[TypeTerm] = None,
    dst_type: Optional[TypeTerm] = None,
) -> Verdict:
    """Fast algebraic compatibility check between src.src_port and dst.dst_port."""
    cs: List[Constraint] = []
    cs.extend(_prefix_constraints(src, "s."))
    cs.extend(_prefix_constraints(dst, "d."))
    cs.append(Eq(TVar(f"s.{src_port}"), TVar(f"d.{dst_port}")))
    if src_type is not None:
        cs.append(Eq(TVar(f"s.{src_port}"), src_type))
    if dst_type is not None:
        cs.append(Eq(TVar(f"d.{dst_port}"), dst_type))

    if kernel_available() and cs:
        kres = kernel_simplify(cs)
        if kres.get("status") == "unsat":
            return Verdict("reject", reasons=("Lean 4 kernel proved ports incompatible",))

    try:
        simplify(cs)
    except UnsatError as e:
        return Verdict("reject", reasons=(str(e),))

    ops = _relevant_opaques(src, src_port) + _relevant_opaques(dst, dst_port)
    if ops:
        return Verdict("unknown", opaques=tuple(ops))
    return Verdict("accept")


def type_connectable(ty: TypeTerm, dst: Schema, dst_port: str) -> Verdict:
    """Fast algebraic check: can concrete type `ty` feed `dst.dst_port`?"""
    cs = list(dst.constraints)
    cs.append(Eq(TVar(dst_port), ty))
    if kernel_available():
        kres = kernel_simplify(cs)
        if kres.get("status") == "unsat":
            return Verdict("reject", reasons=("Lean 4 kernel proved concrete type incompatible",))
    try:
        simplify(cs)
    except UnsatError as e:
        return Verdict("reject", reasons=(str(e),))
    ops = _relevant_opaques(dst, dst_port)
    if ops:
        return Verdict("unknown", opaques=tuple(ops))
    return Verdict("accept")


def suggest_ops(
    registry: Registry,
    source: Union[TypeTerm, Tuple[Schema, str]],
    *,
    pure_only: bool = False,
    include_unknown: bool = True,
) -> List[Tuple[str, str, Verdict]]:
    """Return connectable (opname, input_port, verdict) across native & composite ops."""
    hits: List[Tuple[str, str, Verdict]] = []
    for opname in registry.names():
        op = registry.get(opname)
        if pure_only and not op.schema.effects.is_pure():
            continue
        for p in op.schema.inputs:
            if isinstance(source, tuple):
                src_schema, src_port = source
                v = connectable(src_schema, src_port, op.schema, p.name)
            else:
                v = type_connectable(source, op.schema, p.name)
            if v.status == "accept" or (include_unknown and v.status == "unknown"):
                hits.append((opname, p.name, v))
    hits.sort(key=lambda item: (item[2].status != "accept", item[0], item[1]))
    return hits


def ai_spec(schema: Schema) -> Dict[str, Any]:
    """Compact 6-dim structured specification for AI reasoning & prompt injection."""
    traits = sorted(schema.traits.derived | schema.traits.parametric)
    return {
        "op": schema.name,
        "inputs": [port_summary(schema, p.name).to_dict() for p in schema.inputs],
        "outputs": [port_summary(schema, p.name).to_dict() for p in schema.outputs],
        "attrs": {
            spec.name: {
                "required": spec.required,
                **({"default": spec.default} if spec.default is not None else {}),
                **({"domain": spec.domain[0]} if spec.domain is not None else {}),
            }
            for spec in schema.attrs
        },
        "regions": {
            "count": len(schema.structure.regions),
            "isolated": schema.structure.isolated_from_above,
            "flows": [
                {"src": f.src, "dst": f.dst, "compat": f.compat}
                for f in schema.structure.flows
            ],
        },
        "symbols": [
            {"kind": s.kind, **({"ref_attr": s.ref_attr} if s.ref_attr else {})}
            for s in schema.symbols
        ],
        "effects": {
            "list": [
                {"kind": e.kind, "resource": e.resource, **({"target": e.target} if e.target else {})}
                for e in schema.effects.effects
            ],
            "unknown": schema.effects.unknown_effects,
        },
        "traits": traits,
        "opaques": [o.id for o in schema.traits.opaque],
    }
