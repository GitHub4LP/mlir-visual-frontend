"""Six-dimensional unified Schema and Op = <Schema, Impl> (spec/unified-metamodel.md §1-§2)."""
from __future__ import annotations

from dataclasses import dataclass, field
from typing import Any, Dict, Mapping, Optional, Tuple, Union

from .constraints import AttrDomain, Constraint, Opaque
from .types import AttrTerm, AttrVal, TypeTerm, _freeze


# ---------------------------------------------------------------------------
# 1. Ports
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class PortGroup:
    name: str
    arity: str = "one"  # "one" | "opt" | "var"

    def __post_init__(self) -> None:
        if self.arity not in ("one", "opt", "var"):
            raise ValueError(f"Invalid port arity: {self.arity!r}")

    def to_dict(self) -> dict[str, Any]:
        return {"name": self.name, "arity": self.arity}


# ---------------------------------------------------------------------------
# 2. Attributes (Properties only; Metadata is strictly excluded from Schema)
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class AttrSpec:
    name: str
    required: bool = True
    default: Any = None
    domain: Optional[Tuple[str, Any]] = None  # (domain_kind, spec)
    summary: str = ""

    def __post_init__(self) -> None:
        if self.default is not None:
            object.__setattr__(self, "default", _freeze(self.default))
        if self.domain is not None:
            dk, sp = self.domain
            if dk == "enum" and isinstance(sp, (list, set, tuple)):
                sp = frozenset(_freeze(sp))
            else:
                sp = _freeze(sp)
            object.__setattr__(self, "domain", (dk, sp))

    def to_dict(self) -> dict[str, Any]:
        d: dict[str, Any] = {"name": self.name, "required": self.required}
        if self.default is not None:
            d["default"] = list(self.default) if isinstance(self.default, tuple) else self.default
        if self.domain is not None:
            dk, sp = self.domain
            d["domain"] = {"kind": dk, "spec": sorted(sp) if isinstance(sp, frozenset) else sp}
        if self.summary:
            d["summary"] = self.summary
        return d


# ---------------------------------------------------------------------------
# 3. Regions & Structure
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class RegionFlow:
    """Unified control/data type-flow edge between parent op and its regions.

    Endpoint syntax:
      - "in:<port_name>" or "in:<index>"
      - "out:<port_name>" or "out:<index>"
      - "region:<r>:arg:<k>"
      - "region:<r>:term:<k>"
    """
    src: str
    dst: str
    compat: str = "eq"  # "eq" | "shape_compat"

    def to_dict(self) -> dict[str, Any]:
        return {"src": self.src, "dst": self.dst, "compat": self.compat}


@dataclass(frozen=True)
class RegionSpec:
    name: str
    kind: str = "SSACFG"  # "SSACFG" | "Graph"
    single_block: bool = True
    terminator: Optional[str] = None
    arg_count: Optional[int] = None
    term_arity: Optional[int] = None

    def to_dict(self) -> dict[str, Any]:
        return {
            "name": self.name,
            "kind": self.kind,
            "single_block": self.single_block,
            "terminator": self.terminator,
            "arg_count": self.arg_count,
            "term_arity": self.term_arity,
        }


@dataclass(frozen=True)
class StructureSpec:
    regions: Tuple[RegionSpec, ...] = ()
    flows: Tuple[RegionFlow, ...] = ()
    isolated_from_above: bool = False
    alloc_scope: bool = False
    has_successors: bool = False
    captures: Tuple[str, ...] = ()
    needs_ssacfg: bool = False
    escaping_allocs: Tuple[str, ...] = ()

    def to_dict(self) -> dict[str, Any]:
        return {
            "regions": [r.to_dict() for r in self.regions],
            "flows": [f.to_dict() for f in self.flows],
            "isolated_from_above": self.isolated_from_above,
            "alloc_scope": self.alloc_scope,
            "has_successors": self.has_successors,
            "captures": list(self.captures),
            "needs_ssacfg": self.needs_ssacfg,
            "escaping_allocs": list(self.escaping_allocs),
        }


# ---------------------------------------------------------------------------
# 4. Symbols
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class SymbolRole:
    kind: str  # "definer" | "table" | "user"
    name_attr: Optional[str] = None
    vis_attr: Optional[str] = None
    ref_attr: Optional[str] = None
    expected_sig: Optional[TypeTerm] = None

    def __post_init__(self) -> None:
        if self.kind not in ("definer", "table", "user"):
            raise ValueError(f"Invalid symbol role kind: {self.kind!r}")

    def to_dict(self) -> dict[str, Any]:
        d: dict[str, Any] = {"kind": self.kind}
        if self.name_attr:
            d["name_attr"] = self.name_attr
        if self.vis_attr:
            d["vis_attr"] = self.vis_attr
        if self.ref_attr:
            d["ref_attr"] = self.ref_attr
        if self.expected_sig is not None:
            d["expected_sig"] = self.expected_sig.to_dict()
        return d


# ---------------------------------------------------------------------------
# 5. Effects & Semantics
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class Effect:
    kind: str  # "Read" | "Write" | "Alloc" | "Free"
    resource: str = "Default"
    target: Optional[str] = None  # port name (on Schema) or None (global/unknown)

    def __post_init__(self) -> None:
        if self.kind not in ("Read", "Write", "Alloc", "Free"):
            raise ValueError(f"Invalid effect kind: {self.kind!r}")

    def to_dict(self) -> dict[str, Any]:
        return {"kind": self.kind, "resource": self.resource, "target": self.target}

    def pretty(self) -> str:
        t = f"({self.target})" if self.target else ""
        r = f"@{self.resource}" if self.resource != "Default" else ""
        return f"{self.kind}{t}{r}"


@dataclass(frozen=True)
class EffectsSpec:
    effects: Tuple[Effect, ...] = ()
    may_ub: bool = False
    may_not_terminate: bool = False
    unknown_effects: bool = False

    def is_pure(self) -> bool:
        return not self.effects and not self.unknown_effects

    def is_speculatable(self) -> bool:
        return self.is_pure() and not self.may_ub and not self.may_not_terminate

    def to_dict(self) -> dict[str, Any]:
        return {
            "effects": [e.to_dict() for e in self.effects],
            "may_ub": self.may_ub,
            "may_not_terminate": self.may_not_terminate,
            "unknown_effects": self.unknown_effects,
        }


# ---------------------------------------------------------------------------
# 6. Traits & Interfaces
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class TraitsSpec:
    derived: frozenset[str] = frozenset()
    parametric: frozenset[str] = frozenset()
    opaque: Tuple[Opaque, ...] = ()

    def to_dict(self) -> dict[str, Any]:
        return {
            "derived": sorted(self.derived),
            "parametric": sorted(self.parametric),
            "opaque": [o.to_dict() for o in self.opaque],
        }


# ---------------------------------------------------------------------------
# Unified 6-Dim Schema
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class Schema:
    name: str
    inputs: Tuple[PortGroup, ...] = ()
    outputs: Tuple[PortGroup, ...] = ()
    attrs: Tuple[AttrSpec, ...] = ()
    constraints: Tuple[Constraint, ...] = ()
    structure: StructureSpec = field(default_factory=StructureSpec)
    symbols: Tuple[SymbolRole, ...] = ()
    effects: EffectsSpec = field(default_factory=EffectsSpec)
    traits: TraitsSpec = field(default_factory=TraitsSpec)
    free_syms: Tuple[Tuple[str, Optional[TypeTerm]], ...] = ()
    existentials: Tuple[str, ...] = ()

    def port_names(self) -> Tuple[str, ...]:
        return tuple(p.name for p in self.inputs) + tuple(p.name for p in self.outputs)

    def attr_names(self) -> Tuple[str, ...]:
        return tuple(a.name for a in self.attrs)

    def to_dict(self) -> dict[str, Any]:
        return {
            "name": self.name,
            "inputs": [p.to_dict() for p in self.inputs],
            "outputs": [p.to_dict() for p in self.outputs],
            "attrs": [a.to_dict() for a in self.attrs],
            "constraints": [c.to_dict() for c in self.constraints],
            "structure": self.structure.to_dict(),
            "symbols": [s.to_dict() for s in self.symbols],
            "effects": self.effects.to_dict(),
            "traits": self.traits.to_dict(),
            "free_syms": [
                {"ref": r, "sig": s.to_dict() if s is not None else None}
                for r, s in self.free_syms
            ],
            "existentials": list(self.existentials),
        }

    def pretty(self) -> str:
        ins = ", ".join(f"{p.name}{'' if p.arity == 'one' else ('?' if p.arity == 'opt' else '*')}" for p in self.inputs)
        outs = ", ".join(f"{p.name}{'' if p.arity == 'one' else ('?' if p.arity == 'opt' else '*')}" for p in self.outputs)
        attrs = ", ".join(f"${a.name}{'' if a.required else '?'}" for a in self.attrs)
        hdr = f"op {self.name}({ins}) -> ({outs})"
        if attrs:
            hdr += f" [{attrs}]"
        lines = [hdr]
        if self.traits.derived:
            lines.append("  traits: " + ", ".join(sorted(self.traits.derived)))
        if self.existentials:
            lines.append("  exists: " + ", ".join(self.existentials))
        for c in self.constraints:
            lines.append("  where: " + c.pretty())
        if self.effects.effects or self.effects.may_ub or self.effects.may_not_terminate or self.effects.unknown_effects:
            parts = [e.pretty() for e in self.effects.effects]
            if self.effects.may_ub:
                parts.append("may_ub")
            if self.effects.may_not_terminate:
                parts.append("may_not_terminate")
            if self.effects.unknown_effects:
                parts.append("unknown_effects")
            lines.append("  effects: " + ", ".join(parts))
        if self.free_syms:
            fs = ", ".join(f"@{r}: {s.pretty() if s else '?'}" for r, s in self.free_syms)
            lines.append("  free_syms: " + fs)
        if self.structure.captures:
            lines.append("  captures: " + ", ".join(self.structure.captures))
        for o in self.traits.opaque:
            lines.append("  opaque: " + o.pretty())
        return "\n".join(lines)


# ---------------------------------------------------------------------------
# Graph IR & Op = <Schema, Impl>
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class Node:
    id: str
    op: str
    inputs: Tuple[str, ...] = ()
    outputs: Tuple[str, ...] = ()
    props: Tuple[Tuple[str, Any], ...] = ()
    metadata: Tuple[Tuple[str, Any], ...] = ()  # discardable; ignored by derivation
    regions: Tuple["Region", ...] = ()
    successors: Tuple[str, ...] = ()

    def __post_init__(self) -> None:
        if isinstance(self.props, Mapping):
            object.__setattr__(self, "props", tuple(sorted((k, _freeze(v)) for k, v in self.props.items())))
        if isinstance(self.metadata, Mapping):
            object.__setattr__(self, "metadata", tuple(sorted((k, _freeze(v)) for k, v in self.metadata.items())))

    def prop_dict(self) -> dict[str, Any]:
        return dict(self.props)


@dataclass(frozen=True)
class Block:
    name: str
    args: Tuple[str, ...] = ()
    nodes: Tuple[Node, ...] = ()


@dataclass(frozen=True)
class Region:
    blocks: Tuple[Block, ...] = ()
    kind: str = "SSACFG"  # "SSACFG" | "Graph"


@dataclass(frozen=True)
class PrimitiveImpl:
    dialect: str
    name: str


@dataclass(frozen=True)
class ExternalImpl:
    decl: str


@dataclass(frozen=True)
class GraphImpl:
    inputs: Tuple[str, ...]
    outputs: Tuple[str, ...]
    body: Region

    def all_nodes(self) -> Tuple[Node, ...]:
        out: list[Node] = []

        def walk(reg: Region) -> None:
            for blk in reg.blocks:
                for n in blk.nodes:
                    out.append(n)
                    for r in n.regions:
                        walk(r)

        walk(self.body)
        return tuple(out)


Impl = Union[PrimitiveImpl, GraphImpl, ExternalImpl]


@dataclass(frozen=True)
class Op:
    schema: Schema
    impl: Impl


class Registry:
    """Uniform op registry: native and composite ops share the exact same interface."""

    def __init__(self) -> None:
        self._ops: Dict[str, Op] = {}

    def register(self, op: Op) -> None:
        self._ops[op.schema.name] = op

    def get(self, name: str) -> Op:
        if name not in self._ops:
            raise KeyError(f"Unknown op: {name!r}")
        return self._ops[name]

    def __contains__(self, name: str) -> bool:
        return name in self._ops

    def names(self) -> Tuple[str, ...]:
        return tuple(sorted(self._ops))
