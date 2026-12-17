"""Module-level nested SymbolTable & visibility verification (MLIR Symbol semantics).

Implements:
  - SymbolEntry(name, visibility, sig, op)
  - SymbolTable(entries, children) with duplicate-definition checking
  - resolve_symbol(table, ref) supporting flat `@foo` and nested `@sub::@foo`
    with MLIR visibility rules (`public`, `private`, `nested`)
  - verify_module_symbols(nodes, registry) checking definitions, references,
    visibility, and signature compatibility
"""
from __future__ import annotations

from dataclasses import dataclass, field
from typing import Dict, List, Optional, Sequence, Tuple

from .schema import Node, Registry
from .types import FnT, TypeTerm, parse_type


@dataclass(frozen=True)
class SymbolEntry:
    name: str
    visibility: str = "public"  # "public" | "private" | "nested"
    sig: Optional[TypeTerm] = None
    op: str = ""

    def __post_init__(self) -> None:
        if self.visibility not in ("public", "private", "nested"):
            raise ValueError(f"Invalid symbol visibility: {self.visibility!r}")


@dataclass
class SymbolTable:
    name: str = ""
    entries: Dict[str, SymbolEntry] = field(default_factory=dict)
    children: Dict[str, "SymbolTable"] = field(default_factory=dict)

    def define(self, entry: SymbolEntry) -> Optional[str]:
        if entry.name in self.entries:
            return f"Duplicate symbol definition @{entry.name} in table {self.name or '<root>'}"
        self.entries[entry.name] = entry
        return None


def _parse_ref(ref: str) -> Tuple[str, ...]:
    parts = [p.strip().lstrip("@") for p in ref.split("::") if p.strip()]
    return tuple(parts)


def resolve_symbol(table: SymbolTable, ref: str) -> Tuple[Optional[SymbolEntry], Optional[str]]:
    """Resolve `@foo` or `@sub::@foo` in `table` with MLIR visibility rules."""
    parts = _parse_ref(ref)
    if not parts:
        return None, f"Empty symbol reference: {ref!r}"
    if len(parts) == 1:
        ent = table.entries.get(parts[0])
        if ent is None:
            return None, f"Undefined symbol @{parts[0]}"
        return ent, None

    # Nested reference: walk intermediate SymbolTables (must be public or nested, never private)
    cur = table
    for idx, seg in enumerate(parts[:-1]):
        ent = cur.entries.get(seg)
        if ent is None:
            return None, f"Undefined symbol table @{seg} in {ref}"
        if idx > 0 and ent.visibility == "private":
            return None, f"Cannot traverse private symbol table @{seg} in {ref}"
        child = cur.children.get(seg)
        if child is None:
            return None, f"Symbol @{seg} is not a SymbolTable in {ref}"
        cur = child

    leaf = cur.entries.get(parts[-1])
    if leaf is None:
        return None, f"Undefined nested symbol @{parts[-1]} in {ref}"
    if leaf.visibility == "private":
        return None, f"Cannot reference private symbol @{parts[-1]} from outside table @{cur.name}"
    return leaf, None


def verify_module_symbols(
    nodes: Sequence[Node],
    registry: Registry,
) -> Tuple[SymbolTable, Tuple[str, ...]]:
    """Build a nested SymbolTable from top-level module nodes and verify all symbol uses."""
    root = SymbolTable(name="")
    errors: List[str] = []

    def build_table(ns: Sequence[Node], tbl: SymbolTable) -> None:
        for n in ns:
            callee = registry.get(n.op).schema
            props = n.prop_dict()
            is_def = any(r.kind == "definer" for r in callee.symbols)
            is_tbl = any(r.kind == "table" for r in callee.symbols)
            sym_name = props.get("sym_name")
            if is_def and isinstance(sym_name, str):
                vis = props.get("sym_visibility", "public")
                raw_sig = props.get("function_type")
                sig = parse_type(raw_sig) if isinstance(raw_sig, str) else (raw_sig if isinstance(raw_sig, TypeTerm) else None)
                err = tbl.define(SymbolEntry(sym_name, str(vis), sig, n.op))
                if err:
                    errors.append(err)
            if is_tbl:
                child_name = sym_name if isinstance(sym_name, str) else n.id
                child = SymbolTable(name=child_name)
                tbl.children[child_name] = child
                for r in n.regions:
                    for b in r.blocks:
                        build_table(b.nodes, child)

    build_table(nodes, root)

    def check_uses(ns: Sequence[Node], tbl: SymbolTable) -> None:
        for n in ns:
            callee = registry.get(n.op).schema
            props = n.prop_dict()
            for r in callee.symbols:
                if r.kind == "user" and r.ref_attr:
                    ref = props.get(r.ref_attr)
                    if isinstance(ref, str):
                        ent, err = resolve_symbol(tbl, ref)
                        if err:
                            errors.append(f"node {n.id} ({n.op}): {err}")
                        elif ent is not None and ent.sig is not None and isinstance(ent.sig, FnT):
                            if len(n.inputs) != len(ent.sig.inputs) or len(n.outputs) != len(ent.sig.outputs):
                                errors.append(
                                    f"node {n.id} ({n.op}): arity mismatch against @{ent.name} {ent.sig.pretty()}"
                                )
            is_tbl = any(r.kind == "table" for r in callee.symbols)
            next_tbl = tbl.children.get(props.get("sym_name", n.id), tbl) if is_tbl else tbl
            for r in n.regions:
                for b in r.blocks:
                    check_uses(b.nodes, next_tbl)

    check_uses(nodes, root)
    return root, tuple(errors)
