"""Thin Multi-Level Composite Op Library & Hygienic Inliner backed by Lean 4 Essence.

Provides a clean, zero-solver-duplication consumption layer over `EssenceKernel`:
  - `OpDef` registry storing native MLIR `OpSchema`s and user/AI-defined
    multi-level composite ops (`OpDef = ⟨OpSchema, Option CompositeDef⟩`) on the
    exact same footing.
  - Certified registration: every composite op is derived and validated by the
    machine-checked Lean 4 kernel (`deriveComposite`, `diagnoseCompositeWF`, and
    optional `checkSchemaRefinement`).
  - Design-time port connectability across arbitrary mixes of native and composite
    ops (`can_connect` -> Lean 4 `checkPortConnectable`).
  - Hygienic recursive inlining (`inline_to_native`) that expands nested composite
    nodes down to pure native MLIR IR suitable for `composite_to_mlir_generic` and
    upstream MLIR C++ `Operation.verify()`.
"""

from __future__ import annotations

import copy
from dataclasses import dataclass
from typing import Any, Dict, List, Optional, Tuple

from mlir_ir_bridge import composite_to_mlir_generic, parse_mlir_func
from essence_kernel import EssenceKernel
from verification import verify_mlir_cpp


@dataclass
class OpDef:
    """Schema and optional definition, with instance evidence separate from the schema."""

    schema: Dict[str, Any]
    impl: Optional[Dict[str, Any]] = None
    derived_report: Optional[Dict[str, Any]] = None
    value_types: Optional[Dict[str, Dict[str, Any]]] = None
    actions: Optional[List[dict]] = None
    equations: Optional[List[dict]] = None

    @property
    def contract(self) -> Optional[dict]:
        return (self.derived_report or {}).get("contract")


def _name(schema):
    return ".".join(filter(None, (schema["dialect"], schema["name"])))


class CompositeError(ValueError):
    """Structured error carrying Lean 4 WF diagnostics or refinement violations."""

    def __init__(self, message: str, details: Any = None) -> None:
        super().__init__(message)
        self.details = details


class CompositeLibrary:
    """Authoritative registry of native MLIR ops and multi-level composite ops.

    All constraint solving, well-formedness checking, mechanism synthesis,
    refinement checking, and port connectability are delegated exclusively to
    the machine-checked Lean 4 `EssenceKernel`.
    """

    def __init__(
        self,
        native_schemas: Dict[str, Dict[str, Any]],
        kernel: Optional[EssenceKernel] = None,
    ) -> None:
        self.kernel = kernel or EssenceKernel()
        self.ops: Dict[str, OpDef] = {
            name: OpDef(schema=schema, impl=None)
            for name, schema in native_schemas.items()
        }

    def schema_map(self) -> Dict[str, Dict[str, Any]]:
        """Return `{full_op_name: OpSchema}` covering BOTH native and composite ops."""
        return {name: od.schema for name, od in self.ops.items()}

    def get(self, full_name: str) -> OpDef:
        if full_name not in self.ops:
            raise KeyError(f"Unknown op {full_name!r}")
        return self.ops[full_name]

    def declare_observation(self, name: str, actions=(), *, equations=()) -> None:
        """Assume total observations for a primitive. Supplying new laws replaces the old ones."""
        op = self.get(name)
        if op.impl is not None or op.contract is not None:
            raise CompositeError(f"Observation of {name} must follow from its definition")
        op.actions = copy.deepcopy(list(actions))
        op.equations = copy.deepcopy(list(equations))

    def _bindings(self, names):
        """Ship only referenced contracts and the primitive declarations they use."""
        decls, contracts = {}, []
        for name in dict.fromkeys(names):
            op = self.ops.get(name)
            if op is None:
                continue
            if op.contract is not None:
                contracts.append(op.contract)
                sources = op.contract["requires"]
            else:
                sources = [op.schema]
            for source in sources:
                key = _name(source)
                model = self.ops.get(key)
                if model is not None and model.actions is not None:
                    decls[key] = dict(schema=model.schema, actions=model.actions, equations=model.equations or [])
        return dict(declarations=list(decls.values()), contracts=contracts)

    def observe(self, name: str, arguments: list[int], *, replacement: Optional[str] = None,
                results: Optional[list[int]] = None, depth: int = 2) -> dict:
        """Compare published definitions using the current primitive laws."""
        def reference(key):
            op = self.get(key)
            if op.contract is None:
                raise CompositeError(f"No symbolic contract for {key}",
                                     details=(op.derived_report or {}).get("observationIssue"))
            return dict(use=[op.schema["dialect"], op.schema["name"]])

        return self.kernel.observe(graph=reference(name), arguments=arguments, depth=depth,
                                   results=results, replacement=reference(replacement) if replacement else None,
                                   **self._bindings([name, replacement] if replacement else [name]))

    def define_composite(
        self,
        comp: Dict[str, Any],
        *,
        value_types: Optional[Dict[str, Dict[str, Any]]] = None,
        claimed_schema: Optional[Dict[str, Any]] = None,
        rounds: int = 8,
    ) -> OpDef:
        """Derive, validate, and register a composite op via Lean 4 `deriveComposite`."""
        comp = copy.deepcopy(comp)
        names = []
        for block in comp["body"].get("blocks", ()):
            for n in block.get("nodes", ()):
                if "use" in n:
                    if "schema" in n:
                        raise CompositeError("Specify either use or schema")
                    dialect, name = n.pop("use")
                    source = self.get(f"{dialect}.{name}" if dialect else name)
                    n["schema"] = copy.deepcopy(source.schema)
                names.append(_name(n["schema"]))
        derived = self.kernel.derive(comp, rounds=rounds, **self._bindings(names))
        return self._register(comp, derived, value_types, claimed_schema)

    def _register(self, comp, derived, value_types=None, claimed_schema=None) -> OpDef:
        if not derived["wellFormed"]:
            raise CompositeError(
                f"Composite '{comp['dialect']}.{comp['name']}' failed Lean 4 well-formedness",
                details=derived.get("wfDiagnostics", []),
            )
        if derived["unsat"]:
            raise CompositeError(
                f"Composite '{comp['dialect']}.{comp['name']}' has unsatisfiable constraints",
                details=derived,
            )
        schema = derived["schema"]
        if claimed_schema is not None:
            ref = self.kernel.refine(claimed_schema, schema)
            if not ref["refines"]:
                raise CompositeError(
                    f"Claimed schema for '{comp['dialect']}.{comp['name']}' does not refine derived schema",
                    details=ref["violations"],
                )
        full = _name(schema)
        od = OpDef(schema=schema, impl=comp, derived_report=derived,
                   value_types=copy.deepcopy(value_types))
        self.ops[full] = od
        return od

    def define_from_mlir(
        self,
        mlir_text: str,
        *,
        dialect: str = "custom",
        claimed_schema: Optional[Dict[str, Any]] = None,
        rounds: int = 8,
    ) -> OpDef:
        """Parse a real `.mlir` function into a polymorphic composite op and register it."""
        comp, types = parse_mlir_func(mlir_text, self.schema_map())
        comp["dialect"] = dialect
        return self.define_composite(comp, value_types=types, claimed_schema=claimed_schema, rounds=rounds)

    def _blocks(self, blocks, implicit):
        items = [("entry", blocks)] if isinstance(blocks.get("nodes"), (list, tuple)) else blocks.items()
        for label, body in items:
            if body.keys() - {"nodes", "arguments", "argument_types", "outputs", "exit", "sizes", "successors"}:
                raise CompositeError(f"Unknown field in block {label}")
            row = dict(body, label=label)
            if "outputs" in row:
                exit_op = row.get("exit") or implicit
                row["exit"] = self.get(exit_op).schema if exit_op else None
            elif "exit" in row or "sizes" in row:
                raise CompositeError("An inserted exit needs an explicit output tuple")
            yield row

    def _regions(self, schemas, regions, transfers):
        if transfers.keys() - regions.keys() or regions.keys() - schemas.keys():
            raise CompositeError("Region bindings need an existing owner")
        for key, bodies in regions.items():
            slots = schemas[key].get("regions", [])
            rows = []
            for i, body in enumerate(bodies):
                implicit = slots[i].get("implicitTerminator") if i < len(slots) else None
                rows.append(list(self._blocks(body, implicit)) if body is not None else [])
            yield key, rows, transfers.get(key)

    def compose(self, name: str, instances: Dict[str, str], links, outputs=(), *, calls=None,
                blocks=None, regions=None, transfers=None, **options) -> OpDef:
        """Assemble a graph. Explicit calls forward the full tuple with exact type agreement."""
        schemas = {key: self.get(op).schema for key, op in instances.items()}
        references = {}
        for key, target in (calls or {}).items():
            callee = self.get(target) if isinstance(target, str) else target
            if callee.impl is None:
                raise CompositeError("A retained call needs a definition boundary")
            references[key] = dict(name=callee.impl["name"], boundary=callee.impl["boundary"])
        owners = self._regions(schemas, regions or {}, transfers or {})
        root = self._blocks(blocks or {}, "func.return")
        assembly = self.kernel.assemble(name, schemas, links, outputs, owners=owners, blocks=root,
                                        calls=references, observations=self._bindings(instances.values()), **options)
        if assembly["graph"] is None:
            raise CompositeError(assembly["issue"], details=assembly)
        return self._register(assembly["graph"], assembly["derived"])

    def wiring(self, instances: Dict[str, str], links, **options) -> dict:
        """Each key denotes one use of a native or published declaration."""
        return self.kernel.wiring({key: self.get(name).schema for key, name in instances.items()},
                                  links, **options)

    def can_connect(
        self,
        src_op: str,
        src_idx: int,
        dst_op: str,
        dst_idx: int,
    ) -> Dict[str, Any]:
        """Query Lean 4 `checkPortConnectable` between any native or composite ops."""
        return self.kernel.connectable(
            self.get(src_op).schema, src_idx, self.get(dst_op).schema, dst_idx
        )

    # -----------------------------------------------------------------------
    # Hygienic Recursive Inlining to Pure Native MLIR IR
    # -----------------------------------------------------------------------

    def _registry(self, branch):
        definitions = [
            (op.impl, list((op.value_types or {}).items()))
            for op in self.ops.values() if op.impl is not None
        ]
        jump = self.ops.get(branch)
        return definitions, jump.schema if jump else None

    def inline_report(self, comp: dict, val_types: Optional[dict] = None, *, branch="cf.br") -> dict:
        """Expand through Lean. Omit types for a symbolic graph, supply them for emission."""
        return self.kernel.inline(comp, *self._registry(branch), val_types)

    def inline_to_native(
        self,
        comp: Dict[str, Any],
        val_types: Optional[Dict[str, Dict[str, Any]]] = None,
    ) -> Tuple[Dict[str, Any], Dict[str, Dict[str, Any]]]:
        """Expand registered definitions, preserving the original graph on failure."""
        report = self.inline_report(comp, val_types)
        if "error" in report:
            raise CompositeError(report["error"], details=report)
        return report["host"], dict(report["valueTypes"])

    @staticmethod
    def _source(comp: OpDef | dict, val_types):
        if isinstance(comp, OpDef):
            if comp.impl is None:
                raise CompositeError("Expected a definition with a body")
            comp = comp.impl
        if isinstance(val_types, dict):
            return comp, list(val_types.items())
        args = (v for g in comp["boundary"]["operands"] for v in g["vals"])
        return comp, list(zip(args, val_types, strict=True)) if val_types else []

    def _program(self, members, *, reuse, owner="func.func", exit="func.return", table="builtin.module",
                 branch="cf.br", sizes=None, environment=None, name=None) -> dict:
        sources = [self._source(g, types) for g, types in members]
        convention = None
        if owner in self.ops and exit in self.ops:
            convention = dict(owner=self.get(owner).schema, exit=self.get(exit).schema, sizes=sizes)
        destination = dict(table=self.get(table).schema, name=name, reuse=reuse)
        return self.kernel.program(sources, *self._registry(branch), convention, destination, environment or {})

    def module_report(self, members, **options) -> dict:
        """Solve (definition, types) pairs together. Each retained table keeps its own scope."""
        return self._program(members, reuse=False, **options)

    def native_report(self, comp: OpDef | dict, val_types: dict | list | tuple = (), **options) -> dict:
        """Select the exact entry/return convention. Lean builds and checks the program."""
        body = comp.impl if isinstance(comp, OpDef) else comp
        boundary = (body or {}).get("boundary", {})
        options.setdefault("environment", boundary.get("environment"))
        if boundary.get("isSymbolTable") and boundary.get("enclosingOp"):
            options.setdefault("table", boundary["enclosingOp"])
        return self._program([(comp, val_types)], reuse=True, **options)

    @staticmethod
    def _emit(report, verify_cpp):
        if "error" in report:
            raise CompositeError(report["error"], details=report)
        text = composite_to_mlir_generic(report["host"], dict(report["valueTypes"]))
        if verify_cpp is not False:
            verify_mlir_cpp(text, report["host"], positions_only=verify_cpp is None)
        return text

    def emit_module(self, members, *, verify_cpp=None, **options) -> str:
        return self._emit(self.module_report(members, **options), verify_cpp)

    def emit_native_mlir(
        self,
        comp: OpDef | dict,
        val_types: dict | list | tuple = (),
        *,
        verify_cpp=None,
        **options,
    ) -> str:
        """Emit the checked candidate. Consult native_report for pending requirements."""
        return self._emit(self.native_report(comp, val_types, **options), verify_cpp)

    def apply_certified_rewrite(
        self,
        host: Dict[str, Any],
        *,
        lhs: Dict[str, Any],
        rhs: Dict[str, Any],
        block_idx: int,
        start_idx: int,
        end_idx: int,
        operand_vals: List[str],
        result_vals: List[str],
        val_types: Optional[Dict[str, Dict[str, Any]]] = None,
        name: str = "rewrite",
    ) -> Tuple[Dict[str, Any], Dict[str, Dict[str, Any]]]:
        """Delegate certified in-context subgraph rewriting directly to pure Lean 4 `applyGraphRewrite`."""
        rep = self.kernel.apply_rewrite(
            host,
            lhs,
            rhs,
            block_idx=block_idx,
            start_idx=start_idx,
            end_idx=end_idx,
            operand_vals=operand_vals,
            result_vals=result_vals,
            name=name,
            value_types=val_types,
        )
        if not rep["applied"] or rep["rewrittenHost"] is None:
            details = rep["rewriteReport"]["refinement"]["violations"]
            if not details and rep.get("wfReport"):
                details = rep["wfReport"]["diagnostics"]
            raise CompositeError(
                rep.get("error") or f"Graph rewrite '{name}' rejected by Lean 4 kernel",
                details=details,
            )
        return rep["rewrittenHost"], dict(rep["valueTypes"])
