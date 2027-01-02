"""JSON client for the Lean kernel. Independent of TableGen and native MLIR."""

from __future__ import annotations

import json
import os
from pathlib import Path
import subprocess
from typing import Any, Dict, List, Optional, Sequence


def _assignment(terms=None, ranges=None):
    return dict(terms=list((terms or {}).items()), ranges=list((ranges or {}).items()))


def _endpoint(key):
    node, slot, member = key
    return dict(node=node, slot=slot, member=member)


def _provider(key):
    if type(key) is int or isinstance(key, dict) and key.keys() == {"argument"}:
        return key
    return _endpoint(key)


def _links(links):
    return [[_endpoint(a), _endpoint(b)] for a, b in links]


class EssenceKernel:
    """Thin JSON pipe to the compiled Lean 4 `essence_cli` binary."""

    def __init__(self, cli_path: Optional[str] = None) -> None:
        if cli_path is None:
            repo_root = Path(__file__).resolve().parent.parent
            cand = repo_root / "essence" / ".lake" / "build" / "bin" / "essence_cli"
            cli_path = os.environ.get("ESSENCE_CLI", str(cand))
        self.cli_path = cli_path

    def _call(self, args: List[str], payload: Any) -> Any:
        proc = subprocess.run(
            [self.cli_path, *args],
            input=json.dumps(payload),
            text=True,
            capture_output=True,
            check=False,
        )
        if proc.returncode != 0:
            raise RuntimeError(f"essence_cli {args} failed (rc={proc.returncode}): {proc.stderr.strip()}")
        return json.loads(proc.stdout)

    def inspect_schemas(self, schemas: List[Dict[str, Any]]) -> Dict[str, Any]:
        return self._call(["inspect-schemas"], schemas)

    def partitions(self, requests: list) -> list:
        return self._call(["partitions"], requests)

    def audit_import(self, payload: Any) -> Any:
        return self._call(["audit-import"], payload)

    def derive(self, composite: Dict[str, Any], rounds: int = 8, *,
               declarations: Optional[Sequence[dict]] = None,
               contracts: Sequence[dict] = ()) -> Dict[str, Any]:
        """Request symbolic observations by supplying an explicit binding environment."""
        if declarations is not None or contracts:
            composite = dict(composite, observations=dict(declarations=declarations or [], contracts=contracts))
        return self._call(["derive", "--rounds", str(rounds)], composite)

    def observe(self, declarations: list, graph: dict, arguments: list[int], *,
                definitions: Sequence[dict] = (), contracts: Sequence[dict] = (), depth: int = 2,
                replacement: Optional[dict] = None, results: Optional[list[int]] = None) -> dict:
        """Check the joint type contract and laws on a target-to-source wiring."""
        payload = dict(declarations=declarations, definitions=definitions, contracts=contracts,
                       graph=graph, arguments=arguments, depth=depth)
        if replacement is not None:
            payload["replacement"] = replacement
        if results is not None:
            payload["results"] = results
        return self._call(["observe"], payload)

    def inline(
        self,
        host: Dict[str, Any],
        definitions: List[Any],
        branch: Optional[Dict[str, Any]],
        value_types: Optional[Dict[str, Any]] = None,
    ) -> Dict[str, Any]:
        return self._call(["inline"], {
            "host": host,
            "definitions": definitions,
            "branch": branch,
            "valueTypes": None if value_types is None else list(value_types.items()),
        })

    def program(self, sources, definitions, branch, convention, destination, environment):
        return self._call(["program"], dict(sources=sources, definitions=definitions,
            branch=branch, convention=convention, destination=destination, environment=environment))

    def check_wf(self, composite: Dict[str, Any]) -> bool:
        return bool(self._call(["check-wf"], composite)["wellFormed"])

    def specialize(self, host: dict, value_types: dict) -> dict:
        """Resolve pending fields with the evidence supplied for this instance."""
        return self._call(["specialize"], dict(host=host, valueTypes=list(value_types.items())))

    def instantiate(self, schema: dict, example: Optional[dict] = None, *,
                    terms: Optional[dict] = None, ranges: Optional[dict] = None,
                    environment: Optional[dict] = None) -> dict:
        """Fix public variables or replay ordered readings under this declaration."""
        return self._call(["instantiate"], {
            "schema": schema, "environment": environment or {}, "example": example,
            "bindings": _assignment(terms, ranges),
        })

    def formation(self, schema: dict, *, environment: Optional[dict] = None) -> dict:
        """Recheck a published definition's formation requirements at a new site."""
        return self._call(["formation"], {"schema": schema, "environment": environment or {}})

    def diagnose_wf(self, composite: Dict[str, Any]) -> Dict[str, Any]:
        return self._call(["check-wf"], composite)

    def refine(self, user_schema: Dict[str, Any], derived_schema: Dict[str, Any]) -> Dict[str, Any]:
        return self._call(["refine"], {"user": user_schema, "derived": derived_schema})

    def wiring(self, instances: Dict[str, dict], links: Sequence, *,
               bindings: Optional[dict] = None, environment: Optional[dict] = None) -> dict:
        """Check all result-to-operand links at (instance, slot, member) positions."""
        bindings = bindings or {}
        if bindings.keys() - instances.keys():
            raise ValueError("Bindings refer to an unknown instance")

        nodes = [dict(id=name, schema=schema, bindings=_assignment(**bindings.get(name, {})))
                 for name, schema in instances.items()]
        return self._call(["wiring"], dict(nodes=nodes, links=_links(links), environment=environment or {}))

    def assemble(self, name: str, instances: Dict[str, dict], links: Sequence, outputs: Sequence, *,
                 dialect: str = "custom", inputs=None, sizes=None, properties=None,
                 property_types=None, environment=None, observations=None, calls=None, owners=(), blocks=(),
                 budget=4096) -> dict:
        """Build and check one graph topology, leaving the inferred contract polymorphic."""
        sizes, properties, property_types = sizes or {}, properties or {}, property_types or {}
        calls = calls or {}
        if (sizes.keys() | properties.keys() | property_types.keys() | calls.keys()) - instances.keys():
            raise ValueError("An assembly binding refers to an unknown instance")
        parts = []
        for key, schema in instances.items():
            supplied = properties.get(key, {})
            node = dict(id=key, schema=schema, propTerms=[dict(name=k, term=v) for k, v in supplied.items()],
                        propTypes=list(property_types.get(key, {}).items()))
            parts.append(dict(node=node, sizes=sizes.get(key), callee=calls.get(key)))
        def block(b):
            jumps = []
            for edge in b.get("successors", ()):
                if not isinstance(edge, dict):
                    target, slot = edge
                    edge = dict(target=target, slot=slot)
                if edge.keys() - {"target", "slot", "mode", "produced"}:
                    raise ValueError("Unknown successor binding")
                jumps.append({"mode": "exact", "produced": 0, **edge})
            return dict(label=b["label"], nodes=b["nodes"], sizes=b.get("sizes"), jumps=jumps,
                        exit=b.get("exit"), arguments=[list(map(_endpoint, g)) for g in b.get("arguments", ())],
                        argumentTypes=list(b.get("argument_types", {}).items()),
                        returns=list(map(_provider, b["outputs"])) if "outputs" in b else None)

        scopes = [dict(node=k, bodies=[list(map(block, bs)) for bs in rows], transfers=transfer)
                  for k, rows, transfer in owners]
        request = dict(dialect=dialect, name=name, parts=parts, owners=scopes,
                       blocks=list(map(block, blocks)), budget=budget,
                       links=_links(links), environment=environment or {},
                       inputs=None if inputs is None else [list(map(_endpoint, group)) for group in inputs],
                       outputs=list(map(_provider, outputs)))
        if observations is not None:
            request["observations"] = observations
        return self._call(["assemble"], request)

    def connectable(
        self,
        src_schema: Dict[str, Any],
        src_idx: int,
        dst_schema: Dict[str, Any],
        dst_idx: int,
        *,
        environment: Optional[Dict[str, Any]] = None,
    ) -> Dict[str, Any]:
        return self._call(
            ["connectable"],
            {
                "srcSchema": src_schema,
                "srcIdx": src_idx,
                "dstSchema": dst_schema,
                "dstIdx": dst_idx,
                "environment": environment,
            },
        )

    def check_rewrite(
        self,
        lhs_composite: Dict[str, Any],
        rhs_composite: Dict[str, Any],
        name: str = "rewrite",
    ) -> Dict[str, Any]:
        """Query Lean 4 `checkGraphRewrite` for a `Graph₁ ⟹ Graph₂` rewrite rule."""
        return self._call(
            ["check-rewrite"],
            {"name": name, "lhs": lhs_composite, "rhs": rhs_composite},
        )

    def check_morphism(
        self,
        lhs_composite: Dict[str, Any],
        rhs_composite: Dict[str, Any],
        operand_arities: Optional[List[int]] = None,
        result_arities: Optional[List[int]] = None,
        name: str = "morphism",
        *,
        type_converter: Optional[Any] = None,
        created_operands: Optional[List[int]] = None,
        created_results: Optional[List[int]] = None,
        changes_types: bool = False,
        operand_cast_mask: Optional[List[bool]] = None,
        result_cast_mask: Optional[List[bool]] = None,
        target_op_domains: Optional[List[Dict[str, Any]]] = None,
        target_res_domains: Optional[List[Dict[str, Any]]] = None,
        allowed_added_effects: Optional[List[str]] = None,
        allow_weaker_spec: bool = False,
    ) -> Dict[str, Any]:
        """Query Lean 4 `checkGraphMorphism` for a general `Graph₁ ⟹_τ Graph₂` morphism."""
        boundary: Dict[str, Any] = {
            "operandArities": operand_arities if operand_arities is not None else [],
            "resultArities": result_arities if result_arities is not None else [],
        }
        if created_operands is not None:
            boundary["createdOperands"] = created_operands
        if created_results is not None:
            boundary["createdResults"] = created_results
        if changes_types:
            boundary["changesTypes"] = True
        if operand_cast_mask is not None:
            boundary["operandCastMask"] = operand_cast_mask
        if result_cast_mask is not None:
            boundary["resultCastMask"] = result_cast_mask
        if target_op_domains is not None:
            boundary["targetOpDomains"] = target_op_domains
        if target_res_domains is not None:
            boundary["targetResDomains"] = target_res_domains
        if allowed_added_effects is not None:
            boundary["allowedAddedEffects"] = allowed_added_effects
        if allow_weaker_spec:
            boundary["allowWeakerSpec"] = True
        payload: Dict[str, Any] = {
            "name": name,
            "lhs": lhs_composite,
            "rhs": rhs_composite,
            "boundary": boundary,
        }
        if type_converter is not None:
            payload["typeConverter"] = type_converter
        return self._call(["check-morphism"], payload)

    def apply_rewrite(
        self,
        host: Dict[str, Any],
        lhs: Dict[str, Any],
        rhs: Dict[str, Any],
        *,
        block_idx: int,
        start_idx: int,
        end_idx: int,
        operand_vals: List[str],
        result_vals: List[str],
        name: str = "rewrite",
        value_types: Optional[Dict[str, Any]] = None,
    ) -> Dict[str, Any]:
        """Execute pure Lean 4 `applyGraphRewrite` (certify + hygienic splice + global WF)."""
        return self._call(
            ["apply-rewrite"],
            {
                "name": name,
                "host": host,
                "lhs": lhs,
                "rhs": rhs,
                "blockIdx": block_idx,
                "startIdx": start_idx,
                "endIdx": end_idx,
                "operandVals": operand_vals,
                "resultVals": result_vals,
                "valueTypes": list((value_types or {}).items()),
            },
        )

    def greedy_rewrite(
        self,
        host: Dict[str, Any],
        rules: List[Dict[str, Any]],
        *,
        enable_dce: bool = True,
        max_steps: int = 16,
        schemas: Sequence[Dict[str, Any]] = (),
        value_types: Optional[Dict[str, Any]] = None,
    ) -> Dict[str, Any]:
        """Execute pure Lean 4 `runGreedyRewrites` (certify + nested pattern match + DCE + WF)."""
        return self._call(
            ["greedy-rewrite"],
            {
                "host": host,
                "rules": rules,
                "schemas": schemas,
                "valueTypes": [[v, t] for v, t in (value_types or {}).items() if v.startswith("%")],
                "enableDCE": enable_dce,
                "maxSteps": max_steps,
            },
        )

    def dialect_convert(
        self,
        host: Dict[str, Any],
        target: Dict[str, Any],
        morphisms: List[Dict[str, Any]],
        cast_schema: Dict[str, Any],
        *,
        max_steps: int = 16,
        value_types: Optional[Dict[str, Any]] = None,
    ) -> Dict[str, Any]:
        """Specialize host inputs and retain instance types for checking cast redirects."""
        if value_types:
            boundary = host["boundary"]
            inputs = [v for slot in boundary.get("operands", []) for v in slot["vals"]]
            typed = [[v, value_types[v]] for v in inputs if v in value_types]
            if typed:
                host = {**host, "boundary": {**boundary, "inputTypes": [*boundary.get("inputTypes", []), *typed]}}
        return self._call(
            ["dialect-convert"],
            {
                "host": host,
                "target": target,
                "morphisms": morphisms,
                "castSchema": cast_schema,
                "valueTypes": list((value_types or {}).items()),
                "maxSteps": max_steps,
            },
        )
