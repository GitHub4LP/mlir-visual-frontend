"""Check concrete MLIR and compare interface positions at the emitted instance."""

from mlir import ir

import roles
from successors import read_edges


def _nodes(region):
    for block in region["blocks"]:
        for node in block["nodes"]:
            yield node, region
            for child in node["regions"]:
                yield from _nodes(child)


def _claims(graph):
    for i, (node, region) in enumerate(_nodes(graph["body"])):
        mech = node["schema"]["mechanisms"]
        call = mech["symbol"].get("invocation")
        route = mech["flow"].get("routing")
        if isinstance(call, dict) or isinstance(route, dict) or node["successors"]:
            yield i, node, region, call, route


def _native(region):
    for block in region.blocks:
        for view in block.operations:
            op = view.operation
            yield op, region
            for child in op.regions:
                yield from _native(child)


def _positions(plan):
    def endpoint(p):
        return p["point"], p["indices"]

    # Enumeration order of the successors can differ. Order within a tuple matters.
    return plan["inputs"], plan["outputs"], sorted(
        (endpoint(e["source"]), endpoint(e["target"])) for e in plan["edges"])


def _successors(node, scope, op, region, where):
    labels = [b["id"] for b in scope["blocks"]]
    blocks = list(region.blocks)
    expected = node["successors"]
    if [labels.index(e["blockId"]) for e in expected] != [blocks.index(b) for b in op.successors]:
        raise ValueError(f"Successors differ on emitted {where}")
    if not any(e.get("operandStart") is not None for e in expected):
        return
    observed = read_edges(op._CAPIPtr) if read_edges else None
    if observed is None:
        raise ValueError(f"Cannot confirm successor positions for {where}")
    for edge, (produced, start, size) in zip(expected, observed, strict=True):
        if edge.get("operandStart") is None:
            continue
        if (produced != edge["produced"] or size != len(edge["args"]) or
                (size and start != edge["operandStart"])):
            raise ValueError(f"Forwarded positions differ on emitted {where}")


def verify_mlir_cpp(mlir_text: str, graph=None, *, positions_only=False) -> None:
    claims = list(_claims(graph)) if graph else []
    if positions_only and not claims:
        return
    with ir.Context() as ctx:
        ctx.allow_unregistered_dialects = positions_only
        mod = ir.Module.parse(mlir_text)
        if not mod.operation.verify():
            raise ValueError("The MLIR verifier rejected the candidate")
        if not claims:
            return
        root = mod.operation
        if graph["boundary"].get("enclosingOp") != root.name:
            root, = list(mod.body.operations)
        actual = list(_native(root.regions[0]))
        for index, node, scope, call, routing in claims:
            s = node["schema"]
            name = ".".join(filter(None, (s["dialect"], s["name"])))
            where = f"{name} at {node['id']}"
            if index >= len(actual) or actual[index][0].name != name:
                raise ValueError(f"Cannot locate emitted {where}")
            op, region = actual[index]
            if node["successors"]:
                _successors(node, scope, op, region, where)
            if isinstance(call, dict):
                read = roles.call_positions(op, s["mechanisms"]["symbol"])
                if read != call:
                    raise ValueError(f"Cannot confirm invocation positions for {where}")
            if isinstance(routing, dict):
                native = roles.read_routes(op._CAPIPtr) if roles.read_routes else None
                observed = roles.route_positions(op, node["regions"], native)
                if observed is None:
                    raise ValueError(f"Cannot confirm region transfers for {where}")
                expected = next(iter(routing.values()))["plan"]
                if _positions(expected) != _positions(observed):
                    raise ValueError(f"Region transfers differ on emitted {where}")
