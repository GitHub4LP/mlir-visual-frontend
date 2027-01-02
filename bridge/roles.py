"""Translate method observations to the kernel's ordered role bindings."""

from dataclasses import dataclass
from itertools import product

from successors import read_call, read_positions, read_routes


@dataclass(frozen=True)
class Role:
    provider: str
    methods: tuple[str, ...]
    inputs: str
    outputs: str | None
    storage: bool = False
    delegates: str | None = None


# A missing output selector means the declared relation covers all results.
# getTiedOpOperand reads the range supplied by getDpsInitsMutable.
ROLES = (
    Role("mlir::DestinationStyleOpInterface", ("getDpsInitsMutable",), "getTiedOpOperand", None),
    Role("mlir::LoopLikeOpInterface", ("getInitsMutable", "getLoopResults"),
         "getInitsMutable", "getLoopResults", delegates="regionBranch"),
    Role("mlir::ViewLikeOpInterface", ("getViewSource", "getViewDest"),
         "getViewSource", "getViewDest", storage=True),
)


def call_positions(op, symbol):
    """Only a unique carrier identifies the property or operand of the call."""
    answer = read_call(op._CAPIPtr) if read_call else None
    role = "pending"
    if answer is not None:
        keys, args, results = answer
        ports = dict(args=dict(start=args[0], count=args[1]),
                     results=dict(start=results[0], count=results[1]))
        if len(keys) == 1:
            key = keys[0]
            if isinstance(key, int):
                role = dict(indirect=dict(operand=key, ports=ports))
            elif sum(u["propVar"] == key for u in symbol["symbolUses"]) == 1:
                role = dict(direct=dict(field=key, ports=ports))
    return role


def observe_call(op, schema, events, node_id):
    symbol = schema["mechanisms"]["symbol"]
    role = call_positions(op, symbol)
    deps = list(schema.get("dependencies", []))
    for method in ("getCallableForCallee", "getArgOperands", "getForwardedResults"):
        interface = "mlir::CallOpInterface"
        events.append(dict(kind="opaque_interface_body", op=op.name, nodeId=node_id,
                           hook=f"{interface}.{method}", instanceMapping=role != "pending"))
        deps.append(dict(kind="interface", dialect=schema["dialect"], name=schema["name"],
                         id=interface, method=method))
    return {**schema, "dependencies": deps, "mechanisms": {
        **schema["mechanisms"], "symbol": {**symbol, "invocation": role}}}


def observe_roles(op, schema, operands, results, events, node_id):
    inventory = schema.get("_importInventory", {})
    models = schema.get("mechanisms", {}).get("interfaces", {}).get("models", ())
    selected = [r for r in ROLES if any(m["id"] == r.provider for m in models)]
    if inventory.get("sourceName") != op.name:
        return schema
    if schema.get("mechanisms", {}).get("symbol", {}).get("invocation") == "pending":
        schema = observe_call(op, schema, events, node_id)
    if not selected:
        return schema
    answers = read_positions(op._CAPIPtr) if read_positions else {}
    all_results = list(range(len(op.results)))
    claims, pending = [], []
    deps = list(schema.get("dependencies", []))
    for r in selected:
        given = r.inputs in answers and (not r.outputs or r.outputs in answers)
        left = answers.get(r.inputs)
        right = answers.get(r.outputs) if r.outputs else all_results
        status = "unavailable" if not given else ("absent" if right is None else "present")
        for method in r.methods:
            events.append(dict(kind="opaque_interface_body", op=op.name, nodeId=node_id,
                               hook=f"{r.provider}.{method}", answer=status,
                               instanceMapping=status == "present"))
            deps.append(dict(kind="interface", dialect=schema["dialect"], name=schema["name"],
                             id=r.provider, method=method))
        if not given or right is None or (r.storage and (not left or right != all_results)):
            # Registration alone cannot settle a missing or instance-dependent answer.
            pending.append(dict(id=f"ir.role:{op.name}:{r.provider}:{status}",
                                termDeps=[v for p in schema["properties"]
                                          for v in (p["termVar"], p.get("typeVar")) if v],
                                rangeDeps=([p["rangeVar"] for p in schema["operands"] + schema["results"]]
                                           + [v for region in schema["regions"]
                                              for v in (region["entryArgRange"], region["yieldedRange"])]
                                           + [p["argRange"] for p in schema["successors"]]), intDeps=[]))
            continue
        # An SSA value can refer to multiple operand occurrences. Preserve all of them.
        if r.storage:
            pairs = list(product(left, right))
            left, right = [i for i, _ in pairs], [j for _, j in pairs]
        delegated = r.delegates and answers.get(r.delegates) and not inventory.get("regionTypeEquality")
        claims.append(dict(provider=r.provider, methods=r.methods, storage=r.storage, scope="first",
                           aspects=[] if r.storage or delegated else ["exact"],
                           columns=[left, [len(op.operands) + i for i in right]]))
    f = schema["formula"]
    return {**schema, "dependencies": deps, "formula": {**f, "opaques": [*f["opaques"], *pending]},
            "positionBindings": dict(operands=list(map(len, operands)),
                                     results=list(map(len, results)), claims=claims)}

def route_positions(op, regions, native):
    expected = [(-1, -1, len(op.operands))]
    outputs = [len(op.results)]
    for i, region in enumerate(regions):
        blocks = region["blocks"]
        outputs.append(len(blocks[0]["args"]) if blocks else 0)
        for j, block in enumerate(blocks):
            if block["nodes"]:
                last = block["nodes"][-1]
                if last["schema"]["mechanisms"]["flow"]["isRegionBranchTerminator"]:
                    expected.append((i, j, sum(map(len, last["operandVals"]))))
    if native is None or native[0] != expected:
        return None
    edges = [dict(source=dict(point=src, indices=list(range(start, start + count))),
                  target=dict(point=dst, indices=positions))
             for src, start, count, dst, positions in native[1]]
    return dict(inputs=[n for _, _, n in expected], outputs=outputs, edges=edges)


def observe_routing(op, schema, regions, events, node_id):
    """Keep every route, including observed empty tuples and zero successors."""
    flow = schema.get("mechanisms", {}).get("flow", {})
    if flow.get("routing") != "pending" or not regions:
        return schema
    inventory = schema.get("_importInventory", {})
    native = read_routes(op._CAPIPtr) if read_routes and inventory.get("sourceName") == op.name else None
    plan = route_positions(op, regions, native)
    matched = plan is not None
    provider = "mlir::RegionBranchOpInterface"
    events.append(dict(kind="opaque_interface_body", op=op.name, nodeId=node_id,
                       hook=f"{provider}.getSuccessorRegions", instanceMapping=matched))
    if native is not None and not matched:
        events.append(dict(kind="unresolved_branch_points", op=op.name, nodeId=node_id))
    deps = list(schema.get("dependencies", []))
    for method in ("getSuccessorRegions", "getSuccessorInputs", "getEntrySuccessorOperands",
                   "areTypesCompatible"):
        deps.append(dict(kind="interface", dialect=schema["dialect"], name=schema["name"],
                         id=provider, method=method))
    if not matched:
        return {**schema, "dependencies": deps}
    plan["exact"] = inventory.get("regionTypeEquality") is True
    bound = {**flow, "routing": dict(observed=dict(plan=plan))}
    return {**schema, "dependencies": deps, "mechanisms": {**schema["mechanisms"], "flow": bound}}
