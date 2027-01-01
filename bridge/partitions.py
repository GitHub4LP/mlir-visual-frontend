"""Send the original group declarations and flat counts to Lean in one batch."""


def _nodes(region):
    for block in region.blocks:
        for view in block.operations:
            op = view.operation
            yield op
            for child in op.regions:
                yield from _nodes(child)


def _requests(op, schema, decode):
    mechanism = schema.get("mechanisms", {}).get("segment", {})
    for side, slots, values in (("Operand", "operands", op.operands), ("Result", "results", op.results)):
        key = side.lower() + "SegmentSizes"
        explicit = mechanism.get("attrSized" + side + "Segments", False)
        sizes = None
        if explicit and key in op.attributes:
            sizes = [int(x) for x in decode(op.attributes[key])]
        yield dict(kinds=[s.get("variadicity", "single") for s in schema[slots]],
                   equal=mechanism.get("sameVariadic" + side + "Size", False),
                   total=len(values), explicit=explicit, sizes=sizes)


def read_partitions(region, schemas, kernel, decode, *, owner=None):
    requests = {op: list(_requests(op, schemas[op.name], decode))
                for op in _nodes(region) if op.name in schemas}
    if owner is not None and owner.name in schemas:
        requests[owner] = list(_requests(owner, schemas[owner.name], decode))
    if not requests:
        return {}
    batch = [req for pair in requests.values() for req in pair]
    replies = kernel.partitions(batch)
    if len(replies) != len(batch):
        raise ValueError("Incomplete partition response")
    return {op: list(zip(pair, replies[2*i:2*i+2])) for i, (op, pair) in enumerate(requests.items())}
