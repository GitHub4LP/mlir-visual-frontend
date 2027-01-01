"""Native contracts expressed as ordered projections and side conditions."""

if __package__:
    from .element_layout import BUILTINS
else:
    from element_layout import BUILTINS


def comparison(scope, aspects, slots, layouts):
    extra = [dict(dialect=x.dialect, name=x.name, fields=list(x.fields))
             for x in layouts if x not in BUILTINS]
    return dict(kind="relate", scope=scope, aspects=aspects, select=slots, layouts=extra)


def nonempty(slots):
    return dict(kind="atLeast", count=1, select=slots)


def native_relations(inputs, outputs, layouts):
    shape = ["shaped", "dimensions", "scalable"]
    element = {"fieldOrSelf": {"field": "element"}}
    encoding = {"whenSet": {"field": "encoding"}}
    both = [nonempty(inputs), nonempty(outputs)]
    return {
        "SameOperandsShape": [
            nonempty(inputs), comparison("pairs", shape, inputs, layouts)],
        "SameOperandsAndResultShape": [
            *both, comparison("pairs", shape, inputs + outputs, layouts)],
        "SameOperandsAndResultRank": [
            nonempty(inputs), comparison("pairs", ["rank"], inputs + outputs, layouts)],
        "SameOperandsAndResultType": [
            *both, comparison("first", ["shaped", "dimensions", element, encoding], outputs + inputs, layouts)],
    }


def native_equations(inputs, outputs):
    """Local equations from OpDefinition.h. Field arguments remain fixed."""
    if len(outputs) != 1 or any(p["variadicity"] != "single" for p in inputs + outputs):
        return {}
    forms = {
        1: {"IsIdempotent": ([[0], [1]], 2, 1), "IsInvolution": ([[0], [1]], 2, 0)},
        2: {"IsIdempotent": ([[0, 0]], 1, 0)},
    }
    return {trait: dict(inputs=[1] * len(inputs), outputs=[1], count=1, calls=calls,
                        lhs=lhs, rhs=rhs, conditions=[])
            for trait, (calls, lhs, rhs) in forms.get(len(inputs), {}).items()}


def inferred_copies(op, operands, results):
    """Read the generated identity map. Operand access uses a flat index."""
    for i, slot in enumerate(results):
        inferred = op.get_inferred_result_type(i)
        if not inferred.is_arg() or inferred.get_transformer() != "$_self":
            continue
        arg = op.get_arg_to_operand_attr_or_prop(inferred.get_index())
        if arg.kind() != arg.Kind.Operand:
            continue
        j = arg.operand_or_attribute_index()
        if j < len(operands) and slot["elemVar"] and all(p["variadicity"] == "single" for p in operands[:j + 1]):
            yield i, dict(kind="termEq", lhs=operands[j]["elemVar"], rhs=slot["elemVar"])
