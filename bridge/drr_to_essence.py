"""Translate TableGen Pattern records to postorder DAGs. Lean decides executability."""

import json
import subprocess
import sys
from pathlib import Path

import eudsl_tblgen as et

from ods_to_essence import (
    _ensure_optional_td_fallback, _get_def_list, _get_str, default_mlir_include_dir, term_atom,
)


def _layout(rec, op):
    arguments = rec.get_value_as_dag("arguments")
    slots = []
    for i in range(arguments.get_num_args()):
        mapping = op.get_arg_to_operand_attr_or_prop(i)
        kind = str(mapping.kind()).rsplit(".", 1)[-1].lower()
        name = arguments.get_arg_name_str(i)
        if kind == "operand" and not name:
            name = f"arg{mapping.operand_or_attribute_index()}"
        optional = kind == "attribute" and op.get_attribute(mapping.operand_or_attribute_index()).attr.is_optional()
        slots.append((kind, name, arguments.get_arg(i), optional))
    return slots


def _enum_literal(rec, slot):
    """Only an integer-backed enum of this exact ODS slot has an integer IR encoding."""
    if not rec.is_sub_class_of("ConstantEnumCase") or not isinstance(slot, et.DefInit):
        return None
    attr = rec.get_value_as_def("attr")
    if attr.get_name() != slot.get_def().get_name() or not attr.is_sub_class_of("IntEnumAttr"):
        return None
    return _enum_value(attr, _get_str(rec, "value"))


def _enum_value(attr, name):
    cpp = _get_str(attr, "cppType")
    for case in _get_def_list(attr, "enumerants"):
        qualified = f"{cpp}::{_get_str(case, 'symbol')}"
        if name in (qualified, qualified.removeprefix("::mlir::")):
            return term_atom("int", value=case.get_value_as_int("value"))
    return None


# Only complete, positional predicate templates are translated. The bridge
# resolves enum symbols against the source slot's ODS declaration, never an op name.
_PREDICATES = {
    "($0.getType() == $1.getType())": ("sameType", 2),
    "($0 == nullptr)": ("absent", 1),
    "(::llvm::dyn_cast<ShapedType>($0.getType()).hasStaticShape())": ("staticShape", 1),
}
_WIDTH_ORDER = [
    "(getScalarOrElementWidth($0) > getScalarOrElementWidth($1))",
    "(getScalarOrElementWidth($1) > 0)",
]


def _guard(node, pred, enums):
    args = node["args"]
    if node["bind"] or any(a["kind"] != "symbol" or a["bind"] in ("", "_") for a in args):
        return
    if pred.is_sub_class_of("And"):
        children = _get_def_list(pred, "children")
        node["children"] = [_get_str(c, "predExpr", c.get_name()) for c in children]
        if (len(args) == 2 and len(children) == pred.get_value_as_list_init("children").size()
                and all(c.is_sub_class_of("CPred") for c in children) and node["children"] == _WIDTH_ORDER):
            node["guardKind"] = "wider"
        return
    if not pred.is_sub_class_of("CPred"):
        return
    expr = " ".join(node["expression"].split())
    if not (expr.startswith("(") and expr.endswith(")")):
        return
    expr = "(" + expr[1:-1].strip() + ")"
    if expr in _PREDICATES:
        kind, count = _PREDICATES[expr]
        if len(args) == count:
            node["guardKind"] = kind
        return
    if len(args) != 1:
        return
    enum = enums.get(args[0]["bind"])
    if enum is None:
        return
    choices = []
    for arm in expr[1:-1].split(" || "):
        if not arm.startswith("$0.getValue() == "):
            return
        name = arm.removeprefix("$0.getValue() == ")
        value = _enum_value(enum, name)
        if value is None:
            return
        choices.append(value)
    node.update(guardKind="attrIn", choices=choices)


def _dag(root, *, source_enums=None, guard_enums=None):
    nodes = []

    def visit(dag):
        operator = dag.get_operator()
        rec = operator.get_def() if isinstance(operator, et.DefInit) else None
        name = rec.get_name() if rec else str(operator)
        node = {"kind": "directive", "op": name, "bind": dag.get_name_str(), "args": []}
        layout = []
        pred = None
        if rec and rec.is_sub_class_of("Op"):
            op = et.Operator(rec)
            node.update(kind="op", op=op.get_operation_name(), record=name)
            layout = _layout(rec, op)
            node["arity"] = len(layout)
        elif rec and rec.is_sub_class_of("NativeCodeCall"):
            node.update(kind="native", expression=_get_str(rec, "expression"))
        elif rec and rec.is_sub_class_of("Constraint"):
            predicate = rec.get_value("predicate")
            if predicate and isinstance(predicate.get_value(), et.DefInit):
                pred = predicate.get_value().get_def()
                node.update(kind="constraint", expression=_get_str(pred, "predExpr", pred.get_name()))
        for i in range(dag.get_num_args()):
            arg = dag.get_arg(i)
            kind, slot, spec, optional = layout[i] if i < len(layout) else ("", "", None, False)
            item = {"slotKind": kind, "slot": slot, "bind": dag.get_arg_name_str(i)}
            if (source_enums is not None and kind == "attribute" and item["bind"]
                    and isinstance(spec, et.DefInit) and spec.get_def().is_sub_class_of("IntEnumAttr")):
                source_enums[item["bind"]] = spec.get_def()
            if optional:
                item["optional"] = True
            if isinstance(arg, et.DagInit):
                item.update(kind="node", index=visit(arg))
            elif isinstance(arg, et.UnsetInit):
                item.update(kind="symbol")
            else:
                item.update(kind="opaque", text=str(arg))
                if isinstance(arg, et.DefInit):
                    definition = arg.get_def()
                    value = _enum_literal(definition, spec)
                    if value is not None:
                        item.update(kind="literal", value=value)
                    elif definition.is_sub_class_of("ConstantAttr"):
                        item.update(expression=_get_str(definition, "value"))
            node["args"].append(item)
        if (guard_enums is not None and pred is not None and not rec.is_sub_class_of("TypeConstraint")
                and not rec.is_sub_class_of("AttrConstraint")):
            _guard(node, pred, guard_enums)
        nodes.append(node)
        return len(nodes) - 1

    visit(root)
    return nodes


def _pattern(record, path):
    enums = {}

    def dags(field):
        items = record.get_value_as_list_init(field)
        guards = enums if field == "constraints" else None
        return [_dag(items.get_element(i), guard_enums=guards) for i in range(items.size())]

    delta = record.get_value_as_dag("benefitDelta")
    if (str(delta.get_operator()) != "addBenefit" or delta.get_num_args() != 1
            or not isinstance(delta.get_arg(0), et.IntInit)):
        raise ValueError(f"{record.get_name()}: invalid benefitDelta {delta}")
    source = _dag(record.get_value_as_dag("sourcePattern"), source_enums=enums)
    return {
        "file": path, "name": record.get_name(),
        "sourcePattern": source,
        "resultPatterns": dags("resultPatterns"), "constraints": dags("constraints"),
        "supplementalPatterns": dags("supplementalPatterns"),
        "benefitDelta": delta.get_arg(0).get_value(),
    }


def load_drr(paths, include_dirs=()):
    """Read one or more .td files. Isolate native parser failures and never return a partial batch."""
    if isinstance(paths, (str, Path)):
        paths = [paths]
    rules = []
    for path in paths:
        proc = subprocess.run([sys.executable, __file__, str(path), *map(str, include_dirs)],
                              capture_output=True, text=True)
        if proc.returncode:
            raise ValueError(f"DRR {path} (rc={proc.returncode}): {proc.stderr.strip()[-800:]}")
        rules.extend(json.loads(proc.stdout))
    return rules


if __name__ == "__main__":
    path = sys.argv[1]
    includes = [str(Path(path).resolve().parent), *sys.argv[2:],
                *_ensure_optional_td_fallback(default_mlir_include_dir())]
    keeper = et.RecordKeeper()
    keeper.parse_td(path, includes)
    defs = keeper.get_defs()
    print(json.dumps([_pattern(defs[n], path) for n in defs if defs[n].is_sub_class_of("Pattern")]))
