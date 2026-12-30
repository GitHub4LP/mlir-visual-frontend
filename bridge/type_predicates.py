"""Translate ODS predicates by record identity and typed template structure."""

from __future__ import annotations

from copy import deepcopy

import eudsl_tblgen as et

if __package__:
    from . import term_json as t
    from .element_layout import BUILTINS, ElementLayout
else:
    import term_json as t
    from element_layout import BUILTINS, ElementLayout


def _ref(rec, field):
    rv = rec.get_value(field)
    if rv and isinstance(rv.get_value(), et.DefInit):
        return rv.get_value().get_def()
    return None


def _literal(rec, name, cls=et.StringInit):
    rv = rec.get_value(name)
    value = rv.get_value() if rv else None
    return value.get_value() if isinstance(value, cls) else None


def attribute_type(rec):
    """Identify a storage type and whether the generated getter preserves it."""
    if not rec.is_sub_class_of("Attr") or et.Attribute(rec).is_type_attr():
        return None
    typed = rec.get_records().get_def("TypedAttrInterface")
    domain = _ref(rec, "valueType")
    if domain and domain.get_name() == "NoneType":
        domain = None

    def implements(d):
        return typed and (d == typed or any(implements(b) for b in def_list(d, "baseInterfaces")))

    if not (domain or implements(rec)):
        return None
    identity = (typed and _literal(rec, "storageType") == _literal(rec, "returnType")
                and rec.get_value("convertFromStorage").get_value() ==
                typed.get_value("convertFromStorage").get_value())
    return domain, identity


def _predicate(rec):
    return rec if rec.is_sub_class_of("Pred") else _ref(rec, "predicate")


def def_list(p, field="children"):
    # Keep the list owned by the RecordKeeper. The vector API can free borrowed records.
    rv = p.get_value(field)
    if not rv or not isinstance(rv.get_value(), et.ListInit):
        return []
    xs = rv.get_value()
    return [xs[i].get_def() for i in range(len(xs)) if isinstance(xs[i], et.DefInit)]


# Each wrapper retains one child and fixed arguments. Compare the latter with
# the actual template's interned Init objects, without interpreting their text.
_FRAMES = {
    "Concat": (1, {"prefix": 0, "suffix": 2}),
    "SubstLeaves": (2, {"pattern": 0, "replacement": 1}),
}


def _projection_frame(keeper, template):
    """Read the element predicate context of an upstream container class."""
    cls = keeper.get_class(template)
    if not cls or not cls.get_value("predicate"):
        return ()
    root = cls.get_value("predicate").get_value()
    if not isinstance(root, et.VarDefInit) or root.args_size() != 1:
        return ()
    if [c.get_name() for c in root.get_type().get_classes()] != ["And"]:
        return ()
    args = root.get_arg(0).get_value()
    if not isinstance(args, et.ListInit) or len(args) != 2:
        return ()
    frame, node = [], args[1]
    while isinstance(node, et.VarDefInit):
        classes = node.get_type().get_classes()
        if len(classes) != 1 or classes[0].get_name() not in _FRAMES:
            break
        name = classes[0].get_name()
        child, fixed = _FRAMES[name]
        if node.args_size() != len(fixed) + 1:
            return ()
        fields = [(k, node.get_arg(i).get_value()) for k, i in fixed.items()]
        if not all(isinstance(init, et.StringInit) for _, init in fields):
            return ()
        frame.append((name, fields))
        node = node.get_arg(child).get_value()
    return frame


def _unwrap(pred, frame):
    if not frame:
        return None
    for name, fields in frame:
        kind = _ref(pred, "kind")
        if not kind or kind.get_name() != "PredCombiner" + name or not pred.is_sub_class_of(name):
            return None
        children = def_list(pred)
        if len(children) != 1 or any(pred.get_value(k).get_value() != v for k, v in fields):
            return None
        pred = children[0]
    return pred


def _compare(measure, cmp, bound):
    return dict(kind="compare", measure=measure, cmp=cmp, bound=bound)


def _int(sign, width):
    return t.tc_param("builtin", "int", [width, t.tc_eq_const(t.term_atom("str", value=sign))])


def _fold(node, arg):
    """Substitute one formal parameter through TableGen casts and concatenation."""
    if isinstance(node, et.VarInit):
        return arg
    if isinstance(node, et.StringInit):
        return node.get_value()
    if isinstance(node, et.UnOpInit) and node.get_opcode() == et.UnaryOp.CAST:
        v = _fold(node.get_operand(), arg)
        if v is not None and isinstance(node.get_type(), et.StringRecTy):
            return str(v)
    if isinstance(node, et.BinOpInit) and node.get_opcode() == et.BinaryOp.STRCONCAT:
        x, y = (_fold(c, arg) for c in (node.get_lhs(), node.get_rhs()))
        if isinstance(x, str) and isinstance(y, str):
            return x + y
    return None


def _integer_arg(expr, wrapper, pred):
    """Recover one erased integer slot, requiring exact TableGen replay."""
    if not pred.is_sub_class_of("CPred"):
        return None
    text = _literal(pred, "predExpr")
    frame = _fold(wrapper, _fold(expr, "\0"))
    if text is None or not isinstance(frame, str) or frame.count("\0") != 1:
        return None
    left, right = frame.split("\0")
    try:
        arg = int(text[len(left):len(text) - len(right)])
    except ValueError:
        return None
    if _fold(wrapper, _fold(expr, arg)) == text:
        return arg
    return None


def _rank_leaves(keeper):
    """Keep only references supplied by an instantiated rank template."""
    wrapper = keeper.get_class("CPred").get_value("predExpr").get_value()
    for name, cmp in (("HasRankGreaterOrEqualPred", "le"), ("HasAnyRankOfPred", "eq")):
        cls = keeper.get_class(name)
        if not cls:
            continue
        field = cls.get_value("children")
        parts = field.get_value() if field else None
        if not isinstance(parts, et.ListInit) or len(parts) != 2:
            continue
        node = parts[1]
        if not isinstance(node, et.VarDefInit) or node.args_size() != 1:
            continue
        expr = node.get_arg(0).get_value()
        many = isinstance(expr, et.TernOpInit) and expr.get_opcode() == et.TernaryOp.FOREACH
        if many:
            leaf = expr.get_rhs()
            if not isinstance(leaf, et.VarDefInit) or leaf.args_size() != 1:
                continue
            expr = leaf.get_arg(0).get_value()
        for instance in keeper.get_all_derived_definitions(name):
            children = def_list(instance)
            if len(children) != 2:
                continue
            leaves = def_list(children[1]) if many else [children[1]]
            for pred in leaves:
                arg = _integer_arg(expr, wrapper, pred)
                if arg is not None:
                    yield pred.get_id(), _compare("length", cmp, arg)


class TypePredicates:
    """One declaration environment per RecordKeeper. IDs are local to it."""

    def __init__(self, keeper, layouts=BUILTINS, bindings=None, projections=None):
        self.keeper = keeper
        self.layouts = layouts
        self.atoms = {}
        self.cache = {}
        type_tests = {}
        self.ranks = dict(_rank_leaves(keeper))
        ranked = keeper.get_def("HasRankPred")
        if ranked:
            self.ranks[ranked.get_id()] = t.tc_list_of(t.tc_any())
        self.projections = []
        templates = {"ShapedContainerType": layouts,
                     "Complex": (ElementLayout("builtin", "complex", ("element",)),)}
        for name, fields in (*templates.items(), *(projections or {}).items()):
            frame = _projection_frame(keeper, name)
            if not frame or not fields:
                if name in (projections or {}):
                    raise ValueError(f"Missing projection evidence for {name}")
                continue
            if any(other == frame and tuple(fields) != fs for other, fs in self.projections):
                raise ValueError(f"Conflicting projection declarations at {name}")
            self.projections.append((frame, tuple(fields)))
        for name, domain in self._builtin_domains().items():
            rec = keeper.get_def(name)
            if rec:
                self._bind(rec, domain)
        self._widths()
        for rec in keeper.get_all_derived_definitions("TypeDef"):
            dialect = _ref(rec, "dialect")
            mnemonic = _literal(rec, "mnemonic")
            name = _literal(dialect, "name") if dialect else None
            if name and mnemonic and self._matches(rec, "TypeDef", _literal(rec, "cppType")):
                domain = t.tc_base(name, mnemonic)
                # Distinct records may reference the very same interned type test.
                key = _predicate(rec).get_value("predExpr").get_value()
                if type_tests.setdefault(key, domain) != domain:
                    raise ValueError(f"Ambiguous type identity at {rec.get_name()}")
                self._bind(rec, domain)
        for leaf in keeper.get_all_derived_definitions("CPred"):
            field = leaf.get_value("predExpr")
            if field and (domain := type_tests.get(field.get_value())) is not None:
                self._bind(leaf, domain)
        for name, domain in (bindings or {}).items():
            rec = keeper.get_def(name)
            if not rec or not (rec.is_sub_class_of("TypeConstraint") or rec.is_sub_class_of("Pred")):
                raise ValueError(f"Unknown type predicate {name}")
            self._bind(rec, domain)

    def _bind(self, rec, domain):
        p = _predicate(rec)
        if not p:
            raise ValueError(f"Missing predicate for {rec.get_name()}")
        if self.atoms.setdefault(p.get_id(), domain) != domain:
            raise ValueError(f"Conflicting predicate declarations at {rec.get_name()}")

    def _builtin_domains(self):
        """Trusted primitive domains and field layouts in the active declarations."""
        def heads(layouts):
            return t.tc_any_of([t.tc_base(c.dialect, c.name) for c in layouts])

        any_tc = t.tc_any()
        zero = t.tc_eq_const(t.term_atom("bool", value=False))
        unranked = t.tc_base("builtin", "unranked")
        tensor, memref, vector = BUILTINS
        out = {
            "IsTokenTypePred": t.tc_base("builtin", "token"),
            "NoneType": t.tc_eq_const(t.term_ctor("builtin", "none", [])),
            "Index": t.tc_index(),
            "AnyInteger": t.tc_any_int(),
            "AnySignlessIntegerOrIndex": t.tc_any_of([t.tc_signless_int(), t.tc_index()]),
            "AnyNonZeroBitwidthSignlessInteger": _int("signless", _compare("integer", "ne", 0)),
            "AnyFloat": t.tc_any_float(),
            "AnyComplex": t.tc_base("builtin", "complex"),
            "IsTupleTypePred": t.tc_base("builtin", "tuple"),
            "FunctionType": t.tc_base("builtin", "fn"),
            "IsTensorTypePred": t.tc_base("builtin", "tensor"),
            "IsRankedTensorTypePred": t.tc_tensor_of(any_tc, ranked=True),
            "IsUnrankedTensorTypePred": tensor.project(any_tc, shape=unranked),
            "IsBaseMemRefTypePred": t.tc_base("builtin", "memref"),
            "IsMemRefTypePred": t.tc_memref_of(any_tc),
            "IsUnrankedMemRefTypePred": memref.project(any_tc, shape=unranked),
            "IsShapedTypePred": heads(self.layouts),
            "HasValueSemanticsPred": heads(c for c in self.layouts if c.value_semantics),
        }
        for sign in ("signless", "signed", "unsigned"):
            out[f"Any{sign.capitalize()}Integer"] = _int(sign, any_tc)
        for prefix, flags in (("", any_tc), ("Fixed", t.tc_list_of(zero))):
            for rank, dims in (("AnyRank", any_tc), ("NonZeroRank", _compare("length", "lt", 0))):
                out[f"Is{prefix}VectorOf{rank}TypePred"] = vector.project(any_tc, dims=dims, scalable=flags)
        for name, width in (("BF16", 16), ("TF32", 32)):
            out[name] = t.tc_eq_const(t.term_float(name.lower(), width))
        return out

    def _matches(self, rec, template, arg):
        # Check the whole instantiation. A field alone cannot rule out an override.
        pred = _predicate(rec)
        if arg is None or not pred or not pred.is_sub_class_of("CPred"):
            return False
        expr = self.keeper.get_class(template).get_value("predicate").get_value()
        if not isinstance(expr, et.VarDefInit) or expr.args_size() != 1:
            return False
        wrapper = self.keeper.get_class("CPred").get_value("predExpr").get_value()
        raw = _fold(expr.get_arg(0).get_value(), arg)
        return raw is not None and _fold(wrapper, raw) == _literal(pred, "predExpr")

    def _widths(self):
        for name, sign in (("I", "signless"), ("SI", "signed"), ("UI", "unsigned"),
                           ("AnyI", None), ("F", None)):
            cls = self.keeper.get_class(name)
            if not cls:
                continue
            for rec in self.keeper.get_all_derived_definitions(name):
                width = _literal(rec, "bitwidth", et.IntInit)
                if not self._matches(rec, name, width):
                    continue
                if sign:
                    domain = t.tc_eq_const(t.term_int(width, sign))
                elif name == "F":
                    domain = t.tc_eq_const(t.term_float(f"f{width}", width))
                else:
                    domain = t.tc_param("builtin", "int", [t.tc_int_val(t.ie_const(width)), t.tc_any()])
                self._bind(rec, domain)

    def _rank_domain(self, dims):
        guards = dict(shape=t.tc_param("builtin", "shape", [dims]), dims=dims)
        domains = [layout.project(t.tc_any(), **guards) for layout in self.layouts]
        return t.tc_any_of(domains), all(guards.keys() & layout.fields for layout in self.layouts)

    def translate(self, rec):
        p = _predicate(rec)
        if not p:
            return t.tc_any(), False
        return deepcopy(self._compile(p))

    def _compile(self, p):
        i = p.get_id()
        if i not in self.cache:
            self.cache[i] = self._node(p)
        return self.cache[i]

    def _node(self, p):
        if p.get_id() in self.atoms:
            return self.atoms[p.get_id()], True
        if p.get_id() in self.ranks:
            return self._rank_domain(self.ranks[p.get_id()])
        kind = _ref(p, "kind") if p.is_sub_class_of("CombinedPred") else None
        op = kind.get_name() if kind else None
        if op in ("PredCombinerAnd", "PredCombinerOr"):
            parts = [self._compile(c) for c in def_list(p)]
            if len(parts) == 1:
                return parts[0]
            join = t.tc_all_of if op == "PredCombinerAnd" else t.tc_any_of
            return join([c for c, _ in parts]), all(ok for _, ok in parts)
        if op == "PredCombinerNot":
            children = def_list(p)
            if len(children) == 1:
                c, ok = self._compile(children[0])
                if ok and c["kind"] == "base":
                    return dict(kind="outside", heads=[[c["dialect"], c["name"]]]), True
        for frame, layouts in self.projections:
            child = _unwrap(p, frame)
            if child:
                inner, ok = self._compile(child)
                return t.tc_any_of([c.project(inner) for c in layouts]), ok
        return t.tc_any(), False
