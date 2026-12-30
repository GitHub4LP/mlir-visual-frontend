"""Declarative constructor layouts for shaped element predicates."""

from dataclasses import dataclass


@dataclass(frozen=True)
class ElementLayout:
    """Parameter order in a Term. Optional shape/dims fields carry rank guards."""

    dialect: str
    name: str
    fields: tuple[str, ...]
    value_semantics: bool = False

    def __post_init__(self):
        if self.fields.count("element") != 1 or len(set(self.fields)) != len(self.fields):
            raise ValueError("Expected distinct fields including one element")
        if "shape" in self.fields and "dims" in self.fields:
            raise ValueError("Use either a shape term or a dimension list")

    def field(self, **guards: dict) -> dict:
        i = self.fields.index("element")
        args = [guards.get(field, {"kind": "any"}) for field in self.fields]
        return {"dialect": self.dialect, "name": self.name,
                "before": args[:i], "after": args[i + 1:]}

    def project(self, inner: dict, **guards: dict) -> dict:
        return {"kind": "project", **self.field(**guards), "inner": inner}


BUILTINS = (
    ElementLayout("builtin", "tensor", ("shape", "element", "encoding"), True),
    ElementLayout("builtin", "memref", ("shape", "element", "layout", "space")),
    ElementLayout("builtin", "vector", ("dims", "scalable", "element"), True),
)


def extend_layouts(extra: tuple[ElementLayout, ...]) -> tuple[ElementLayout, ...]:
    layouts = BUILTINS + tuple(extra)
    if len({(layout.dialect, layout.name) for layout in layouts}) != len(layouts):
        raise ValueError("Duplicate shaped constructor")
    return layouts
