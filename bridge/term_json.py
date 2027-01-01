"""Wire constructors for the Lean term and constraint language."""

from typing import Any, Dict, List, Optional


def tc_any() -> Dict[str, Any]:
    return {"kind": "any"}


def tc_eq_const(term: Dict[str, Any]) -> Dict[str, Any]:
    return {"kind": "eqConst", "term": term}


def tc_base(dialect: str, name: str) -> Dict[str, Any]:
    return {"kind": "base", "dialect": dialect, "name": name}


def tc_param(dialect: str, name: str, params: List[Dict[str, Any]]) -> Dict[str, Any]:
    return {"kind": "param", "dialect": dialect, "name": name, "params": params}


def tc_var(var: str, inner: Optional[Dict[str, Any]] = None) -> Dict[str, Any]:
    return {"kind": "var", "var": var, "inner": inner or tc_any()}


def tc_all_of(cs: List[Dict[str, Any]]) -> Dict[str, Any]:
    return {"kind": "allOf", "constraints": cs}


def tc_any_of(cs: List[Dict[str, Any]]) -> Dict[str, Any]:
    return {"kind": "anyOf", "constraints": cs}


def tc_items(params: List[Dict[str, Any]]) -> Dict[str, Any]:
    return dict(kind="items", params=params)


def tc_list_of(elem: Dict[str, Any], length: Optional[Dict[str, Any]] = None) -> Dict[str, Any]:
    return {"kind": "listOf", "elem": elem, "len": length}


def tc_int_val(expr: Dict[str, Any]) -> Dict[str, Any]:
    return {"kind": "intVal", "expr": expr}


def ie_const(v: int) -> Dict[str, Any]:
    return {"kind": "const", "value": v}


def ie_var(name: str) -> Dict[str, Any]:
    return {"kind": "var", "var": name}


def term_atom(kind: str, **kwargs: Any) -> Dict[str, Any]:
    return {"kind": "atom", "atom": {"kind": kind, **kwargs}}


def term_ctor(dialect: str, name: str, params: List[Dict[str, Any]]) -> Dict[str, Any]:
    return {"kind": "ctor", "dialect": dialect, "name": name, "params": params}


def term_int(width: int, sign: str = "signless") -> Dict[str, Any]:
    return term_ctor("builtin", "int", [term_atom("int", value=width), term_atom("str", value=sign)])


def term_float(kind: str, width: int) -> Dict[str, Any]:
    return term_ctor("builtin", "float", [term_atom("str", value=kind), term_atom("int", value=width)])


def term_index() -> Dict[str, Any]:
    return term_ctor("builtin", "index", [])


def tc_signless_int() -> Dict[str, Any]:
    return tc_param("builtin", "int", [tc_any(), tc_eq_const(term_atom("str", value="signless"))])


def tc_any_int() -> Dict[str, Any]:
    return tc_base("builtin", "int")


def tc_any_float() -> Dict[str, Any]:
    return tc_base("builtin", "float")


def tc_index() -> Dict[str, Any]:
    return tc_eq_const(term_index())


def tc_i1() -> Dict[str, Any]:
    return tc_eq_const(term_int(1, "signless"))


def tc_tensor_of(elem: Dict[str, Any], ranked: bool = False) -> Dict[str, Any]:
    shape = tc_base("builtin", "shape") if ranked else tc_any()
    return tc_param("builtin", "tensor", [shape, elem, tc_any()])


def tc_memref_of(elem: Dict[str, Any], ranked: bool = True) -> Dict[str, Any]:
    shape = tc_base("builtin", "shape") if ranked else tc_any()
    return tc_param("builtin", "memref", [shape, elem, tc_any(), tc_any()])


def tc_vector_of(elem: Dict[str, Any]) -> Dict[str, Any]:
    return tc_param("builtin", "vector", [tc_any(), tc_any(), elem])


def tc_container_like(elem: Dict[str, Any]) -> Dict[str, Any]:
    """MLIR TypeLike = scalar | tensor<*, elem> | vector<*, elem>."""
    return tc_any_of([elem, tc_tensor_of(elem), tc_vector_of(elem)])
