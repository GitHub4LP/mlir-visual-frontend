"""MLIR Dialect, OpInterface, and TypeInterface Registry & Dispatch Model.

Models MLIR's extensibility architecture (IR/Dialect.h, IR/OpDefinition.h, Support/InterfaceSupport.h):
  - `DialectSpec`: namespace, ops, custom types, custom attributes, dependent dialects
  - `OpInterfaceSpec`: named interface contract with a structural/semantic verifier over `Schema`
  - `TypeInterfaceSpec`: named type interface contract with a predicate over `TypeTerm`
  - `DialectRegistry`: unified registry of dialects, op interfaces, and type interfaces, supporting
    `op_implements(op, iface_name)`, `type_implements(ty, iface_name)`, and `verify_op_interfaces(op)`.
"""
from __future__ import annotations

from dataclasses import dataclass
from typing import Callable, Dict, List, Optional, Tuple

from .schema import Op, Registry, Schema
from .types import ComplexT, FloatT, IndexT, IntT, ShapedT, TypeTerm


@dataclass(frozen=True)
class OpInterfaceSpec:
    name: str
    methods: Tuple[str, ...] = ()
    verifier: Optional[Callable[[Schema], Tuple[bool, str]]] = None
    summary: str = ""


@dataclass(frozen=True)
class TypeInterfaceSpec:
    name: str
    methods: Tuple[str, ...] = ()
    predicate: Callable[[TypeTerm], bool] = lambda _: False
    summary: str = ""


@dataclass(frozen=True)
class DialectSpec:
    name: str
    ops: Tuple[str, ...] = ()
    types: Tuple[str, ...] = ()
    attrs: Tuple[str, ...] = ()
    dependent_dialects: Tuple[str, ...] = ()


def _is_shaped_type(ty: TypeTerm) -> bool:
    return isinstance(ty, ShapedT)


def _is_memref_elem_type(ty: TypeTerm) -> bool:
    return isinstance(ty, (IntT, FloatT, IndexT, ComplexT)) or (
        isinstance(ty, ShapedT) and ty.container == "vector"
    )


def _is_vector_elem_type(ty: TypeTerm) -> bool:
    return isinstance(ty, (IntT, FloatT, IndexT))


BUILTIN_TYPE_INTERFACES: Tuple[TypeInterfaceSpec, ...] = (
    TypeInterfaceSpec(
        name="ShapedTypeInterface",
        methods=("getShape", "hasRank", "getElementType", "cloneWith"),
        predicate=_is_shaped_type,
        summary="Types with a shape and element type (tensor, memref, vector).",
    ),
    TypeInterfaceSpec(
        name="MemRefElementTypeInterface",
        methods=(),
        predicate=_is_memref_elem_type,
        summary="Valid element types for MemRefType (int, float, index, complex, vector).",
    ),
    TypeInterfaceSpec(
        name="VectorElementTypeInterface",
        methods=(),
        predicate=_is_vector_elem_type,
        summary="Valid element types for VectorType (int, float, index).",
    ),
)


def _verify_cast_iface(schema: Schema) -> Tuple[bool, str]:
    if len(schema.inputs) < 1 or len(schema.outputs) < 1:
        return False, "CastOpInterface requires at least 1 input and 1 output"
    return True, ""


def _verify_dps_iface(schema: Schema) -> Tuple[bool, str]:
    if len(schema.inputs) < 1:
        return False, "DestinationStyleOpInterface requires input/init operands"
    return True, ""


def _verify_view_like_iface(schema: Schema) -> Tuple[bool, str]:
    if len(schema.inputs) < 1 or len(schema.outputs) != 1:
        return False, "ViewLikeOpInterface requires >= 1 input (source) and 1 output (view)"
    return True, ""


def _verify_region_branch_iface(schema: Schema) -> Tuple[bool, str]:
    if not schema.structure.regions:
        return False, "RegionBranchOpInterface requires at least 1 region"
    return True, ""


def _verify_symbol_table_iface(schema: Schema) -> Tuple[bool, str]:
    if not schema.structure.regions:
        return False, "SymbolTable requires at least 1 single-block region"
    return True, ""


BUILTIN_OP_INTERFACES: Tuple[OpInterfaceSpec, ...] = (
    OpInterfaceSpec("MemoryEffectsOpInterface", ("getEffects",), None, "Memory side-effect modeling"),
    OpInterfaceSpec("RegionBranchOpInterface", ("getSuccessorRegions",), _verify_region_branch_iface, "Structured region control flow"),
    OpInterfaceSpec("CastOpInterface", ("areCastCompatible",), _verify_cast_iface, "Type cast compatibility"),
    OpInterfaceSpec("DestinationStyleOpInterface", ("getDpsInputs", "getDpsInits"), _verify_dps_iface, "Destination-passing style ops"),
    OpInterfaceSpec("ViewLikeOpInterface", ("getViewSource",), _verify_view_like_iface, "Memory/tensor view-producing ops"),
    OpInterfaceSpec("TilingInterface", ("getLoopIteratorTypes", "getIterationDomain", "getTiledImplementation"), None, "Loop tiling interface"),
    OpInterfaceSpec("BufferizableOpInterface", ("bufferizesToMemoryRead", "bufferizesToMemoryWrite", "bufferize"), None, "Tensor-to-memref bufferization"),
    OpInterfaceSpec("OffsetSizeAndStrideOpInterface", ("getMixedOffsets", "getMixedSizes", "getMixedStrides"), None, "Strided slice/subview indexing"),
    OpInterfaceSpec("ShapedDimOpInterface", ("getShapedValue", "getDimension"), None, "Dynamic dimension query"),
    OpInterfaceSpec("SymbolOpInterface", ("getName", "getVisibility"), None, "Named symbol definition"),
    OpInterfaceSpec("SymbolTable", ("lookup", "insert", "erase"), _verify_symbol_table_iface, "Symbol table scope container"),
    OpInterfaceSpec("CallOpInterface", ("getCallableForCallee", "getArgOperands"), None, "Direct/indirect call interface"),
)


class DialectRegistry:
    """Unified registry for MLIR Dialects, OpInterfaces, and TypeInterfaces."""

    def __init__(self) -> None:
        self._dialects: Dict[str, DialectSpec] = {}
        self._op_interfaces: Dict[str, OpInterfaceSpec] = {
            spec.name: spec for spec in BUILTIN_OP_INTERFACES
        }
        self._type_interfaces: Dict[str, TypeInterfaceSpec] = {
            spec.name: spec for spec in BUILTIN_TYPE_INTERFACES
        }

    def register_dialect(self, dialect: DialectSpec) -> None:
        self._dialects[dialect.name] = dialect

    def register_op_interface(self, iface: OpInterfaceSpec) -> None:
        self._op_interfaces[iface.name] = iface

    def register_type_interface(self, iface: TypeInterfaceSpec) -> None:
        self._type_interfaces[iface.name] = iface

    def get_dialect(self, name: str) -> DialectSpec:
        return self._dialects[name]

    def dialect_names(self) -> Tuple[str, ...]:
        return tuple(sorted(self._dialects))

    def op_implements(self, op: Op, iface_name: str) -> bool:
        """Check whether `op` declares or satisfies `iface_name`."""
        traits = op.schema.traits
        all_t = traits.derived | traits.parametric
        if iface_name in all_t:
            return True
        if iface_name == "SymbolTable":
            return any(s.kind == "table" for s in op.schema.symbols)
        if iface_name == "SymbolOpInterface":
            return any(s.kind == "definer" for s in op.schema.symbols)
        if iface_name == "MemoryEffectsOpInterface":
            return True
        return False

    def type_implements(self, ty: TypeTerm, iface_name: str) -> bool:
        spec = self._type_interfaces.get(iface_name)
        if spec is None:
            return False
        return spec.predicate(ty)

    def verify_op_interfaces(self, op: Op) -> Tuple[bool, Tuple[str, ...]]:
        """Run all registered OpInterface contract verifiers for interfaces implemented by `op`."""
        errs: List[str] = []
        for name, spec in self._op_interfaces.items():
            if self.op_implements(op, name) and spec.verifier is not None:
                ok, msg = spec.verifier(op.schema)
                if not ok:
                    errs.append(f"{op.schema.name} violates {name}: {msg}")
        return (len(errs) == 0), tuple(errs)

    @classmethod
    def from_op_registry(cls, reg: Registry) -> "DialectRegistry":
        """Build a DialectRegistry grouped by dialect prefix from a populated op `Registry`."""
        dr = cls()
        by_dia: Dict[str, List[str]] = {}
        for opname in reg.names():
            dia = opname.split(".", 1)[0] if "." in opname else "builtin"
            by_dia.setdefault(dia, []).append(opname)
        for dia, ops in sorted(by_dia.items()):
            dr.register_dialect(DialectSpec(name=dia, ops=tuple(sorted(ops))))
        return dr
