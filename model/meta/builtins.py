"""Curated declarative 6-dim native op definitions for reference and testing."""
from __future__ import annotations

from .constraints import (
    AttrDomain,
    AttrEq,
    Bitwidth,
    BroadcastTail,
    ContainerEq,
    ElemEq,
    ElemKindIn,
    Eq,
    KindIn,
    LayoutIdentity,
    Opaque,
    Permute,
    RankEq,
    ShapeCompat,
    ShapeEq,
    Signless,
    WidthOrder,
)
from .schema import (
    AttrSpec,
    Effect,
    EffectsSpec,
    Op,
    PortGroup,
    PrimitiveImpl,
    RegionFlow,
    RegionSpec,
    Registry,
    Schema,
    StructureSpec,
    SymbolRole,
    TraitsSpec,
)
from .types import AttrVar, FnT, IndexT, IntT, Ranked, ShapedT, TVar

_INT_LIKE = frozenset({"int", "index"})
_SCALAR_OR_SHAPED_INT = frozenset({"int", "index", "tensor", "vector"})
_SCALAR_OR_SHAPED_FLOAT = frozenset({"float", "tensor", "vector"})
_SHAPED = frozenset({"tensor", "memref", "vector"})


def _prim(schema: Schema) -> Op:
    dia, nm = schema.name.split(".", 1)
    return Op(schema=schema, impl=PrimitiveImpl(dia, nm))


def standard_registry() -> Registry:
    """Build a Registry populated with clean declarative 6-dim native ops."""
    reg = Registry()

    # arith.addi: (lhs, rhs) -> (result), SameOperandsAndResultType, signless int/index or container
    reg.register(_prim(Schema(
        name="arith.addi",
        inputs=(PortGroup("lhs"), PortGroup("rhs")),
        outputs=(PortGroup("result"),),
        constraints=(
            KindIn(TVar("lhs"), _SCALAR_OR_SHAPED_INT),
            ElemKindIn(TVar("lhs"), _INT_LIKE),
            Eq(TVar("lhs"), TVar("rhs")),
            Eq(TVar("lhs"), TVar("result")),
        ),
        traits=TraitsSpec(derived=frozenset({"Pure", "Speculatable", "SameOperandsAndResultType", "InferTypeOpInterface", "OneResult"})),
    )))

    # arith.muli
    reg.register(_prim(Schema(
        name="arith.muli",
        inputs=(PortGroup("lhs"), PortGroup("rhs")),
        outputs=(PortGroup("result"),),
        constraints=(
            KindIn(TVar("lhs"), _SCALAR_OR_SHAPED_INT),
            ElemKindIn(TVar("lhs"), _INT_LIKE),
            Eq(TVar("lhs"), TVar("rhs")),
            Eq(TVar("lhs"), TVar("result")),
        ),
        traits=TraitsSpec(derived=frozenset({"Pure", "Speculatable", "SameOperandsAndResultType", "InferTypeOpInterface", "OneResult"})),
    )))

    # arith.divsi: Pure (no memory effect) but may_ub (div by zero) -> NOT Speculatable
    reg.register(_prim(Schema(
        name="arith.divsi",
        inputs=(PortGroup("lhs"), PortGroup("rhs")),
        outputs=(PortGroup("result"),),
        constraints=(
            KindIn(TVar("lhs"), _SCALAR_OR_SHAPED_INT),
            ElemKindIn(TVar("lhs"), _INT_LIKE),
            Eq(TVar("lhs"), TVar("rhs")),
            Eq(TVar("lhs"), TVar("result")),
        ),
        effects=EffectsSpec(may_ub=True),
        traits=TraitsSpec(derived=frozenset({"Pure", "SameOperandsAndResultType", "InferTypeOpInterface", "OneResult"})),
    )))

    # arith.addf / arith.mulf
    for nm in ("arith.addf", "arith.mulf"):
        reg.register(_prim(Schema(
            name=nm,
            inputs=(PortGroup("lhs"), PortGroup("rhs")),
            outputs=(PortGroup("result"),),
            constraints=(
                KindIn(TVar("lhs"), _SCALAR_OR_SHAPED_FLOAT),
                ElemKindIn(TVar("lhs"), frozenset({"float"})),
                Eq(TVar("lhs"), TVar("rhs")),
                Eq(TVar("lhs"), TVar("result")),
            ),
            traits=TraitsSpec(derived=frozenset({"Pure", "Speculatable", "SameOperandsAndResultType", "InferTypeOpInterface", "OneResult"})),
        )))

    # arith.extsi: signless int widening with matching shape & container
    reg.register(_prim(Schema(
        name="arith.extsi",
        inputs=(PortGroup("in"),),
        outputs=(PortGroup("out"),),
        constraints=(
            KindIn(TVar("in"), _SCALAR_OR_SHAPED_INT),
            KindIn(TVar("out"), _SCALAR_OR_SHAPED_INT),
            ElemKindIn(TVar("in"), frozenset({"int"})),
            ElemKindIn(TVar("out"), frozenset({"int"})),
            Signless(TVar("in")),
            Signless(TVar("out")),
            ContainerEq(TVar("in"), TVar("out")),
            ShapeEq(TVar("in"), TVar("out")),
            WidthOrder(TVar("in"), "<", TVar("out")),
        ),
        traits=TraitsSpec(derived=frozenset({"Pure", "Speculatable", "AllShapesMatch", "OneResult"})),
    )))

    # arith.cmpi: property `predicate` (enum)
    reg.register(_prim(Schema(
        name="arith.cmpi",
        inputs=(PortGroup("lhs"), PortGroup("rhs")),
        outputs=(PortGroup("result"),),
        attrs=(AttrSpec("predicate", required=True, domain=("enum", ("eq", "ne", "slt", "sle", "sgt", "sge", "ult", "ule", "ugt", "uge"))),),
        constraints=(
            KindIn(TVar("lhs"), _SCALAR_OR_SHAPED_INT),
            ElemKindIn(TVar("lhs"), _INT_LIKE),
            Eq(TVar("lhs"), TVar("rhs")),
            ElemKindIn(TVar("result"), frozenset({"int"})),
            Bitwidth(TVar("result"), "==", 1),
            ShapeEq(TVar("lhs"), TVar("result")),
        ),
        traits=TraitsSpec(derived=frozenset({"Pure", "Speculatable", "AllShapesMatch", "OneResult"})),
    )))

    # tensor.cast: compatible tensor shapes, same element type (intermediate cannot be eliminated by Eq)
    reg.register(_prim(Schema(
        name="tensor.cast",
        inputs=(PortGroup("source"),),
        outputs=(PortGroup("dest"),),
        constraints=(
            KindIn(TVar("source"), frozenset({"tensor"})),
            KindIn(TVar("dest"), frozenset({"tensor"})),
            ElemEq(TVar("source"), TVar("dest")),
            ShapeCompat(TVar("source"), TVar("dest")),
        ),
        traits=TraitsSpec(derived=frozenset({"Pure", "Speculatable", "AllElementTypesMatch", "OneResult"})),
    )))

    # linalg.transpose: attr `permutation`
    reg.register(_prim(Schema(
        name="linalg.transpose",
        inputs=(PortGroup("input"),),
        outputs=(PortGroup("result"),),
        attrs=(AttrSpec("permutation", required=True, domain=("int_array", None)),),
        constraints=(
            KindIn(TVar("input"), frozenset({"tensor"})),
            KindIn(TVar("result"), frozenset({"tensor"})),
            ElemEq(TVar("input"), TVar("result")),
            RankEq(TVar("input"), TVar("result")),
            Permute(TVar("input"), TVar("result"), AttrVar("permutation")),
        ),
        traits=TraitsSpec(derived=frozenset({"Pure", "Speculatable", "AllElementTypesMatch", "OneResult"})),
    )))

    # memref.alloca: allocates in AutomaticAllocationScope
    reg.register(_prim(Schema(
        name="memref.alloca",
        inputs=(),
        outputs=(PortGroup("memref"),),
        constraints=(KindIn(TVar("memref"), frozenset({"memref"})),),
        effects=EffectsSpec(effects=(Effect("Alloc", "AutomaticAllocationScope", "memref"),)),
        traits=TraitsSpec(derived=frozenset({"OneResult"})),
    )))

    # memref.load (0-D simplified for clean effect tests)
    reg.register(_prim(Schema(
        name="memref.load",
        inputs=(PortGroup("memref"),),
        outputs=(PortGroup("result"),),
        constraints=(
            KindIn(TVar("memref"), frozenset({"memref"})),
            ElemEq(TVar("memref"), TVar("result")),
        ),
        effects=EffectsSpec(effects=(Effect("Read", "Default", "memref"),)),
        traits=TraitsSpec(derived=frozenset({"OneResult"})),
    )))

    # memref.store (0-D simplified for clean effect tests)
    reg.register(_prim(Schema(
        name="memref.store",
        inputs=(PortGroup("value"), PortGroup("memref")),
        outputs=(),
        constraints=(
            KindIn(TVar("memref"), frozenset({"memref"})),
            ElemEq(TVar("memref"), TVar("value")),
        ),
        effects=EffectsSpec(effects=(Effect("Write", "Default", "memref"),)),
        traits=TraitsSpec(derived=frozenset({"ZeroResults"})),
    )))

    # memref.cast (pure view/alias op: can alias input memref to output)
    reg.register(_prim(Schema(
        name="memref.cast",
        inputs=(PortGroup("source"),),
        outputs=(PortGroup("dest"),),
        constraints=(
            KindIn(TVar("source"), frozenset({"memref"})),
            KindIn(TVar("dest"), frozenset({"memref"})),
            ElemEq(TVar("source"), TVar("dest")),
            ShapeCompat(TVar("source"), TVar("dest")),
        ),
        traits=TraitsSpec(derived=frozenset({"Pure", "Speculatable", "OneResult"})),
    )))

    # scf.yield (terminator)
    reg.register(_prim(Schema(
        name="scf.yield",
        inputs=(PortGroup("results", "var"),),
        outputs=(),
        traits=TraitsSpec(derived=frozenset({"Pure", "Speculatable", "ZeroResults"})),
    )))

    # scf.if: unified RegionFlow across both branches
    reg.register(_prim(Schema(
        name="scf.if",
        inputs=(PortGroup("condition"),),
        outputs=(PortGroup("results", "var"),),
        constraints=(Eq(TVar("condition"), IntT(1, "")),),
        structure=StructureSpec(
            regions=(
                RegionSpec("then", "SSACFG", single_block=True, terminator="scf.yield", arg_count=0),
                RegionSpec("else", "SSACFG", single_block=True, terminator="scf.yield", arg_count=0),
            ),
            flows=(
                RegionFlow("region:0:term:0+", "out:results", "eq"),
                RegionFlow("region:1:term:0+", "out:results", "eq"),
            ),
        ),
    )))

    # scf.for: unified RegionFlow for lb/ub/step -> iv, initArgs -> iterArgs, yield -> iterArgs & results
    reg.register(_prim(Schema(
        name="scf.for",
        inputs=(PortGroup("lb"), PortGroup("ub"), PortGroup("step"), PortGroup("initArgs", "var")),
        outputs=(PortGroup("results", "var"),),
        constraints=(
            KindIn(TVar("lb"), _INT_LIKE),
            Eq(TVar("lb"), TVar("ub")),
            Eq(TVar("lb"), TVar("step")),
        ),
        structure=StructureSpec(
            regions=(RegionSpec("body", "SSACFG", single_block=True, terminator="scf.yield"),),
            flows=(
                RegionFlow("in:lb", "region:0:arg:0", "eq"),
                RegionFlow("in:initArgs", "region:0:arg:1+", "eq"),
                RegionFlow("in:initArgs", "region:0:term:0+", "eq"),
                RegionFlow("in:initArgs", "out:results", "eq"),
            ),
        ),
        effects=EffectsSpec(may_ub=True),
    )))

    # func.call1: single-arg, single-result symbol user (demonstrates Attr <-> Symbol -> Type)
    reg.register(_prim(Schema(
        name="func.call1",
        inputs=(PortGroup("arg"),),
        outputs=(PortGroup("res"),),
        attrs=(AttrSpec("callee", required=True, domain=("sym_ref", None)),),
        symbols=(SymbolRole("user", ref_attr="callee", expected_sig=FnT((TVar("arg"),), (TVar("res"),))),),
        effects=EffectsSpec(unknown_effects=True),
    )))

    # custom.opaque_op: demonstrates Opaque constraint propagation + segment sizes + attr domain
    reg.register(_prim(Schema(
        name="custom.opaque_op",
        inputs=(PortGroup("x"), PortGroup("y")),
        outputs=(PortGroup("z"),),
        attrs=(AttrSpec("mode", required=True, domain=("enum", ("fast", "exact"))),),
        constraints=(
            Eq(TVar("x"), TVar("z")),
        ),
        traits=TraitsSpec(
            opaque=(Opaque("custom.hw_check", (TVar("x"), AttrVar("mode")), "Hardware-specific layout/mode check"),),
        ),
    )))

    # custom.segmented: demonstrates Attr -> Ports segment sizing
    reg.register(_prim(Schema(
        name="custom.segmented",
        inputs=(PortGroup("xs", "var"), PortGroup("ys", "var")),
        outputs=(PortGroup("out"),),
        attrs=(AttrSpec("operandSegmentSizes", required=True, domain=("int_array", 2)),),
        constraints=(Eq(TVar("xs[0]"), TVar("out")),),
        traits=TraitsSpec(derived=frozenset({"Pure", "Speculatable", "OneResult"})),
    )))

    return reg
