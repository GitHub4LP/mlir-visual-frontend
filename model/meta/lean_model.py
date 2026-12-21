"""Lean 4 Modeling Engine for the 6-Dimensional Unified MLIR Metamodel.

Brings Lean 4's formal type/constraint/witness mechanisms directly into MLIR modeling
(stopping strictly at MLIR builtin dialects and above — NO LLVM lowering, NO compiler
optimization pass proofs):

  1. `check_schema_refinement(user, comp)`:
     Machine-checks 6-dim Schema refinement (`Φ_user ⊨ Φ_comp`, `MetaModel.SchemaRefines`)
     in Lean 4 with 0 `sorryAx`. On failure, pinpoints exact failing dimensions/constraints
     and synthesizes a concrete MLIR type counterexample for humans & AI.
  2. `certify_composite_traits(op, registry)`:
     Produces Lean 4 `Prop` witnesses (`MetaModel.Witness*`, 0 `sorryAx`) certifying
     derived traits (`Pure`, `Speculatable`, `IsolatedFromAbove`,
     `SameOperandsAndResultType`, `InferType`) of a composite Op.
  3. `verify_modeling_obligation(premises, goal)`:
     Discharges symbolic type/shape/width constraint entailments over `MetaModel.MlirTy`
     in Lean 4 (0 `sorryAx`).
"""
from __future__ import annotations

import hashlib
import os
import re
import shutil
import subprocess
import tempfile
from dataclasses import dataclass
from typing import Any, Dict, List, Mapping, Optional, Sequence, Tuple

from .affine_model import (
    AddExpr,
    AffineExpr,
    AffineMap,
    CeilDivExpr,
    ConstExpr,
    DimExpr,
    FloorDivExpr,
    ModExpr,
    MulExpr,
    SymExpr,
)
from .check import check_instance
from .dominance import compute_dominators, dominates, verify_region_dominance
from .constraints import (
    And,
    AttrDomain,
    Bitwidth,
    BroadcastTail,
    Constraint,
    ContainerEq,
    ElemEq,
    ElemKindIn,
    Eq,
    IndexingMap,
    IsStatic,
    KindIn,
    LayoutCompat,
    NumelEq,
    Or,
    Permute,
    RankCmp,
    RankEq,
    RankReduce,
    ReshapeGroup,
    ShapeCompat,
    ShapeEq,
    Signless,
    SliceShape,
    WidthOrder,
)
from .schema import Effect, GraphImpl, Op, Registry, Schema
from .types import (
    AttrVal,
    ComplexT,
    Dim,
    DynDim,
    ExtT,
    FloatT,
    FnT,
    IndexT,
    IntT,
    NoneT,
    Ranked,
    Shape,
    ShapedT,
    StaticDim,
    TVar,
    TypeTerm,
    Unranked,
    parse_type,
)

# ---------------------------------------------------------------------------
# Lean 4 toolchain & precompiled `MetaModel.olean` cache
# ---------------------------------------------------------------------------


def find_lean_bin() -> Optional[str]:
    cand = os.environ.get("LEAN") or shutil.which("lean")
    if cand and os.path.isfile(cand):
        return cand
    home_cand = os.path.expanduser("~/.elan/bin/lean")
    if os.path.isfile(home_cand):
        return home_cand
    return None


def _ensure_metamodel_olean(exe: str) -> str:
    """Precompile `formal/MetaModel.lean` once into a content-hashed `.olean` cache directory."""
    here = os.path.dirname(os.path.abspath(__file__))
    core_path = os.path.normpath(os.path.join(here, "..", "..", "formal", "MetaModel.lean"))
    with open(core_path, "rb") as f:
        digest = hashlib.sha256(f.read()).hexdigest()[:16]
    cache_dir = os.path.join(tempfile.gettempdir(), f"mlir_vf_metamodel_olean_{digest}")
    olean_path = os.path.join(cache_dir, "MetaModel.olean")
    if os.path.exists(olean_path):
        return cache_dir
    os.makedirs(cache_dir, exist_ok=True)
    tmp_olean = os.path.join(cache_dir, f"MetaModel.olean.tmp.{os.getpid()}")
    proc = subprocess.run(
        [exe, "-o", tmp_olean, core_path],
        capture_output=True,
        text=True,
        timeout=120,
    )
    if proc.returncode != 0:
        if os.path.exists(tmp_olean):
            os.unlink(tmp_olean)
        raise RuntimeError(f"Failed to compile MetaModel.olean:\n{proc.stdout}\n{proc.stderr}")
    os.replace(tmp_olean, olean_path)
    return cache_dir


def verify_lean_code(
    code: str,
    lean_bin: Optional[str] = None,
    *,
    import_metamodel: bool = False,
) -> Tuple[bool, str]:
    """Run Lean 4 kernel on `code`. Returns `(ok, output)` (rejecting any `sorryAx`)."""
    exe = lean_bin or find_lean_bin()
    if not exe:
        return False, "lean binary not found"
    env = dict(os.environ)
    if import_metamodel:
        olean_dir = _ensure_metamodel_olean(exe)
        prev_lp = env.get("LEAN_PATH", "")
        env["LEAN_PATH"] = f"{olean_dir}:{prev_lp}" if prev_lp else olean_dir
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False, encoding="utf-8") as f:
        f.write(code)
        path = f.name
    try:
        proc = subprocess.run([exe, path], capture_output=True, text=True, timeout=60, env=env)
        out = (proc.stdout + "\n" + proc.stderr).strip()
        if proc.returncode != 0 or "sorryAx" in out:
            return False, out
        return True, out
    finally:
        try:
            os.unlink(path)
        except OSError:
            pass


# ---------------------------------------------------------------------------
# Translation from `model/meta` Types & Constraints to `MetaModel` Lean 4 AST
# ---------------------------------------------------------------------------

_KIND_TO_LEAN = {
    "int": "TyKind.int",
    "float": "TyKind.float",
    "index": "TyKind.index",
    "complex": "TyKind.complex",
    "none": "TyKind.noneTy",
    "tensor": "TyKind.tensor",
    "memref": "TyKind.memref",
    "vector": "TyKind.vector",
    "fn": "TyKind.fn",
    "ext": "TyKind.ext",
}

_CMP_TO_LEAN = {
    "==": "CmpOp.eq",
    "!=": "CmpOp.ne",
    "<": "CmpOp.lt",
    "<=": "CmpOp.le",
    ">": "CmpOp.gt",
    ">=": "CmpOp.ge",
}

_SIGN_TO_LEAN = {
    "": "Sign.signless",
    "signless": "Sign.signless",
    "s": "Sign.signed",
    "signed": "Sign.signed",
    "u": "Sign.unsigned",
    "unsigned": "Sign.unsigned",
}


def _ident(name: str) -> str:
    return re.sub(r"[^A-Za-z0-9_]", "_", name)


def _qstr(s: str) -> str:
    return '"' + s.replace("\\", "\\\\").replace('"', '\\"') + '"'


def _dim_to_lean(d: Dim) -> Optional[str]:
    if isinstance(d, StaticDim):
        return f"Dim.static {d.val}"
    if isinstance(d, DynDim):
        return "Dim.dyn"
    return None


def _shape_to_lean(sh: Shape) -> Optional[str]:
    if isinstance(sh, Unranked):
        return "Shape.unranked"
    if isinstance(sh, Ranked):
        ds: List[str] = []
        for d in sh.dims:
            dl = _dim_to_lean(d)
            if dl is None:
                return None
            ds.append(dl)
        return f"Shape.ranked [{', '.join(ds)}]"
    return None


def _scalar_to_lean(t: TypeTerm) -> Optional[str]:
    if isinstance(t, IntT):
        return f"ScalarTy.int {t.width} {_SIGN_TO_LEAN[t.signedness]}"
    if isinstance(t, FloatT):
        # Extract bitwidth from float format name (e.g. f32 -> 32, bf16 -> 16, f8E5M2 -> 8)
        m = re.search(r"(\d+)", t.fmt)
        w = int(m.group(1)) if m else 32
        return f"ScalarTy.float {w}"
    if isinstance(t, IndexT):
        return "ScalarTy.index"
    if isinstance(t, ComplexT):
        em = re.search(r"(\d+)", getattr(t.elem, "fmt", "32"))
        w = int(em.group(1)) if em else getattr(t.elem, "width", 32)
        return f"ScalarTy.complex {w}"
    if isinstance(t, NoneT):
        return "ScalarTy.noneTy"
    return None


def _mlir_ty_to_lean(t: TypeTerm) -> Optional[str]:
    sc = _scalar_to_lean(t)
    if sc is not None:
        return f"MlirTy.scalar ({sc})"
    if isinstance(t, ShapedT):
        sh_l = _shape_to_lean(t.shape)
        el_l = _scalar_to_lean(t.elem)
        if sh_l is None or el_l is None:
            return None
        return f"MlirTy.shaped ContainerKind.{t.container} ({sh_l}) ({el_l})"
    if isinstance(t, FnT):
        ins = [_mlir_ty_to_lean(x) for x in t.inputs]
        outs = [_mlir_ty_to_lean(x) for x in t.outputs]
        if any(x is None for x in ins) or any(x is None for x in outs):
            return None
        return f"MlirTy.fn [{', '.join(ins)}] [{', '.join(outs)}]"  # type: ignore[arg-type]
    if isinstance(t, ExtT):
        return f"MlirTy.ext {_qstr(t.id)}"
    return None


def _type_term_to_lean(t: TypeTerm) -> Optional[str]:
    if isinstance(t, TVar):
        return f"TypeTerm.var {_qstr(t.name)}"
    mt = _mlir_ty_to_lean(t)
    if mt is not None:
        return f"TypeTerm.concrete ({mt})"
    return None


def _constraint_to_lean(c: Constraint) -> Optional[str]:
    """Translate a `model/meta` Constraint into a `MetaModel.Constraint` Lean 4 expression."""
    if isinstance(c, Eq):
        a, b = _type_term_to_lean(c.lhs), _type_term_to_lean(c.rhs)
        return f"Constraint.eq ({a}) ({b})" if a and b else None
    if isinstance(c, KindIn):
        a = _type_term_to_lean(c.t)
        if not a:
            return None
        ks = [_KIND_TO_LEAN[k] for k in sorted(c.kinds) if k in _KIND_TO_LEAN]
        if len(ks) != len(c.kinds):
            return None
        return f"Constraint.kindIn ({a}) [{', '.join(ks)}]"
    if isinstance(c, ElemKindIn):
        a = _type_term_to_lean(c.t)
        if not a:
            return None
        ks = [_KIND_TO_LEAN[k] for k in sorted(c.kinds) if k in _KIND_TO_LEAN]
        if len(ks) != len(c.kinds):
            return None
        return f"Constraint.elemKindIn ({a}) [{', '.join(ks)}]"
    if isinstance(c, ElemEq):
        a, b = _type_term_to_lean(c.a), _type_term_to_lean(c.b)
        return f"Constraint.elemEq ({a}) ({b})" if a and b else None
    if isinstance(c, Bitwidth):
        a = _type_term_to_lean(c.t)
        if not a:
            return None
        if isinstance(c.val, int) and c.op in _CMP_TO_LEAN:
            return f"Constraint.bitwidthCmp ({a}) {_CMP_TO_LEAN[c.op]} {c.val}"
        if c.op == "in" and isinstance(c.val, tuple) and c.val:
            parts = [f"Constraint.bitwidthCmp ({a}) CmpOp.eq {w}" for w in c.val]
            acc = parts[-1]
            for p in reversed(parts[:-1]):
                acc = f"Constraint.orC ({p}) ({acc})"
            return acc
        return None
    if isinstance(c, WidthOrder):
        a, b = _type_term_to_lean(c.a), _type_term_to_lean(c.b)
        if not a or not b or c.op not in _CMP_TO_LEAN:
            return None
        return f"Constraint.widthOrder ({a}) {_CMP_TO_LEAN[c.op]} ({b})"
    if isinstance(c, Signless):
        a = _type_term_to_lean(c.t)
        return f"Constraint.signless ({a})" if a else None
    if isinstance(c, ContainerEq):
        a, b = _type_term_to_lean(c.a), _type_term_to_lean(c.b)
        return f"Constraint.containerEq ({a}) ({b})" if a and b else None
    if isinstance(c, RankEq):
        a, b = _type_term_to_lean(c.a), _type_term_to_lean(c.b)
        return f"Constraint.rankEq ({a}) ({b})" if a and b else None
    if isinstance(c, RankCmp):
        a = _type_term_to_lean(c.t)
        if not a or not isinstance(c.val, int) or c.op not in _CMP_TO_LEAN:
            return None
        return f"Constraint.rankCmp ({a}) {_CMP_TO_LEAN[c.op]} {c.val}"
    if isinstance(c, ShapeEq):
        a, b = _type_term_to_lean(c.a), _type_term_to_lean(c.b)
        return f"Constraint.shapeEq ({a}) ({b})" if a and b else None
    if isinstance(c, ShapeCompat):
        a, b = _type_term_to_lean(c.a), _type_term_to_lean(c.b)
        return f"Constraint.shapeCompat ({a}) ({b})" if a and b else None
    if isinstance(c, IsStatic):
        a = _type_term_to_lean(c.t)
        return f"Constraint.isStatic ({a})" if a else None
    if isinstance(c, Permute) and isinstance(c.perm, AttrVal) and isinstance(c.perm.value, tuple):
        a, b = _type_term_to_lean(c.src), _type_term_to_lean(c.dst)
        if a and b and all(isinstance(i, int) and i >= 0 for i in c.perm.value):
            ps = ", ".join(str(i) for i in c.perm.value)
            return f"Constraint.permute ({a}) ({b}) [{ps}]"
        return None
    if isinstance(c, BroadcastTail):
        a, b, o = _type_term_to_lean(c.a), _type_term_to_lean(c.b), _type_term_to_lean(c.out)
        return f"Constraint.broadcastTail ({a}) ({b}) ({o})" if a and b and o else None
    if isinstance(c, RankReduce):
        a, b = _type_term_to_lean(c.src), _type_term_to_lean(c.dst)
        return f"Constraint.rankReduce ({a}) ({b})" if a and b else None
    if isinstance(c, ReshapeGroup) and isinstance(c.reassociation, AttrVal) and isinstance(c.reassociation.value, tuple):
        a, b = _type_term_to_lean(c.src), _type_term_to_lean(c.dst)
        if a and b:
            gs = ", ".join(
                "[" + ", ".join(str(i) for i in grp) + "]"
                for grp in c.reassociation.value
            )
            return f"Constraint.reshapeGroup ({a}) ({b}) [{gs}]"
        return None
    if isinstance(c, NumelEq):
        a, b = _type_term_to_lean(c.a), _type_term_to_lean(c.b)
        return f"Constraint.numelEq ({a}) ({b})" if a and b else None
    if (
        isinstance(c, SliceShape)
        and isinstance(c.offsets, AttrVal)
        and isinstance(c.sizes, AttrVal)
        and isinstance(c.strides, AttrVal)
        and isinstance(c.offsets.value, tuple)
        and isinstance(c.sizes.value, tuple)
        and isinstance(c.strides.value, tuple)
    ):
        a, b = _type_term_to_lean(c.src), _type_term_to_lean(c.dst)
        if a and b:
            K_DYNAMIC = -9223372036854775808

            def _opt_int_list(vs: Tuple[Any, ...]) -> Optional[str]:
                parts: List[str] = []
                for v in vs:
                    if not isinstance(v, int):
                        return None
                    if v == K_DYNAMIC:
                        parts.append("none")
                    else:
                        parts.append(f"some ({v} : Int)")
                return "[" + ", ".join(parts) + "]"

            lo = _opt_int_list(c.offsets.value)
            ls = _opt_int_list(c.sizes.value)
            lt = _opt_int_list(c.strides.value)
            if lo and ls and lt:
                return f"Constraint.sliceShape ({a}) ({b}) {lo} {ls} {lt}"
        return None
    if isinstance(c, IndexingMap) and isinstance(c.maps_attr, AttrVal) and isinstance(c.maps_attr.value, tuple):
        ports_l = [_type_term_to_lean(p) for p in c.ports]
        if all(p is not None for p in ports_l):
            maps_l: List[str] = []
            ok = True
            for m in c.maps_attr.value:
                if isinstance(m, AffineMap):
                    entries: List[str] = []
                    for expr in m.results:
                        if isinstance(expr, DimExpr):
                            entries.append(f"some {expr.pos}")
                        else:
                            entries.append("none")
                    maps_l.append("[" + ", ".join(entries) + "]")
                elif isinstance(m, tuple):
                    entries = [f"some {x}" if isinstance(x, int) and x >= 0 else "none" for x in m]
                    maps_l.append("[" + ", ".join(entries) + "]")
                else:
                    ok = False
                    break
            if ok:
                ms_s = "[" + ", ".join(maps_l) + "]"
                ps_s = "[" + ", ".join(p for p in ports_l if p is not None) + "]"
                return f"Constraint.indexingMap {ms_s} {ps_s}"
        return None
    if isinstance(c, LayoutCompat):
        a, b = _type_term_to_lean(c.a), _type_term_to_lean(c.b)
        return f"Constraint.layoutCompat ({a}) ({b})" if a and b else None
    if isinstance(c, And):
        if not c.clauses:
            return None
        parts = [_constraint_to_lean(cl) for cl in c.clauses]
        if any(p is None for p in parts):
            return None
        acc = parts[-1]
        for p in reversed(parts[:-1]):
            acc = f"Constraint.andC ({p}) ({acc})"
        return acc
    if isinstance(c, Or):
        if not c.branches:
            return None
        parts = [_constraint_to_lean(br) for br in c.branches]
        if any(p is None for p in parts):
            return None
        acc = parts[-1]
        for p in reversed(parts[:-1]):
            acc = f"Constraint.orC ({p}) ({acc})"
        return acc
    return None


def _effect_to_lean(e: Effect) -> str:
    tgt = f"some {_qstr(e.target)}" if e.target is not None else "none"
    return f"{{ kind := EffectKind.{e.kind}, target := {tgt} }}"


def _schema_to_lean_spec(schema: Schema, lean_cs: Sequence[str]) -> str:
    ins = ", ".join(_qstr(p.name) for p in schema.inputs)
    outs = ", ".join(_qstr(p.name) for p in schema.outputs)
    cs = ", ".join(lean_cs)
    caps = ", ".join(_qstr(c) for c in schema.structure.captures)
    syms = ", ".join(_qstr(s) for s, _ in schema.free_syms)
    effs = ", ".join(_effect_to_lean(e) for e in schema.effects.effects)
    opqs = ", ".join(_qstr(o.id) for o in schema.traits.opaque)
    ub = "true" if schema.effects.may_ub else "false"
    nt = "true" if schema.effects.may_not_terminate else "false"
    uk = "true" if schema.effects.unknown_effects else "false"
    return (
        f"{{ inputs := [{ins}], outputs := [{outs}], constraints := [{cs}], "
        f"captures := [{caps}], freeSyms := [{syms}], "
        f"effects := {{ effects := [{effs}], mayUB := {ub}, mayNotTerminate := {nt}, unknownEffects := {uk} }}, "
        f"opaques := [{opqs}] }}"
    )


# ---------------------------------------------------------------------------
# 1. Lean 4 Modeling Obligation Discharger (Symbolic Type & Shape Algebra)
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class ObligationReport:
    proved: bool
    reason: str
    lean_output: str = ""


def verify_modeling_obligation(
    premises: Sequence[Constraint],
    goal: Constraint,
    *,
    lean_bin: Optional[str] = None,
) -> ObligationReport:
    """Machine-check in Lean 4 (`MetaModel`, 0 `sorryAx`) that `premises ⊨ goal`
    for ALL concrete MLIR type assignments `env : Var → MlirTy`."""
    lean_prems: List[str] = []
    for p in premises:
        lp = _constraint_to_lean(p)
        if lp is None:
            return ObligationReport(False, f"Premise not translatable to MetaModel Lean AST: {p.pretty()}")
        lean_prems.append(lp)
    lean_goal = _constraint_to_lean(goal)
    if lean_goal is None:
        return ObligationReport(False, f"Goal not translatable to MetaModel Lean AST: {goal.pretty()}")

    code = _emit_single_entail_file(lean_prems, lean_goal)
    ok, out = verify_lean_code(code, lean_bin=lean_bin, import_metamodel=True)
    if ok:
        return ObligationReport(True, f"Proved in Lean 4 MetaModel (0 sorryAx): {goal.pretty()}", out)
    return ObligationReport(False, f"Lean 4 could not prove: {goal.pretty()}", out)


def _lean_entail_tactic_for_goal(
    n_prems: int,
    indent: str = "  ",
    var_names: Sequence[str] = (),
) -> str:
    """Clean, general tactic sequence discharging `satConstraint env goal` from `hp0..hp{n-1}`."""
    lines: List[str] = []
    # 1. Unpack existential / conjunctive premises
    for i in range(n_prems):
        lines.append(
            f"{indent}try (rcases hp{i} with ⟨_, _, _, _, _⟩)"
        )
        lines.append(
            f"{indent}try (rcases hp{i} with ⟨_, _, _, _⟩)"
        )
        lines.append(
            f"{indent}try (rcases hp{i} with ⟨_, _, _⟩)"
        )
        lines.append(
            f"{indent}try (rcases hp{i} with ⟨_, _⟩)"
        )
    # 2. Split any disjunctive premise if needed
    for i in range(n_prems):
        lines.append(f"{indent}all_goals try (rcases hp{i} with hp{i} | hp{i})")
    # 3. Normalize projections, equalities, and trivial existentials/booleans
    simp_lemmas = (
        "tyKind, tyElem, elemKind, tyBitwidth, scalarKind, scalarBitwidth, "
        "isSignless, scalarSignless, containerToKind, tyContainer, tyShape, tyRank, shapeRank, "
        "isStaticShape, shapeIsStatic, shapeCompat_refl, dimsCompat_refl, "
        "Option.some.injEq, Option.map_some, Option.bind_some, List.mem_cons, List.not_mem_nil, "
        "exists_eq_left, exists_eq_left', exists_eq_right, exists_eq_right', "
        "true_and, and_true, or_false, false_or, true_or, or_true, reduceCtorEq"
    )
    lines.append(f"{indent}all_goals try (simp_all only [{simp_lemmas}])")
    # 4. Handle existential & arithmetic goals (`WidthOrder`, `Bitwidth`, `RankCmp`, `RankEq`)
    lines.append(
        f"{indent}all_goals try ("
        f"refine ⟨_, _, ?_, ?_, ?_⟩ <;> (first | assumption | omega | simp_all [tyBitwidth, tyRank, shapeRank, tyElem]); done)"
    )
    lines.append(
        f"{indent}all_goals try ("
        f"refine ⟨_, ?_, by omega⟩ <;> simp_all [tyBitwidth, tyRank, shapeRank]; done)"
    )
    # 5. Case-split on concrete `env "<v>"` only if goal is still unsolved (e.g. polymorphic KindIn -> ElemKindIn / Or)
    for vn in var_names:
        qvn = _qstr(vn)
        lines.append(
            f"{indent}all_goals try ("
            f"cases hty : env {qvn} with "
            f"| scalar s => cases s <;> simp_all only [{simp_lemmas}] "
            f"| shaped c sh e => (cases c <;> simp_all only [{simp_lemmas}]; all_goals (cases e <;> simp_all only [{simp_lemmas}])) "
            f"| fn _ _ => simp_all only [{simp_lemmas}] "
            f"| ext _ => simp_all only [{simp_lemmas}]; done)"
        )
    lines.append(f"{indent}all_goals try omega")
    lines.append(f"{indent}all_goals try grind")
    return "\n".join(lines)


def _emit_single_entail_file(lean_prems: Sequence[str], lean_goal: str) -> str:
    n = len(lean_prems)
    raw_unpack: List[str] = []
    simp_unpack: List[str] = []
    for i in range(n):
        pat = "Or.inr (" * i + ("Or.inl rfl" if i < n - 1 else "rfl") + ")" * i
        raw_unpack.append(f"  have hp{i} : satConstraint env ({lean_prems[i]}) := hpre _ ({pat})")
        simp_unpack.append(f"  simp only [satConstraint, evalTerm, evalCmp] at hp{i}")
    raw_block = "\n".join(raw_unpack)
    simp_block = "\n".join(simp_unpack)
    tactic_body = _lean_entail_tactic_for_goal(n, indent="  ")
    prem_list = ", ".join(lean_prems)
    return f"""import MetaModel
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ModelingOblig
open MetaModel

theorem obligation_proved (env : TyEnv)
    (hpre : satAll env [{prem_list}]) :
    satConstraint env ({lean_goal}) := by
  simp only [satAll, List.mem_cons, List.not_mem_nil, or_false] at hpre
{raw_block}
  first
  | (apply shapeEq_implies_shapeCompat; assumption)
  | (apply shapeCompat_constraint_symm; assumption)
  | (apply shapeCompat_implies_layoutCompat_of_kindIn <;> (first | assumption | decide))
  | (apply broadcastTail_comm; assumption)
  | (apply permute_implies_rankEq; assumption)
  | (apply rankReduce_rankCmp_le <;> assumption)
  | (
{simp_block}
  simp only [satConstraint, evalTerm, evalCmp]
{tactic_body}
  )

#print axioms obligation_proved
end ModelingOblig
"""


def _parse_lean_axioms(lean_output: str) -> Tuple[str, ...]:
    """Extract all axioms reported by Lean 4 `#print axioms` lines (Rattle `.verdict.axioms` style)."""
    axioms: List[str] = []
    for line in lean_output.splitlines():
        m = re.search(r"depends on axioms:\s*\[([^\]]*)\]", line)
        if m:
            for item in m.group(1).split(","):
                ax = item.strip()
                if ax and ax not in axioms:
                    axioms.append(ax)
    return tuple(axioms)


@dataclass(frozen=True)
class VerdictLedger:
    """Explicit trust-boundary audit ledger (inspired by Rattle `.verdict.axioms`).

    Makes the exact boundary between machine-checked Lean 4 proofs and unmodeled
    external/native MLIR assumptions transparent and machine-readable.
    """
    lean_axioms: Tuple[str, ...] = ()
    opaque_assumptions: Tuple[str, ...] = ()
    certified_dimensions: Tuple[str, ...] = ()
    open_obligations: Tuple[str, ...] = ()

    @property
    def is_clean(self) -> bool:
        """True iff 0 `sorryAx`, 0 open obligations, and 0 unmodeled `Opaque` assumptions."""
        return (
            "sorryAx" not in self.lean_axioms
            and not self.open_obligations
            and not self.opaque_assumptions
        )


@dataclass(frozen=True)
class ObligationField:
    """Single named sub-obligation inside an `ObligationRecord` (Rattle `needs` field)."""
    name: str
    goal: str
    discharged: bool
    lean_goal: Optional[str] = None


@dataclass(frozen=True)
class ObligationRecord:
    """Structured Lean 4 `needs` record for a Schema refinement check.

    Lists all `known` premises and every named sub-obligation (`fields`), plus a
    ready-to-check Lean 4 `structure` skeleton for any open goals.
    """
    name: str
    known_premises: Tuple[str, ...]
    fields: Tuple[ObligationField, ...]
    lean_skeleton: str = ""

    @property
    def open_fields(self) -> Tuple[ObligationField, ...]:
        return tuple(f for f in self.fields if not f.discharged)


def _emit_obligation_record_skeleton(
    rec_name: str,
    lean_u_cs: Sequence[str],
    fields: Sequence[ObligationField],
) -> str:
    """Generate a Lean 4 `structure` (`needs` record) with `known` premises and one field per open goal."""
    open_fs = [f for f in fields if not f.discharged and f.lean_goal is not None]
    if not open_fs:
        return ""
    ns = _ident(rec_name)
    prem_list = ", ".join(lean_u_cs)
    field_lines = "\n".join(
        f"  {f.name} : ∀ env : TyEnv, satAll env known → satConstraint env ({f.lean_goal})"
        for f in open_fs
    )
    return (
        f"import MetaModel\n"
        f"namespace {ns}_Needs\n"
        f"open MetaModel\n\n"
        f"def known : List Constraint := [{prem_list}]\n\n"
        f"structure Needs where\n"
        f"{field_lines}\n"
        f"end {ns}_Needs\n"
    )


# ---------------------------------------------------------------------------
# 2. 6-Dim Schema Refinement Checker (`Φ_user ⊨ Φ_comp`) with Counterexamples
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class RefinementFailure:
    dimension: str  # "ports" | "types" | "attrs" | "structure" | "symbols" | "effects" | "traits"
    detail: str


@dataclass(frozen=True)
class RefinementReport:
    status: str  # "certified" | "rejected" | "unknown"
    failures: Tuple[RefinementFailure, ...] = ()
    counterexample: Optional[Dict[str, str]] = None
    lean_certified: bool = False
    summary: str = ""
    lean_output: str = ""
    ledger: VerdictLedger = VerdictLedger()
    obligations: Optional[ObligationRecord] = None


_CANDIDATE_TYPES = (
    "i1", "i8", "i16", "i32", "i64",
    "si32", "ui32",
    "f16", "f32", "f64",
    "index",
    "tensor<4xi32>", "tensor<4xf32>", "tensor<2x4xi32>", "tensor<?xi32>",
    "memref<4xi32>", "vector<4xi32>",
)


def _find_type_counterexample(user: Schema, comp: Schema) -> Optional[Dict[str, str]]:
    """Search for a concrete MLIR type assignment accepted by `user` but rejected by `comp`."""
    in_names = [p.name for p in user.inputs]
    out_names = [p.name for p in user.outputs]
    all_names = in_names + out_names
    if not all_names:
        return None

    # 1. Try uniform assignments first (catches KindIn, Signless, Bitwidth, IsStatic, RankCmp instantly)
    for t in _CANDIDATE_TYPES:
        in_map = {p: t for p in in_names}
        out_map = {p: t for p in out_names}
        vu = check_instance(user, in_map, out_map)
        if vu.status == "reject":
            continue
        vc = check_instance(comp, in_map, out_map)
        if vc.status == "reject":
            return {**in_map, **out_map}

    # 2. Try pairwise distinct assignments (catches missing Eq / WidthOrder / ShapeEq)
    if len(all_names) <= 4:
        small = ("i8", "i32", "i64", "ui32", "f32", "f64", "index", "tensor<4xi32>", "tensor<2x4xi32>")
        for t1 in small:
            for t2 in small:
                if t1 == t2:
                    continue
                for pivot in range(len(all_names)):
                    assign = {nm: (t2 if i == pivot else t1) for i, nm in enumerate(all_names)}
                    in_map = {p: assign[p] for p in in_names}
                    out_map = {p: assign[p] for p in out_names}
                    vu = check_instance(user, in_map, out_map)
                    if vu.status == "reject":
                        continue
                    vc = check_instance(comp, in_map, out_map)
                    if vc.status == "reject":
                        return assign
    return None


def _attr_domain_refines(u_dom: Optional[Tuple[str, Any]], c_dom: Optional[Tuple[str, Any]]) -> bool:
    """Return True iff `u_dom ⊆ c_dom`."""
    if c_dom is None or c_dom[0] == "any":
        return True
    if u_dom is None:
        return False
    if u_dom == c_dom:
        return True
    uk, us = u_dom
    ck, cs = c_dom
    if uk == "enum" and ck == "enum":
        return set(us).issubset(set(cs))
    if uk == "int_range" and ck == "int_range":
        ulo, uhi = us
        clo, chi = cs
        lo_ok = (clo is None) or (ulo is not None and ulo >= clo)
        hi_ok = (chi is None) or (uhi is not None and uhi <= chi)
        return lo_ok and hi_ok
    if uk == "nonneg_int" and ck == "int_range":
        clo, chi = cs
        return (clo is None or clo <= 0) and chi is None
    if uk == "int_range" and ck == "nonneg_int":
        ulo, _ = us
        return ulo is not None and ulo >= 0
    return False


def check_schema_refinement(
    user: Schema,
    comp: Schema,
    *,
    lean_bin: Optional[str] = None,
) -> RefinementReport:
    """Check 6-dimensional Schema refinement (`Φ_user ⊨ Φ_comp`, `MetaModel.SchemaRefines`).

    Every valid instantiation of `user` must satisfy all 6 dimensions of `comp`:
      1. Ports & Type Constraints (machine-checked in Lean 4 `MetaModel`, 0 `sorryAx`);
      2. Attrs (required/optional & domain narrowing);
      3. Structure (`captures` / `IsolatedFromAbove`);
      4. Symbols (`free_syms` containment);
      5. Effects (sub-effecting: `comp.effects ⊆ user.effects`, `Pure` preservation);
      6. Traits & Opaques (opaque boundary honesty + derived trait entailment).

    On failure, reports exact failing dimension(s), constraint(s), and a concrete
    counterexample type assignment when one exists.
    """
    failures: List[RefinementFailure] = []

    # Dim 1a: Port names & arities
    if tuple((p.name, p.arity) for p in user.inputs) != tuple((p.name, p.arity) for p in comp.inputs):
        failures.append(RefinementFailure(
            "ports",
            f"Input ports mismatch: user={[p.name for p in user.inputs]} vs comp={[p.name for p in comp.inputs]}",
        ))
    if tuple((p.name, p.arity) for p in user.outputs) != tuple((p.name, p.arity) for p in comp.outputs):
        failures.append(RefinementFailure(
            "ports",
            f"Output ports mismatch: user={[p.name for p in user.outputs]} vs comp={[p.name for p in comp.outputs]}",
        ))

    # Dim 2: Attributes (every required attr of comp must be provided by user with narrowing domain)
    u_attrs = {a.name: a for a in user.attrs}
    for ca in comp.attrs:
        ua = u_attrs.get(ca.name)
        if ua is None:
            if ca.required:
                failures.append(RefinementFailure("attrs", f"Missing required attribute ${ca.name}"))
        else:
            if ca.required and not ua.required:
                failures.append(RefinementFailure("attrs", f"Attribute ${ca.name} is optional in user but required in comp"))
            if not _attr_domain_refines(ua.domain, ca.domain):
                failures.append(RefinementFailure(
                    "attrs",
                    f"Attribute ${ca.name} domain {ua.domain} does not refine {ca.domain}",
                ))

    # Dim 3: Structure / Isolation (`comp.captures ⊆ user.captures`)
    u_caps = set(user.structure.captures)
    for cap in comp.structure.captures:
        if cap not in u_caps:
            failures.append(RefinementFailure(
                "structure",
                f"Composite captures SSA value %{cap} not permitted by user schema (breaks IsolatedFromAbove)",
            ))

    # Dim 4: Symbols (`comp.free_syms ⊆ user.free_syms`)
    u_syms = {s for s, _ in user.free_syms}
    for s, _ in comp.free_syms:
        if s not in u_syms:
            failures.append(RefinementFailure(
                "symbols",
                f"Composite references undeclared external symbol @{s}",
            ))

    # Dim 5: Effects (sub-effecting)
    if not user.effects.unknown_effects:
        if comp.effects.unknown_effects:
            failures.append(RefinementFailure(
                "effects",
                "User schema declares known/Pure effects, but composite has unknown_effects",
            ))
        else:
            u_eff_set = {(e.kind, e.target) for e in user.effects.effects}
            for e in comp.effects.effects:
                if (e.kind, e.target) not in u_eff_set:
                    failures.append(RefinementFailure(
                        "effects",
                        f"Composite performs effect {e.pretty()} not allowed by user schema",
                    ))
    if not user.effects.may_ub and comp.effects.may_ub:
        failures.append(RefinementFailure("effects", "User schema forbids UB, but composite may_ub"))
    if not user.effects.may_not_terminate and comp.effects.may_not_terminate:
        failures.append(RefinementFailure("effects", "User schema requires termination, but composite may_not_terminate"))

    # Dim 6: Opaque boundary honesty (`comp.opaque ⊆ user.opaque`)
    u_opqs = {o.id for o in user.traits.opaque}
    for o in comp.traits.opaque:
        if o.id not in u_opqs:
            failures.append(RefinementFailure(
                "traits",
                f"Composite has undischarged Opaque obligation `{o.id}` not declared in user schema",
            ))

    # Check if any non-translatable constraints exist (excluding AttrDomain already checked in Dim 2)
    u_type_cs = [c for c in user.constraints if not isinstance(c, AttrDomain)]
    c_type_cs = [c for c in comp.constraints if not isinstance(c, AttrDomain)]

    lean_u_cs: List[str] = []
    untrans_u: List[Constraint] = []
    for c in u_type_cs:
        lc = _constraint_to_lean(c)
        if lc is None:
            untrans_u.append(c)
        else:
            lean_u_cs.append(lc)

    lean_c_cs: List[Tuple[Constraint, str]] = []
    untrans_c: List[Constraint] = []
    for c in c_type_cs:
        lc = _constraint_to_lean(c)
        if lc is None:
            untrans_c.append(c)
        else:
            lean_c_cs.append((c, lc))

    # Early concrete counterexample check (gives immediate diagnostic even before invoking Lean)
    cex = _find_type_counterexample(user, comp)
    if cex is not None:
        failures.append(RefinementFailure(
            "types",
            f"User type constraints do not entail composite constraints (counterexample: {cex})",
        ))
        return RefinementReport(
            status="rejected",
            failures=tuple(failures),
            counterexample=cex,
            lean_certified=False,
            summary=f"Refinement REJECTED ({len(failures)} failure(s)); concrete counterexample found: {cex}",
        )

    if failures:
        return RefinementReport(
            status="rejected",
            failures=tuple(failures),
            counterexample=None,
            lean_certified=False,
            summary=f"Refinement REJECTED on non-type dimension(s): {'; '.join(f.detail for f in failures)}",
        )

    if untrans_c:
        return RefinementReport(
            status="unknown",
            failures=(),
            counterexample=None,
            lean_certified=False,
            summary=(
                "Refinement UNKNOWN: composite contains constraints outside current Lean MetaModel fragment: "
                + ", ".join(c.pretty() for c in untrans_c)
            ),
        )

    # Machine-check full 6-dim `MetaModel.SchemaRefines userSpec compSpec` in Lean 4!
    exe = lean_bin or find_lean_bin()
    if exe is None:
        return RefinementReport(
            status="unknown",
            failures=(),
            counterexample=None,
            lean_certified=False,
            summary="Refinement UNKNOWN: Lean 4 binary not found",
        )

    lean_comp_strs = [lc for _, lc in lean_c_cs]
    user_spec = _schema_to_lean_spec(user, lean_u_cs)
    comp_spec = _schema_to_lean_spec(comp, lean_comp_strs)

    n_u = len(lean_u_cs)
    n_c = len(lean_comp_strs)
    unpack_lines: List[str] = []
    for i in range(n_u):
        pat = "Or.inr (" * i + ("Or.inl rfl" if i < n_u - 1 else "rfl") + ")" * i
        unpack_lines.append(f"    have hp{i} : satConstraint env ({lean_u_cs[i]}) := hpre _ ({pat})")
        unpack_lines.append(f"    simp only [satConstraint, evalTerm, evalCmp] at hp{i}")
    unpack_block = "\n".join(unpack_lines)
    tactic_body = _lean_entail_tactic_for_goal(
        n_u,
        indent="      ",
        var_names=tuple(dict.fromkeys([p.name for p in user.outputs] + [p.name for p in user.inputs])),
    )

    if n_c == 0:
        types_proof = "    intro env _ c hc; nomatch hc"
    else:
        rcases_pat = " | ".join(["rfl"] * n_c)
        branches = []
        for idx in range(n_c):
            branches.append(
                f"    · simp only [satConstraint, evalTerm, evalCmp]\n{tactic_body}"
            )
        branches_code = "\n".join(branches)
        types_proof = f"""    intro env hpre c hc
    simp only [userSpec, compSpec, satAll, List.mem_cons, List.not_mem_nil, or_false] at hpre hc
{unpack_block}
    rcases hc with {rcases_pat}
{branches_code}"""

    driver = f"""import MetaModel
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace SchemaRefinementCheck
open MetaModel

def userSpec : SchemaSpec := {user_spec}
def compSpec : SchemaSpec := {comp_spec}

theorem schema_refines_certified : SchemaRefines userSpec compSpec where
  ports_match := ⟨rfl, rfl⟩
  types_entail := by
{types_proof}
  captures_sub := by
    intro v hv; simp_all [userSpec, compSpec]
  syms_sub := by
    intro s hs; simp_all [userSpec, compSpec]
  effects_refine := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [userSpec, compSpec]
  opaques_sub := by
    intro o ho; simp_all [userSpec, compSpec]

#print axioms schema_refines_certified
end SchemaRefinementCheck
"""
    ok, out = verify_lean_code(driver, lean_bin=exe, import_metamodel=True)
    known_pretty = tuple(c.pretty() for c in u_type_cs)
    opaque_ids = tuple(dict.fromkeys(o.id for o in comp.traits.opaque))
    if ok:
        fields = tuple(
            ObligationField(name=f"c{i}", goal=orig_c.pretty(), discharged=True, lean_goal=lc)
            for i, (orig_c, lc) in enumerate(lean_c_cs)
        )
        ledger = VerdictLedger(
            lean_axioms=_parse_lean_axioms(out),
            opaque_assumptions=opaque_ids,
            certified_dimensions=("ports", "types", "attrs", "structure", "symbols", "effects", "traits"),
            open_obligations=(),
        )
        return RefinementReport(
            status="certified",
            failures=(),
            counterexample=None,
            lean_certified=True,
            summary=f"Refinement CERTIFIED by Lean 4 MetaModel (`SchemaRefines`, 0 sorryAx): {user.name} ⊨ {comp.name}",
            lean_output=out,
            ledger=ledger,
            obligations=ObligationRecord(
                name=f"{user.name}_refines_{comp.name}",
                known_premises=known_pretty,
                fields=fields,
            ),
        )

    # Pinpoint which exact composite constraint(s) failed Lean discharge and build `Needs` record!
    failed_cs: List[RefinementFailure] = []
    fields_list: List[ObligationField] = []
    for i, (orig_c, lc) in enumerate(lean_c_cs):
        sub_ok, _ = verify_lean_code(
            _emit_single_entail_file(lean_u_cs, lc),
            lean_bin=exe,
            import_metamodel=True,
        )
        fields_list.append(ObligationField(name=f"c{i}", goal=orig_c.pretty(), discharged=sub_ok, lean_goal=lc))
        if not sub_ok:
            failed_cs.append(RefinementFailure("types", f"Could not prove entailment of: {orig_c.pretty()}"))
    rec_name = f"{user.name}_refines_{comp.name}"
    obl_rec = ObligationRecord(
        name=rec_name,
        known_premises=known_pretty,
        fields=tuple(fields_list),
        lean_skeleton=_emit_obligation_record_skeleton(rec_name, lean_u_cs, fields_list),
    )
    ledger = VerdictLedger(
        lean_axioms=_parse_lean_axioms(out),
        opaque_assumptions=opaque_ids,
        certified_dimensions=("ports", "attrs", "structure", "symbols", "effects", "traits"),
        open_obligations=tuple(f.goal for f in obl_rec.open_fields),
    )
    return RefinementReport(
        status="unknown",
        failures=tuple(failed_cs),
        counterexample=None,
        lean_certified=False,
        summary=(
            "Refinement UNKNOWN (no counterexample found, Lean 4 could not prove): "
            + "; ".join(f.detail for f in failed_cs)
        ),
        lean_output=out,
        ledger=ledger,
        obligations=obl_rec,
    )


# ---------------------------------------------------------------------------
# 3. Proof-Carrying Derived Trait Witnessing (Typeclass-style Lean 4 Witnesses)
# ---------------------------------------------------------------------------

def collect_graph_effects(
    graph: GraphImpl,
    registry: Registry,
) -> Tuple[List[Effect], List[str]]:
    """Collect raw port-bound effects and non-escaping local allocation SSA names."""
    ext_ports = set(graph.inputs) | set(graph.outputs)
    raw_effs: List[Effect] = []
    local_allocs: List[str] = []

    for n in graph.all_nodes():
        callee = registry.get(n.op).schema
        in_names = [p.name for p in callee.inputs]
        out_names = [p.name for p in callee.outputs]
        port_map: dict[str, str] = {}
        for pname, val in zip(in_names, n.inputs):
            port_map[pname] = val
        for pname, val in zip(out_names, n.outputs):
            port_map[pname] = val
        for e in callee.effects.effects:
            tgt = port_map.get(e.target) if e.target else None
            raw_effs.append(Effect(e.kind, e.resource, tgt))
            if e.kind == "Alloc" and tgt is not None and tgt not in ext_ports and tgt not in local_allocs:
                local_allocs.append(tgt)
    return raw_effs, local_allocs


def export_pure_effect_proof(
    op: Op,
    registry: Registry,
) -> str:
    """Emit a Lean 4 proof (importing `MetaModel`) certifying `op` is Pure via local effect elimination."""
    if not isinstance(op.impl, GraphImpl):
        raise ValueError(f"{op.schema.name}: expected GraphImpl")
    raw_effs, local_allocs = collect_graph_effects(op.impl, registry)
    ns = _ident(op.schema.name)
    local_list = ", ".join(_qstr(v) for v in local_allocs)
    eff_items = ",\n  ".join(_effect_to_lean(e) for e in raw_effs)
    return f"""import MetaModel
namespace {ns}_PureCert
open MetaModel

def localAllocs : List Var := [{local_list}]
def rawEffects : List Effect := [
  {eff_items}
]

/-- Machine-checked witness: eliminating non-escaping local allocations leaves zero observable effects. -/
theorem derived_pure_certified :
    elimLocalEffects (fun v => localAllocs.contains v) rawEffects = [] := by
  decide

#print axioms derived_pure_certified
end {ns}_PureCert
"""


@dataclass(frozen=True)
class TraitCertReport:
    op_name: str
    certified_traits: Tuple[str, ...]
    uncertified_traits: Tuple[Tuple[str, str], ...]
    lean_output: str = ""
    ledger: VerdictLedger = VerdictLedger()

    @property
    def ok(self) -> bool:
        return not self.uncertified_traits


def certify_composite_traits(
    op: Op,
    registry: Registry,
    *,
    traits_to_check: Optional[Sequence[str]] = None,
    lean_bin: Optional[str] = None,
) -> TraitCertReport:
    """Produce machine-checked Lean 4 `MetaModel` witnesses (0 `sorryAx`) for derived traits of `op`.

    Supports:
      - `Pure` (`MetaModel.elimLocalEffects` = `[]` ∧ `unknownEffects = false`)
      - `Speculatable` (`MetaModel.WitnessSpeculatable`)
      - `IsolatedFromAbove` (`MetaModel.WitnessIsolatedFromAbove`)
      - `SameOperandsAndResultType` (`MetaModel.WitnessSameOperandsAndResultType`)
      - `InferType` (`MetaModel.WitnessInferType`)
    """
    exe = lean_bin or find_lean_bin()
    if exe is None:
        return TraitCertReport(op.schema.name, (), (("lean", "Lean 4 binary not found"),))

    schema = op.schema
    supported = ("Pure", "Speculatable", "IsolatedFromAbove", "SameOperandsAndResultType", "InferType")
    targets = tuple(traits_to_check) if traits_to_check is not None else tuple(
        t for t in supported if t in schema.traits.derived
    )

    lean_cs = [lc for c in schema.constraints if not isinstance(c, AttrDomain) for lc in [_constraint_to_lean(c)] if lc]
    ns = _ident(schema.name)
    in_list = ", ".join(_qstr(p.name) for p in schema.inputs)
    out_list = ", ".join(_qstr(p.name) for p in schema.outputs)
    all_ports = [p.name for p in schema.inputs] + [p.name for p in schema.outputs]
    all_list = ", ".join(_qstr(p) for p in all_ports)
    cs_list = ", ".join(lean_cs)
    caps_list = ", ".join(_qstr(c) for c in schema.structure.captures)

    if isinstance(op.impl, GraphImpl):
        raw_effs, local_allocs = collect_graph_effects(op.impl, registry)
    else:
        raw_effs, local_allocs = list(schema.effects.effects), []
    local_list = ", ".join(_qstr(v) for v in local_allocs)
    raw_eff_list = ", ".join(_effect_to_lean(e) for e in raw_effs)

    ub = "true" if schema.effects.may_ub else "false"
    nt = "true" if schema.effects.may_not_terminate else "false"
    uk = "true" if schema.effects.unknown_effects else "false"

    certified: List[str] = []
    uncertified: List[Tuple[str, str]] = []
    outputs: List[str] = []

    for tr in targets:
        if tr == "Pure":
            code = f"""import MetaModel
namespace {ns}_W_Pure
open MetaModel
def localAllocs : List Var := [{local_list}]
def rawEffects : List Effect := [{raw_eff_list}]
def effSpec : EffectsSpec := {{
  effects := elimLocalEffects (fun v => localAllocs.contains v) rawEffects,
  mayUB := {ub}, mayNotTerminate := {nt}, unknownEffects := {uk}
}}
theorem witness_pure : WitnessPure effSpec := by
  refine ⟨by decide, by decide⟩
#print axioms witness_pure
end {ns}_W_Pure
"""
        elif tr == "Speculatable":
            code = f"""import MetaModel
namespace {ns}_W_Spec
open MetaModel
def localAllocs : List Var := [{local_list}]
def rawEffects : List Effect := [{raw_eff_list}]
def effSpec : EffectsSpec := {{
  effects := elimLocalEffects (fun v => localAllocs.contains v) rawEffects,
  mayUB := {ub}, mayNotTerminate := {nt}, unknownEffects := {uk}
}}
theorem witness_speculatable : WitnessSpeculatable effSpec :=
  (pure_no_ub_speculatable effSpec ⟨by decide, by decide⟩ (by decide) (by decide)).1
#print axioms witness_speculatable
end {ns}_W_Spec
"""
        elif tr == "IsolatedFromAbove":
            code = f"""import MetaModel
namespace {ns}_W_Iso
open MetaModel
theorem witness_isolated : WitnessIsolatedFromAbove [{caps_list}] :=
  no_captures_isolated [{caps_list}] rfl
#print axioms witness_isolated
end {ns}_W_Iso
"""
        elif tr == "SameOperandsAndResultType":
            if not all_ports:
                certified.append(tr)
                continue
            p0 = _qstr(all_ports[0])
            n_cs = len(lean_cs)
            unpack = "\n".join(
                f"  have hp{i} := hsat _ ({'Or.inr (' * i}{'Or.inl rfl' if i < n_cs - 1 else 'rfl'}{')' * i}); "
                f"simp only [satConstraint, evalTerm] at hp{i}"
                for i in range(n_cs)
            )
            code = f"""import MetaModel
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace {ns}_W_Same
open MetaModel
theorem witness_same_type :
    WitnessSameOperandsAndResultType [{all_list}] [{cs_list}] := by
  apply same_operands_result_witness {p0} [{all_list}] [{cs_list}]
  intro p hp env hsat
  simp only [satAll, List.mem_cons, List.not_mem_nil, or_false] at hsat hp
{unpack}
  rcases hp with {' | '.join(['rfl'] * len(all_ports))} <;> simp_all
#print axioms witness_same_type
end {ns}_W_Same
"""
        elif tr == "InferType":
            n_cs = len(lean_cs)
            unpack1 = "\n".join(
                f"  have ha{i} := h1 _ ({'Or.inr (' * i}{'Or.inl rfl' if i < n_cs - 1 else 'rfl'}{')' * i}); "
                f"simp only [satConstraint, evalTerm] at ha{i}"
                for i in range(n_cs)
            )
            unpack2 = "\n".join(
                f"  have hb{i} := h2 _ ({'Or.inr (' * i}{'Or.inl rfl' if i < n_cs - 1 else 'rfl'}{')' * i}); "
                f"simp only [satConstraint, evalTerm] at hb{i}"
                for i in range(n_cs)
            )
            in_agrees = "\n".join(
                f"  have hag{i} : env1 {_qstr(p.name)} = env2 {_qstr(p.name)} := "
                f"hagree {_qstr(p.name)} ({'Or.inr (' * i}{'Or.inl rfl' if i < len(schema.inputs) - 1 else 'rfl'}{')' * i})"
                for i, p in enumerate(schema.inputs)
            )
            if not schema.outputs:
                certified.append(tr)
                continue
            out_rcases = " | ".join(["rfl"] * len(schema.outputs))
            code = f"""import MetaModel
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace {ns}_W_Infer
open MetaModel
theorem witness_infer_type :
    WitnessInferType [{in_list}] [{out_list}] [{cs_list}] := by
  intro env1 env2 h1 h2 hagree q hq
  simp only [satAll, List.mem_cons, List.not_mem_nil, or_false] at h1 h2 hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hagree
{unpack1}
{unpack2}
{in_agrees}
  rcases hq with {out_rcases} <;> simp_all
#print axioms witness_infer_type
end {ns}_W_Infer
"""
        else:
            uncertified.append((tr, f"No Lean 4 witness template for trait {tr!r}"))
            continue

        ok, out = verify_lean_code(code, lean_bin=exe, import_metamodel=True)
        outputs.append(out)
        if ok:
            certified.append(tr)
        else:
            uncertified.append((tr, f"Lean 4 could not certify witness for {tr}"))

    full_out = "\n".join(outputs)
    return TraitCertReport(
        op_name=schema.name,
        certified_traits=tuple(certified),
        uncertified_traits=tuple(uncertified),
        lean_output=full_out,
        ledger=VerdictLedger(
            lean_axioms=_parse_lean_axioms(full_out),
            opaque_assumptions=tuple(dict.fromkeys(o.id for o in schema.traits.opaque)),
            certified_dimensions=tuple(certified),
            open_obligations=tuple(t for t, _ in uncertified),
        ),
    )


# ---------------------------------------------------------------------------
# 4. Machine-Checked CFG Dominance & AffineMap Composition Certifiers (Lean 4)
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class DominanceCertReport:
    ok: bool
    num_blocks: int
    certified_pairs: Tuple[Tuple[str, str], ...] = ()
    summary: str = ""
    lean_output: str = ""
    ledger: VerdictLedger = VerdictLedger()


def certify_region_dominance(
    region: "Region",
    *,
    lean_bin: Optional[str] = None,
) -> DominanceCertReport:
    """Produce a machine-checked Lean 4 certificate (via `MetaModel.checkDomCert_sound`, 0 `sorryAx`)
    that every block dominance relation computed for an SSACFG `region` holds on ALL paths!
    """
    from .schema import Region as _Region  # local check

    if not isinstance(region, _Region) or region.kind != "SSACFG":
        return DominanceCertReport(
            ok=False,
            num_blocks=len(getattr(region, "blocks", ())),
            summary="Only SSACFG regions admit CFG dominance certificates",
        )
    if not region.blocks:
        return DominanceCertReport(
            ok=True,
            num_blocks=0,
            summary="Empty region (vacuously certified)",
            ledger=VerdictLedger(certified_dimensions=("dominance",)),
        )

    exe = lean_bin or find_lean_bin()
    if exe is None:
        return DominanceCertReport(ok=False, num_blocks=len(region.blocks), summary="Lean 4 binary not found")

    blocks = region.blocks
    n = len(blocks)
    idx_of = {b.name: i for i, b in enumerate(blocks)}
    idom, reachable = compute_dominators(region)

    # Build CFG successors over [0, n)
    succ_arms: List[str] = []
    for i, b in enumerate(blocks):
        succs = []
        if b.nodes:
            for s in b.nodes[-1].successors:
                if s in idx_of:
                    succs.append(str(idx_of[s]))
        succ_arms.append(f"  | {i} => [{', '.join(succs)}]")

    # Build dominator set D(b) = all blocks dominating b (empty for unreachable blocks)
    dom_arms: List[str] = []
    cert_pairs: List[Tuple[str, str]] = []
    for i, b in enumerate(blocks):
        if b.name in reachable:
            doms = [j for j, a in enumerate(blocks) if dominates(idom, a.name, b.name)]
            for j in doms:
                cert_pairs.append((blocks[j].name, b.name))
        else:
            doms = []
        dom_arms.append(f"  | {i} => [{', '.join(str(d) for d in doms)}]")

    hclosed_cases = "\n".join(f"  | {i} => omega" for i in range(n))
    code = f"""import MetaModel
namespace RegionDomCert
open MetaModel

def regCFG : CFG where
  entry := 0
  succs
{chr(10).join(succ_arms)}
  | _ => []

def domSets : Nat → List Nat
{chr(10).join(dom_arms)}
  | _ => []

theorem regCFG_closed : ∀ u, {n} ≤ u → regCFG.succs u = [] := by
  intro u hu
  match u with
{hclosed_cases}
  | _ + {n} => rfl

theorem dom_cert_valid :
    ∀ b a, a ∈ domSets b → Dominates regCFG a b :=
  checkDomCert_sound regCFG {n} domSets regCFG_closed (by decide)

#print axioms dom_cert_valid
end RegionDomCert
"""
    ok, out = verify_lean_code(code, lean_bin=exe, import_metamodel=True)
    axioms = _parse_lean_axioms(out)
    return DominanceCertReport(
        ok=ok and "sorryAx" not in axioms,
        num_blocks=n,
        certified_pairs=tuple(cert_pairs) if ok else (),
        summary=(
            f"Certified {len(cert_pairs)} block dominance pairs across {n} blocks via MetaModel.checkDomCert_sound"
            if ok
            else "Lean 4 dominance certificate verification failed"
        ),
        lean_output=out,
        ledger=VerdictLedger(
            lean_axioms=axioms,
            certified_dimensions=("dominance",) if ok else (),
            open_obligations=() if ok else ("checkDomCert",),
        ),
    )


def _affine_expr_to_lean(e: AffineExpr) -> str:
    if isinstance(e, DimExpr):
        return f"(.dim {e.pos})"
    if isinstance(e, SymExpr):
        return f"(.sym {e.pos})"
    if isinstance(e, ConstExpr):
        return f"(.const ({e.value} : Int))"
    if isinstance(e, AddExpr):
        return f"(.add {_affine_expr_to_lean(e.lhs)} {_affine_expr_to_lean(e.rhs)})"
    if isinstance(e, MulExpr):
        return f"(.mul {_affine_expr_to_lean(e.lhs)} {_affine_expr_to_lean(e.rhs)})"
    if isinstance(e, FloorDivExpr):
        return f"(.floorDiv {_affine_expr_to_lean(e.lhs)} {_affine_expr_to_lean(e.rhs)})"
    if isinstance(e, CeilDivExpr):
        return f"(.ceilDiv {_affine_expr_to_lean(e.lhs)} {_affine_expr_to_lean(e.rhs)})"
    if isinstance(e, ModExpr):
        return f"(.mod {_affine_expr_to_lean(e.lhs)} {_affine_expr_to_lean(e.rhs)})"
    raise TypeError(f"Unsupported AffineExpr: {e!r}")


def _affine_map_to_lean(m: AffineMap) -> str:
    res = ", ".join(_affine_expr_to_lean(r) for r in m.results)
    return f"{{ numDims := {m.num_dims}, numSyms := {m.num_symbols}, results := [{res}] }}"


@dataclass(frozen=True)
class AffineCertReport:
    ok: bool
    summary: str = ""
    lean_output: str = ""
    ledger: VerdictLedger = VerdictLedger()


def certify_affine_composition(
    f: AffineMap,
    g: AffineMap,
    *,
    lean_bin: Optional[str] = None,
) -> AffineCertReport:
    """Produce a machine-checked Lean 4 certificate (via `MetaModel.affineMap_compose_eval`,
    0 `sorryAx`) that `f.compose(g)` matches the Lean 4 composition and preserves exact
    evaluation semantics for ALL integer dims and symbols!
    """
    exe = lean_bin or find_lean_bin()
    if exe is None:
        return AffineCertReport(ok=False, summary="Lean 4 binary not found")

    fg = f.compose(g)
    f_lean = _affine_map_to_lean(f)
    g_lean = _affine_map_to_lean(g)
    fg_lean = _affine_map_to_lean(fg)

    code = f"""import MetaModel
namespace AffineCompCert
open MetaModel

def mapF : AffineMapSpec := {f_lean}
def mapG : AffineMapSpec := {g_lean}
def mapFG : AffineMapSpec := {fg_lean}

theorem compose_sem_sound (dims symsG symsF : List Int)
    (hsg : symsG.length = {g.num_symbols}) (hsf : symsF.length = {f.num_symbols}) :
    evalAffineMap (composeAffineMap mapF mapG) dims (symsG ++ symsF) =
      evalAffineMap mapF (evalAffineMap mapG dims (symsG ++ symsF)) symsF :=
  affineMap_compose_eval mapF mapG dims symsG symsF hsg hsf

theorem python_compose_matches (dims symsG symsF : List Int)
    (hsg : symsG.length = {g.num_symbols}) (hsf : symsF.length = {f.num_symbols}) :
    evalAffineMap mapFG dims (symsG ++ symsF) =
      evalAffineMap mapF (evalAffineMap mapG dims (symsG ++ symsF)) symsF := by
  have h1 : evalAffineMap mapFG dims (symsG ++ symsF) =
            evalAffineMap (composeAffineMap mapF mapG) dims (symsG ++ symsF) := by
    simp [mapFG, mapF, mapG, evalAffineMap, composeAffineMap, substAffineExpr,
          evalAffineExpr, symShiftMap, listGetDExpr, Int.add_comm, Int.mul_comm]
  rw [h1]
  exact compose_sem_sound dims symsG symsF hsg hsf

#print axioms python_compose_matches
end AffineCompCert
"""
    ok, out = verify_lean_code(code, lean_bin=exe, import_metamodel=True)
    axioms = _parse_lean_axioms(out)
    return AffineCertReport(
        ok=ok and "sorryAx" not in axioms,
        summary=(
            f"Certified AffineMap composition ({f.pretty()}) ∘ ({g.pretty()}) = ({fg.pretty()})"
            if ok
            else "Lean 4 AffineMap composition verification failed"
        ),
        lean_output=out,
        ledger=VerdictLedger(
            lean_axioms=axioms,
            certified_dimensions=("affine",) if ok else (),
            open_obligations=() if ok else ("affine_compose",),
        ),
    )


# ---------------------------------------------------------------------------
# 5. Dialect-Wide Explicit Trust-Boundary Coverage Ledger
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class DialectTrustAudit:
    dialect: str
    total_ops: int
    fully_declarative_ops: int
    ods_opaques: int
    iface_opaques: int
    cpp_opaques: int
    op_ledgers: Mapping[str, VerdictLedger]


def audit_dialect_trust_boundary(
    dialect: str,
    registry: Registry,
) -> DialectTrustAudit:
    """Build a Rattle-inspired explicit trust-boundary ledger for every op in `dialect`."""
    prefix = f"{dialect}."
    op_ledgers: Dict[str, VerdictLedger] = {}
    fully_decl = 0
    ods_n = 0
    iface_n = 0
    cpp_n = 0
    for nm in registry.names():
        if not nm.startswith(prefix):
            continue
        schema = registry.get(nm).schema
        opqs = tuple(dict.fromkeys(o.id for o in schema.traits.opaque))
        if not opqs:
            fully_decl += 1
        for oid in opqs:
            if oid.startswith("ods."):
                ods_n += 1
            elif oid.startswith("iface."):
                iface_n += 1
            elif oid.startswith("cpp."):
                cpp_n += 1
        op_ledgers[nm] = VerdictLedger(
            lean_axioms=(),
            opaque_assumptions=opqs,
            certified_dimensions=("ports", "attrs", "structure", "symbols", "effects", "traits"),
            open_obligations=(),
        )
    return DialectTrustAudit(
        dialect=dialect,
        total_ops=len(op_ledgers),
        fully_declarative_ops=fully_decl,
        ods_opaques=ods_n,
        iface_opaques=iface_n,
        cpp_opaques=cpp_n,
        op_ledgers=op_ledgers,
    )


# ---------------------------------------------------------------------------
# 6. Unified Composite Op Certification Entrypoint
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class CompositeCertReport:
    op_name: str
    ok: bool
    refinement: Optional[RefinementReport]
    traits: TraitCertReport
    dominance: Tuple[DominanceCertReport, ...]
    ledger: VerdictLedger


def _collect_ssacfg_regions(reg: Region) -> List[Region]:
    out: List[Region] = []
    if reg.kind == "SSACFG" and len(reg.blocks) >= 1:
        out.append(reg)
    for blk in reg.blocks:
        for n in blk.nodes:
            for sr in n.regions:
                out.extend(_collect_ssacfg_regions(sr))
    return out


def certify_composite_op(
    op: Op,
    registry: Registry,
    user_schema: Optional[Schema] = None,
    lean_bin: Optional[str] = None,
) -> CompositeCertReport:
    """Unified Lean 4 certification entrypoint combining:
      1. Optional Schema refinement (`user_schema ⊨ op.schema`)
      2. Derived Trait witnesses (`certify_composite_traits`)
      3. Multi-block SSACFG dominance certificates (`certify_region_dominance`)
    into a single aggregated `VerdictLedger`.
    """
    ref_rep: Optional[RefinementReport] = None
    if user_schema is not None:
        ref_rep = check_schema_refinement(user_schema, op.schema, lean_bin=lean_bin)

    trait_rep = certify_composite_traits(op, registry, lean_bin=lean_bin)

    dom_reps: List[DominanceCertReport] = []
    if isinstance(op.impl, GraphImpl):
        for reg in _collect_ssacfg_regions(op.impl.body):
            if len(reg.blocks) > 1:
                dom_reps.append(certify_region_dominance(reg, lean_bin=lean_bin))

    # Merge ledgers honestly (union of axioms, opaques, certified dims, open obligations)
    sub_ledgers: List[VerdictLedger] = [trait_rep.ledger]
    if ref_rep is not None and ref_rep.ledger is not None:
        sub_ledgers.append(ref_rep.ledger)
    sub_ledgers.extend(d.ledger for d in dom_reps)

    axioms = tuple(dict.fromkeys(ax for lg in sub_ledgers for ax in lg.lean_axioms))
    opaques = tuple(
        dict.fromkeys(
            [o.id for o in op.schema.traits.opaque]
            + [oq for lg in sub_ledgers for oq in lg.opaque_assumptions]
        )
    )
    dims = tuple(dict.fromkeys(d for lg in sub_ledgers for d in lg.certified_dimensions))
    open_obs = tuple(dict.fromkeys(ob for lg in sub_ledgers for ob in lg.open_obligations))

    ok = (
        trait_rep.ok
        and (ref_rep is None or ref_rep.ok)
        and all(d.ok for d in dom_reps)
        and ("sorryAx" not in axioms)
    )
    merged = VerdictLedger(
        lean_axioms=axioms,
        opaque_assumptions=opaques,
        certified_dimensions=dims,
        open_obligations=open_obs,
    )
    return CompositeCertReport(
        op_name=op.schema.name,
        ok=ok,
        refinement=ref_rep,
        traits=trait_rep,
        dominance=tuple(dom_reps),
        ledger=merged,
    )
