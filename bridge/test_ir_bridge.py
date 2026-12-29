"""End-to-end tests for the bidirectional `mlir.ir <-> Essence` bridge.

Feeds real `.mlir` assembly text through `mlir.ir.Module.parse` -> `mlir_ir_bridge`
-> proved Lean 4 `essence_cli derive` -> MLIR generic assembly round-trip.
"""

from __future__ import annotations

import copy
import unittest
from unittest.mock import patch
from typing import Dict, List

import mlir.ir as ir

from mlir_ir_bridge import (
    composite_to_mlir_generic,
    parse_mlir_func,
    parse_mlir_module,
    parse_mlir_with_status,
)
from ods_to_essence import EssenceKernel, load_upstream_dialects


def _has_eq(eqs: List[Dict[str, str]], a: str, b: str) -> bool:
    """Check whether `a` and `b` are in the same equivalence class induced by `interPortEqs`."""
    if a == b:
        return True
    adj: Dict[str, List[str]] = {}
    for e in eqs:
        adj.setdefault(e["lhs"], []).append(e["rhs"])
        adj.setdefault(e["rhs"], []).append(e["lhs"])
    seen = {a}
    stack = [a]
    while stack:
        cur = stack.pop()
        for nxt in adj.get(cur, ()):
            if nxt == b:
                return True
            if nxt not in seen:
                seen.add(nxt)
                stack.append(nxt)
    return False


class TestMlirIrBridge(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.schemas = load_upstream_dialects(
            ("builtin", "arith", "tensor", "scf", "memref", "func", "cf", "affine")
        )
        cls.kernel = EssenceKernel()

    def test_import_distinguishes_equal_count_substitutions(self):
        from unittest.mock import patch
        from mlir_ir_bridge import _split_values_by_slots

        src = """module { func.func @use(%a: i32, %b: i32) -> i32 {
          %r = arith.addi %a, %b : i32
          return %r : i32
        }}"""
        schemas = {name: copy.deepcopy(self.schemas[name]) for name in ("func.func", "func.return", "arith.addi")}
        _, _, clean = parse_mlir_with_status(src, schemas)
        self.assertTrue(clean["declarationExact"])

        def swap(values, slots, sizes):
            return list(reversed(_split_values_by_slots(values, slots, sizes)))

        with patch("mlir_ir_bridge._split_values_by_slots", side_effect=swap):
            _, _, swapped = parse_mlir_with_status(src, schemas)
        self.assertEqual(swapped["inventory"]["sourceOperands"], swapped["inventory"]["emittedOperands"])
        self.assertEqual(swapped["status"], "fallback")
        self.assertTrue(any(e["kind"] == "inventory.ir" and e["nodeId"] == "n0" for e in swapped["events"]))

        # Unrecognized reasons must stay on the declaration axis through IR import.
        preds = schemas["arith.addi"]["formula"]["opaques"]
        preds.append(dict(id="new_reason:x", termDeps=[], rangeDeps=[], intDeps=[]))
        _, _, unknown = parse_mlir_with_status(src, schemas)
        self.assertFalse(unknown["declarationExact"])
        self.assertIn("new_reason", [e["kind"] for e in unknown["declarationReasons"]])
        preds.pop()

        slots = schemas["arith.addi"]["operands"]
        slots[1]["elemVar"] = slots[0]["elemVar"]
        _, _, changed = parse_mlir_with_status(src, schemas)
        self.assertEqual(changed["status"], "fallback")
        self.assertFalse(changed["declarationExact"])
        self.assertTrue(any(e["kind"] == "inventory.slot" for e in changed["events"]))

    def test_01_real_mlir_arith_polymorphic_and_roundtrip(self) -> None:
        """Real .mlir function -> polymorphic principal signature + Pure/SameType + MLIR roundtrip."""
        src = """
module {
  func.func @saxpy_int(%a: i32, %b: i32, %c: i32) -> i32 {
    %0 = arith.muli %a, %b : i32
    %1 = arith.addi %0, %c : i32
    return %1 : i32
  }
}
"""
        comp, val_types = parse_mlir_func(src, self.schemas, "saxpy_int")
        res = self.kernel.derive(comp)
        self.assertFalse(res["unsat"])
        self.assertTrue(res["wellFormed"])
        eqs = res["interPortEqs"]
        self.assertTrue(_has_eq(eqs, "ext:arg0", "ext:arg1"))
        self.assertTrue(_has_eq(eqs, "ext:arg0", "ext:arg2"))
        self.assertTrue(_has_eq(eqs, "ext:arg0", "ext:res0"))
        mech = res["schema"]["mechanisms"]
        self.assertTrue(mech["effect"]["isPure"])
        self.assertTrue(mech["placement"]["isolatedFromAbove"])
        self.assertTrue(mech["algebraic"]["sameOperandsAndResultType"])
        self.assertEqual(mech["algebraic"]["inferableResultSlots"], [0])

        # Round-trip back to MLIR generic assembly and re-parse with mlir.ir
        emitted = composite_to_mlir_generic(comp, val_types)
        with ir.Context() as ctx:
            ctx.allow_unregistered_dialects = True
            reparsed = ir.Module.parse(emitted)
            self.assertIn("arith.muli", str(reparsed))
            self.assertIn("arith.addi", str(reparsed))

    def test_02_real_mlir_multiblock_cfg_branch_args(self) -> None:
        """Real multi-block CFG (.mlir with cf.cond_br / cf.br block arguments)
        verifies L1 dominance + L4 terminators + cross-block type unification in Lean 4."""
        src = """
module {
  func.func @cfg_select(%c: i1, %a: i32, %b: i32) -> i32 {
    cf.cond_br %c, ^bb1(%a : i32), ^bb2(%b : i32)
  ^bb1(%x: i32):
    %t = arith.addi %x, %a : i32
    cf.br ^bb3(%t : i32)
  ^bb2(%y: i32):
    cf.br ^bb3(%y : i32)
  ^bb3(%z: i32):
    return %z : i32
  }
}
"""
        comp, val_types, status = parse_mlir_with_status(src, self.schemas, func_name="cfg_select")
        self.assertTrue(any(e.get("hook") == "BranchOpInterface.getSuccessorOperands" for e in status["events"]))
        self.assertFalse(status["bodyModeled"])
        pending = self.kernel.derive(comp)
        uses = pending["schema"]["dependencies"]
        self.assertEqual([u["method"] for u in uses], ["getSuccessorOperands"] * 3)
        self.assertEqual({c["verdict"] for c in pending["environmentChecks"]}, {"unknown"})
        # Registering the declarations resolves the method, leaving its body opaque.
        names = {f"{u['dialect']}.{u['name']}" for u in uses}
        comp["boundary"]["environment"] = dict(declarations=[self.schemas[n] for n in sorted(names)])
        checks = self.kernel.diagnose_wf(comp)["environmentChecks"]
        self.assertEqual({c["verdict"] for c in checks}, {"accept"})
        res = self.kernel.derive(comp)
        self.assertEqual(res["wfVerdict"], "unknown")
        self.assertFalse(res["unsat"])
        self.assertTrue(res["wellFormed"])
        eqs = res["interPortEqs"]
        # Across cf.cond_br -> ^bb1/^bb2 -> ^bb3, arg1 (%a), arg2 (%b), and res0 (%z) unify!
        self.assertTrue(_has_eq(eqs, "ext:arg1", "ext:res0"))
        self.assertTrue(_has_eq(eqs, "ext:arg2", "ext:res0"))
        # Condition arg0 is pinned to i1 by cf.cond_br's ODS TypeConstraint!
        doms = {p["slotName"]: p["domain"] for p in res["portDomains"]}
        self.assertEqual(doms["arg0"]["kind"], "eqConst")
        self.assertEqual(doms["arg0"]["term"]["name"], "int")
        self.assertEqual(doms["arg0"]["term"]["params"][0]["atom"]["value"], 1)

        # Round-trip CFG back to MLIR generic assembly and re-parse
        emitted = composite_to_mlir_generic(comp, val_types)
        with ir.Context() as ctx:
            ctx.allow_unregistered_dialects = True
            reparsed = ir.Module.parse(emitted)
            self.assertIn("cf.cond_br", str(reparsed))

    def test_native_successor_ranges_and_missing_interface(self):
        from mlir_ir_bridge import read_edges
        from test_mlir_oracle import mlir_cpp_verifies

        self.assertIsNotNone(read_edges, "Build the adapter with python bridge/successors.py")
        cast = self.schemas["builtin.unrealized_conversion_cast"]
        target = dict(mode="partial", legalDialects=["cf", "func"])
        for count in (1, 2, 3):
            cases = ", ".join((str(i) if i else "default") + f": ^b{i}(%a{i} : i32)" for i in range(count))
            blocks = " ".join(f"^b{i}(%r{i}: i32): return %r{i} : i32" for i in range(count))
            src = ("module { func.func @probe(%i: i32, %a0: i32, %a1: i32, %a2: i32) -> i32 { "
                   f"cf.switch %i : i32, [{cases}] {blocks} }} }}")
            ok, err = mlir_cpp_verifies(src)
            self.assertTrue(ok, err)
            for reader in (read_edges, None):
                with self.subTest(count=count, native=bool(reader)), patch("mlir_ir_bridge.read_edges", reader):
                    comp, types, status = parse_mlir_with_status(src, self.schemas)
                    self.assertEqual(status["silentDrops"], 0)
                    term = comp["body"]["blocks"][0]["nodes"][0]
                    self.assertTrue(term["schema"]["mechanisms"]["segment"]["nestedOperandSegments"])
                    d = self.kernel.derive(comp)
                    self.assertTrue(d["wellFormed"], d["wfDiagnostics"])
                    self.assertFalse(d["unsat"])
                    self.assertEqual(d["wfVerdict"], "unknown")
                    aliases = d["schema"]["mechanisms"]["effect"]["aliasing"]
                    self.assertEqual({a["operandSlot"] for a in aliases}, set(range(1 if reader else 0, count + 1)))
                    linked = {i for i in range(4) if _has_eq(d["interPortEqs"], f"ext:arg{i}", "ext:res0")}
                    self.assertEqual(linked, set(range(1, count + 1)) if reader else set())
                    hooks = [o for o in d["schema"]["formula"]["opaques"] if "getSuccessorOperands" in o["id"]]
                    self.assertEqual(len(hooks), 1 if reader else count)
                    if not reader:
                        self.assertEqual(len({o["id"] for o in hooks}), count)
                        self.assertTrue(all(len(o["termDeps"]) == count + 2 for o in hooks))
                    rep = self.kernel.dialect_convert(comp, target, [], cast, value_types=types)
                    self.assertEqual(rep["coConversion"]["successorVerdict"], "accept" if reader else "unknown")
                    self.assertEqual(rep["contractVerdict"], "unknown")
                    if reader:
                        # Earlier imports attached the mapping hook to speculative trailing groups.
                        for edge in term["successors"]:
                            del edge["mode"]
                            edge["args"] = ["%v0"]
                        legacy = self.kernel.derive(comp)
                        self.assertEqual(legacy["wfVerdict"], "unknown")
                        self.assertFalse(legacy["interPortEqs"])

    def test_03_real_mlir_scf_if_local_alloc_and_subview_escape(self) -> None:
        """Real .mlir scf.if with local memref.alloc -> NoMemoryEffect;
        real .mlir memref.subview escape -> Alloc conserved."""
        src_local = """
module {
  func.func @local_scratch(%v: f32) -> f32 {
    %buf = memref.alloc() : memref<f32>
    memref.store %v, %buf[] : memref<f32>
    %out = memref.load %buf[] : memref<f32>
    return %out : f32
  }
}
"""
        comp_loc, _ = parse_mlir_func(src_local, self.schemas, "local_scratch")
        res_loc = self.kernel.derive(comp_loc)
        self.assertFalse(res_loc["unsat"])
        self.assertTrue(res_loc["wellFormed"])
        self.assertEqual(len(res_loc["localAllocs"]), 1)
        self.assertEqual(
            res_loc["schema"]["mechanisms"]["effect"]["effects"],
            {"kind": "known", "effects": []},
        )
        self.assertTrue(_has_eq(res_loc["interPortEqs"], "ext:arg0", "ext:res0"))

        src_esc = """
module {
  func.func @escape_view() -> memref<2xf32, strided<[1], offset: 1>> {
    %buf = memref.alloc() : memref<4xf32>
    %view = memref.subview %buf[1] [2] [1] : memref<4xf32> to memref<2xf32, strided<[1], offset: 1>>
    return %view : memref<2xf32, strided<[1], offset: 1>>
  }
}
"""
        comp_esc, _ = parse_mlir_func(src_esc, self.schemas, "escape_view")
        res_esc = self.kernel.derive(comp_esc)
        self.assertFalse(res_esc["unsat"])
        self.assertTrue(res_esc["wellFormed"])
        self.assertEqual(len(res_esc["localAllocs"]), 1)
        self.assertIn(res_esc["localAllocs"][0], res_esc["escapingVals"])
        effs = res_esc["schema"]["mechanisms"]["effect"]["effects"]
        self.assertEqual(effs["kind"], "known")
        self.assertTrue(any(e["kind"] == "alloc" for e in effs["effects"]))

    def test_scoped_ssa_names_are_distinct_ir_values(self):
        from test_mlir_oracle import mlir_cpp_verifies

        add = "%y = arith.addi %x, %x : i8"
        fn = f"func.func @f(%x: i8) -> i8 {{ {add} return %y : i8 }}"
        bad = "module { " + fn.replace(add, f"{add} {add}") + " }"
        self.assertFalse(mlir_cpp_verifies(bad)[0])
        src = "module { " + fn + fn.replace("@f", "@g") + " }"
        ok, err = mlir_cpp_verifies(src)
        self.assertTrue(ok, err)
        comp, _ = parse_mlir_module(src, self.schemas)
        self.assertTrue(self.kernel.derive(comp)["wellFormed"])
        first, second = [n["regions"][0]["blocks"][0] for n in comp["body"]["blocks"][0]["nodes"]]
        self.assertNotEqual(first["args"], second["args"])
        result = first["nodes"][0]["resultVals"][0][0]
        self.assertNotEqual(result, second["nodes"][0]["resultVals"][0][0])
        second["nodes"][0]["resultVals"] = [[result]]
        second["nodes"][1]["operandVals"] = [[result]]
        self.assertEqual(self.kernel.diagnose_wf(comp)["verdict"], "reject")

    def test_04_real_mlir_module_symbol_table_resolution(self) -> None:
        """Real .mlir module with private @helper + caller resolves @helper cleanly in Lean 4."""
        src = """
module {
  func.func private @helper(%x: i32) -> i32 {
    return %x : i32
  }
  func.func @main(%a: i32) -> i32 {
    %r = func.call @helper(%a) : (i32) -> i32
    return %r : i32
  }
}
"""
        # Open single-function view bubbles unresolved @helper
        comp_main, _ = parse_mlir_func(src, self.schemas, "main")
        res_main = self.kernel.derive(comp_main)
        self.assertFalse(res_main["unsat"])
        self.assertTrue(
            any(u["symName"] == ["helper"] for u in res_main["schema"]["mechanisms"]["symbol"]["symbolUses"])
        )

        # Closed module SymbolTable view resolves @helper completely
        comp_mod, _ = parse_mlir_module(src, self.schemas)
        res_mod = self.kernel.derive(comp_mod)
        self.assertFalse(res_mod["unsat"])
        self.assertTrue(res_mod["wellFormed"])
        self.assertEqual(res_mod["schema"]["mechanisms"]["symbol"]["symbolUses"], [])

    def test_05_real_mlir_affine_attr_and_concrete_pin_check(self) -> None:
        """Real .mlir with AffineMapAttr & preserve_concrete_types=True checks concrete instantiation."""
        src = """
#map = affine_map<(d0)[s0] -> (d0 + s0)>
module {
  func.func @aff_apply(%i: index, %s: index) -> index {
    %r = affine.apply #map(%i)[%s]
    return %r : index
  }
}
"""
        comp, _ = parse_mlir_func(src, self.schemas, "aff_apply", preserve_concrete_types=True)
        # Verify the AffineMap property was faithfully lowered to Essence `Term.affine`
        aff_node = comp["body"]["blocks"][0]["nodes"][0]
        map_props = [p["term"] for p in aff_node["propTerms"] if p["name"] == "map"]
        self.assertEqual(len(map_props), 1)
        self.assertEqual(map_props[0]["kind"], "affine")
        self.assertEqual(map_props[0]["map"]["numDims"], 1)
        self.assertEqual(map_props[0]["map"]["numSyms"], 1)

        res = self.kernel.derive(comp)
        self.assertFalse(res["unsat"])
        self.assertTrue(res["wellFormed"])

    def test_06_stress_test_10_dialects_and_linalg_dps_soundness(self) -> None:
        """Stress-test all 10 upstream dialects (263 ops):
        - Lossless ingestion into Lean 4;
        - linalg.generic conservatively retains `effects = unknown` + DPS aliasing edge;
        - affine.for with local memref.alloc + affine.store/load eliminates local effects."""
        all10 = load_upstream_dialects(
            ("builtin", "arith", "tensor", "scf", "memref", "func", "cf", "affine", "linalg", "vector")
        )
        summary = self.kernel.inspect_schemas(list(all10.values()))
        self.assertGreaterEqual(summary["totalSchemas"], 190)

        # linalg.generic has C++ MemoryEffectOpInterface without NoMemoryEffect -> must stay unknown!
        lg = all10["linalg.generic"]
        self.assertEqual(lg["mechanisms"]["effect"]["effects"], {"kind": "unknown"})
        self.assertIn({"resultSlot": 0, "operandSlot": 1}, lg["mechanisms"]["effect"]["aliasing"])

        # Real .mlir with linalg.generic on memrefs -> NOT falsely Pure / NoMemoryEffect!
        src_linalg = """
#id = affine_map<(d0) -> (d0)>
module {
  func.func @linalg_inc(%in: memref<4xf32>, %out: memref<4xf32>) {
    linalg.generic {
      indexing_maps = [#id, #id],
      iterator_types = ["parallel"]
    } ins(%in : memref<4xf32>) outs(%out : memref<4xf32>) {
    ^bb0(%a: f32, %b: f32):
      %s = arith.addf %a, %b : f32
      linalg.yield %s : f32
    }
    return
  }
}
"""
        comp_lg, _ = parse_mlir_func(src_linalg, all10, "linalg_inc")
        res_lg = self.kernel.derive(comp_lg)
        self.assertFalse(res_lg["unsat"])
        self.assertTrue(res_lg["wellFormed"])
        self.assertEqual(res_lg["schema"]["mechanisms"]["effect"]["effects"], {"kind": "unknown"})
        self.assertFalse(res_lg["schema"]["mechanisms"]["effect"]["isPure"])

        # Real .mlir with affine.for over local memref.alloc -> local effects eliminated!
        src_affine = """
module {
  func.func @affine_local_buf(%v: f32) -> f32 {
    %buf = memref.alloc() : memref<4xf32>
    affine.for %i = 0 to 4 {
      affine.store %v, %buf[%i] : memref<4xf32>
    }
    %c0 = arith.constant 0 : index
    %out = affine.load %buf[%c0] : memref<4xf32>
    return %out : f32
  }
}
"""
        comp_aff, _ = parse_mlir_func(src_affine, all10, "affine_local_buf")
        res_aff = self.kernel.derive(comp_aff)
        self.assertFalse(res_aff["unsat"])
        self.assertTrue(res_aff["wellFormed"])
        self.assertEqual(len(res_aff["localAllocs"]), 1)
        self.assertEqual(
            res_aff["schema"]["mechanisms"]["effect"]["effects"],
            {"kind": "known", "effects": []},
        )

    def test_06_affine_and_integer_set_no_silent_mislowering(self) -> None:
        """Affine/IntegerSet lowering never silently mutates semantics:
        - IntegerSet preserves both `== 0` and `>= 0` flags and expressions;
        - Semi-affine div/mod with symbolic divisor raises `UnsupportedAffineExprError`
          and falls back losslessly to `builtin.affineMapAttr` + `opaque_boundary` status;
        - Unknown IntExpr kinds raise ValueError in `_fmt_int_expr`."""
        import mlir.ir as ir
        from mlir_ir_bridge import (
            UnsupportedAffineExprError,
            _fmt_int_expr,
            _fmt_term_attr,
            affine_map_to_term,
            integer_set_to_term,
            mlir_attr_to_term,
            parse_mlir_with_status,
        )

        with ir.Context():
            iset = ir.IntegerSet.get(
                2,
                1,
                [ir.AffineExpr.get_dim(0) - ir.AffineExpr.get_symbol(0), ir.AffineExpr.get_dim(1)],
                [True, False],
            )
            term_iset = integer_set_to_term(iset)
            self.assertEqual(term_iset["kind"], "intSet")
            conds = term_iset["set"]["conds"]
            self.assertEqual(len(conds), 2)
            self.assertTrue(conds[0]["isEq"])
            self.assertFalse(conds[1]["isEq"])
            self.assertNotEqual(conds[0]["expr"], {"kind": "const", "value": 0})
            rendered = _fmt_term_attr(term_iset)
            self.assertIn("== 0", rendered)
            self.assertIn(">= 0", rendered)
            reparsed = ir.Attribute.parse(rendered)
            self.assertIsInstance(reparsed, ir.IntegerSetAttr)

            # Regression: newer MLIR bindings drop `.isinstance` while
            # `IntegerSetConstraint.expr` still returns base `ir.AffineExpr`.
            from mlir_ir_bridge import _as_affine

            def _make_no_isinstance_cls(target_cls):
                class _NoIsinstanceCls:
                    def __new__(cls, expr):
                        return target_cls(expr)

                return _NoIsinstanceCls

            raw_expr = list(iset.constraints)[0].expr
            self.assertIsNone(_as_affine(raw_expr, _make_no_isinstance_cls(ir.AffineConstantExpr)))
            casted = _as_affine(raw_expr, _make_no_isinstance_cls(ir.AffineAddExpr))
            self.assertIsInstance(casted, ir.AffineAddExpr)

            # Regression: `AffineMap.results` also returns base `ir.AffineExpr` without auto-downcast.
            amap_attr = ir.Attribute.parse("affine_map<(d0)[s0] -> (d0 + s0, d0 * 2)>")
            raw_map_expr = list(amap_attr.value.results)[0]
            self.assertIsInstance(_as_affine(raw_map_expr, _make_no_isinstance_cls(ir.AffineAddExpr)), ir.AffineAddExpr)

            # Regression: `ir.DictAttr` yields `NamedAttribute` on MLIR Python bindings (not `str` keys)
            # and must lower + round-trip losslessly.
            dict_attr = ir.Attribute.parse('{a = 1 : i64, b = "hi"}')
            dict_term = mlir_attr_to_term(dict_attr)
            self.assertEqual(dict_term["kind"], "dict")
            self.assertEqual([e["key"] for e in dict_term["entries"]], ["a", "b"])
            reparsed_dict = ir.Attribute.parse(_fmt_term_attr(dict_term))
            self.assertIsInstance(reparsed_dict, ir.DictAttr)

            semi_attr = ir.Attribute.parse("affine_map<(d0)[s0] -> (d0 floordiv s0, d0 ceildiv s0, d0 mod s0)>")
            with self.assertRaises(UnsupportedAffineExprError):
                affine_map_to_term(semi_attr.value)
            preserved = mlir_attr_to_term(semi_attr)
            self.assertEqual(preserved["kind"], "ctor")
            self.assertEqual(preserved["dialect"], "builtin")
            self.assertEqual(preserved["name"], "affineMapAttr")
            self.assertEqual(_fmt_term_attr(preserved), str(semi_attr))

        with self.assertRaises(ValueError):
            _fmt_int_expr({"kind": "bogus_kind"})

        # Semi-affine attr inside IR must surface `opaque_affine_attr` event and `opaque_boundary`
        src_semi = """
module {
  func.func @semi(%x: i32) -> i32 {
    %y = arith.addi %x, %x {semi = affine_map<(d0)[s0] -> (d0 floordiv s0)>} : i32
    return %y : i32
  }
}
"""
        _, _, st = parse_mlir_with_status(src_semi, self.schemas, func_name="semi")
        self.assertEqual(st["status"], "opaque_boundary")
        self.assertTrue(st["declarationExact"])
        self.assertFalse(st["bodyModeled"])
        self.assertTrue(any(e["kind"] == "opaque_affine_attr" and e["attr"] == "semi" for e in st["events"]))
        self.assertTrue(st["reconciled"])
        self.assertEqual(st["silentDrops"], 0)
        inv = st["inventory"]
        self.assertEqual(inv["sourceOps"], inv["emittedOps"])
        self.assertEqual(inv["sourceOperands"], inv["emittedOperands"])
        self.assertEqual(inv["sourceResults"], inv["emittedResults"])
        self.assertEqual(inv["sourceAttrs"], inv["emittedAttrs"])
        self.assertEqual(inv["sourceRegions"], inv["emittedRegions"])
        self.assertEqual(inv["sourceSuccessors"], inv["emittedSuccessors"])
        self.assertEqual(inv["unaccountedCount"], 0)

    def test_07_multi_exit_boundary_visibility_and_generic_callable(self) -> None:
        """Multi-exit direct SSA boundary output not dominating all exits fails WF,
        while custom CallableOpInterface ops parse without hardcoding `func.func`."""
        # 1) Multi-exit CFG with non-ReturnLike exits where boundary output `%r1` is only in ^bb1
        comp = {
            "dialect": "custom",
            "name": "bad_multi_exit",
            "boundary": {
                "operands": [
                    {"slot": {"name": "c", "variadicity": "single", "rangeVar": "rc", "elemVar": "ec"}, "vals": ["%c"]},
                    {"slot": {"name": "a", "variadicity": "single", "rangeVar": "ra", "elemVar": "ea"}, "vals": ["%a"]},
                ],
                "results": [
                    {"slot": {"name": "out", "variadicity": "single", "rangeVar": "ro", "elemVar": "eo"}, "vals": ["%r1"]},
                ],
                "properties": [],
                "regions": [],
                "successors": [],
                "isSymbolTable": False,
                "regionKind": "ssaCFG",
            },
            "body": {
                "id": "r0",
                "kind": "ssaCFG",
                "blocks": [
                    {
                        "id": "bb0",
                        "args": ["%c", "%a"],
                        "nodes": [{
                            "id": "br0",
                            "schema": self.schemas["cf.cond_br"],
                            "operandVals": [["%c"], [], []],
                            "resultVals": [],
                            "propTerms": [],
                            "regions": [],
                            "successors": [
                                {"blockId": "bb1", "args": []},
                                {"blockId": "bb2", "args": []},
                            ],
                        }],
                    },
                    {
                        "id": "bb1",
                        "args": [],
                        "nodes": [{
                            "id": "add1",
                            "schema": self.schemas["arith.addi"],
                            "operandVals": [["%a"], ["%a"]],
                            "resultVals": [["%r1"]],
                            "propTerms": [],
                            "regions": [],
                            "successors": [],
                        }],
                    },
                    {
                        "id": "bb2",
                        "args": [],
                        "nodes": [{
                            "id": "add2",
                            "schema": self.schemas["arith.addi"],
                            "operandVals": [["%a"], ["%a"]],
                            "resultVals": [["%r2"]],
                            "propTerms": [],
                            "regions": [],
                            "successors": [],
                        }],
                    },
                ],
            },
        }
        rep = self.kernel.derive(comp)
        self.assertEqual(rep["wfVerdict"], "reject")
        self.assertFalse(rep["wellFormed"])
        self.assertTrue(
            any("does not dominate all exit blocks" in d.get("message", "") for d in rep.get("wfDiagnostics", []))
        )

        # 2) Generic callable op + custom ReturnLike terminator parsed via modeled mechanisms
        #    (no `func.func` / `func.return` op-name hardcoding)
        custom_fn_schema = copy.deepcopy(self.schemas["func.func"])
        custom_fn_schema["dialect"] = "my_lang"
        custom_fn_schema["name"] = "def"
        custom_ret_schema = copy.deepcopy(self.schemas["func.return"])
        custom_ret_schema["dialect"] = "my_lang"
        custom_ret_schema["name"] = "ret"
        custom_ret_schema["mechanisms"]["placement"]["hasParent"] = None
        ext_schemas = dict(self.schemas)
        ext_schemas["my_lang.def"] = custom_fn_schema
        ext_schemas["my_lang.ret"] = custom_ret_schema
        custom_src = """
module {
  "my_lang.def"() ({
  ^bb0(%x: i32):
    %y = arith.addi %x, %x : i32
    "my_lang.ret"(%y) : (i32) -> ()
  }) {sym_name = "double_it", function_type = (i32) -> i32} : () -> ()
}
"""
        parsed_comp, _ = parse_mlir_func(custom_src, ext_schemas, func_name="double_it")
        self.assertEqual(parsed_comp["name"], "double_it")
        parsed_rep = self.kernel.derive(parsed_comp)
        self.assertTrue(parsed_rep["wellFormed"])
        self.assertFalse(parsed_rep["unsat"])

    def test_08_boundary_output_verdict(self) -> None:
        schemas = {name: copy.deepcopy(self.schemas[name]) for name in
                   ("func.func", "func.return", "cf.br", "cf.cond_br", "arith.addi")}
        for schema in schemas.values():
            schema["formula"]["opaques"] = []
        src = """
        module {
          func.func @split(%c: i1, %a: i32) -> i32 {
            cf.cond_br %c, ^left, ^right
          ^left:
            %v = arith.addi %a, %a : i32
            return %v : i32
          ^right:
            return %a : i32
          }
          func.func @loop(%a: i32) {
            %v = arith.addi %a, %a : i32
            cf.br ^loop
          ^loop:
            cf.br ^loop
          }
        }
        """
        def check_rule(graph: dict, expected: str) -> None:
            rewrite = self.kernel.check_rewrite(graph, graph)
            morphism = self.kernel.check_morphism(
                graph, graph, [1] * len(graph["boundary"]["operands"]), [1], changes_types=True
            )
            self.assertFalse(morphism["isIdentity"])
            for report in (rewrite, morphism):
                self.assertEqual(report["verdict"], expected)
                self.assertEqual(report["valid"], expected != "reject")

        split, _ = parse_mlir_func(src, schemas, "split")
        self.assertEqual(self.kernel.diagnose_wf(split)["verdict"], "accept")
        check_rule(split, "accept")
        pinned, _ = parse_mlir_func(src, schemas, "split", preserve_concrete_types=True)
        concrete = self.kernel.derive(pinned)
        self.assertEqual(concrete["wfVerdict"], "accept", concrete["wfDiagnostics"])
        self.assertFalse(concrete["unsat"])
        output = split["boundary"]["results"][0]
        output["vals"] = ["%missing"]
        bad = self.kernel.diagnose_wf(split)
        self.assertEqual(bad["verdict"], "reject")
        self.assertEqual(bad["diagnostics"][0]["law"], "L1")
        check_rule(split, "reject")

        loop, _ = parse_mlir_func(src, schemas, "loop")
        self.assertEqual(self.kernel.diagnose_wf(loop)["verdict"], "accept")
        entry = loop["body"]["blocks"][0]
        loop["boundary"]["results"] = [{"slot": output["slot"], "vals": entry["args"]}]
        self.assertEqual(self.kernel.diagnose_wf(loop)["verdict"], "accept")
        loop["boundary"]["results"][0]["vals"] = entry["nodes"][0]["resultVals"][0]
        self.assertEqual(self.kernel.diagnose_wf(loop)["verdict"], "unknown")
        self.assertEqual(self.kernel.derive(loop)["wfVerdict"], "unknown")
        check_rule(loop, "unknown")


if __name__ == "__main__":
    unittest.main(verbosity=2)
