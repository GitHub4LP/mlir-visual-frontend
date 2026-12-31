"""End-to-end integration sanity tests for the thin eudsl-tblgen -> Lean 4 Essence bridge.

These tests verify:
  1. Generic mechanism translation of real upstream LLVM `.td` dialects
     (`builtin`, `arith`, `tensor`, `scf`, `memref`, `func`) into Essence JSON
     and lossless ingestion by the Lean 4 `essence_cli` binary.
  2. End-to-end principal-signature derivation & 7-family mechanism synthesis by
     the formally proved Lean 4 kernel (`deriveComposite`) directly on graphs
     built from real ODS-imported op schemas (zero hand-written schemas).
"""

from __future__ import annotations

import unittest
from typing import Any, Dict, List

from ods_to_essence import (
    EssenceKernel,
    load_upstream_dialects,
    term_atom,
)


def _port_slot(name: str, variadicity: str = "single") -> Dict[str, Any]:
    return {
        "name": name,
        "variadicity": variadicity,
        "rangeVar": f"ext_r:{name}",
        "elemVar": f"ext:{name}" if variadicity == "single" else None,
    }


def _has_eq(eqs: List[Dict[str, str]], a: str, b: str) -> bool:
    return any(
        (e["lhs"] == a and e["rhs"] == b) or (e["lhs"] == b and e["rhs"] == a)
        for e in eqs
    )


class TestOdsToEssenceBridge(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.schemas = load_upstream_dialects()
        cls.kernel = EssenceKernel()

    def test_01_upstream_dialects_lossless_ingestion(self) -> None:
        """All 6 real upstream MLIR dialects decode losslessly into Lean 4 Essence."""
        self.assertGreaterEqual(len(self.schemas), 100)
        summary = self.kernel.inspect_schemas(list(self.schemas.values()))
        self.assertEqual(summary["totalSchemas"], len(self.schemas))
        self.assertGreater(summary["pure"], 20)
        self.assertGreater(summary["explicitMemoryEffects"], 5)
        self.assertGreater(summary["recursiveMemoryEffects"], 3)
        self.assertGreater(summary["isolatedFromAbove"], 1)
        self.assertGreater(summary["symbolTables"], 0)
        self.assertGreater(summary["symbolUsers"], 0)
        self.assertGreater(summary["aliasingOps"], 0)
        self.assertGreater(summary["withOpaqueVerifier"], 10)

        # Spot-check generic mechanism mapping (one representative per family)
        addi = self.schemas["arith.addi"]
        self.assertEqual(addi["mechanisms"]["effect"]["effects"], {"kind": "known", "effects": []})
        self.assertEqual(addi["mechanisms"]["effect"]["speculatability"], "always")
        alg = addi["mechanisms"]["algebraic"]
        self.assertIn("mlir::OpTrait::SameOperandsAndResultType", alg["declaredRelations"])
        self.assertFalse(alg["sameOperandsAndResultType"])
        self.assertTrue(addi["mechanisms"]["algebraic"]["commutative"])

        divsi = self.schemas["arith.divsi"]
        self.assertEqual(divsi["mechanisms"]["effect"]["effects"], {"kind": "known", "effects": []})
        self.assertEqual(divsi["mechanisms"]["effect"]["speculatability"], "conditional")

        alloc = self.schemas["memref.alloc"]
        alloc_effs = alloc["mechanisms"]["effect"]["effects"]["effects"]
        self.assertTrue(any(e["kind"] == "alloc" and e["target"] == {"kind": "resultSlot", "index": 0} for e in alloc_effs))

        load = self.schemas["memref.load"]
        load_effs = load["mechanisms"]["effect"]["effects"]["effects"]
        self.assertTrue(any(e["kind"] == "read" and e["target"] == {"kind": "operandSlot", "index": 0} for e in load_effs))

        store = self.schemas["memref.store"]
        store_effs = store["mechanisms"]["effect"]["effects"]["effects"]
        self.assertTrue(any(e["kind"] == "write" and e["target"] == {"kind": "operandSlot", "index": 1} for e in store_effs))

        # ODS declares a view but does not identify the returned source position.
        # The instance test checks the precise edge against the native method.
        subview = self.schemas["memref.subview"]
        self.assertCountEqual(subview["mechanisms"]["effect"]["aliasing"],
                              [dict(resultSlot=0, operandSlot=i) for i in range(len(subview["operands"]))])

        scf_if = self.schemas["scf.if"]
        self.assertTrue(scf_if["mechanisms"]["effect"]["recursiveMemoryEffects"])
        self.assertEqual(scf_if["mechanisms"]["effect"]["speculatability"], "recursive")

        mod = self.schemas["builtin.module"]
        self.assertTrue(mod["mechanisms"]["symbol"]["isSymbolTable"])
        self.assertTrue(mod["mechanisms"]["placement"]["isolatedFromAbove"])
        self.assertEqual(mod["regions"][0]["kind"], "graphRegion")

        call = self.schemas["func.call"]
        self.assertTrue(any(u["propVar"] == "callee" for u in call["mechanisms"]["symbol"]["symbolUses"]))

    def test_02_real_ods_arith_polymorphic_composition(self) -> None:
        """Lean 4 derives polymorphic signature, purity and an inferred result from real ODS arith ops."""
        comp = {
            "dialect": "user",
            "name": "add_mul_ods",
            "boundary": {
                "operands": [
                    {"slot": _port_slot("a"), "vals": ["%a"]},
                    {"slot": _port_slot("b"), "vals": ["%b"]},
                    {"slot": _port_slot("c"), "vals": ["%c"]},
                ],
                "results": [
                    {"slot": _port_slot("z"), "vals": ["%z"]},
                ],
            },
            "body": {
                "id": "r0",
                "kind": "ssaCFG",
                "blocks": [{
                    "id": "bb0",
                    "args": ["%a", "%b", "%c"],
                    "nodes": [
                        {
                            "id": "n_add",
                            "schema": self.schemas["arith.addi"],
                            "operandVals": [["%a"], ["%b"]],
                            "resultVals": [["%t"]],
                        },
                        {
                            "id": "n_mul",
                            "schema": self.schemas["arith.muli"],
                            "operandVals": [["%t"], ["%c"]],
                            "resultVals": [["%z"]],
                        },
                        {
                            "id": "n_ret",
                            "schema": self.schemas["func.return"],
                            "operandVals": [["%z"]],
                            "resultVals": [],
                        },
                    ],
                }],
            },
        }
        res = self.kernel.derive(comp)
        self.assertFalse(res["unsat"])
        self.assertTrue(res["wellFormed"])
        eqs = res["interPortEqs"]
        self.assertFalse(_has_eq(eqs, "ext:a", "ext:b"))
        self.assertFalse(_has_eq(eqs, "ext:a", "ext:c"))
        self.assertTrue(_has_eq(eqs, "ext:a", "ext:z"))
        mech = res["schema"]["mechanisms"]
        self.assertTrue(mech["placement"]["isolatedFromAbove"])
        self.assertTrue(mech["effect"]["isPure"])
        self.assertFalse(mech["algebraic"]["sameOperandsAndResultType"])
        self.assertEqual(mech["algebraic"]["inferableResultSlots"], [0])

    def test_03_real_ods_memref_local_alloc_vs_subview_escape(self) -> None:
        """Lean 4 eliminates non-escaping local alloc+store+load and preserves TypesMatchWith eq;
        aliasing via real ODS memref.subview conserves the Alloc effect."""
        # (a) Local scratchpad: alloc -> store %v -> load %out (buf does NOT escape)
        comp_local = {
            "dialect": "user",
            "name": "scratch_roundtrip_ods",
            "boundary": {
                "operands": [{"slot": _port_slot("v"), "vals": ["%v"]}],
                "results": [{"slot": _port_slot("out"), "vals": ["%out"]}],
            },
            "body": {
                "id": "r0",
                "kind": "ssaCFG",
                "blocks": [{
                    "id": "bb0",
                    "args": ["%v"],
                    "nodes": [
                        {
                            "id": "n_alloc",
                            "schema": self.schemas["memref.alloc"],
                            "operandVals": [[], []],
                            "resultVals": [["%buf"]],
                        },
                        {
                            "id": "n_store",
                            "schema": self.schemas["memref.store"],
                            "operandVals": [["%v"], ["%buf"], []],
                            "resultVals": [],
                        },
                        {
                            "id": "n_load",
                            "schema": self.schemas["memref.load"],
                            "operandVals": [["%buf"], []],
                            "resultVals": [["%out"]],
                        },
                        {
                            "id": "n_ret",
                            "schema": self.schemas["func.return"],
                            "operandVals": [["%out"]],
                            "resultVals": [],
                        },
                    ],
                }],
            },
        }
        res_local = self.kernel.derive(comp_local)
        self.assertFalse(res_local["unsat"])
        self.assertTrue(res_local["wellFormed"])
        self.assertEqual(res_local["localAllocs"], ["%buf"])
        self.assertNotIn("%buf", res_local["escapingVals"])
        # All local Alloc/Write/Read effects eliminated -> NoMemoryEffect!
        self.assertEqual(
            res_local["schema"]["mechanisms"]["effect"]["effects"],
            {"kind": "known", "effects": []},
        )
        # Real ODS TypesMatchWith on memref.store & memref.load unifies %v == %out!
        self.assertTrue(_has_eq(res_local["interPortEqs"], "ext:v", "ext:out"))
        self.assertTrue(res_local["schema"]["mechanisms"]["algebraic"]["sameOperandsAndResultType"])

        # (b) Escaping via real ODS memref.subview (ViewLikeOpInterface aliasing!)
        comp_escape = {
            "dialect": "user",
            "name": "subview_escape_ods",
            "boundary": {
                "operands": [],
                "results": [{"slot": _port_slot("view"), "vals": ["%view"]}],
            },
            "body": {
                "id": "r0",
                "kind": "ssaCFG",
                "blocks": [{
                    "id": "bb0",
                    "args": [],
                    "nodes": [
                        {
                            "id": "n_alloc",
                            "schema": self.schemas["memref.alloc"],
                            "operandVals": [[], []],
                            "resultVals": [["%buf"]],
                        },
                        {
                            "id": "n_view",
                            "schema": self.schemas["memref.subview"],
                            "operandVals": [["%buf"], [], [], []],
                            "resultVals": [["%view"]],
                        },
                        {
                            "id": "n_ret",
                            "schema": self.schemas["func.return"],
                            "operandVals": [["%view"]],
                            "resultVals": [],
                        },
                    ],
                }],
            },
        }
        res_escape = self.kernel.derive(comp_escape)
        self.assertFalse(res_escape["unsat"])
        self.assertTrue(res_escape["wellFormed"])
        self.assertIn("%buf", res_escape["localAllocs"])
        self.assertIn("%buf", res_escape["escapingVals"])
        effs = res_escape["schema"]["mechanisms"]["effect"]["effects"]
        self.assertEqual(effs["kind"], "known")
        self.assertTrue(any(e["kind"] == "alloc" for e in effs["effects"]))

    def test_04_real_ods_symbol_scoping_open_vs_module(self) -> None:
        """Real ODS func.call bubbles unresolved @helper in an open composite,
        and resolves cleanly inside a real ODS builtin.module + func.func SymbolTable."""
        call_node = {
            "id": "n_call",
            "schema": self.schemas["func.call"],
            "operandVals": [["%x"]],
            "resultVals": [["%y"]],
            "propTerms": [{"name": "callee", "term": term_atom("symRef", path=["helper"])}],
        }
        ret_y = {
            "id": "n_ret",
            "schema": self.schemas["func.return"],
            "operandVals": [["%y"]],
            "resultVals": [],
        }
        comp_open = {
            "dialect": "user",
            "name": "open_call_ods",
            "boundary": {
                "operands": [{"slot": _port_slot("x"), "vals": ["%x"]}],
                "results": [{"slot": _port_slot("y"), "vals": ["%y"]}],
            },
            "body": {
                "id": "r0",
                "kind": "ssaCFG",
                "blocks": [{"id": "bb0", "args": ["%x"], "nodes": [call_node, ret_y]}],
            },
        }
        res_open = self.kernel.derive(comp_open)
        self.assertFalse(res_open["unsat"])
        self.assertTrue(res_open["wellFormed"])
        sym_uses_open = res_open["schema"]["mechanisms"]["symbol"]["symbolUses"]
        self.assertTrue(any(u["symName"] == ["helper"] for u in sym_uses_open))

        # Now place @helper def + call inside a real ODS builtin.module SymbolTable
        helper_def = {
            "id": "n_helper",
            "schema": self.schemas["func.func"],
            "operandVals": [],
            "resultVals": [],
            "propTerms": [
                {"name": "sym_name", "term": term_atom("str", value="helper")},
                {"name": "sym_visibility", "term": term_atom("str", value="private")},
            ],
            "regions": [{"id": "r_helper", "kind": "ssaCFG", "blocks": []}],
        }
        comp_mod = {
            "dialect": "user",
            "name": "closed_module_ods",
            "boundary": {
                "operands": [{"slot": _port_slot("x"), "vals": ["%x"]}],
                "results": [{"slot": _port_slot("y"), "vals": ["%y"]}],
                "isSymbolTable": True,
                "regionKind": "graphRegion",
            },
            "body": {
                "id": "r_mod",
                "kind": "graphRegion",
                "blocks": [{"id": "bb0", "args": ["%x"], "nodes": [helper_def, call_node]}],
            },
        }
        res_mod = self.kernel.derive(comp_mod)
        self.assertFalse(res_mod["unsat"])
        self.assertEqual(res_mod["schema"]["mechanisms"]["symbol"]["symbolUses"], [])

    def test_05_real_ods_type_contradiction_unsat(self) -> None:
        """Wiring real ODS arith.addi (SignlessIntegerOrIndexLike) into arith.addf (FloatLike)
        is proved unsatisfiable by the Lean 4 kernel."""
        comp_bad = {
            "dialect": "user",
            "name": "int_to_float_mismatch_ods",
            "boundary": {
                "operands": [
                    {"slot": _port_slot("a"), "vals": ["%a"]},
                    {"slot": _port_slot("b"), "vals": ["%b"]},
                    {"slot": _port_slot("c"), "vals": ["%c"]},
                ],
                "results": [{"slot": _port_slot("z"), "vals": ["%z"]}],
            },
            "body": {
                "id": "r0",
                "kind": "ssaCFG",
                "blocks": [{
                    "id": "bb0",
                    "args": ["%a", "%b", "%c"],
                    "nodes": [
                        {
                            "id": "n_addi",
                            "schema": self.schemas["arith.addi"],
                            "operandVals": [["%a"], ["%b"]],
                            "resultVals": [["%t"]],
                        },
                        {
                            "id": "n_addf",
                            "schema": self.schemas["arith.addf"],
                            "operandVals": [["%t"], ["%c"]],
                            "resultVals": [["%z"]],
                        },
                    ],
                }],
            },
        }
        res_bad = self.kernel.derive(comp_bad)
        self.assertTrue(res_bad["unsat"])

    def test_06_real_ods_scf_if_recursive_effects_and_speculatability(self) -> None:
        """Real ODS scf.if resolves RecursiveMemoryEffects + RecursivelySpeculatable:
        pure body (arith.addi) -> Pure; conditionally-speculatable body (arith.divsi) ->
        NoMemoryEffect & conditional & !Pure."""
        def make_if_comp(op_name: str) -> Dict[str, Any]:
            return {
                "dialect": "user",
                "name": f"if_{op_name.replace('.', '_')}",
                "boundary": {
                    "operands": [
                        {"slot": _port_slot("cond"), "vals": ["%cond"]},
                        {"slot": _port_slot("a"), "vals": ["%a"]},
                        {"slot": _port_slot("b"), "vals": ["%b"]},
                    ],
                    "results": [{"slot": _port_slot("out"), "vals": ["%out"]}],
                },
                "body": {
                    "id": "r_top",
                    "kind": "ssaCFG",
                    "blocks": [{
                        "id": "bb0",
                        "args": ["%cond", "%a", "%b"],
                        "nodes": [
                            {
                                "id": "n_if",
                                "schema": self.schemas["scf.if"],
                                "operandVals": [["%cond"]],
                                "resultVals": [["%out"]],
                                "regions": [
                                    {
                                        "id": "r_then",
                                        "kind": "ssaCFG",
                                        "blocks": [{
                                            "id": "bb_then",
                                            "args": [],
                                            "nodes": [
                                                {
                                                    "id": "n_op",
                                                    "schema": self.schemas[op_name],
                                                    "operandVals": [["%a"], ["%b"]],
                                                    "resultVals": [["%t"]],
                                                },
                                                {
                                                    "id": "n_y1",
                                                    "schema": self.schemas["scf.yield"],
                                                    "operandVals": [["%t"]],
                                                    "resultVals": [],
                                                },
                                            ],
                                        }],
                                    },
                                    {
                                        "id": "r_else",
                                        "kind": "ssaCFG",
                                        "blocks": [{
                                            "id": "bb_else",
                                            "args": [],
                                            "nodes": [
                                                {
                                                    "id": "n_y2",
                                                    "schema": self.schemas["scf.yield"],
                                                    "operandVals": [["%a"]],
                                                    "resultVals": [],
                                                },
                                            ],
                                        }],
                                    },
                                ],
                            },
                            {
                                "id": "n_ret",
                                "schema": self.schemas["func.return"],
                                "operandVals": [["%out"]],
                                "resultVals": [],
                            },
                        ],
                    }],
                },
            }

        res_pure = self.kernel.derive(make_if_comp("arith.addi"))
        self.assertFalse(res_pure["unsat"])
        self.assertTrue(res_pure["wellFormed"])
        eff_pure = res_pure["schema"]["mechanisms"]["effect"]
        self.assertEqual(eff_pure["effects"], {"kind": "known", "effects": []})
        self.assertEqual(eff_pure["speculatability"], "always")
        self.assertTrue(eff_pure["isPure"])
        self.assertTrue(_has_eq(res_pure["interPortEqs"], "ext:a", "ext:out"))

        res_div = self.kernel.derive(make_if_comp("arith.divsi"))
        self.assertFalse(res_div["unsat"])
        self.assertTrue(res_div["wellFormed"])
        eff_div = res_div["schema"]["mechanisms"]["effect"]
        self.assertEqual(eff_div["effects"], {"kind": "known", "effects": []})
        self.assertEqual(eff_div["speculatability"], "conditional")
        self.assertFalse(eff_div["isPure"])

    def test_07_all_25_high_level_upstream_dialects_and_direct_td_loading(self) -> None:
        """All 25 high/mid-level upstream MLIR dialects (strictly above LLVM) decode
        losslessly into Lean 4 Essence, and direct `.td` path loading works with zero code changes."""
        from ods_to_essence import HIGH_LEVEL_UPSTREAM_DIALECTS, default_mlir_include_dir

        schemas25 = load_upstream_dialects(HIGH_LEVEL_UPSTREAM_DIALECTS)
        # LLVM 22 wheels omit build-generated Linalg yamlgen ops (~596 ops); LLVM 21 ships ~687 ops
        self.assertGreaterEqual(len(schemas25), 550)
        summary = self.kernel.inspect_schemas(list(schemas25.values()))
        self.assertEqual(summary["totalSchemas"], len(schemas25))
        self.assertGreaterEqual(summary["pure"], 300)
        native = [s["mechanisms"]["algebraic"] for s in schemas25.values()]
        self.assertEqual(summary["sameOperandsAndResultType"], sum(m["sameOperandsAndResultType"] for m in native))
        self.assertTrue(any(m["declaredRelations"] for m in native))
        self.assertGreaterEqual(summary["symbolTables"], 3)

        # Spot-check newly ingested high-level dialects
        for op_name in (
            "math.fma",
            "complex.add",
            "index.add",
            "tosa.matmul",
            "bufferization.to_tensor",
            "shape.shape_of",
            "quant.qcast",
            "sparse_tensor.values",
            "ub.poison",
            "ml_program.global",
            "async.execute",
            "pdl.pattern",
            "transform.sequence",
            "irdl.dialect",
            "shard.grid",
        ):
            self.assertIn(op_name, schemas25, f"Missing expected op {op_name}")

        # Direct arbitrary `.td` file path loading (zero shortcut registration needed)
        inc = default_mlir_include_dir()
        direct = load_upstream_dialects([f"{inc}/mlir/Dialect/Math/IR/MathOps.td"])
        self.assertIn("math.fma", direct)

    def test_08_exhaustive_ods_trait_audit_no_silent_drops(self) -> None:
        """Unmodeled verifying ODS traits (e.g. Elementwise, ResultsBroadcastableShape,
        SymbolUserOpInterface) emit explicit `ods.trait:...` OpaquePreds instead of
        being silently dropped, and `::mlir::OpTrait::`-qualified segment traits map cleanly."""
        from ods_to_essence import audit_schema_import, audit_schemas_import

        # arith.addi carries Elementwise (which has verifyElementwise in MLIR C++)
        addi_opqs = [o["id"] for o in self.schemas["arith.addi"]["formula"]["opaques"]]
        self.assertTrue(
            any(oid.startswith("ods.trait:arith.addi:Elementwise") for oid in addi_opqs),
            f"Expected explicit ods.trait for Elementwise, got: {addi_opqs}",
        )
        self.assertEqual(audit_schema_import(self.schemas["arith.addi"])["status"], "opaque_boundary")

        # func.call carries SymbolUserOpInterface::Trait
        call_opqs = [o["id"] for o in self.schemas["func.call"]["formula"]["opaques"]]
        self.assertTrue(
            any("SymbolUserOpInterface::Trait" in oid for oid in call_opqs),
            f"Expected explicit ods.trait for SymbolUserOpInterface, got: {call_opqs}",
        )

        # tosa.add carries ResultsBroadcastableShape
        tosa_schemas = load_upstream_dialects(("tosa",))
        tosa_add_opqs = [o["id"] for o in tosa_schemas["tosa.add"]["formula"]["opaques"]]
        self.assertTrue(
            any("ResultsBroadcastableShape" in oid for oid in tosa_add_opqs),
            f"Expected explicit ods.trait for ResultsBroadcastableShape, got: {tosa_add_opqs}",
        )
        tosa_audit = audit_schemas_import(tosa_schemas)
        self.assertGreater(tosa_audit["opaqueByCategory"].get("ods.trait", 0), 0)

        # Namespaced `::mlir::OpTrait::SameVariadicOperandSize` is normalized and modeled
        self.assertTrue(
            tosa_schemas["tosa.conv2d"]["mechanisms"]["segment"].get("sameVariadicOperandSize"),
            "Expected ::mlir::OpTrait::SameVariadicOperandSize on tosa.conv2d to be modeled",
        )

    def test_09_variadic_result_opaques_and_source_inventory_reconciliation(self) -> None:
        """Check upstream variadic obligations, loss and absent provenance."""
        import copy
        from ods_to_essence import (
            HIGH_LEVEL_UPSTREAM_DIALECTS,
            audit_schema_import,
            audit_schemas_import,
        )

        schemas25 = load_upstream_dialects(HIGH_LEVEL_UPSTREAM_DIALECTS)
        for op_name in ("tosa.cond_if", "tosa.while_loop", "transform.sequence"):
            opqs = [o["id"] for o in schemas25[op_name]["formula"]["opaques"]]
            self.assertTrue(
                any(oid.startswith(f"ods.type:{op_name}.out.") for oid in opqs),
                f"Expected explicit ods.type opaque for variadic result on {op_name}, got: {opqs}",
            )

        st25 = audit_schemas_import(schemas25)
        self.assertEqual(st25["reconciledCount"], st25["totalOps"], st25)
        self.assertEqual(st25["unreconciledCount"], 0, st25)
        self.assertEqual(st25["silentDrops"], 0, st25)

        # Negative test: mutating a schema to drop an `ods.type:` OpaquePred MUST be detected!
        corrupted = copy.deepcopy(schemas25["tosa.cond_if"])
        corrupted["formula"]["opaques"] = [
            o for o in corrupted["formula"]["opaques"] if not o["id"].startswith("ods.type:")
        ]
        corrupted_audit = audit_schema_import(corrupted)
        self.assertTrue(corrupted_audit["reconciled"])
        self.assertGreater(
            corrupted_audit["silentDrops"],
            0,
            f"Expected inventory reconciliation to catch dropped ods.type opaque: {corrupted_audit}",
        )

        # Negative test: hand-crafted schema without `_importInventory` reports `reconciled = False`
        handcrafted = copy.deepcopy(schemas25["arith.addi"])
        handcrafted.pop("_importInventory", None)
        hc_audit = audit_schema_import(handcrafted)
        self.assertFalse(hc_audit["reconciled"])
        self.assertFalse(hc_audit["declarationExact"])

        # Two-axis exactness via Lean 4 kernel (`audit-import`): unrecognized reason fails closed onto `declaration`
        unknown_opq = copy.deepcopy(schemas25["arith.addi"])
        unknown_opq["formula"]["opaques"].append({"id": "unrecognized_kind:x", "args": []})
        u_audit = audit_schema_import(unknown_opq)
        self.assertFalse(u_audit["declarationExact"])
        self.assertNotEqual(u_audit["status"], "exact")

    def test_source_identities_and_native_properties(self):
        from copy import deepcopy
        from pathlib import Path
        from tempfile import TemporaryDirectory
        from unittest.mock import patch
        from ods_to_essence import audit_schema_import, audit_schemas_import

        with TemporaryDirectory() as tmp:
            td = Path(tmp) / "Slots.td"
            td.write_text("""
include "mlir/IR/OpBase.td"
include "mlir/IR/Properties.td"
def Example : Dialect { let name = "example"; }
def Mix : Op<Example, "mix"> {
  let arguments = (ins AnyType:$x, UnitProp:$flag, AnyType:$y, I64Attr:$size, I32Prop:$step);
  let results = (outs AnyType);
  let hasVerifier = 1;
}
""")
            schema = load_upstream_dialects([str(td), str(td)])["example.mix"]
            other = td.with_name("Conflict.td")
            other.write_text(td.read_text().replace("$step", "$stride"))
            with self.assertRaisesRegex(ValueError, "example.mix"):
                load_upstream_dialects([str(td), str(other)])
            with patch("ods_to_essence.et.get_requested_op_definitions", return_value=[]):
                with self.assertRaisesRegex(ValueError, "Mix"):
                    load_upstream_dialects([str(td)])

        self.assertEqual([(p["name"], p["required"]) for p in schema["properties"]],
                         [("flag", False), ("size", True), ("step", True)])
        predicates = schema["formula"]["opaques"]
        flag = next(p for p in predicates if p["id"].startswith("ods.property:") and "default=false" in p["id"])
        self.assertEqual(flag["termDeps"], ["prop:flag"])
        self.assertIn("prop:step", next(p for p in predicates if p["id"].startswith("ods.cpp_verifier:"))["termDeps"])
        intact = audit_schema_import(schema, self.kernel)
        self.assertTrue(intact["declarationExact"], intact)
        self.assertFalse(intact["bodyModeled"])
        miskeyed = audit_schemas_import({"example.other": schema}, self.kernel)
        self.assertEqual(miskeyed["status"], "fallback")
        self.assertEqual(miskeyed["discrepancies"]["example.other"][0]["kind"], "inventory.name")

        for field, mutate in (
            ("slot", lambda s: s.update(operands=[s["operands"][0]] * 2)),
            ("slot", lambda s: s["operands"].reverse()),
            ("slot", lambda s: s["results"][0].update(variadicity="optional")),
            ("slot", lambda s: s["properties"][0].update(required=True)),
            ("binding", lambda s: s["formula"]["opaques"][0].update(termDeps=["prop:step"])),
            ("binding", lambda s: s["formula"]["opaques"].append(predicates[0])),
            ("name", lambda s: s.update(name="other")),
        ):
            damaged = deepcopy(schema)
            mutate(damaged)
            report = audit_schema_import(damaged, self.kernel)
            self.assertEqual(report["status"], "fallback", report)
            self.assertFalse(report["declarationExact"])
            self.assertIn("inventory." + field, [e["kind"] for e in report["declarationReasons"]])


if __name__ == "__main__":
    unittest.main(verbosity=2)
