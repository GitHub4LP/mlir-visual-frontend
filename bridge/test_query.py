"""End-to-end tests for formally sound Lean 4 `refine` and `connectable` queries.

Every query is executed directly by the machine-checked Lean 4 `essence_cli`
(`Essence/Query.lean`: `checkSchemaRefinement` & `checkPortConnectable`).
"""

from __future__ import annotations

import copy
import unittest

from mlir_ir_bridge import parse_mlir_func
from ods_to_essence import EssenceKernel, load_upstream_dialects


class QueryEndToEndTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.schemas = load_upstream_dialects(
            ("builtin", "arith", "tensor", "scf", "memref", "func", "linalg")
        )
        cls.kernel = EssenceKernel()

    def test_01_connectable_int_to_int_and_reject_int_to_float(self) -> None:
        """arith.addi -> arith.muli is connectable; arith.addi -> arith.addf is NOT."""
        addi = self.schemas["arith.addi"]
        muli = self.schemas["arith.muli"]
        addf = self.schemas["arith.addf"]

        ok = self.kernel.connectable(addi, 0, muli, 0)
        self.assertTrue(ok["connectable"], f"Expected arith.addi -> arith.muli connectable: {ok}")

        bad = self.kernel.connectable(addi, 0, addf, 0)
        self.assertFalse(bad["connectable"], f"Expected arith.addi -> arith.addf rejected: {bad}")

    def test_02_connectable_memref_alloc_to_load_vs_addi(self) -> None:
        """memref.alloc -> memref.load(0) is connectable; memref.alloc -> arith.addi(0) is NOT."""
        alloc = self.schemas["memref.alloc"]
        load = self.schemas["memref.load"]
        addi = self.schemas["arith.addi"]

        ok = self.kernel.connectable(alloc, 0, load, 0)
        self.assertTrue(ok["connectable"], f"Expected memref.alloc -> memref.load connectable: {ok}")

        bad = self.kernel.connectable(alloc, 0, addi, 0)
        self.assertFalse(bad["connectable"], f"Expected memref.alloc -> arith.addi rejected: {bad}")

    def test_03_refine_reflexive_and_false_pure_rejected(self) -> None:
        """A derived schema refines itself, but falsely claiming Pure on arith.divsi fails."""
        mlir_text = """
        module {
          func.func @div_pipe(%a: i32, %b: i32) -> i32 {
            %q = arith.divsi %a, %b : i32
            return %q : i32
          }
        }
        """
        comp, _ = parse_mlir_func(mlir_text, self.schemas)
        derived = self.kernel.derive(comp)["schema"]

        # Reflexive: derived refines itself
        self_rep = self.kernel.refine(derived, derived)
        self.assertTrue(self_rep["refines"], f"Reflexive refinement failed: {self_rep}")
        self.assertEqual(self_rep["violations"], [])

        # False Pure claim: arith.divsi is conditionally speculatable, NOT always speculatable!
        claimed_pure = copy.deepcopy(derived)
        claimed_pure["mechanisms"]["effect"]["speculatability"] = "always"
        bad_rep = self.kernel.refine(claimed_pure, derived)
        self.assertFalse(bad_rep["refines"], "Falsely claiming Pure on arith.divsi must fail")
        dims = {v["dimension"] for v in bad_rep["violations"]}
        self.assertIn("speculatability", dims)

    def test_04_refine_false_no_memory_effect_on_linalg_generic_rejected(self) -> None:
        """Falsely claiming NoMemoryEffect on linalg.generic (unknown effects) must fail."""
        generic = self.schemas["linalg.generic"]
        claimed_no_mem = copy.deepcopy(generic)
        claimed_no_mem["mechanisms"]["effect"]["effects"] = {"kind": "known", "effects": []}
        rep = self.kernel.refine(claimed_no_mem, generic)
        self.assertFalse(rep["refines"], "Claiming NoMemoryEffect on unknown-effect linalg.generic must fail")
        dims = {v["dimension"] for v in rep["violations"]}
        self.assertIn("effect", dims)

    def test_05_refine_false_isolated_from_above_rejected(self) -> None:
        """Falsely claiming IsolatedFromAbove on a composite with free external captures must fail."""
        mlir_text = """
        module {
          func.func @pure_add(%a: i32, %b: i32) -> i32 {
            %s = arith.addi %a, %b : i32
            return %s : i32
          }
        }
        """
        comp, _ = parse_mlir_func(mlir_text, self.schemas)
        derived = self.kernel.derive(comp)["schema"]
        # Simulate an actual composite that is NOT IsolatedFromAbove
        non_iso = copy.deepcopy(derived)
        non_iso["mechanisms"]["placement"]["isolatedFromAbove"] = False
        claimed_iso = copy.deepcopy(derived)
        claimed_iso["mechanisms"]["placement"]["isolatedFromAbove"] = True

        rep = self.kernel.refine(claimed_iso, non_iso)
        self.assertFalse(rep["refines"])
        dims = {v["dimension"] for v in rep["violations"]}
        self.assertIn("placement", dims)

    def test_06_refine_omitted_cross_port_equality_rejected(self) -> None:
        """User schema omitting a required cross-port type equality (arg0 == res0) must fail."""
        mlir_text = """
        module {
          func.func @add_id(%a: i32, %b: i32) -> i32 {
            %s = arith.addi %a, %b : i32
            return %s : i32
          }
        }
        """
        comp, _ = parse_mlir_func(mlir_text, self.schemas)
        derived = self.kernel.derive(comp)["schema"]

        # Strip all termEq constraints and SameOperandsAndResultType from user schema
        # while keeping identical per-port domains!
        weaker = copy.deepcopy(derived)
        weaker["mechanisms"]["algebraic"]["sameOperandsAndResultType"] = False
        weaker["mechanisms"]["algebraic"]["inferableResultSlots"] = []
        weaker["formula"]["core"] = [
            c for c in weaker["formula"]["core"] if c.get("kind") != "termEq"
        ]
        rep = self.kernel.refine(weaker, derived)
        self.assertFalse(rep["refines"], "Omitting cross-port equality must fail refinement")
        dims = {v["dimension"] for v in rep["violations"]}
        self.assertIn("relations", dims)

    def test_07_connectable_single_to_variadic_slot(self) -> None:
        """Single result -> variadic operand slot: arith.addf -> memref.load.indices rejected;
        arith.addi -> memref.load.indices accepted with narrowed `index` domain."""
        addf = self.schemas["arith.addf"]
        addi = self.schemas["arith.addi"]
        load = self.schemas["memref.load"]

        # memref.load operand 1 is variadic `indices` (must be `index`)
        bad = self.kernel.connectable(addf, 0, load, 1)
        self.assertFalse(bad["connectable"], f"FloatLike cannot wire into index variadic slot: {bad}")

        ok = self.kernel.connectable(addi, 0, load, 1)
        self.assertTrue(ok["connectable"], f"SignlessIntOrIndexLike can wire into index slot: {ok}")
        # Merged domain must narrow to builtin.index (eqConst or base)!
        dom = ok["mergedDomain"]
        dom_name = dom["term"]["name"] if dom.get("kind") == "eqConst" else dom.get("name")
        self.assertEqual(dom_name, "index")

    def test_08_deep_recursive_wf_diagnostics(self) -> None:
        """Deep recursive L1/Placement/L3/L4/L5 diagnostics pinpoint exact nested violations."""
        # Build a composite with a nested scf.if whose thenRegion violates:
        # 1) Placement: func.return inside scf.if (HasParent=[func.func])
        # 2) L3 SingleBlock: 2 blocks inside scf.if's single-block thenRegion
        scf_if = self.schemas["scf.if"]
        func_ret = self.schemas["func.return"]
        scf_yield = self.schemas["scf.yield"]

        # Verify ODS resolved C++ class names -> canonical MLIR dialect.op names!
        self.assertEqual(func_ret["mechanisms"]["placement"]["hasParent"], ["func.func"])
        self.assertIn("scf.if", scf_yield["mechanisms"]["placement"]["hasParent"])

        bad_comp = {
            "dialect": "user",
            "name": "bad_nested",
            "boundary": {
                "operands": [{
                    "slot": {"name": "c", "variadicity": "single", "rangeVar": "c_r", "elemVar": "c"},
                    "vals": ["%c"],
                }],
                "results": [],
                "regionKind": "graphRegion",
            },
            "body": {
                "id": "top",
                "kind": "graphRegion",
                "blocks": [{
                    "id": "bb0",
                    "args": [],
                    "nodes": [{
                        "id": "nested_if",
                        "schema": scf_if,
                        "operandVals": [["%c"]],
                        "resultVals": [[]],
                        "regions": [
                            {
                                "id": "then_reg",
                                "kind": "ssaCFG",
                                "blocks": [
                                    {
                                        "id": "then_bb0",
                                        "args": [],
                                        "nodes": [{
                                            "id": "illegal_ret",
                                            "schema": func_ret,
                                            "operandVals": [[]],
                                            "resultVals": [],
                                        }],
                                    },
                                    {
                                        "id": "then_bb1",
                                        "args": [],
                                        "nodes": [{
                                            "id": "extra_yield",
                                            "schema": scf_yield,
                                            "operandVals": [[]],
                                            "resultVals": [],
                                        }],
                                    },
                                ],
                            },
                            {
                                "id": "else_reg",
                                "kind": "ssaCFG",
                                "blocks": [{
                                    "id": "else_bb0",
                                    "args": [],
                                    "nodes": [{
                                        "id": "ok_yield",
                                        "schema": scf_yield,
                                        "operandVals": [[]],
                                        "resultVals": [],
                                    }],
                                }],
                            },
                        ],
                    }],
                }],
            },
        }
        rep = self.kernel.diagnose_wf(bad_comp)
        self.assertFalse(rep["wellFormed"])
        self.assertEqual(rep["verdict"], "reject")
        laws = {(d["law"], d["nodeId"]) for d in rep["diagnostics"]}
        self.assertIn(("Placement", "illegal_ret"), laws)
        self.assertIn(("L3", "nested_if"), laws)

    def test_09_three_valued_wf_verdict(self) -> None:
        src = """
        module {
          func.func @nested(%c: i1, %a: i32) -> i32 {
            %v = scf.if %c -> (i32) {
              %b = arith.addi %a, %a : i32
              scf.yield %b : i32
            } else { scf.yield %a : i32 }
            return %v : i32
          }
        }
        """
        # Isolate the predicate under test without mutating shared ODS schemas.
        schemas = {name: copy.deepcopy(self.schemas[name]) for name in
                   ("func.func", "func.return", "scf.if", "scf.yield", "arith.addi")}
        for schema in schemas.values():
            schema["formula"]["opaques"] = []
        comp, _ = parse_mlir_func(src, schemas)
        branch = comp["body"]["blocks"][0]["nodes"][0]
        add = branch["regions"][0]["blocks"][0]["nodes"][0]

        def check(expected: str, well_formed: bool) -> None:
            rep = self.kernel.diagnose_wf(comp)
            derived = self.kernel.derive(comp)
            self.assertEqual(rep["verdict"], expected)
            self.assertEqual(rep["wellFormed"], well_formed)
            self.assertEqual(bool(rep["diagnostics"]), not well_formed)
            self.assertEqual(derived["wfVerdict"], expected)
            self.assertEqual(derived["wellFormed"], well_formed)
            self.assertEqual(derived["wfDiagnostics"], rep["diagnostics"])

        check("accept", True)
        add["schema"]["formula"]["opaques"] = [
            {"id": "custom", "termDeps": [], "intDeps": [], "rangeDeps": []}
        ]
        check("unknown", True)
        self.assertEqual(self.kernel.check_rewrite(comp, comp)["verdict"], "unknown")
        add["operandVals"][0] = ["%undef"]
        check("reject", False)

    def test_07_three_valued_verdict_connectability_and_refinement(self) -> None:
        """Three-valued `verdict` (`accept` / `reject` / `unknown`) on
        `checkPortConnectable` and `checkSchemaRefinement` distinguishes
        definite rejection, definite acceptance, and opaque-boundary unknown."""
        # (a) Connectability: definite reject (int -> float)
        r_rej = self.kernel.connectable(
            self.schemas["arith.addi"], 0, self.schemas["arith.addf"], 0
        )
        self.assertFalse(r_rej["connectable"])
        self.assertEqual(r_rej["verdict"], "reject")

        # (b) Connectability: definite accept (zero opaques, clean integer schemas)
        s_int_a = dict(self.schemas["arith.addi"])
        s_int_a["formula"] = {"core": self.schemas["arith.addi"]["formula"]["core"], "opaques": []}
        s_int_b = dict(self.schemas["arith.muli"])
        s_int_b["formula"] = {"core": self.schemas["arith.muli"]["formula"]["core"], "opaques": []}
        r_acc = self.kernel.connectable(s_int_a, 0, s_int_b, 0)
        self.assertTrue(r_acc["connectable"])
        self.assertFalse(r_acc["hasOpaques"])
        self.assertEqual(r_acc["verdict"], "accept")

        # (c) Connectability: unknown when core-compatible but OpaquePred remains
        r_unk = self.kernel.connectable(
            self.schemas["arith.addi"], 0, self.schemas["arith.muli"], 0
        )
        self.assertTrue(r_unk["connectable"])
        if r_unk["hasOpaques"]:
            self.assertEqual(r_unk["verdict"], "unknown")
        else:
            self.assertEqual(r_unk["verdict"], "accept")

        # (d) Schema refinement: unaccounted OpaquePred in derived yields `unknown`
        derived_with_opq = dict(s_int_a)
        derived_with_opq["formula"] = {
            "core": s_int_a["formula"]["core"],
            "opaques": [{"id": "ods.cpp_verifier:custom", "termDeps": [], "intDeps": [], "rangeDeps": []}],
        }
        ref_unk = self.kernel.refine(s_int_a, derived_with_opq)
        self.assertTrue(ref_unk["refines"])
        self.assertEqual(ref_unk["verdict"], "unknown")
        ref_acc = self.kernel.refine(derived_with_opq, derived_with_opq)
        self.assertTrue(ref_acc["refines"])
        self.assertEqual(ref_acc["verdict"], "accept")


if __name__ == "__main__":
    unittest.main()
