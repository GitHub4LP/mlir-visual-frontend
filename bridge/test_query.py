"""End-to-end tests for formally sound Lean 4 `refine` and `connectable` queries.

Every query is executed directly by the machine-checked Lean 4 `essence_cli`
(`Essence/Query.lean`: `checkSchemaRefinement` & `checkPortConnectable`).
"""

from __future__ import annotations

import copy
import unittest

from mlir_ir_bridge import parse_mlir_func
from ods_to_essence import (
    EssenceKernel, ie_const, ie_var, load_upstream_dialects, tc_any, tc_eq_const, tc_int_val, tc_param,
    term_atom, term_int,
)


class BoundaryContractTests(unittest.TestCase):
    kernel = EssenceKernel()

    @staticmethod
    def slot(v):
        return dict(name=v, elemVar=v, rangeVar="r" + v, variadicity="single")

    @staticmethod
    def width(v, expr):
        domain = tc_param("builtin", "int", [tc_int_val(expr), tc_eq_const(term_atom("str", value="signless"))])
        return dict(kind="termSat", var=v, constraint=domain)

    @staticmethod
    def rel(op, lhs, rhs):
        return dict(kind="intRel", cmp=op, lhs=lhs, rhs=rhs)

    def ordered(self, relation="lt", node="n", pins=()):
        i, j = ie_var("i"), ie_var("j")
        core = [self.width("a", i), self.width("b", j), dict(kind="termEq", lhs="out", rhs="a"),
                self.rel("le", ie_const(1), i), self.rel("le", ie_const(1), j)]
        if relation in ("gt", "ge"):
            core.append(self.rel("lt" if relation == "gt" else "le", j, i))
        elif relation != "free":
            core.append(self.rel(relation, i, j))
        op = dict(dialect="ex", name=relation, formula=dict(core=core, opaques=[]),
                  operands=[self.slot("a"), self.slot("b")], results=[self.slot("out")])
        n = dict(id=node, schema=op, operandVals=[["%a"], ["%b"]], resultVals=[["%r"]])
        boundary = dict(operands=[dict(slot=self.slot("p"), vals=["%a"]), dict(slot=self.slot("q"), vals=["%b"])],
                        results=[dict(slot=self.slot("r"), vals=["%r"])], regionKind="graphRegion",
                        inputTypes=[[v, term_int(w)] for v, w in zip(("%a", "%b"), pins)])
        body = dict(kind="graphRegion", id="body", blocks=[dict(id="entry", args=["%a", "%b"], nodes=[n])])
        return dict(dialect="ex", name="composite_" + op["name"], boundary=boundary, body=body)

    def test_order_is_part_of_the_contract(self):
        # Two integer widths stand in exactly one of three orders.
        orders = {"lt": {-1}, "le": {-1, 0}, "eq": {0}, "ne": {-1, 1}, "gt": {1},
                  "ge": {0, 1}, "free": {-1, 0, 1}}
        for a, source in orders.items():
            for b, target in orders.items():
                for node in ("n", "fresh"):
                    with self.subTest(lhs=a, rhs=b, node=node):
                        report = self.kernel.check_rewrite(self.ordered(a), self.ordered(b, node))
                        self.assertEqual(report["valid"], source <= target)
                        self.assertEqual(report["verdict"], "accept" if source <= target else "reject")

    def test_inconsistent_replacement_is_not_committed(self):
        host, a, b = self.ordered(pins=(8, 16)), self.ordered(), self.ordered("gt")
        self.assertFalse(self.kernel.derive(host)["unsat"])
        self.assertTrue(self.kernel.derive(self.ordered("gt", pins=(8, 16)))["unsat"])
        once = self.kernel.apply_rewrite(host, a, b, block_idx=0, start_idx=0, end_idx=1,
                                         operand_vals=["%a", "%b"], result_vals=["%r"])
        self.assertFalse(once["applied"])
        self.assertIsNone(once["rewrittenHost"])
        loop = self.kernel.greedy_rewrite(host, [dict(name="flip", lhs=a, rhs=b)], enable_dce=False)
        self.assertEqual(loop["stepsApplied"], 0)
        self.assertFalse(self.kernel.derive(loop["host"])["unsat"])

    def test_symbolic_reuse_preserves_width_order_and_opaque_arguments(self):
        body = self.ordered()
        caller = self.ordered(node="call")
        caller["body"]["blocks"][0]["nodes"][0]["schema"] = self.kernel.derive(body)["schema"]
        report = self.kernel.inline(caller, [(body, [])], None)
        self.assertEqual(report["pathVerdict"], "accept")
        self.assertTrue(report["forward"]["valid"] and report["reverse"]["valid"])

        def declared(node, dep):
            g = self.ordered(node=node)
            g["body"]["blocks"][0]["nodes"][0]["schema"]["formula"]["opaques"] = [
                dict(id="example.predicate", termDeps=[], intDeps=[ie_var(dep)], rangeDeps=[])
            ]
            return self.kernel.derive(g)["schema"]

        original = declared("n", "i")
        self.assertEqual(self.kernel.refine(original, declared("fresh", "i"))["verdict"], "accept")
        self.assertEqual(self.kernel.refine(original, declared("fresh", "j"))["verdict"], "unknown")

    def test_unproved_rule_and_specialized_window(self):
        def restricted(pins):
            g = self.ordered(pins=pins)
            op = g["body"]["blocks"][0]["nodes"][0]["schema"]
            op["name"] = "restricted"
            op["formula"]["core"].append(self.rel("ne", ie_var("i"), ie_const(8)))
            return g

        site = dict(block_idx=0, start_idx=0, end_idx=1, operand_vals=["%a", "%b"], result_vals=["%r"])
        general = self.ordered()
        unknown = self.kernel.apply_rewrite(general, general, restricted(()), **site)
        self.assertFalse(unknown["applied"])
        self.assertEqual(unknown["pathVerdict"], "unknown")

        lhs, rhs = self.ordered(pins=(9, 16)), restricted((9, 16))
        self.assertEqual(self.kernel.check_rewrite(lhs, rhs)["verdict"], "accept")
        self.assertEqual(self.kernel.check_rewrite(self.ordered(pins=(8, 16)), restricted((8, 16)))["verdict"],
                         "reject")
        for pins, expected in [((), False), ((8, 16), False), ((9, 16), True)]:
            host = self.ordered(pins=pins)
            once = self.kernel.apply_rewrite(host, lhs, rhs, **site)
            greedy = self.kernel.greedy_rewrite(host, [dict(name="specialized", lhs=lhs, rhs=rhs)], enable_dce=False)
            self.assertEqual(once["applied"], expected)
            self.assertEqual(greedy["stepsApplied"], int(expected))
        wrong = {**site, "operand_vals": ["%b", "%a"]}
        self.assertFalse(self.kernel.apply_rewrite(lhs, lhs, rhs, **wrong)["applied"])

    def test_unresolved_wiring_is_not_a_model(self):
        w = ie_var("w")
        square = self.rel("eq", dict(kind="mul", lhs=w, rhs=w), ie_const(2))
        src = dict(dialect="ex", name="source", formula=dict(core=[self.width("v", w), square], opaques=[]),
                   results=[self.slot("v")])
        dst = dict(dialect="ex", name="sink", operands=[self.slot("v")])
        rep = self.kernel.connectable(src, 0, dst, 0)
        self.assertFalse(rep["hasOpaques"])
        self.assertNotEqual(rep["verdict"], "accept")

    def test_connectability_needs_a_model(self):
        k = ie_var("k")
        scaled = dict(kind="mul", lhs=ie_const(2), rhs=k)
        odd = dict(kind="add", lhs=scaled, rhs=ie_const(1))

        def port(expr, side):
            core = [self.width("v", ie_var("w")), self.rel("le", ie_const(1), k),
                    self.rel("eq", ie_var("w"), expr)]
            return dict(dialect="ex", name=side, formula=dict(core=core, opaques=[]), **{side: [self.slot("v")]})

        for expr in (scaled, odd):
            a = port(expr, "results")
            self.assertEqual(self.kernel.connectable(a, 0, port(expr, "operands"), 0)["verdict"], "accept")
            b = port(odd if expr == scaled else scaled, "operands")
            self.assertEqual(self.kernel.connectable(a, 0, b, 0)["verdict"], "reject")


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

    def test_shared_integer_witness_across_ports(self) -> None:
        def schema(a, b):
            def domain(slot, width):
                if isinstance(width, int):
                    tc = tc_eq_const(term_int(width))
                else:
                    tc = tc_param("builtin", "int", [tc_int_val(ie_var(width)), tc_any()])
                return {"kind": "termSat", "var": slot["elemVar"], "constraint": tc}

            sc = self.schemas["arith.extsi"]
            core = [domain(sc["operands"][0], a), domain(sc["results"][0], b)]
            return {**sc, "formula": {"core": core, "opaques": []}}

        shared = schema("w", "w")
        for a, b in [(8, 8), (8, 16), ("a", "a"), ("a", "b"), ("w", "b")]:
            with self.subTest(a=a, b=b):
                rep = self.kernel.refine(schema(a, b), shared)
                self.assertEqual(rep["refines"], a == b)
                self.assertTrue(self.kernel.refine(schema(a, b), schema("x", "y"))["refines"])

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

        # Seeing a native answer once leaves the mapping conditional. For
        # this isolated verifier test supply that exact plan as a local law.
        check("unknown", True)
        provider = branch["schema"]
        routing = provider["mechanisms"]["flow"]["routing"]
        self.assertTrue(routing["observed"]["plan"]["edges"])
        provider["mechanisms"]["flow"]["routing"] = dict(declared=routing["observed"])
        comp["boundary"]["environment"]["declarations"] = [provider]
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
