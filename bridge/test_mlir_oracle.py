"""Bidirectional Differential Oracle: Lean 4 Essence Kernel vs REAL LLVM MLIR C++ Verifier.

Tests all 3 directions of the formal 3-valued soundness contract against live
`mlir.ir.Module.parse` + `Operation.verify()`:

  1. Valid 10-dialect MLIR corpus (builtin, arith, tensor, scf, memref, func,
     cf, affine, linalg, vector):
       MLIR C++ `verify() == True`
         ==> Lean 4 Essence `wellFormed == True` AND `unsat == False`
             (both polymorphic and concrete-type-pinned!).

  2. Invalid IR across every structural & type law (L1 dominance/isolation,
     Placement HasParent, L3 arity/SingleBlock, L4 terminators/CFG args,
     L5 duplicate SymbolTable, type contradictions):
       Lean 4 Essence rejects (`wf == False` or `unsat == True`)
         ==> Real MLIR C++ `verify()` MUST ALSO REJECT (0 false rejections!).

  3. 3-valued honesty boundary (complex C++ dialect verifiers):
       Real MLIR C++ `verify()` rejects
         ==> Lean 4 Essence either rejects (`wf == False` or `unsat == True`)
             OR explicitly retains an argument-bound `OpaquePred` (`unknown`),
             NEVER silently accepting with `opaques == []`!
"""

from __future__ import annotations

import copy
import unittest
from typing import Any, Dict, List, Tuple

from mlir import ir

from mlir_ir_bridge import (
    composite_to_mlir_generic,
    parse_mlir_func,
    parse_mlir_module,
)
from ods_to_essence import (
    EssenceKernel,
    load_upstream_dialects,
    tc_eq_const,
    term_float,
    term_index,
    term_int,
)

ALL_10_DIALECTS = (
    "builtin", "arith", "tensor", "scf", "memref",
    "func", "cf", "affine", "linalg", "vector",
)


def mlir_cpp_verifies(mlir_text: str) -> Tuple[bool, str]:
    """Run REAL upstream LLVM MLIR C++ parser + verifier on `mlir_text`."""
    try:
        with ir.Context():
            mod = ir.Module.parse(mlir_text)
            ok = bool(mod.operation.verify())
            return ok, ""
    except Exception as exc:
        return False, str(exc)


class TestMlirCppDifferentialOracle(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.schemas = load_upstream_dialects(ALL_10_DIALECTS)
        cls.kernel = EssenceKernel()

    # -----------------------------------------------------------------------
    # Direction 3: Real MLIR C++ Verified Corpus across ALL 10 Dialects
    # -----------------------------------------------------------------------

    def test_01_valid_10_dialect_corpus_zero_false_rejections(self) -> None:
        """Every real MLIR C++ verified function across all 10 dialects MUST pass
        Lean 4 Essence (`wellFormed=True`, `unsat=False`) both polymorphically
        and with concrete types pinned."""
        corpus: List[Tuple[str, str]] = [
            (
                "arith_scalar_and_cmp_select",
                """
                module {
                  func.func @f(%a: i32, %b: i32) -> i64 {
                    %s = arith.addi %a, %b : i32
                    %cmp = arith.cmpi slt, %a, %b : i32
                    %sel = arith.select %cmp, %a, %s : i32
                    %ext = arith.extsi %sel : i32 to i64
                    return %ext : i64
                  }
                }
                """,
            ),
            (
                "arith_tensor_and_vector_poly",
                """
                module {
                  func.func @f(%t: tensor<4x8xi32>, %v: vector<4xf32>) -> (tensor<4x8xi32>, vector<4xf32>) {
                    %t2 = arith.addi %t, %t : tensor<4x8xi32>
                    %v2 = arith.addf %v, %v : vector<4xf32>
                    return %t2, %v2 : tensor<4x8xi32>, vector<4xf32>
                  }
                }
                """,
            ),
            (
                "tensor_extract_insert_dim_empty",
                """
                module {
                  func.func @f(%src: tensor<4x8xf32>, %i: index, %j: index) -> (tensor<4x8xf32>, index) {
                    %c0 = arith.constant 0 : index
                    %d = tensor.dim %src, %c0 : tensor<4x8xf32>
                    %val = tensor.extract %src[%i, %j] : tensor<4x8xf32>
                    %e = tensor.empty() : tensor<4x8xf32>
                    %ins = tensor.insert %val into %e[%i, %j] : tensor<4x8xf32>
                    return %ins, %d : tensor<4x8xf32>, index
                  }
                }
                """,
            ),
            (
                "vector_broadcast_fma_reduction",
                """
                module {
                  func.func @f(%s: f32, %v: vector<4xf32>) -> f32 {
                    %b = vector.broadcast %s : f32 to vector<4xf32>
                    %m = vector.fma %b, %v, %v : vector<4xf32>
                    %r = vector.reduction <add>, %m : vector<4xf32> into f32
                    return %r : f32
                  }
                }
                """,
            ),
            (
                "memref_alloc_store_load_subview_dealloc",
                """
                module {
                  func.func @f(%x: f32, %i: index) -> f32 {
                    %buf = memref.alloc() : memref<8xf32>
                    memref.store %x, %buf[%i] : memref<8xf32>
                    %sv = memref.subview %buf[0] [4] [1] : memref<8xf32> to memref<4xf32>
                    %c0 = arith.constant 0 : index
                    %v = memref.load %sv[%c0] : memref<4xf32>
                    memref.dealloc %buf : memref<8xf32>
                    return %v : f32
                  }
                }
                """,
            ),
            (
                "scf_for_iter_args_and_if",
                """
                module {
                  func.func @f(%cond: i1, %n: index, %init: i32) -> i32 {
                    %c0 = arith.constant 0 : index
                    %c1 = arith.constant 1 : index
                    %one = arith.constant 1 : i32
                    %loop = scf.for %iv = %c0 to %n step %c1 iter_args(%acc = %init) -> (i32) {
                      %next = scf.if %cond -> (i32) {
                        %a = arith.addi %acc, %one : i32
                        scf.yield %a : i32
                      } else {
                        scf.yield %acc : i32
                      }
                      scf.yield %next : i32
                    }
                    return %loop : i32
                  }
                }
                """,
            ),
            (
                "scf_while_before_after",
                """
                module {
                  func.func @f(%init: i32, %lim: i32) -> i32 {
                    %one = arith.constant 1 : i32
                    %res = scf.while (%arg = %init) : (i32) -> i32 {
                      %cond = arith.cmpi slt, %arg, %lim : i32
                      scf.condition(%cond) %arg : i32
                    } do {
                    ^bb0(%arg2: i32):
                      %next = arith.addi %arg2, %one : i32
                      scf.yield %next : i32
                    }
                    return %res : i32
                  }
                }
                """,
            ),
            (
                "cf_multiblock_diamond",
                """
                module {
                  func.func @f(%cond: i1, %a: i32, %b: i32) -> i32 {
                    cf.cond_br %cond, ^bb1(%a : i32), ^bb2(%b : i32)
                  ^bb1(%x: i32):
                    %x2 = arith.addi %x, %a : i32
                    cf.br ^bb3(%x2 : i32)
                  ^bb2(%y: i32):
                    %y2 = arith.muli %y, %b : i32
                    cf.br ^bb3(%y2 : i32)
                  ^bb3(%z: i32):
                    return %z : i32
                  }
                }
                """,
            ),
            (
                "affine_for_if_apply_load_store",
                """
                #map = affine_map<(d0) -> (d0 + 1)>
                #set = affine_set<(d0) : (d0 - 2 >= 0)>
                module {
                  func.func @f(%m: memref<16xf32>, %val: f32) -> index {
                    %c0 = arith.constant 0 : index
                    %idx = affine.apply #map(%c0)
                    affine.for %i = 0 to 8 {
                      affine.if #set(%i) {
                        affine.store %val, %m[%i] : memref<16xf32>
                      }
                    }
                    return %idx : index
                  }
                }
                """,
            ),
            (
                "scf_forall_and_alloca_scope",
                """
                module {
                  func.func @f(%in: tensor<8xf32>, %out: tensor<8xf32>) -> (tensor<8xf32>, f32) {
                    %c0 = arith.constant 0 : index
                    %res = scf.forall (%i) in (8) shared_outs(%o = %out) -> (tensor<8xf32>) {
                      %slice = tensor.extract_slice %in[%i] [1] [1] : tensor<8xf32> to tensor<1xf32>
                      scf.forall.in_parallel {
                        tensor.parallel_insert_slice %slice into %o[%i] [1] [1] : tensor<1xf32> into tensor<8xf32>
                      }
                    }
                    %v = memref.alloca_scope -> (f32) {
                      %tmp = memref.alloca() : memref<1xf32>
                      %zero = arith.constant 0.0 : f32
                      memref.store %zero, %tmp[%c0] : memref<1xf32>
                      %ld = memref.load %tmp[%c0] : memref<1xf32>
                      memref.alloca_scope.return %ld : f32
                    }
                    return %res, %v : tensor<8xf32>, f32
                  }
                }
                """,
            ),
            (
                "linalg_generic_and_fill_tensor",
                """
                #id = affine_map<(d0) -> (d0)>
                module {
                  func.func @f(%in: tensor<8xf32>, %c: f32) -> tensor<8xf32> {
                    %empty = tensor.empty() : tensor<8xf32>
                    %filled = linalg.fill ins(%c : f32) outs(%empty : tensor<8xf32>) -> tensor<8xf32>
                    %out = linalg.generic {
                      indexing_maps = [#id, #id],
                      iterator_types = ["parallel"]
                    } ins(%in : tensor<8xf32>) outs(%filled : tensor<8xf32>) {
                    ^bb0(%a: f32, %b: f32):
                      %s = arith.addf %a, %b : f32
                      linalg.yield %s : f32
                    } -> tensor<8xf32>
                    return %out : tensor<8xf32>
                  }
                }
                """,
            ),
        ]

        for name, mlir_text in corpus:
            with self.subTest(case=name):
                ok_cpp, err = mlir_cpp_verifies(mlir_text)
                self.assertTrue(ok_cpp, f"Corpus case {name} failed real MLIR C++ verify: {err}")

                # 1) Polymorphic derivation
                comp_poly, _ = parse_mlir_func(mlir_text, self.schemas, preserve_concrete_types=False)
                res_poly = self.kernel.derive(comp_poly)
                self.assertTrue(
                    res_poly["wellFormed"],
                    f"[{name}] Lean 4 WF false-rejected valid MLIR: {res_poly.get('wfDiagnostics')}",
                )
                self.assertFalse(
                    res_poly["unsat"],
                    f"[{name}] Lean 4 polymorphic derive false-rejected valid MLIR!",
                )

                # 2) Concrete-type-pinned derivation
                comp_conc, _ = parse_mlir_func(mlir_text, self.schemas, preserve_concrete_types=True)
                res_conc = self.kernel.derive(comp_conc)
                self.assertTrue(
                    res_conc["wellFormed"],
                    f"[{name}] Lean 4 concrete WF false-rejected valid MLIR: {res_conc.get('wfDiagnostics')}",
                )
                self.assertFalse(
                    res_conc["unsat"],
                    f"[{name}] Lean 4 concrete derive false-rejected valid MLIR!",
                )

    def test_02_valid_module_with_nested_symbols(self) -> None:
        """Real MLIR C++ verified builtin.module with private/public funcs passes Lean 4."""
        mlir_text = """
        module {
          func.func private @helper(%x: i32) -> i32 {
            %s = arith.addi %x, %x : i32
            return %s : i32
          }
          func.func @main(%a: i32) -> i32 {
            %r = func.call @helper(%a) : (i32) -> i32
            return %r : i32
          }
        }
        """
        ok_cpp, err = mlir_cpp_verifies(mlir_text)
        self.assertTrue(ok_cpp, f"Valid module failed MLIR C++ verify: {err}")
        comp, _ = parse_mlir_module(mlir_text, self.schemas)
        res = self.kernel.derive(comp)
        self.assertTrue(res["wellFormed"], f"Valid module failed Lean 4 WF: {res.get('wfDiagnostics')}")
        self.assertFalse(res["unsat"])

    # -----------------------------------------------------------------------
    # Direction 1: Essence Rejections MUST ALSO Be Rejected by Real MLIR C++
    # -----------------------------------------------------------------------

    def test_03_essence_rejects_agree_with_mlir_cpp_verifier(self) -> None:
        """Every structural (L1/Placement/L3/L4/L5) and type violation caught by
        Lean 4 Essence MUST also be rejected by real LLVM MLIR C++ `verify()`."""
        # Helper: build a pinned type-error composite and emit generic MLIR
        def assert_both_reject(
            label: str,
            comp: Dict[str, Any],
            mlir_text: str,
            *,
            expect_wf_false: bool = False,
            expect_unsat: bool = False,
            expect_law: str | None = None,
        ) -> None:
            with self.subTest(case=label):
                ok_cpp, _ = mlir_cpp_verifies(mlir_text)
                self.assertFalse(
                    ok_cpp,
                    f"[{label}] Real MLIR C++ ACCEPTED an IR that Essence rejects!",
                )
                res = self.kernel.derive(comp)
                if expect_wf_false:
                    self.assertFalse(res["wellFormed"], f"[{label}] Essence failed to catch WF violation")
                    if expect_law:
                        laws = {d["law"] for d in res["wfDiagnostics"]}
                        self.assertIn(expect_law, laws, f"[{label}] Expected law {expect_law}, got {laws}")
                if expect_unsat:
                    self.assertTrue(res["unsat"], f"[{label}] Essence failed to catch type contradiction")

        # 1) L1 Dominance: use %v before its defining op in same block
        comp_dom, vtypes_dom = parse_mlir_func(
            """
            module {
              func.func @f(%a: i32) -> i32 {
                %b = arith.addi %a, %a : i32
                %c = arith.muli %b, %a : i32
                return %c : i32
              }
            }
            """,
            self.schemas,
        )
        # Swap the first two ops so %b is used before definition
        nodes = comp_dom["body"]["blocks"][0]["nodes"]
        nodes[0], nodes[1] = nodes[1], nodes[0]
        assert_both_reject(
            "L1_use_before_def",
            comp_dom,
            composite_to_mlir_generic(comp_dom, vtypes_dom),
            expect_wf_false=True,
            expect_law="L1",
        )

        # 2) Placement HasParent: func.return placed directly inside scf.if
        comp_hp, vtypes_hp = parse_mlir_func(
            """
            module {
              func.func @f(%cond: i1) {
                scf.if %cond {
                  scf.yield
                } else {
                  scf.yield
                }
                return
              }
            }
            """,
            self.schemas,
        )
        then_nodes = comp_hp["body"]["blocks"][0]["nodes"][0]["regions"][0]["blocks"][0]["nodes"]
        then_nodes[0]["schema"] = self.schemas["func.return"]
        assert_both_reject(
            "Placement_func_return_in_scf_if",
            comp_hp,
            composite_to_mlir_generic(comp_hp, vtypes_hp),
            expect_wf_false=True,
            expect_law="Placement",
        )

        # 3) L3 SingleBlock: 2 blocks inside scf.if thenRegion
        comp_sb, vtypes_sb = parse_mlir_func(
            """
            module {
              func.func @f(%cond: i1) {
                scf.if %cond {
                  scf.yield
                } else {
                  scf.yield
                }
                return
              }
            }
            """,
            self.schemas,
        )
        then_reg = comp_sb["body"]["blocks"][0]["nodes"][0]["regions"][0]
        then_reg["blocks"].append({
            "id": "bb_extra",
            "args": [],
            "nodes": [{
                "id": "y_extra",
                "schema": self.schemas["scf.yield"],
                "operandVals": [[]],
                "resultVals": [],
                "propTerms": [],
                "regions": [],
                "successors": [],
                "discardableAttrs": [],
            }],
        })
        assert_both_reject(
            "L3_single_block_violation",
            comp_sb,
            composite_to_mlir_generic(comp_sb, vtypes_sb),
            expect_wf_false=True,
            expect_law="L3",
        )

        # 4) L4 Missing terminator in ssaCFG block
        comp_noterm, vtypes_noterm = parse_mlir_func(
            """
            module {
              func.func @f(%a: i32) {
                %b = arith.addi %a, %a : i32
                return
              }
            }
            """,
            self.schemas,
        )
        comp_noterm["body"]["blocks"][0]["nodes"].pop()  # remove func.return
        assert_both_reject(
            "L4_missing_terminator",
            comp_noterm,
            composite_to_mlir_generic(comp_noterm, vtypes_noterm),
            expect_wf_false=True,
            expect_law="L4",
        )

        # 5) L4 CFG successor block-arg count mismatch
        comp_cfg, vtypes_cfg = parse_mlir_func(
            """
            module {
              func.func @f(%a: i32) -> i32 {
                cf.br ^bb1(%a : i32)
              ^bb1(%x: i32):
                return %x : i32
              }
            }
            """,
            self.schemas,
        )
        # Drop the block arg from ^bb1 while cf.br still passes 1 arg
        comp_cfg["body"]["blocks"][1]["args"] = []
        assert_both_reject(
            "L4_successor_arg_count_mismatch",
            comp_cfg,
            """
            module {
              func.func @f(%a: i32) -> i32 {
                cf.br ^bb1(%a : i32)
              ^bb1:
                return %a : i32
              }
            }
            """,
            expect_wf_false=True,
            expect_law="L4",
        )

        # 6) L5 Duplicate SymbolTable definition
        comp_dup, _ = parse_mlir_module(
            """
            module {
              func.func @dup() { return }
              func.func @other() { return }
            }
            """,
            self.schemas,
        )
        # Rename @other -> @dup in Essence IR
        for p in comp_dup["body"]["blocks"][0]["nodes"][1]["propTerms"]:
            if p["name"] == "sym_name":
                p["term"] = {"kind": "atom", "atom": {"kind": "str", "value": "dup"}}
        assert_both_reject(
            "L5_duplicate_symbol",
            comp_dup,
            """
            module {
              func.func @dup() { return }
              func.func @dup() { return }
            }
            """,
            expect_wf_false=True,
            expect_law="L5",
        )

        # 7) Type contradiction: arith.addi on f32 (FloatLike vs SignlessIntOrIndexLike)
        comp_ty, vtypes_ty = parse_mlir_func(
            """
            module {
              func.func @f(%a: f32, %b: f32) -> f32 {
                %s = arith.addf %a, %b : f32
                return %s : f32
              }
            }
            """,
            self.schemas,
            preserve_concrete_types=True,
        )
        # Replace arith.addf schema with arith.addi while keeping f32 pinned!
        for n in comp_ty["body"]["blocks"][0]["nodes"]:
            if n["schema"]["name"] == "addf":
                n["schema"] = self.schemas["arith.addi"]
        assert_both_reject(
            "Type_arith_addi_on_f32",
            comp_ty,
            composite_to_mlir_generic(comp_ty, vtypes_ty),
            expect_unsat=True,
        )

        # 8) Type contradiction: mismatched operand types on arith.addi (i32 vs i64)
        comp_mis, vtypes_mis = parse_mlir_func(
            """
            module {
              func.func @f(%a: i32, %b: i64) -> i32 {
                %e = arith.trunci %b : i64 to i32
                %s = arith.addi %a, %e : i32
                return %s : i32
              }
            }
            """,
            self.schemas,
            preserve_concrete_types=True,
        )
        # Rewire arith.addi second operand directly to %b (i64)
        for n in comp_mis["body"]["blocks"][0]["nodes"]:
            if n["schema"]["name"] == "addi":
                n["operandVals"][1] = [comp_mis["boundary"]["operands"][1]["vals"][0]]
        assert_both_reject(
            "Type_arith_addi_i32_i64_mismatch",
            comp_mis,
            composite_to_mlir_generic(comp_mis, vtypes_mis),
            expect_unsat=True,
        )

        # 9) L4 Mid-block terminator (cf.br before arith.addi in same block)
        comp_mid, vtypes_mid = parse_mlir_func(
            """
            module {
              func.func @f(%a: i32) -> i32 {
                %b = arith.addi %a, %a : i32
                cf.br ^bb1(%b : i32)
              ^bb1(%x: i32):
                return %x : i32
              }
            }
            """,
            self.schemas,
        )
        bb0_nodes = comp_mid["body"]["blocks"][0]["nodes"]
        bb0_nodes[0], bb0_nodes[1] = bb0_nodes[1], bb0_nodes[0]
        assert_both_reject(
            "L4_mid_block_terminator",
            comp_mid,
            """
            module {
              func.func @f(%a: i32) -> i32 {
                cf.br ^bb1(%a : i32)
                %b = arith.addi %a, %a : i32
              ^bb1(%x: i32):
                return %x : i32
              }
            }
            """,
            expect_wf_false=True,
            expect_law="L4",
        )

        # 10) L1 IsolatedFromAbove violation: nested func.func capturing outer SSA value %a
        comp_iso = {
            "dialect": "user",
            "name": "iso_viol",
            "boundary": {
                "operands": [{
                    "slot": {"name": "a", "variadicity": "single", "rangeVar": "a_r", "elemVar": "a"},
                    "vals": ["%a"],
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
                        "id": "inner_fn",
                        "schema": self.schemas["func.func"],
                        "operandVals": [],
                        "resultVals": [],
                        "propTerms": [{"name": "sym_name", "term": {"kind": "atom", "atom": {"kind": "str", "value": "inner"}}}],
                        "regions": [{
                            "id": "inner_body",
                            "kind": "ssaCFG",
                            "blocks": [{
                                "id": "ibb0",
                                "args": [],
                                "nodes": [{
                                    "id": "bad_use",
                                    "schema": self.schemas["arith.addi"],
                                    "operandVals": [["%a"], ["%a"]],
                                    "resultVals": [["%r"]],
                                    "propTerms": [],
                                    "regions": [],
                                    "successors": [],
                                    "discardableAttrs": [],
                                }, {
                                    "id": "ret",
                                    "schema": self.schemas["func.return"],
                                    "operandVals": [[]],
                                    "resultVals": [],
                                    "propTerms": [],
                                    "regions": [],
                                    "successors": [],
                                    "discardableAttrs": [],
                                }],
                            }],
                        }],
                        "successors": [],
                        "discardableAttrs": [],
                    }],
                }],
            },
        }
        assert_both_reject(
            "L1_isolated_from_above_capture",
            comp_iso,
            """
            module {
              func.func @outer(%a: i32) {
                func.func @inner() {
                  %r = arith.addi %a, %a : i32
                  return
                }
                return
              }
            }
            """,
            expect_wf_false=True,
            expect_law="L1",
        )

    # -----------------------------------------------------------------------
    # Direction 2: 3-Valued Boundary Honesty (0 Silent False Acceptances)
    # -----------------------------------------------------------------------

    def test_04_three_valued_honesty_on_cpp_dialect_verifiers(self) -> None:
        """When real MLIR C++ rejects an op via a custom C++ dialect verifier
        (e.g., invalid arith.extsi narrowing i64->i32, or linalg.generic bad
        indexing_maps), Lean 4 Essence MUST either directly reject OR honestly
        expose `opaques` (3-valued `unknown`) — NEVER silently claim `accept`!"""
        # Case A: arith.extsi narrowing i64 -> i32 (rejected by C++ verifier)
        bad_extsi_mlir = """
        module {
          func.func @f(%a: i64) -> i32 {
            %r = "arith.extsi"(%a) : (i64) -> i32
            func.return %r : i32
          }
        }
        """
        ok_cpp, _ = mlir_cpp_verifies(bad_extsi_mlir)
        self.assertFalse(ok_cpp, "MLIR C++ must reject narrowing arith.extsi")

        # Build equivalent pinned Essence composite
        comp_valid, vtypes = parse_mlir_func(
            """
            module {
              func.func @f(%a: i32) -> i64 {
                %r = arith.extsi %a : i32 to i64
                return %r : i64
              }
            }
            """,
            self.schemas,
            preserve_concrete_types=True,
        )
        # Swap pinned types so input is i64 and output is i32
        for n in comp_valid["body"]["blocks"][0]["nodes"]:
            if n["schema"]["name"] == "type_pin":
                c0, c1 = n["schema"]["formula"]["core"][0], n["schema"]["formula"]["core"][1]
                c0["constraint"], c1["constraint"] = c1["constraint"], c0["constraint"]
        res = self.kernel.derive(comp_valid)
        caught_or_unknown = (
            (not res["wellFormed"])
            or res["unsat"]
            or len(res["schema"]["formula"]["opaques"]) > 0
        )
        self.assertTrue(
            caught_or_unknown,
            f"3-valued soundness VIOLATION: silently accepted invalid arith.extsi! {res}",
        )

        # Case B: linalg.generic with mismatched indexing_maps rank (rejected by C++ verifier)
        bad_linalg_mlir = """
        #bad_map = affine_map<(d0, d1) -> (d0)>
        module {
          func.func @f(%in: tensor<8xf32>, %out_init: tensor<8xf32>) -> tensor<8xf32> {
            %out = linalg.generic {
              indexing_maps = [#bad_map, #bad_map],
              iterator_types = ["parallel"]
            } ins(%in : tensor<8xf32>) outs(%out_init : tensor<8xf32>) {
            ^bb0(%a: f32, %b: f32):
              %s = arith.addf %a, %b : f32
              linalg.yield %s : f32
            } -> tensor<8xf32>
            return %out : tensor<8xf32>
          }
        }
        """
        ok_cpp_lin, _ = mlir_cpp_verifies(bad_linalg_mlir)
        self.assertFalse(ok_cpp_lin, "MLIR C++ must reject linalg.generic with bad indexing_maps")
        # In Essence, linalg.generic has explicit C++ verifier OpaquePred (never lies!)
        self.assertTrue(
            len(self.schemas["linalg.generic"]["formula"]["opaques"]) > 0,
            "linalg.generic MUST carry an explicit OpaquePred for its C++ verifier",
        )


if __name__ == "__main__":
    unittest.main()
