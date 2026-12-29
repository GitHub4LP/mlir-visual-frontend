"""Real TableGen records → Lean greedy driver → MLIR C++ verifier."""

import tempfile
import unittest
from pathlib import Path

from drr_to_essence import load_drr
from essence_session import EssenceSession
from mlir_ir_bridge import parse_mlir_func
from test_mlir_oracle import mlir_cpp_verifies


PATTERNS = """
include "mlir/IR/PatternBase.td"
include "mlir/Dialect/Arith/IR/ArithOps.td"
include "mlir/Dialect/Shape/IR/ShapeOps.td"
include "mlir/Dialect/Tensor/IR/TensorOps.td"

def Redundant : Pat<(SelectOp $p, (SelectOp $p, $a, $_), $b), (SelectOp $p, $a, $b)>;
def Preferred : Pattern<(SelectOp $p, (SelectOp $p, $a, $_), $b),
                        [(SelectOp $p, $a, $b)], [], [], (addBenefit 2)>;
def RoundTrip : Pat<(Shape_SizeToIndexOp (Shape_IndexToSizeOp $x)), (replaceWithValue $x)>;
def Min : Pat<(SelectOp (Arith_CmpIOp ConstantEnumCase<Arith_CmpIPredicateAttr, "slt">,
                         $x, $y), $x, $y), (Arith_MinSIOp $x, $y)>;
def NegAdd : Pat<(Arith_AddFOp (Arith_NegFOp $x, $_), $y, $flags, $rm),
                 (Arith_SubFOp $y, $x, $flags, $rm)>;
def Guard : Constraint<CPred<"false">>;
def Same : Constraint<CPred<"$0.getType() == $1.getType()">>;
def Missing : Constraint<CPred<"$0 == nullptr">>;
def Equality : Constraint<CPred<"$0.getValue() == arith::CmpIPredicate::eq || "
                               "$0.getValue() == arith::CmpIPredicate::ne">>;
def Wider : Constraint<And<[CPred<"getScalarOrElementWidth($0) > getScalarOrElementWidth($1)">,
                            CPred<"getScalarOrElementWidth($1) > 0">]>>;
def Static : Constraint<CPred<"::llvm::dyn_cast<ShapedType>($0.getType()).hasStaticShape()">>;
def AndIn : Pat<(Arith_AndIOp (Arith_ExtSIOp $x), (Arith_ExtSIOp $y)),
                 (Arith_ExtSIOp (Arith_AndIOp $x, $y)), [(Same $x, $y)]>;
def ShareResult : Pat<(Arith_AndIOp (Arith_ExtSIOp $x), (Arith_ExtSIOp $y)),
    (Arith_ExtSIOp (Arith_AndIOp (Arith_AndIOp:$t $x, $y), $t)), [(Same $x, $y)]>;
def NoBuilder : Pat<(Arith_AndIOp (Arith_ExtSIOp $x), (Arith_ExtSIOp $y)),
    (Arith_AndIOp (Arith_ExtSIOp $x), (Arith_ExtSIOp $y))>;
def BadResult : Pattern<(Arith_AndIOp (Arith_ExtSIOp $x), (Arith_ExtSIOp $y)),
    [(Arith_AndIOp (Arith_AndIOp $x, $y), (Arith_AndIOp $x, $y))], [], [], (addBenefit 2)>;
def ShiftNeg : Pat<(Arith_MulFOp (Arith_NegFOp $x, $n), $y, $f, $r),
                    (Arith_NegFOp (Arith_MulFOp $x, $y, $f, $r), $n)>;
def Compare : Pat<(Arith_CmpIOp $pred, (Arith_ExtSIOp $a), (Arith_ExtSIOp $b)),
                  (Arith_CmpIOp $pred, $a, $b), [(Same $a, $b), (Equality $pred)]>;
def Mul : Pat<(Arith_MulFOp (Arith_NegFOp $x, $_), (Arith_NegFOp $y, $_), $f, $r),
              (Arith_MulFOp $x, $y, $f, $r), [(Same $x, $y), (Missing $r)]>;
def Narrow : Pat<(Arith_TruncIOp:$t (Arith_ExtSIOp:$e $x), $overflow),
                 (Arith_ExtSIOp $x), [(Wider $e, $t), (Wider $t, $x)]>;
def StaticCast : Pat<(Tensor_CastOp:$res (Shape_ConstShapeOp $arg)), (Shape_ConstShapeOp $arg),
                     [(Static $res)]>;
def Partial : Pat<(SelectOp $p, $a, $b), (replaceWithValue $a), [(Same $a, $b), (Guard $p)]>;
def WrongKind : Pat<(SelectOp $p, $a, $b), (replaceWithValue $a), [(Missing $p)]>;
def Typed : Pat<(SelectOp $p, I32:$a, $b), (replaceWithValue $a)>;
def Hook : NativeCodeCall<"neverRun($0)">;
def Guarded : Pat<(SelectOp:$res $p, $a, $b), (replaceWithValue $a), [(Guard $res)]>;
def Native : Pat<(SelectOp $p, $a, $b), (Hook $a)>;
def Extra : Pat<(SelectOp $p, $a, $b), (replaceWithValue $a), [], [(Hook $b)]>;
def Unbound : Pat<(SelectOp $p, $a, $b), (replaceWithValue $missing)>;
def Unsafe : Pat<(Arith_AddIOp $a, $b, $flags), (Arith_RemSIOp $a, $b)>;
def Reverse : Pat<(Shape_IndexToSizeOp (Shape_SizeToIndexOp $x)), (replaceWithValue $x)>;
def Cast : Pat<(Arith_BitcastOp (Arith_BitcastOp $x)), (Arith_BitcastOp $x)>;
def Extend : Pat<(Arith_ExtSIOp (Arith_ExtUIOp $x, $flags)), (Arith_ExtUIOp $x, $flags)>;
def Invalid : Pat<(Arith_AddIOp $a, $b, $flags), (SelectOp $a, $a, $b)>;
"""

SHARED = """
module {func.func @shared(%p:i1, %q:i1, %a:i32, %b:i32, %c:i32) -> (i32,i32) {
  %mid = arith.select %p, %a, %b : i32
  %out = arith.select %p, %mid, %c : i32
  return %mid, %out : i32, i32 }}
"""


class TestDRR(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.session = EssenceSession(dialects=("builtin", "arith", "shape", "tensor", "func", "cf"))
        with tempfile.TemporaryDirectory() as tmp:
            td = Path(tmp) / "rules.td"
            td.write_text(PATTERNS)
            cls.rules = {p["name"]: p for p in load_drr(td)}

    def rewrite(self, host, *names, **kwargs):
        return self.session.rewrite(host, [self.rules[n] for n in names], **kwargs)

    def test_shared_producer_repeated_operand_and_priority(self):
        names = ["Redundant", "Preferred"]
        out, rep = self.rewrite(SHARED, *names, enable_dce=False)
        self.assertEqual([p["benefit"] for p in rep["drr"]], [2, 4])
        self.assertEqual(rep["appliedRules"], [self.rules["Preferred"]["file"] + "#Preferred"])
        self.assertEqual(rep["pathVerdict"], "unknown")
        self.assertIn('"arith.select"(%v0, %v2, %v3)', out)
        self.assertIn('"arith.select"(%v0, %v2, %v4)', out)
        _, miss = self.rewrite(SHARED.replace("%p, %mid", "%q, %mid"), *names)
        self.assertEqual(miss["stepsApplied"], 0)

    def test_audit_distinguishes_guards_from_refinement_failure(self):
        rule = self.rules["Guarded"]
        self.assertEqual(rule["sourcePattern"][0]["bind"], "res")
        self.assertEqual(rule["constraints"][0][0]["args"][0]["bind"], "res")
        self.assertIn("false", rule["constraints"][0][0]["expression"])
        self.assertIn("neverRun", self.rules["Native"]["resultPatterns"][0][0]["expression"])
        _, rep = self.rewrite(SHARED, "Guarded", "Native", "Extra", "Unbound", "Typed", "Unsafe", enable_dce=False)
        self.assertEqual(rep["status"], "skipped")
        self.assertEqual(rep["stepsApplied"], 0)
        for d in rep["drr"][:-1]:
            self.assertEqual(d["compilation"], "unknown")
            self.assertTrue(d["reason"])
            self.assertNotIn("check", d)
        self.assertFalse(rep["drr"][0]["importStatus"]["bodyModeled"])
        self.assertEqual(rep["drr"][-1]["check"]["verdict"], "reject")
        self.assertEqual(rep["rejectedRules"], [rule["file"] + "#Unsafe"])

    def test_nested_result_types_reach_the_next_match(self):
        body = '''module {func.func @f(%x:i8, %y:i8, %z:i8) -> i32 {
          %a = arith.extsi %x : i8 to i32
          %b = arith.extsi %y : i8 to i32
          %c = arith.extsi %z : i8 to i32
          %p = arith.andi %a, %b : i32
          %r = arith.andi %p, %c : i32
          return %r : i32 }}'''
        out, rep = self.rewrite(body, "AndIn", is_module=True)
        self.assertEqual(rep["status"], "converged")
        self.assertEqual(sum(n.endswith("#AndIn") for n in rep["appliedRules"]), 2)
        self.assertEqual(out.count('"arith.extsi"'), 1)
        self.assertEqual(out.count("(i8, i8) -> (i8)"), 2)
        self.assertEqual(len(dict(rep["generatedTypes"])), 2)

    def test_nested_result_sharing_and_failed_candidate_rollback(self):
        body = '''module {func.func @f(%x:i8, %y:i8) -> (i32, i32) {
          %a = arith.extsi %x : i8 to i32
          %b = arith.extsi %y : i8 to i32
          %r = arith.andi %a, %b : i32
          return %a, %r : i32, i32 }}'''
        out, rep = self.rewrite(body, "ShareResult")
        self.assertEqual(len(rep["generatedTypes"]), 2)
        first, second = (v for v, _ in rep["generatedTypes"])
        self.assertIn(f'{second} = "arith.andi"({first}, {first})', out)
        self.assertIn('"func.return"(%v2, %v4)', out)
        _, blocked = self.rewrite(body, "BadResult", "NoBuilder")
        self.assertIn("unknown nested result type", blocked["drr"][1]["reason"])
        self.assertEqual((blocked["status"], blocked["generatedTypes"]), ("blocked", []))
        _, retried = self.rewrite(body, "BadResult", "AndIn")
        self.assertEqual(len(retried["generatedTypes"]), 1)
        self.assertTrue(retried["appliedRules"][0].endswith("#AndIn"))

    def test_nested_property_copy_preserves_storage_type(self):
        body = '''module {func.func @f(%x:f32, %y:f32) -> f32 {
          %a = arith.negf %x : f32
          %r = arith.mulf %a, %y upward fastmath<nnan> : f32
          return %r : f32 }}'''
        for rm in ("upward ", ""):
            out, rep = self.rewrite(body.replace("upward ", rm), "ShiftNeg")
            self.assertEqual(rep["status"], "converged")
            self.assertEqual("roundingmode = 2 : i32" in out, bool(rm))
            self.assertIn("fastmath = #arith.fastmath<nnan>", out)
            self.assertIn(f'"arith.negf"({rep["generatedTypes"][0][0]})', out)

    def test_type_and_enum_guards(self):
        body = '''module {func.func @f(%x:i8, %y:i8) -> i1 {
          %a = arith.extsi %x : i8 to i32
          %b = arith.extsi %y : i8 to i32
          %r = arith.cmpi eq, %a, %b : i32
          return %r : i1 }}'''
        for pred in ("eq", "ne", "slt"):
            out, rep = self.rewrite(body.replace("eq,", pred + ","), "Compare")
            audit = rep["drr"][0]
            self.assertEqual((audit["guardCount"], audit["importStatus"]["status"]), (2, "exact"))
            self.assertEqual('"arith.cmpi"(%v0, %v1)' in out, pred != "slt")
        shared = body.replace("          %b = arith.extsi %y : i8 to i32", "").replace("%a, %b", "%a, %a")
        out, _ = self.rewrite(shared, "Compare")
        self.assertIn('"arith.cmpi"(%v0, %v0)', out)
        mismatch = body.replace("%y:i8", "%y:i16").replace("%y : i8", "%y : i16")
        _, rep = self.rewrite(mismatch, "Compare")
        self.assertEqual((rep["stepsApplied"], rep["status"]), (0, "converged"))

    def test_optional_attribute_and_missing_type_evidence(self):
        body = '''module {func.func @f(%x:f32, %y:f32) -> f32 {
          %a = arith.negf %x : f32
          %b = arith.negf %y : f32
          %r = arith.mulf %a, %b : f32
          return %r : f32 }}'''
        out, rep = self.rewrite(body, "Mul")
        self.assertEqual(rep["drr"][0]["mode"], "generic")
        self.assertIn('"arith.mulf"(%v0, %v1)', out)
        _, miss = self.rewrite(body.replace("%a, %b :", "%a, %b upward :"), "Mul")
        self.assertEqual((miss["stepsApplied"], miss["status"]), (0, "converged"))
        schemas = self.session.native_schemas
        host, _ = parse_mlir_func(body, schemas)
        blocked = self.session.kernel.greedy_rewrite(
            host, [self.rules["Mul"]], enable_dce=False,
            schemas=[schemas["arith.mulf"], schemas["arith.negf"]],
        )
        self.assertEqual((blocked["stepsApplied"], blocked["status"]), (0, "blocked"))

    def test_element_width_and_static_shape_guards(self):
        for tmpl in ("{}", "vector<4x{}>", "vector<[4]x{}>", "tensor<?x{}>"):
            for width in (4, 8, 16):
                x, e, t = (tmpl.format(f"i{w}") for w in (8, 32, width))
                body = f'''module {{func.func @f(%x:{x}) -> {t} {{
                  %a = arith.extsi %x : {x} to {e}
                  %r = arith.trunci %a : {e} to {t}
                  return %r : {t} }}}}'''
                out, rep = self.rewrite(body, "Narrow")
                self.assertEqual(rep["status"], "converged")
                self.assertEqual('"arith.trunci"' in out, width <= 8)
        for dim in ("3", "?", "*"):
            ty = f"tensor<{dim}xindex>"
            body = f'''module {{func.func @f() -> {ty} {{
              %a = shape.const_shape [2, 3, 4] : tensor<3xindex>
              %r = tensor.cast %a : tensor<3xindex> to {ty}
              return %r : {ty} }}}}'''
            out, rep = self.rewrite(body, "StaticCast")
            self.assertEqual(rep["status"], "converged")
            self.assertEqual('"tensor.cast"' in out, dim != "3")

    def test_unknown_or_mistyped_guard_blocks_compilation(self):
        _, rep = self.rewrite(SHARED, "Partial", "WrongKind", enable_dce=False)
        self.assertEqual((rep["status"], rep["stepsApplied"]), ("skipped", 0))
        partial, wrong = rep["drr"]
        self.assertFalse(partial["importStatus"]["bodyModeled"])
        self.assertEqual(partial["reason"], "unmodeled constraints")
        self.assertIn("incompatible constraint", wrong["reason"])

    def test_instance_guard_preserves_redirect_types(self):
        def round_trip(ty):
            return f'''module {{func.func @size(%x:{ty}) -> !shape.size {{
              %i = "shape.size_to_index"(%x) : ({ty}) -> index
              %s = "shape.index_to_size"(%i) : (index) -> !shape.size
              return %s : !shape.size }}}}'''

        out, rep = self.rewrite(round_trip("!shape.size"), "Reverse")
        rule = rep["drr"][0]
        self.assertEqual((rule["check"]["verdict"], rule["mode"]), ("reject", "per_match"))
        self.assertEqual(rep["pathVerdict"], "unknown")
        self.assertIn('"func.return"(%v0)', out)
        self.assertNotIn('"shape.', out)
        bad = round_trip("index")
        self.assertFalse(mlir_cpp_verifies(bad.replace("return %s", "return %x"))[0])
        _, rep = self.rewrite(bad, "Reverse")
        self.assertEqual((rep["status"], rep["stepsApplied"]), ("blocked", 0))

    def test_compatible_shape_is_not_transitive(self):
        # Both casts through the dynamic dimension verify. The direct cast fails.
        body = '''module {func.func @f(%x:memref<4xi32>, %y:i32) -> (memref<8xi32>, i32) {
          %a = arith.bitcast %x : memref<4xi32> to memref<?xf32>
          %b = arith.bitcast %a : memref<?xf32> to memref<8xi32>
          %c = arith.bitcast %y : i32 to f32
          %d = arith.bitcast %c : f32 to i32
          return %b, %d : memref<8xi32>, i32 }}'''
        bad = body.replace("%a : memref<?xf32> to", "%x : memref<4xi32> to")
        self.assertFalse(mlir_cpp_verifies(bad)[0])
        out, rep = self.rewrite(body, "Cast", enable_dce=False)
        self.assertEqual((rep["status"], rep["stepsApplied"]), ("blocked", 1))
        self.assertEqual(rep["appliedRules"], [self.rules["Cast"]["file"] + "#Cast"])
        self.assertIn('"arith.bitcast"(%v2)', out)
        self.assertEqual(out.count('"arith.bitcast"(%v1)'), 2)

    def test_instance_checks_all_ssa_pins(self):
        body = '''module {func.func @f(%x:tensor<4xi8>) -> tensor<4xi32> {
          %a = arith.extui %x : tensor<4xi8> to tensor<4xi16>
          %b = arith.extsi %a : tensor<4xi16> to tensor<4xi32>
          return %b : tensor<4xi32> }}'''
        out, rep = self.rewrite(body, "Extend")
        self.assertEqual(rep["status"], "converged")
        self.assertNotIn('"arith.extsi"', out)
        self.assertIn('"arith.extui"(%v0)', out)
        schemas = self.session.native_schemas
        host, types = parse_mlir_func(body, schemas)
        for evidence, status in (({}, "skipped"), ({"%v0": types["%v0"]}, "blocked")):
            rep = self.session.kernel.greedy_rewrite(
                host, [self.rules["Extend"]], enable_dce=False, value_types=evidence,
                schemas=[schemas["arith.extui"], schemas["arith.extsi"]],
            )
            self.assertEqual((rep["status"], rep["stepsApplied"]), (status, 0))

    def test_concrete_match_cannot_ignore_required_types(self):
        body = '''module {func.func @f(%a:i32, %b:i32) -> i32 {
          %r = arith.addi %a, %b : i32
          return %r : i32 }}'''
        _, rep = self.rewrite(body, "Invalid", enable_dce=False)
        self.assertEqual(rep["drr"][0]["check"]["verdict"], "reject")
        self.assertEqual((rep["status"], rep["stepsApplied"]), ("blocked", 0))

    def test_replacement_updates_exports_and_cfg(self):
        body = '''module {func.func @size(%x:index) -> index {
          %s = "shape.index_to_size"(%x) : (index) -> !shape.size
          %i = "shape.size_to_index"(%s) : (!shape.size) -> index
          return %i : index }}'''
        out, rep = self.rewrite(body, "RoundTrip")
        self.assertEqual(rep["host"]["boundary"]["results"][0]["vals"], ["%v0"])
        self.assertIn('"func.return"(%v0)', out)
        self.assertNotIn('"shape.', out)
        cfg = body.replace("return %i : index", "cf.br ^next(%i : index)\n^next(%a:index): return %a : index")
        out, rep = self.rewrite(cfg, "RoundTrip")
        self.assertIn('"cf.br"(%v0)', out)
        branch = rep["host"]["body"]["blocks"][0]["nodes"][-1]
        self.assertEqual(branch["successors"][0]["args"], ["%v0"])

    def test_custom_layout_and_missing_schema(self):
        with tempfile.TemporaryDirectory() as tmp:
            td = Path(tmp) / "custom.td"
            td.write_text('''include "mlir/IR/PatternBase.td"
def Example : Dialect { let name = "example"; let cppNamespace = "::example"; }
def Before : Op<Example, "before"> {
  let arguments = (ins AnyType:$x, I64Attr:$scale, AnyType:$y);
  let results = (outs AnyType:$out);
}
def After : Op<Example, "after"> {
  let arguments = (ins I64Attr:$factor, AnyType:$x, AnyType:$y);
  let results = (outs AnyType:$out);
}
def Move : Pat<(Before $x, $k, $y), (After $k, $x, $y)>;
def BadLayout : Pat<(Before $x, $y), (After $k, $x, $y)>;
''')
            rules = load_drr(td)
            session = EssenceSession(dialects=("builtin", "func"))
            _, missing = session.rewrite(SHARED, rules, enable_dce=False)
            self.assertTrue(all("missing schema" in p["reason"] for p in missing["drr"]))
            session.load_td(str(td))
        # This local dialect has no registered C++ verifier.
        out, rep = session.rewrite('''module {func.func @custom(%x:i32, %y:i32) -> i32 {
  %r = "example.before"(%x, %y) {scale = 7 : i64} : (i32, i32) -> i32
  return %r : i32 }}''', rules, verify_cpp=False)
        self.assertIn('"example.after"(%v0, %v1) {factor = 7 : i64}', out)
        audit = {d["name"]: d for d in rep["drr"]}
        self.assertIn("layout mismatch", audit["BadLayout"]["reason"])
        self.assertEqual(audit["Move"]["check"]["verdict"], "accept")

    def test_enum_and_optional_property(self):
        host = '''module {func.func @min(%x:i32,%y:i32) -> i32 {
          %p = arith.cmpi slt, %x, %y : i32
          %t = arith.select %p, %x, %y : i32
          return %t : i32 }}'''
        out, _ = self.rewrite(host, "Min")
        self.assertIn('"arith.minsi"', out)
        _, miss = self.rewrite(host.replace("slt", "sgt"), "Min")
        self.assertEqual(miss["stepsApplied"], 0)
        out, _ = self.rewrite('''module {func.func @neg(%x:f32,%y:f32) -> f32 {
          %p = arith.negf %x : f32
          %t = arith.addf %p, %y fastmath<nnan> : f32
          return %t : f32 }}''', "NegAdd")
        self.assertIn('"arith.subf"(%v1, %v0)', out)
        self.assertIn('fastmath = #arith.fastmath<nnan>', out)
