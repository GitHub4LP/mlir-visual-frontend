# 复合签名符号推导的样例检验：PYTHONPATH=model:dev/sig CONCOLIC_OUT=/tmp/cc.jsonl python3 dev/sig/phisym_test.py
import sys; sys.argv = ['x', 'tensor', '1']
import z3, phisym as P
S1 = P.derive([('arith.mulf', [['a'], ['x']], [['m']]), ('arith.addf', [['m'], ['b']], [['y']])], ['a', 'x', 'b', 'y'])
print(S1.show())
f = 'tensor<?x4xf32>'
assert S1.admits(a=f, x=f, b=f, y=f) == z3.sat and S1.admits(a=f, x=f, b='tensor<?x4xf16>', y=f) == z3.unsat
A = {"static_offsets": "array<i64: 1, 0>", "static_sizes": "array<i64: 2, 4>", "static_strides": "array<i64: 1, 1>"}
S2 = P.derive([('tensor.extract_slice', [['t'], [], [], []], [['r']], A), ('arith.addf', [['r'], ['b']], [['y']])], ['t', 'b', 'y'])
print(S2.show())
for ty, want in [('tensor<3x4xf32>', 1), ('tensor<?x?xf32>', 1), ('tensor<2x4xf32>', 0), ('tensor<3x4xi32>', 0), ('tensor<3x4x5xf32>', 0)]:
    assert (S2.admits(t=ty) == z3.sat) == bool(want), ty
for p in S2.ports: print(S2.facts(p))
assert S2.facts('y') == 'y ∈ tensor, rank=2, d0=2, d1=4, elt ∈ float'
print('PASS')
