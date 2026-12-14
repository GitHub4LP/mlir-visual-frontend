# 复合签名差分：随机小图 → phisym.derive。
# (a) 化简等价：Φ_化简 ⇔ ⋀Φ_节点[代换]（z3，含被剪枝原子）；(b) 从 Φ 取样的端口类型（连同内部值）写成 IR 交 MLIR，须接受；
# (c) 内部值全部消去时：随机端口元组，Φ 判定与 MLIR 须一致。
# PYTHONPATH=model:dev/sig CONCOLIC_OUT=/tmp/cc.jsonl python3 dev/sig/phisym_diff.py N
import sys; N = int(sys.argv[1]) if len(sys.argv) > 1 else 30; sys.argv = ['x', 'tensor', '1']
import random, collections, z3, phisym as P, sigform as SF, typesig as TS, oracle as OR
F = SF.F; Ty = P.Ty
SL = {"static_offsets": "array<i64: 1, 0>", "static_sizes": "array<i64: 2, 4>", "static_strides": "array<i64: 1, 1>"}
OPS = [  # (op, 每组输入个数, 输出组数, 属性)
    ('arith.addf', [1, 1], 1, None), ('arith.mulf', [1, 1], 1, None), ('arith.addi', [1, 1], 1, None),
    ('arith.negf', [1], 1, None), ('arith.extf', [1], 1, None), ('arith.truncf', [1], 1, None), ('arith.sitofp', [1], 1, None),
    ('arith.cmpf', [1, 1], 1, {'predicate': '1 : i64'}), ('arith.select', [1, 1, 1], 1, None),
    ('tensor.extract_slice', [1, 0, 0, 0], 1, SL), ('tensor.cast', [1], 1, None),
    ('tensor.collapse_shape', [1], 1, {'reassociation': '[[0, 1]]'}), ('tensor.expand_shape', [1, 0], 1, {'reassociation': '[[0, 1]]', 'static_output_shape': 'array<i64: 2, 4>'}),
]
def graph(rng):
    vals, nodes, k = [], [], 0
    for _ in range(rng.choice([2, 2, 3])):
        op, gi, no, at = rng.choice(OPS); G = []
        for c in gi:
            g = []
            for _ in range(c):
                if vals and rng.random() < 0.6: g.append(rng.choice(vals))
                else: g.append(f'p{k}'); k += 1
            G.append(g)
        o = f'v{len(nodes)}'; nodes.append((op, G, [[o]], at)); vals.append(o)
    used = {v for n in nodes for g in n[1] for v in g}
    ins = sorted({v for n in nodes for g in n[1] for v in g if v.startswith('p')})
    outs = [n[2][0][0] for n in nodes if n[2][0][0] not in used]
    return nodes, ins, outs
def ir(nodes, ins, T):
    L = [f'func.func @f({", ".join(f"%{v}: {T[v]}" for v in ins)}) {{']
    for op, G, Go, at in nodes:
        a = [v for g in G for v in g]; o = Go[0][0]
        pr = dict(at or {})
        if len(G) > 1 and op.startswith('tensor.'): pr['operandSegmentSizes'] = f'array<i32: {", ".join(str(len(g)) for g in G)}>'
        props = ('<{' + ', '.join(f'{k} = {v}' for k, v in pr.items()) + '}>') if pr and op != 'arith.cmpf' else ''
        if op == 'arith.cmpf': props = '{predicate = 1 : i64}'
        L.append(f'  %{o} = "{op}"({", ".join("%" + v for v in a)}) {props} : ({", ".join(T[v] for v in a)}) -> {T[o]}')
    return '\n'.join(L + ['  return', '}'])
def mlir(t):
    tr, ds = OR.get().verify(t, unreg='!hark.fresh' in t)   # !hark.fresh = 任意其他类型的占位
    if tr == 'ok': return True
    if tr in ('reject', 'crash'): return False
    import re
    if any(re.search(r"'\w+\.\w+' op ", m) and not re.search(r'requires attribute|expected .*attribute|missing|property', m) for _, m in ds): return False   # 解析即校验：op 诊断 = 拒绝
    return None
rng = random.Random(7); st = collections.Counter(); bad = []
for gi in range(N):
    nodes, ins, outs = graph(rng); ports = ins + outs
    try: S = P.derive([(o, G, Go, at) for o, G, Go, at in nodes], ports)
    except SF.Untranslated as e: st['未翻译 ' + str(e.args[0])[:50]] += 1; continue
    # (a) 化简等价（内部值：raw 中被代换的值用代换式回代）
    raw = S.raw
    for x, t in S.sub: raw = z3.substitute(raw, (x, t))
    for a, b, nm in ((S.formula(), raw, '化简过窄'), (raw, S.formula(), '化简过宽')):
        so = z3.Solver(); so.set('timeout', 30000); so.add(*S.wf, a, z3.Not(b)); r = so.check()
        st[f'(a){r}'] += 1
        if r == z3.sat: bad.append((nm, nodes, ports))
    if S.sat() != z3.sat: st['Φ 不可满足'] += 1; continue
    # (b) 从 Φ 取样（秩 ≤ 4，随机加形状约束以分散）
    allv = sorted(S.X); so = z3.Solver(); so.set('timeout', 30000); so.add(S.formula())
    so.add(*[z3.Implies(Ty.is_Sh(S.X[v]), Ty.rk(S.X[v]) <= 4) for v in allv])
    m = None
    for k in range(4):
        if so.check() != z3.sat: break
        m = so.model(); T = {v: TS.show(F.decode(S.value(m, v))) for v in allv}
        mo = mlir(ir(nodes, ins, T)); st[f'(b)MLIR {mo}'] += 1
        if mo is not True: bad.append(('过宽' if mo is False else 'b不可判', ir(nodes, ins, T), OR.get().verify(ir(nodes, ins, T))[1][:2]))
        so.add(z3.Or(*[S.X[p] != m.eval(S.X[p], model_completion=True) for p in ports]))
    # (c) 内部值全消去时双向
    if S.inner: st['(c)有剩余∃'] += 1; continue
    base = rng.choice(['f32', 'f16', 'i32', 'tensor<3x4xf32>', 'tensor<?x4xf16>', 'tensor<2x4xi32>', 'vector<2xf32>', 'tensor<8xf32>'])
    for k in range(6):
        POOL = ['f32', 'f64', 'f16', 'i1', 'i32', 'tensor<2x4xf32>', 'tensor<3x4xf32>', 'tensor<2x4xi1>', 'tensor<8xf32>', 'tensor<?x?xf32>', 'tensor<2x4xf16>', 'vector<2xi1>', 'tensor<3x5xf64>']
        if k % 2 == 0 and m is not None:
            T = {p: TS.show(F.decode(m.eval(S.X[p], model_completion=True))) for p in ports}; T[rng.choice(ports)] = rng.choice(POOL)
        else: T = {v: (base if rng.random() < 0.6 else rng.choice(POOL)) for v in ports}
        so2 = z3.Solver(); so2.set('timeout', 30000); so2.add(S.formula(), *[S.X[p] == F.conc(TS.parse(T[p])) for p in ports])
        r = so2.check(); f = True if r == z3.sat else False if r == z3.unsat else None
        if f is None: st['(c)Φ unknown'] += 1; continue
        mm = so2.model() if f else None
        if f: T.update({v: TS.show(F.decode(S.value(mm, v))) for v in allv if v not in ports})
        else:   # 内部值由代换确定：用任一满足节点约束之外的求值无从得到 ⇒ 用代换式在端口上求值
            m0 = z3.Solver(); m0.add(*[S.X[p] == F.conc(TS.parse(T[p])) for p in ports]); m0.check(); mm = m0.model()
            try: T.update({v: TS.show(F.decode(S.value(mm, v))) for v in allv if v not in ports})
            except Exception: st['(c)内部不可解码'] += 1; continue
        mo = mlir(ir(nodes, ins, T))
        if mo is None:
            st['(c)MLIR不可判'] += 1
            if st['(c)MLIR不可判'] <= 2: print('不可判样例', ir(nodes, ins, T), OR.get().verify(ir(nodes, ins, T))[1][:2])
            continue
        st[f'(c)MLIR{mo}/Φ{f}'] += 1
        if mo is not f: bad.append(('不一致', ir(nodes, ins, T), mo, f))
print(dict(st)); print('问题', len(bad))
for b in bad[:6]: print(b)
