# 12-13：opdsl yaml 命名 linalg op 的 Φ 与 MLIR 差分抽查（自定义语法 ins/outs；从 Φ 取样 + 单端口扰动）。
# 用法：linalg_named_diff.py [每 op 样本数] [op 子串,...]
import sys, os, random, collections, z3; os.environ.setdefault('TYCOL', '1'); N = int(sys.argv[1]) if len(sys.argv) > 1 else 4
ONLY = sys.argv[2].split(',') if len(sys.argv) > 2 else None; sys.argv = ['x', 'linalg', '1']
import sigform as SF, typesig as TS, oracle as OR, nfrules as NR, phisym as PS
F = SF.F
ELS = ['f16', 'bf16', 'f32', 'f64', 'i1', 'i8', 'i32', 'index', 'complex<f32>', 'si8']
EXTRA = {'linalg.transpose': (1, 1, {'permutation': 'array<i64: 1, 0>'}, 'permutation = [1, 0]'),
         'linalg.transpose/3': (1, 1, {'permutation': 'array<i64: 2, 0, 1>'}, 'permutation = [2, 0, 1]'),
         'linalg.broadcast': (1, 1, {'dimensions': 'array<i64: 1>'}, 'dimensions = [1]'),
         'linalg.matmul': (2, 1, None, None),
         'linalg.batch_matmul': (2, 1, None, None),
         'linalg.batch_reduce_matmul': (2, 1, None, None),
         'linalg.matmul/bc': (2, 1, {'indexing_maps': '[affine_map<(d0, d1, d2) -> (d2)>, affine_map<(d0, d1, d2) -> (d2, d1)>, affine_map<(d0, d1, d2) -> (d0, d1)>]'}, 'P:indexing_maps = [affine_map<(d0, d1, d2) -> (d2)>, affine_map<(d0, d1, d2) -> (d2, d1)>, affine_map<(d0, d1, d2) -> (d0, d1)>]'),
         'linalg.contract': (2, 1, {'indexing_maps': '[affine_map<(d0, d1, d2) -> (d0, d2)>, affine_map<(d0, d1, d2) -> (d2, d1)>, affine_map<(d0, d1, d2) -> (d0, d1)>]'}, 'P:indexing_maps = [affine_map<(d0, d1, d2) -> (d0, d2)>, affine_map<(d0, d1, d2) -> (d2, d1)>, affine_map<(d0, d1, d2) -> (d0, d1)>]'),
         'linalg.elementwise': (2, 1, {'kind': '#linalg.elementwise_kind<add>', 'indexing_maps': '[affine_map<(d0, d1) -> (d0, d1)>, affine_map<(d0, d1) -> (d1)>, affine_map<(d0, d1) -> (d0, d1)>]'}, 'P:kind=#linalg.elementwise_kind<add> indexing_maps = [affine_map<(d0, d1) -> (d0, d1)>, affine_map<(d0, d1) -> (d1)>, affine_map<(d0, d1) -> (d0, d1)>]'),
         'linalg.elementwise/exp': (1, 1, {'kind': '#linalg.elementwise_kind<exp>', 'indexing_maps': '[affine_map<(d0, d1) -> (d0, d1)>, affine_map<(d0, d1) -> (d0, d1)>]'}, 'P:kind=#linalg.elementwise_kind<exp> indexing_maps = [affine_map<(d0, d1) -> (d0, d1)>, affine_map<(d0, d1) -> (d0, d1)>]'),
         'linalg.elementwise/sel': (3, 1, {'kind': '#linalg.elementwise_kind<select>', 'indexing_maps': '[affine_map<(d0) -> (d0)>, affine_map<(d0) -> (d0)>, affine_map<(d0) -> (d0)>, affine_map<(d0) -> (d0)>]'}, 'P:kind=#linalg.elementwise_kind<select> indexing_maps = [affine_map<(d0) -> (d0)>, affine_map<(d0) -> (d0)>, affine_map<(d0) -> (d0)>, affine_map<(d0) -> (d0)>]'),
         'linalg.broadcast/0': (1, 1, {'dimensions': 'array<i64: 0, 2>'}, 'dimensions = [0, 2]')}
def text(op, ins, outs, res, suf=None):
    a = ins + outs; hd = ', '.join(f'%a{i}: {t}' for i, t in enumerate(a))
    vi = ', '.join(f'%a{i}' for i in range(len(ins))); vo = ', '.join(f'%a{i}' for i in range(len(ins), len(a)))
    pre = ''
    if suf and suf.startswith('P:'): pre, suf = ' ' + suf[2:], None
    tail = f' {suf}' if suf else f' -> {", ".join(res)}'
    return (f'func.func @f({hd}) {{\n  %r = {op}{pre} ins({vi} : {", ".join(ins)}) outs({vo} : {", ".join(outs)}){tail}\n  return\n}}')
def verdict(t):
    r, ds = OR.get().verify(t)
    if r == 'ok': return True
    if r in ('reject', 'crash', 'verify'): return False
    if any('linalg' in m or "op " in m for _, m in ds): return False
    return None
def perturb(rng, t):
    p = TS.parse(t)
    if TS.shaped(p) and p[1] is not None and rng.random() < 0.6:
        ds = list(p[1])
        if ds and rng.random() < 0.7: i = rng.randrange(len(ds)); ds[i] = rng.choice([1, 2, 3, 5, None])
        else: ds = ds[:-1] if ds and rng.random() < 0.5 else ds + [2]
        return TS.show((p[0], tuple(ds), p[2]) + tuple(p[3:]))
    e = rng.choice(ELS)
    return TS.show((p[0], p[1], TS.parse(e)) + tuple(p[3:])) if TS.shaped(p) else e
def main():
    rng = random.Random(3); st = collections.Counter(); bad = []
    items = [('linalg.' + nm, so) for nm, so in NR.linalg_yaml().items()] + [(k, None) for k in EXTRA]
    for key, so in items:
        op = key.split('/')[0]; nm = op.split('.', 1)[1]; at = None; suf = None
        if ONLY and not any(x == nm or x == op or x == key for x in ONLY): continue
        if so is None: ni, no, at, suf = EXTRA[key]
        else: k = [a['kind'] for a in so['args']]; ni = sum(x in ('input_tensor', 'scalar') for x in k); no = k.count('output_tensor')
        Pi = [z3.Const(f'i{j}', F.Ty) for j in range(ni)]; Po = [z3.Const(f'o{j}', F.Ty) for j in range(no)]; Pr = [z3.Const(f'r{j}', F.Ty) for j in range(no)]
        try: Phi = SF.phi_g('linalg', op, [Pi, Po], [Pr], PS.U(), attrs=at)[0]
        except SF.Untranslated as e: st['未译'] += 1; print('未译', op, e.args[0]); continue
        s = z3.Solver(); s.set('timeout', 30000); s.add(Phi)
        s.add(*[z3.Implies(F.Ty.is_Sh(P), z3.And(F.Ty.rk(P) <= 6, *[z3.Or(D(P) == -1, z3.And(D(P) >= 0, D(P) <= 6)) for D in F.DIMS])) for P in Pi + Po + Pr])
        for j in range(N):
            s.push()
            if rng.random() < 0.5: s.add(SF.isF(SF.elt(Po[0])) if rng.random() < 0.5 else SF.isI(SF.elt(Po[0])))
            if rng.random() < 0.5: s.add(*[SF.isT(P) for P in Pi])
            r = s.check()
            if r != z3.sat: s.pop(); r = s.check()
            else: m = s.model(); s.pop()
            if r != z3.sat: st['Φ耗尽' if r == z3.unsat else 'Φ超时'] += 1; break
            if 'm' not in dir() or m is None: m = s.model()
            ts = [TS.show(F.decode(m.eval(P, model_completion=True))) for P in Pi + Po + Pr]
            s.add(z3.Or(*[P != m.eval(P, model_completion=True) for P in Pi + Po + Pr])); m = None
            cases = [(ts, True)]
            for _ in range(3):
                t2 = list(ts); i = rng.randrange(len(t2)); t2[i] = perturb(rng, t2[i])
                if i >= ni and i < ni + no and rng.random() < 0.7: t2[i + no] = t2[i]       # 输出与结果同改（DPS）
                if suf and not suf.startswith('P:'): t2[ni + no:] = t2[ni:ni + no]
                cases.append((t2, None))
            for tt, _ in cases:
                try: tv = [F.conc(TS.parse(t)) for t in tt]
                except Exception: continue
                mo = verdict(text(op, tt[:ni], tt[ni:ni + no], tt[ni + no:], suf))
                if mo is None: st['MLIR不可判'] += 1; continue
                s2 = z3.Solver(); s2.set('timeout', 30000); s2.add(Phi, *[P == v for P, v in zip(Pi + Po + Pr, tv)])
                f = s2.check(); f = True if f == z3.sat else False if f == z3.unsat else None
                st[f'MLIR{mo}/Φ{f}'] += 1
                if f is not mo: bad.append((op, tt, mo, f))
    for k, v in sorted(st.items()): print(k, v)
    print('不一致', len(bad))
    for b in bad[:12]: print(b)
if __name__ == '__main__': main()
