# 显示的复合签名（Ψ ∧ 残余，内部值作 ∃）与 Φ 的差分抽查：从 Φ 取端口样本（应被接受）并单端口扰动（random 类型），
# 比较 sat(Φ ∧ 端口=值) 与 sat(Ψ ∧ 残余 ∧ 端口=值)。Φ 对 MLIR 的一致性另由 compsym_test / recomp_test 抽查。样本检验，非证明。
# 用法：PYTHONPATH=model:dev/sig:<mlir 绑定目录> python3 dev/sig/proj_test.py [每图样本数] [文件名子串,...]
import sys, os, glob, random; N = int(sys.argv[1]) if len(sys.argv) > 1 else 4; ONLY = sys.argv[2].split(',') if len(sys.argv) > 2 else None
sys.argv = ['x', 'arith', '1']
import z3, compsym as CS, sigform as SF, phisym as PS, typesig as TS, importlib
sys.path.insert(0, os.path.dirname(__file__)); T = importlib.import_module('sigform_test'); F = SF.F
rng = random.Random(1); bad = []; tot = {}
for f in sorted(glob.glob('model/signatures/composite/*.mlir')):
    name = os.path.basename(f)
    if ONLY and not any(o in name for o in ONLY): continue
    sl, a, r = CS.from_mlir(open(f).read()); S = CS.derive(sl, a + r)
    CS.register('hark.' + name.split('_', 1)[1][:-5], S, len(a))
    ps, rp, rq, ex = S.project(); PS.ALIAS.clear()
    D = z3.And(*S.wf, *[c for _, c in ps], *[c for _, c in rp + rq])
    def sat(P, eq):
        so = z3.Solver(); so.set('timeout', 30000); so.add(P, *eq); return so.check()
    so = z3.Solver(); so.set('timeout', 30000); so.add(S.formula()); k = 0
    so.add(*[z3.Implies(F.Ty.is_Fn(x), z3.And(F.Ty.ni(x) <= 3, F.Ty.no(x) <= 3)) for x in S.X.values()])   # 取样偏好：函数类型个数小（只影响取样）
    while k < N and so.check() == z3.sat:
        m = so.model(); vals = {p: S.value(m, p) for p in S.ports}; k += 1
        so.add(z3.Or(*[S.X[p] != vals[p] for p in S.ports]))
        ty = {p: TS.show(F.decode(vals[p])) for p in S.ports}
        try: [TS.parse(t) for t in ty.values()]
        except ValueError: tot[(name, '样本类型文本不可解析', '跳过')] = tot.get((name, '样本类型文本不可解析', '跳过'), 0) + 1; continue
        cases = [ty] + [dict(ty, **{p: T.rnd(rng, ty[p])}) for p in [rng.choice(S.ports) for _ in range(3)]]
        for c in cases:
            eq = [S.X[p] == F.conc(TS.parse(t)) for p, t in c.items()]
            x, y = sat(S.formula(), eq), sat(D, eq)
            key = (name, str(x), str(y)); tot[key] = tot.get(key, 0) + 1
            if x != y: bad.append((name, x, y, c))
    print(name, ex, flush=True)
for k, v in sorted(tot.items()): print(*k, v)
print('不一致', len(bad))
for b in bad[:8]: print(b)
