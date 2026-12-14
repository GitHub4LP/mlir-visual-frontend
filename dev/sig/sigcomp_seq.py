# 第 106 轮：无界词汇下的复合签名 Φ_graph = ∃内部. ⋀Φ_op，检验其范围不受有界 U（秩≤3、维≤64）限制。
# 每图：求一组“越界”外部类型（某端口秩≥5 且某维≥1000），见证交 MLIR；再扰动对照。
import os, sys, random, collections, json, types, z3
os.environ['TYCOL'] = '1'; sys.setrecursionlimit(20000)
import sigform as SF, typesig as TS
import sigcomp_test as C
Fs = SF.F; W = types.SimpleNamespace(Ty=Fs.Ty, conc=Fs.conc, decode=None)
C.F = W; C.U = SF.make_U(); T0 = C.T0
def big(X, ext):   # 某外部端口为有秩形状、秩≥5、首维≥1000
    Ty = Fs.Ty; cs = []
    for v in ext:
        t = X[v]; cs.append(z3.And(Ty.is_Sh(t), Ty.rk(t) >= 5, Ty.rk(t) <= 12, Fs.DIMS[0](t) >= 1000, *[z3.Or(D(t) <= 4096) for D in Fs.DIMS]))
    return z3.Or(*cs)
if __name__ == '__main__':
    rng = random.Random(11); st = collections.Counter(); bad = []
    for g in range(int(sys.argv[1]) if len(sys.argv) > 1 else 20):
        nodes, ext, vals = C.build(rng, rng.randint(2, 5))
        Phi, X = C.phi_graph(nodes, ext, vals)
        s = z3.Solver(); s.set('timeout', 60000); s.add(Phi, big(X, ext))
        r = s.check(); st[f'越界见证/Φ {r}'] += 1
        if r != z3.sat: 
            if r == z3.unsat:
                s0 = z3.Solver(); s0.set('timeout', 60000); s0.add(Phi); r0 = s0.check(); st[f'越界unsat时/Φ本身 {r0}'] += 1
                if r0 != z3.unsat: bad.append(('越界不可满足但Φ可满足', [n[0] for n in nodes], r0)) 
            continue
        m = s.model(); ty = {v: TS.show(Fs.decode(m.eval(X[v], model_completion=True))) for v in X}
        mo = C.mlir(C.text(nodes, ext, ty)); st[f'越界见证/MLIR {mo}'] += 1
        if mo is not True: bad.append(('见证被拒', nodes, ty, mo))
        for k in range(4):   # 扰动
            ty2 = dict(ty); v = rng.choice(list(ty2)); ty2[v] = T0.rnd(rng, ty2[v])
            try: tv = {u: Fs.conc(TS.parse(t)) for u, t in ty2.items()}
            except Exception: continue
            mo2 = C.mlir(C.text(nodes, ext, ty2))
            if mo2 is None: st['扰动/MLIR不可判'] += 1; continue
            s2 = z3.Solver(); s2.set('timeout', 60000); s2.add(Phi, *[X[u] == tv[u] for u in tv])
            r2 = s2.check(); f = True if r2 == z3.sat else False if r2 == z3.unsat else None
            st[f'扰动/MLIR{mo2}/Φ{f}'] += 1
            if f is not mo2: bad.append(('扰动不一致', [n[0] for n in nodes], ty2, mo2, f))
    print(json.dumps(st, ensure_ascii=False, indent=0)); print('问题', len(bad))
    for b in bad[:8]: print(' ', str(b)[:500])
