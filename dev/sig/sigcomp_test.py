# 第 104 轮：复合 op 签名 Φ_graph = ∃内部值. ⋀ Φ_op（原生公式按连线代换），与 MLIR 对照。
# 随机图：k 个已翻译的 arith op，输入取已有值或新外部参数；结果全作内部值（另随机暴露若干为外部结果）。
import sys, random, collections, json, z3
sys.setrecursionlimit(20000)
import sigform as SF, tyform as F, typesig as TS, odsjson as J, oracle as OR, lazy as LZ
import sigform_test as T0   # 复用 rnd / OK_ATTR（导入时不跑：见 __main__ 守卫）
LZ.DIMHI = 64; U = SF.make_U(3)
OPS = [op for op in J.ops('arith') if op not in ('arith.constant', 'arith.select', 'arith.scaling_extf', 'arith.scaling_truncf')]
def build(rng, k):
    nodes, vals, ext = [], [], []
    for i in range(k):
        op = rng.choice(OPS); S = SF.O.lookup(op)[1]
        ins = []
        for _ in S['ins']:
            if vals and rng.random() < 0.6: ins.append(rng.choice(vals))
            else: v = f'a{len(ext)}'; ext.append(v); ins.append(v)
        outs = [f'v{i}_{j}' for j in range(len(S['outs']))]
        nodes.append((op, ins, outs)); vals += outs
    return nodes, ext, vals
def phi_graph(nodes, ext, vals):
    X = {v: z3.Const(v, F.Ty) for v in ext + vals}
    cs = []
    for op, ins, outs in nodes:
        f, _ = SF.phi('arith', op, [X[v] for v in ins], [X[v] for v in outs], U); cs.append(f)
    return z3.And(*cs), X
def text(nodes, ext, ty):
    a = ', '.join(f'%{v}: {ty[v]}' for v in ext)
    body = []
    for op, ins, outs in nodes:
        r = f'%{outs[0]}' if len(outs) == 1 else '%' + outs[0].rsplit('_', 1)[0] + f':{len(outs)}'
        body.append(f'  {r} = "{op}"({", ".join("%" + v for v in ins)}) {T0.OK_ATTR.get(op, "")} : ({", ".join(ty[v] for v in ins)}) -> ({", ".join(ty[v] for v in outs)})')
    t = f'func.func @f({a}) {{\n' + '\n'.join(body) + '\n  return\n}'
    # 多结果 op 的值名 %vI#j
    for op, ins, outs in nodes:
        if len(outs) > 1:
            for j, o in enumerate(outs): t = t.replace(f'%{o})', f'%{o.rsplit("_",1)[0]}#{j})').replace(f'%{o},', f'%{o.rsplit("_",1)[0]}#{j},')
    return t
def mlir(t):
    tr, ds = OR.get().verify(t)
    if tr == 'ok': return True
    if tr in ('reject', 'crash'): return False
    if any("'arith." in m for _, m in ds): return False
    return None
if __name__ == '__main__':
    rng = random.Random(7); st = collections.Counter(); bad = []
    G = int(sys.argv[1]) if len(sys.argv) > 1 else 30
    for g in range(G):
        nodes, ext, vals = build(rng, rng.randint(2, 5))
        Phi, X = phi_graph(nodes, ext, vals)
        s = z3.Solver(); s.set('timeout', 30000); s.add(Phi)
        r = s.check(); st[f'图/Φ {r}'] += 1
        if r != z3.sat: continue
        for k in range(8):
            if s.check() != z3.sat: break
            m = s.model(); ty = {v: TS.show(F.decode(m.eval(X[v], model_completion=True))) for v in X}
            mo = mlir(text(nodes, ext, ty)); st[f'取样/MLIR {mo}'] += 1
            if mo is not True: bad.append(('过宽?', nodes, ty, mo))
            s.add(z3.Or(*[X[v] != m.eval(X[v], model_completion=True) for v in ext]))   # 换一组外部类型
            # 扰动一个值（外部或内部），整体与 MLIR 对照
            ty2 = dict(ty); v = rng.choice(list(ty2)); ty2[v] = T0.rnd(rng, ty2[v])
            try: tv = {u: F.conc(TS.parse(t)) for u, t in ty2.items()}
            except Exception: continue
            mo2 = mlir(text(nodes, ext, ty2))
            if mo2 is None: st['扰动/MLIR不可判'] += 1; continue
            s2 = z3.Solver(); s2.set('timeout', 30000); s2.add(Phi, *[X[u] == tv[u] for u in tv])
            r2 = s2.check(); f = True if r2 == z3.sat else False if r2 == z3.unsat else None
            st[f'扰动/MLIR{mo2}/Φ{f}'] += 1
            if f is not mo2: bad.append(('扰动不一致', nodes, ty2, mo2, f))
            # ∃：只固定外部参数，内部值留给求解器（最大范围的投影）
            s3 = z3.Solver(); s3.set('timeout', 30000); s3.add(Phi, *[X[u] == tv[u] for u in ext])
            r3 = s3.check(); st[f'∃投影/{r3}'] += 1
            if r3 == z3.sat:   # 见证：求解器给的内部类型交 MLIR
                m3 = s3.model(); ty3 = {u: TS.show(F.decode(m3.eval(X[u], model_completion=True))) for u in X}
                mo3 = mlir(text(nodes, ext, ty3)); st[f'∃见证/MLIR {mo3}'] += 1
                if mo3 is not True: bad.append(('∃见证被拒', nodes, ty3, mo3))
            elif mo2 is True: bad.append(('∃投影漏', nodes, ty2))
    print(json.dumps(st, ensure_ascii=False, indent=0)); print('问题', len(bad))
    for b in bad[:6]: print(' ', str(b)[:600])
