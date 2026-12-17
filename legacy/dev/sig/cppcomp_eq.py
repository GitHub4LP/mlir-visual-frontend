# 编译出的 C++ verify 公式 vs 现有人工规则（sigform.OPRULE/DECLRULE）：在 Φ_op 其余部分下 z3 判等价。用法：cppcomp_eq.py op,…
import sys, os, json, glob; ops = sys.argv[1].split(','); sys.argv = ['x', 'arith', '1']; os.environ['CPPCOMP'] = '0'   # 基准只含人工条目
import z3, sigform as SF, cppcomp as CC
ATT = {}; U = SF.make_U()
for f in sorted(glob.glob('model/signatures/instances/attrs_*.json')): ATT.update(json.load(open(f)))
if os.environ.get('EQ_ATTRS'): ATT.update({o: json.loads(os.environ['EQ_ATTRS']) for o in ops})   # 覆盖属性上下文
for op in ops:
    d = op.split('.')[0]; L = SF.O.lookup(op)
    if L is None: print(op, '无签名'); continue
    S0 = L[1]
    NS = [int(x) for x in os.environ['EQ_N'].split(',')] if os.environ.get('EQ_N') else [1] * len(S0['ins'] + S0['outs'])   # 各端口组个数（变长组可指定）
    G = [[z3.Const(f'{a[0]}{i}', SF.Ty) for i in range(k)] for a, k in zip(S0['ins'] + S0['outs'], NS)]
    Gi, Go = G[:len(S0['ins'])], G[len(S0['ins']):]
    try:
        f = CC.compile_verify(d, op)
        tab = SF.DECLRULE if op in SF.DECLRULE else SF.OPRULE if op in SF.OPRULE else None
        if tab is None: print(op, '无人工规则'); continue
        hand = tab[op]
        SF._CUR_ATTRS[0] = ATT.get(op) or {}; SF._CUR_OP[0] = op
        comp = f(*G)
        hd = hand(*G)
        base, _ = SF.phi_g(d, op, Gi, Go, U, allow_regions=True, attrs=ATT.get(op))
        if os.environ.get('EQ_RK_LE_W'): base = z3.And(base, *[SF.Ty.rk(t) <= SF.RMAX - 1 for g in G for t in g])   # 只在秩 < W 内判（rank_window 类 op）
        s = z3.Solver(); s.set('timeout', 20000); s.add(base, hd != comp); r = s.check()
        print(op, {'unsat': '等价', 'sat': '不等价', 'unknown': 'unknown'}[str(r)], (str(s.model())[:300] if r == z3.sat else ''))
    except SF.Untranslated as e: print(op, '未译', e.args[0])
    except Exception as e: print(op, 'EXC', repr(e)[:200])
