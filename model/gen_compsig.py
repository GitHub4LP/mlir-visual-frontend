# 复合 op 签名表：model/signatures/composite/*.mlir（每个文件一个 func.func，函数体即复合 op 的图）→ model/signatures/composite.txt。
# 端口 = 入口块参数 + 被 return 的值；其余值为内部值：等于端口或由端口唯一定出者消去（Sig.project），其余留作 ∃ 并经 z3 检验与原 Φ 等价。按文件名序登记为 hark.<函数名>，后面的图可把前面的复合 op 当节点用。
# 用法：PYTHONPATH=model:dev/sig:<mlir 绑定目录> python3 model/gen_compsig.py
import sys, os, re, glob, hashlib
sys.argv = ['x', 'arith', '1']
import compsym as CS, sigform as SF, phisym as PS
CACHE = os.environ.get('COMPSIG_CACHE', '/workspace/work/compsig_cache'); os.makedirs(CACHE, exist_ok=True)
KEY = hashlib.sha1(open(PS.__file__, 'rb').read()).hexdigest()[:12]
D = os.path.join(os.path.dirname(__file__), 'signatures')
out, gaps = [], []
for f in sorted(glob.glob(os.path.join(D, 'composite', '*.mlir'))):
    src = open(f).read(); m = re.search(r'func\.func @(\w+)\(', src); name = m.group(1)
    d, i = 1, m.end()
    while d: d += {'(': 1, ')': -1}.get(src[i], 0); i += 1
    srcn = re.findall(r'%(\w+)\s*:', src[m.end():i - 1])
    doc = ' '.join(l.strip('/ ') for l in src.splitlines() if l.startswith('//'))
    try:
        sl, args, ret = CS.from_mlir(src)
        S = CS.derive(sl, args + ret)
        CS.register('hark.' + name, S, len(args))
        ren = dict(zip(args, ['%' + x for x in srcn]))
        rn = lambda t: re.sub(r'%arg\d+\b', lambda q: ren.get(q.group(0), q.group(0)), t)
        ck = os.path.join(CACHE, hashlib.sha1((KEY + src).encode()).hexdigest()[:16] + '.txt')
        if os.path.exists(ck): body = open(ck).read()
        else:
            ps, rp, rq, ex = S.project()
            ivs = sorted({str(c) for _, a in rq for c in PS._consts(a) if str(c) in S.inner})
            lines = [x for x in (PS.lab(o) for o, _ in rp + rq) if x != '⊤']
            ivs = ivs + list(PS.EPS); PS.ALIAS.clear()
            hd = f'({", ".join(S.ports)}): ' + (f'∃ {", ".join(ivs)}. ' if ivs else '')
            body = hd + ('\n  ' + '\n  ∧ '.join(lines) if lines else '⊤（端口摘要即签名）') + '\n' + '\n'.join('  · ' + n for n, _ in ps) + f'\n  （消去：{ex}）'
            open(ck, 'w').write(body)
        rw = sorted(SF.SHIFT_OPS & set(re.findall(r'\b([a-z_]+\.[a-z_.]+)\b', src)))     # 见 signatures/rank_window.txt
        if rw: body += f'\n  （秩 ≤ W 时精确：含 {"、".join(rw)}）'
        out.append(f'## hark.{name}   （{os.path.basename(f)}：{doc}）\n' + rn(body))
    except SF.Untranslated as e: gaps.append((name, str(e.args[0])[:150]))
    print(name, file=sys.stderr, flush=True)
with open(os.path.join(D, 'composite.txt'), 'w') as fo:
    fo.write(f'# 复合 op：{len(out)} 个已推导，{len(gaps)} 个缺口（由 model/gen_compsig.py 从 signatures/composite/*.mlir 生成，勿手改）\n'
             '# 与原生签名同一词汇、同一格式；已登记的复合 op 可作节点再组合（compsym.register）。\n\n' + '\n\n'.join(out))
    fo.write('\n\n# 缺口\n' + '\n'.join(f'- {o}：{w}' for o, w in gaps) + '\n')
print('composite', len(out), len(gaps))
