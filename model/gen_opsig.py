# 原生 op 签名数据（批量生成，与复合签名同一格式）：每个 op = 单节点图的 phisym.derive。
# 输出 model/signatures/<方言>.txt：签名 + 各端口最大范围摘要；译不了的列入缺口并写原因。
# 可变/可选端口组各取 1 个值；需属性的 op 用 model/signatures/instances/attrs_*.json 中的一组属性（签名对属性是一族公式，此处为其一个实例）。
import sys, os, json, glob; dia = sys.argv[1]; sys.argv = ['x', dia, '1']
import phisym as P, sigform as SF, odsjson as J
ATT = {}
for f in sorted(glob.glob(os.path.join(os.path.dirname(__file__), 'signatures', 'instances', 'attrs_*.json'))): ATT.update(json.load(open(f)))
out, gaps = [], []
# 区域结构实例（图定下后给定；签名对结构是一族公式，此处为其一个实例）：区域 → 块 → 参数名、终结子、终结子操作数名
def B(args, last, term, regs=None): return {'args': args, 'last': last, 'term': term, **({'regs': regs} if regs else {})}   # regs：终结子自身的区域（如 scf.reduce）
REGSPEC = {
    'tensor.generate': [[B(['body.i0'], 'tensor.yield', ['body.yield'])]],
    'tensor.pad': [[B(['body.i0', 'body.i1'], 'tensor.yield', ['body.yield'])]],
    'func.func': [[B(['body.arg0'], 'func.return', ['body.ret0'])]],
    'scf.for': [[B(['body.iv', 'body.iter0'], 'scf.yield', ['body.yield0'])]],
    'scf.if': [[B([], 'scf.yield', ['then.yield0'])], [B([], 'scf.yield', ['else.yield0'])]],
    'affine.for': [[B(['body.iv', 'body.iter0'], 'affine.yield', ['body.yield0'])]],
    'affine.if': [[B([], 'affine.yield', ['then.yield0'])], [B([], 'affine.yield', ['else.yield0'])]],
    'affine.parallel': [[B(['body.iv0', 'body.iv1'], 'affine.yield', ['body.yield0'])]],
    'scf.while': [[B(['before.arg0'], 'scf.condition', ['before.cond', 'before.cond0'])], [B(['after.arg0'], 'scf.yield', ['after.yield0'])]],
    'scf.execute_region': [[B([], 'scf.yield', ['body.yield0'])]],
    'scf.index_switch': [[B([], 'scf.yield', ['default.yield0'])], [B([], 'scf.yield', ['case0.yield0'])]],
    'scf.parallel': [[B(['body.iv0'], 'scf.reduce', ['body.red0'], [[B(['red.lhs', 'red.rhs'], 'scf.reduce.return', ['red.ret'])]])]],
    'scf.forall': [[B(['body.iv0', 'body.out0'], 'scf.forall.in_parallel', [], [[B([], None, [])]])]],
    'scf.forall.in_parallel': [[B([], None, [])]],
    'scf.reduce': [[B(['red.lhs', 'red.rhs'], 'scf.reduce.return', ['red.ret'])]],
    'memref.generic_atomic_rmw': [[B(['body.cur'], 'memref.atomic_yield', ['body.yield'])]],
    'memref.alloca_scope': [[B([], 'memref.alloca_scope.return', ['body.ret0'])]],
    'vector.mask': [[B([], 'vector.yield', ['body.yield0'])]],
    'linalg.generic': [[B(['body.in0', 'body.out0'], 'linalg.yield', ['body.yield0'])]],
    'linalg.map': [[B(['body.in0', 'body.init0'], 'linalg.yield', ['body.yield0'])]],
    'linalg.reduce': [[B(['body.in0', 'body.init0'], 'linalg.yield', ['body.yield0'])]],     # 空 mask 实例（被包裹 op 的期望掩码在复合签名中由图给定）
}
def _yaml_arity(op):
    if not op.startswith('linalg.'): return {}
    import nfrules as NR
    if op in ('linalg.matmul', 'linalg.batch_matmul', 'linalg.batch_reduce_matmul', 'linalg.contract', 'linalg.elementwise'): return {'inputs': 2, 'outputs': 1}
    so = NR.linalg_yaml().get(op.split('.', 1)[1])
    if so is None: return {}
    k = [a['kind'] for a in so['args']]
    return {'inputs': sum(x in ('input_tensor', 'scalar') for x in k), 'outputs': k.count('output_tensor')}
ONLY = os.environ.get('GEN_ONLY')
for op in J.ops(dia):
    if (ONLY and op != ONLY) or os.environ.get('GEN_MERGE'): continue
    L = SF.O.lookup(op)
    if L is None: gaps.append((op, '无 ODS 签名')); continue
    S0 = L[1]; seen = {}
    def nm(n):
        n = n or 'v'; seen[n] = seen.get(n, 0) + 1; return n if seen[n] == 1 else f'{n}{seen[n]}'
    ar = _yaml_arity(op)        # opdsl 命名 op：inputs/outputs 的个数由 yaml 定
    gi = [[nm(a[0]) for _ in range(ar.get(a[0], 1))] for a in S0['ins']]; go = [[nm(a[0]) for _ in range(ar.get(a[0], 1))] for a in S0['outs']]
    rg = REGSPEC.get(op)
    ports = [v for g in gi + go for v in g] + ([v for reg in rg for b in reg for v in b['args'] + b['term'] + [x for r2 in b.get('regs') or [] for b2 in r2 for x in b2['args'] + b2['term']]] if rg else [])
    try:
        nodes = [(op, gi, go, ATT.get(op), rg)]
        for reg in rg or []:                     # 终结子是区域里的节点：按其 ODS 端口切分操作数
            for b in reg:
                if b['last'] is None: continue          # 无终结子的块（NoTerminator，如 in_parallel 体）
                TS0 = SF.O.lookup(b['last'])[1]; rest = list(b['term']); grp = []
                for a in TS0['ins']:
                    if a[2] == 'one': grp.append(rest[:1]); rest = rest[1:]
                    else: grp.append(rest); rest = []
                nodes.append((b['last'], grp, [], None, b.get('regs')))
                for r2 in b.get('regs') or []:
                    for b2 in r2:
                        if b2['last'] is None: continue
                        TS2 = SF.O.lookup(b2['last'])[1]; rest2 = list(b2['term']); g2 = []
                        for a in TS2['ins']:
                            if a[2] == 'one': g2.append(rest2[:1]); rest2 = rest2[1:]
                            else: g2.append(rest2); rest2 = []
                        nodes.append((b2['last'], g2, []))
        S = P.derive(nodes, ports)
        BUD = float(os.environ.get('GEN_FACT_BUDGET', '0')); import time as _t; t0 = _t.time(); fs = []
        for p in ports:     # 端口摘要只是 Φ 的显示投影；GEN_FACT_BUDGET 秒用尽后其余端口不算（如实标出），Φ 本身不受影响
            fs.append(S.facts(p, tmo=5000) if not BUD or _t.time() - t0 < BUD else f'{p}：摘要未算（求解超过 {BUD:g} 秒；Φ 完整）')
        out.append(f'## {op}' + (f'   属性实例 {ATT[op]}' if ATT.get(op) else '') + (f'   区域实例 ' + ' | '.join('; '.join(f"({', '.join(b['args'])}) … {b['last']}({', '.join(b['term'])})" for b in reg) for reg in rg) if rg else '') + '\n' + S.show() + '\n' + '\n'.join('  · ' + f for f in fs))
    except SF.Untranslated as e: gaps.append((op, str(e.args[0])[:150]))
    except Exception as e: gaps.append((op, 'EXC ' + repr(e)[:150]))
    print(op, file=sys.stderr, flush=True)
if ONLY:     # 单 op 模式（每 op 独立进程，限内存）：结果写 JSON 片段，由 GEN_MERGE 汇总
    json.dump({'out': out, 'gaps': gaps}, open(os.environ['GEN_FRAG'], 'w'), ensure_ascii=False); sys.exit(0)
if os.environ.get('GEN_MERGE'):
    out, gaps = [], []
    for op in J.ops(dia):
        fp = os.path.join(os.environ['GEN_MERGE'], op + '.json')
        if not os.path.exists(fp): gaps.append((op, '生成进程超时或超内存')); continue
        d = json.load(open(fp)); out += d['out']; gaps += [tuple(g) for g in d['gaps']]
os.makedirs('model/signatures', exist_ok=True)
with open(f'model/signatures/{dia}.txt', 'w') as f:
    f.write(f'# {dia}：{len(out)} 个 op 已入词汇，{len(gaps)} 个缺口（由 model/gen_opsig.py 生成，勿手改）\n\n' + '\n\n'.join(out))
    f.write('\n\n# 缺口\n' + '\n'.join(f'- {o}：{w}' for o, w in gaps) + '\n')
print(dia, len(out), len(gaps))
