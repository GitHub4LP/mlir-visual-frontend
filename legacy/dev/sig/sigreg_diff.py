# 区域 op 的 Φ 与 MLIR 差分抽查：从 Φ 取样（含块参数/终结子端口）+ 单端口扰动，拼成带区域的通用形式 IR 交 MLIR 判定。
import sys, random, os; os.environ.setdefault('TYCOL', '1'); NARG = int(sys.argv[1]) if len(sys.argv) > 1 else 6; sys.argv = ['x', 'scf', '1']
import z3, phisym as P, sigform as SF, typesig as TS, oracle as OR, json
sys.path.insert(0, os.path.dirname(__file__))
import importlib; T = importlib.import_module('sigform_test')
F = SF.F
def B(args, last, term, ops=()):
    b = {'args': args, 'last': last, 'term': term, 'ops': list(ops), 'nops': len(ops) + 1}
    if ops: wn, wi, wo, wa = ops[0]; b['first'] = {'op': wn, 'ins': [v for g in wi for v in g], 'outs': [v for g in wo for v in g], 'attrs': dict(wa or {})}
    return b   # ops：块内终结子前的 op (名, 输入, 输出, 属性)
ONLY = os.environ.get('SR_ONLY')
SPEC = {   # op → (输入组, 输出组, 区域结构, 属性)
    'tensor.generate': ([['e0']], [['r0']], [[B(['gi0'], 'tensor.yield', ['gy'])]], None),
    'tensor.pad': ([['src'], ['l0'], ['h0']], [['r0']], [[B(['pi0', 'pi1'], 'tensor.yield', ['py'])]], {'static_low': 'array<i64: 1, -9223372036854775808>', 'static_high': 'array<i64: 2, -9223372036854775808>'}),
    'scf.for': ([['lb'], ['ub'], ['st'], ['i0']], [['r0']], [[B(['iv', 'it0'], 'scf.yield', ['y0'])]], None),
    'scf.if': ([['c']], [['r0']], [[B([], 'scf.yield', ['t0'])], [B([], 'scf.yield', ['e0'])]], None),
    'scf.while': ([['i0']], [['r0']], [[B(['ba0'], 'scf.condition', ['bc', 'bc0'])], [B(['aa0'], 'scf.yield', ['ay0'])]], None),
    'scf.execute_region': ([], [['r0']], [[B([], 'scf.yield', ['y0'])]], None),
    'vector.mask': ([['m'], []], [['r0']], [[B([], 'vector.yield', ['y0'])]], None),
    'vector.mask/pt': ([['m'], ['pt']], [['r0']], [[B([], 'vector.yield', ['y0'])]], None),
    'vector.mask/red': ([['m'], []], [['r0']], [[B([], 'vector.yield', ['y0'], [('vector.reduction', [['wv'], []], [['y0']], {'kind': '#vector.kind<add>'})])]], None),
    'vector.mask/tr': ([['m'], []], [['r0']], [[B([], 'vector.yield', ['y0'], [('vector.transfer_read', [['ws'], ['wi'], ['wp'], []], [['y0']], {'permutation_map': 'affine_map<(d0) -> (d0)>', 'in_bounds': '[false]', 'operandSegmentSizes': 'array<i32: 1, 1, 1, 0>'})])]], None),
    'vector.mask/tr_pt': ([['m'], ['pt']], [['r0']], [[B([], 'vector.yield', ['y0'], [('vector.transfer_read', [['ws'], ['wi'], ['wp'], []], [['y0']], {'permutation_map': 'affine_map<(d0) -> (d0)>', 'in_bounds': '[false]', 'operandSegmentSizes': 'array<i32: 1, 1, 1, 0>'})])]], None),
    'vector.mask/red_pt': ([['m'], ['pt']], [['r0']], [[B([], 'vector.yield', ['y0'], [('vector.reduction', [['wv'], []], [['y0']], {'kind': '#vector.kind<add>'})])]], None),
    'linalg.generic/tr': ([['a'], ['o']], [['r0']], [[B(['ba', 'bo'], 'linalg.yield', ['y0'])]], {'indexing_maps': '[affine_map<(d0, d1) -> (d1, d0)>, affine_map<(d0, d1) -> (d0, d1)>]', 'iterator_types': '[#linalg.iterator_type<parallel>, #linalg.iterator_type<parallel>]'}),
    'linalg.generic/mm': ([['a', 'b'], ['o']], [['r0']], [[B(['ba', 'bb', 'bo'], 'linalg.yield', ['y0'])]], {'indexing_maps': '[affine_map<(d0, d1, d2) -> (d0, d2)>, affine_map<(d0, d1, d2) -> (d2, d1)>, affine_map<(d0, d1, d2) -> (d0, d1)>]', 'iterator_types': '[#linalg.iterator_type<parallel>, #linalg.iterator_type<parallel>, #linalg.iterator_type<reduction>]'}),
    'linalg.generic/conv': ([['a', 'b'], ['o']], [['r0']], [[B(['ba', 'bb', 'bo'], 'linalg.yield', ['y0'])]], {'indexing_maps': '[affine_map<(d0, d1) -> (d0 * 2 + d1)>, affine_map<(d0, d1) -> (d1)>, affine_map<(d0, d1) -> (d0)>]', 'iterator_types': '[#linalg.iterator_type<parallel>, #linalg.iterator_type<reduction>]'}),
    'linalg.generic/sc': ([['a', 'c'], ['o']], [['r0']], [[B(['ba', 'bc', 'bo'], 'linalg.yield', ['y0'])]], {'indexing_maps': '[affine_map<(d0) -> (d0)>, affine_map<(d0) -> ()>, affine_map<(d0) -> (d0)>]', 'iterator_types': '[#linalg.iterator_type<parallel>]'}),
    'linalg.map': ([['a', 'b'], ['o']], [['r0']], [[B(['ba', 'bb', 'bo'], 'linalg.yield', ['y0'])]], None),
    'linalg.reduce': ([['a'], ['o']], [['r0']], [[B(['ba', 'bo'], 'linalg.yield', ['y0'])]], {'dimensions': 'array<i64: 1>'}),
    'linalg.reduce/2': ([['a', 'b'], ['o', 'p']], [['r0', 'r1']], [[B(['ba', 'bb', 'bo', 'bp'], 'linalg.yield', ['y0', 'y1'])]], {'dimensions': 'array<i64: 0, 2>'}),
    'linalg.softmax': ([['a'], ['o']], [['r0']], [], {'dimension': '1 : i64'}),
    'linalg.winograd_filter_transform': ([['a'], ['o']], [['r0']], [], {'fmr': '0 : i32'}),
    'linalg.winograd_input_transform': ([['a'], ['o']], [['r0']], [], {'fmr': '0 : i32'}),
    'linalg.winograd_output_transform': ([['a'], ['o']], [['r0']], [], {'fmr': '1 : i32'}),
    'linalg.pack': ([['a'], ['o'], [], []], [['r0']], [], {'inner_dims_pos': 'array<i64: 0, 1>', 'static_inner_tiles': 'array<i64: 2, 3>', 'operandSegmentSizes': 'array<i32: 1, 1, 0, 0>'}),
    'linalg.pack/op': ([['a'], ['o'], ['p'], []], [['r0']], [], {'inner_dims_pos': 'array<i64: 1>', 'outer_dims_perm': 'array<i64: 1, 0>', 'static_inner_tiles': 'array<i64: 4>', 'operandSegmentSizes': 'array<i32: 1, 1, 1, 0>'}),
    'linalg.unpack': ([['a'], ['o'], []], [['r0']], [], {'inner_dims_pos': 'array<i64: 0>', 'static_inner_tiles': 'array<i64: 2>', 'operandSegmentSizes': 'array<i32: 1, 1, 0>'}),
    'affine.apply': ([['x']], [['r0']], [], {'map': 'affine_map<(d0) -> (d0 * 2)>'}),
    'affine.min': ([['x', 'y']], [['r0']], [], {'map': 'affine_map<(d0)[s0] -> (d0, s0 + 16)>'}),
    'affine.load': ([['m'], ['i']], [['r0']], [], {'map': 'affine_map<(d0) -> (d0, d0 + 1)>'}),
    'affine.store': ([['v'], ['m'], ['i']], [], [], {'map': 'affine_map<(d0) -> (d0)>'}),
    'affine.vector_load': ([['m'], ['i']], [['r0']], [], {'map': 'affine_map<(d0) -> (d0)>'}),
    'affine.vector_store': ([['v'], ['m'], ['i']], [], [], {'map': 'affine_map<(d0) -> (d0, 3)>'}),
    'affine.delinearize_index': ([['x'], ['b']], [['r0', 'r1']], [], {'static_basis': 'array<i64: 4, -9223372036854775808>'}),
    'affine.linearize_index': ([['x', 'y'], ['b']], [['r0']], [], {'static_basis': 'array<i64: -9223372036854775808>', 'operandSegmentSizes': 'array<i32: 2, 1>'}),
    'affine.for': ([['l'], ['u'], ['a']], [['r0']], [[B(['iv', 'ba'], 'affine.yield', ['y0'])]], {'lowerBoundMap': 'affine_map<(d0) -> (d0)>', 'upperBoundMap': 'affine_map<(d0) -> (d0 + 8)>', 'step': '1 : index', 'operandSegmentSizes': 'array<i32: 1, 1, 1>'}),
    'affine.if': ([['x']], [['r0']], [[B([], 'affine.yield', ['y0'])], [B([], 'affine.yield', ['y1'])]], {'condition': 'affine_set<(d0) : (d0 - 10 >= 0)>'}),
    'affine.parallel': ([['x', 'x2']], [['r0']], [[B(['iv0', 'iv1'], 'affine.yield', ['y0'])]], {'lowerBoundsMap': 'affine_map<(d0) -> (0, 0)>', 'lowerBoundsGroups': 'dense<1> : tensor<2xi32>', 'upperBoundsMap': 'affine_map<(d0) -> (d0, 8)>', 'upperBoundsGroups': 'dense<1> : tensor<2xi32>', 'steps': '[1, 1]', 'reductions': '[0]'}),
    'scf.index_switch': ([['a']], [['r0']], [[B([], 'scf.yield', ['d0'])], [B([], 'scf.yield', ['k0'])]], {'cases': 'array<i64: 3>'}),
}
def text(op, spec, ty, attrs):
    gi, go, rg, _ = spec
    ins = [v for g in gi for v in g]
    dfn = {v for reg in rg for b in reg for (_, _, wo, _) in b['ops'] for g in wo for v in g}
    caps = [v for reg in rg for b in reg for v in [x for (_, wi, _, _) in b['ops'] for g in wi for x in g] + b['term'] if v not in b['args'] and v not in dfn]
    fa = list(dict.fromkeys(ins + caps))
    head = ', '.join(f'%{v}: {ty[v]}' for v in fa)
    regs = []
    for reg in rg:
        bl = []
        for b in reg:
            hdr = f'^bb0({", ".join(f"%{a}: {ty[a]}" for a in b["args"])}):' if b['args'] else ''
            for wn, wi, wo, wa in b['ops']:
                wiv = [v for g in wi for v in g]; wov = [v for g in wo for v in g]
                wat = ('<{' + ', '.join(f'{k} = {v}' for k, v in wa.items()) + '}>') if wa else ''
                hdr += f'\n    {", ".join("%" + v for v in wov)} = "{wn}"({", ".join("%" + v for v in wiv)}) {wat} : ({", ".join(ty[v] for v in wiv)}) -> ({", ".join(ty[v] for v in wov)})'
            bl.append(f'{hdr}\n    "{b["last"]}"({", ".join("%" + v for v in b["term"])}) : ({", ".join(ty[v] for v in b["term"])}) -> ()')
        regs.append('{\n  ' + '\n'.join(bl) + '\n  }')
    outs = [v for g in go for v in g]
    attrs = dict(attrs or {})
    if op == 'tensor.pad': attrs['operandSegmentSizes'] = 'array<i32: 1, 1, 1>'
    if op == 'linalg.generic': attrs['operandSegmentSizes'] = f'array<i32: {len(gi[0])}, {len(gi[1])}>'
    at = ('<{' + ', '.join(f'{k} = {v}' for k, v in attrs.items()) + '}>') if attrs else ''
    res = (f'%res:{len(outs)} = ' if len(outs) > 1 else '%res = ') if outs else ''
    return (f'func.func @f({head}) {{\n  {res}"{op}"({", ".join("%" + v for v in ins)}) {at} {"(" + ", ".join(regs) + ")" if regs else ""} : '
            f'({", ".join(ty[v] for v in ins)}) -> ({", ".join(ty[v] for v in outs)})\n  return\n}}')
def main(N=6, seed=1):
    rng = random.Random(seed); bad = []; cnt = {}; crash = []
    for op, spec in SPEC.items():
        if ONLY and op.split('/')[0] not in ONLY.split(','): continue
        gi, go, rg, at = spec; opn = op.split('/')[0]
        nodes = [(opn, gi, go, at, rg)] + [(wn, wi, wo, wa) for reg in rg for b in reg for (wn, wi, wo, wa) in b['ops']] + \
                [(b['last'], [b['term'][:1], b['term'][1:]] if b['last'] == 'scf.condition' else [b['term']], []) for reg in rg for b in reg]
        ports = list(dict.fromkeys([v for g in gi + go for v in g] + [v for reg in rg for b in reg for v in b['args'] + [x for (_, wi, wo, _) in b['ops'] for g in wi + wo for x in g] + b['term']]))
        S = P.derive(nodes, ports, prune=False)
        s = z3.Solver(); s.set('timeout', 30000); s.add(S.formula())
        s.add(*[z3.Implies(F.Ty.is_Fn(S.X[v]), z3.And(F.Ty.ni(S.X[v]) <= 3, F.Ty.no(S.X[v]) <= 3)) for v in ports])   # 取样偏好：函数类型个数小（只影响取样，不改 Φ）
        if 'ws' in ports and os.environ.get('SR_SCALAR_EL'): s.add(z3.Not(SF.isV(SF.el(S.X['ws']))))   # 取样偏好：避开 MLIR 崩溃域（向量元素源）
        for k in range(N):
            if s.check() != z3.sat: break
            m = s.model(); vals = {v: S.value(m, v) for v in ports}; ty = {v: TS.show(F.decode(vals[v])) for v in ports}
            s.add(z3.Or(*[S.X[v] != vals[v] for v in ports if v not in [str(x) for x, _ in S.sub]]))
            cases = [(ty, True)]
            for _ in range(2):
                t2 = dict(ty); v = rng.choice(ports); t2[v] = T.rnd(rng, ty[v]); cases.append((t2, None))
            for tt, exp in cases:
                if any(len(str(v)) > 2000 for v in tt.values()): continue      # 秩极大的样本（解析器上限），跳过
                _t = text(opn, spec, tt, at); r = OR.get().verify(_t, unreg='!hark.fresh' in _t)[0]
                ok = r == 'ok'
                phi_v = S.admits(**tt) == z3.sat
                key = f'{op} MLIR{ok} Φ{phi_v}'; cnt[key] = cnt.get(key, 0) + 1
                if ok != phi_v and r == 'crash': crash.append((op, tt))       # MLIR 断言崩溃：不计入不一致，单列
                elif ok != phi_v and r in ('ok', 'parse', 'verify'): bad.append((op, r, tt))
    for k, v in sorted(cnt.items()): print(k, v)
    print('不一致', len(bad), 'MLIR 崩溃', len(crash))
    for c in crash[:3]: print('crash', c)
    for b in bad[:6]: print(b)
if __name__ == '__main__': main(NARG)
