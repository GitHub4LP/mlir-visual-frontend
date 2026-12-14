# 第 104 轮：Φ_op 与 MLIR 逐 op 双向差分（不枚举，直接从公式取样 + 随机元组）。
# 用法：PYTHONPATH=model:work/dev97 python3 work/dev97/sigform_test.py arith [每 op 样本数]
import sys, re, random, collections, json, z3
sys.setrecursionlimit(20000)
import sigform as SF, tyform as F, typesig as TS, odsjson as J, oracle as OR, lazy as LZ
import os; CPP = os.environ.get('SF_CPP') == '1'
dia = sys.argv[1]; N = int(sys.argv[2]) if len(sys.argv) > 2 else 40
LZ.DIMHI = 64
U = SF.make_U(3)
F = SF.F
def DEC(m, P):
    v = m.eval(P, model_completion=True)
    return F.decode(v, m) if SF.SEQ else F.decode(v)
OK_ATTR = {'arith.cmpi': '{predicate = 0 : i64}', 'arith.cmpf': '{predicate = 1 : i64}'}
ATTRS = json.load(open(os.environ['SF_ATTRS'])) if os.environ.get('SF_ATTRS') else {}   # op → {属性名: 文本}
for _o, _a in ATTRS.items():
    if _a: OK_ATTR[_o] = '<{' + ', '.join(f'{k} = {v}' for k, v in _a.items()) + '}>'
def text(op, ins, outs):
    a = ', '.join(f'%a{i}: {t}' for i, t in enumerate(ins))
    r = '%r' + (f':{len(outs)}' if len(outs) > 1 else '')
    if not outs: r = None
    return (f'func.func @f({a}) {{\n  ' + (f'{r} = ' if r else '') + f'"{op}"({", ".join(f"%a{i}" for i in range(len(ins)))}) {OK_ATTR.get(op, "")} : '
            f'({", ".join(ins)}) -> ({", ".join(outs)})\n  return\n}}')
SEG = {}
def text_seg(op, ins, outs):
    t = text(op, ins, outs); seg = SEG.get(op)
    if not seg: return t
    pr = ', '.join(seg + ([OK_ATTR[op][2:-2]] if OK_ATTR.get(op, '').startswith('<{') else []))
    return t.replace(f'"{op}"(', f'"{op}"(', 1).replace(f') {OK_ATTR.get(op, "")} :', f') <{{{pr}}}> :', 1) if not OK_ATTR.get(op, '').startswith('{') else t.replace(f') {OK_ATTR[op]} :', f') <{{{pr}}}> {OK_ATTR[op]} :', 1)
def mlir(op, ins, outs):
    tr, ds = OR.get().verify(text_seg(op, ins, outs))
    if tr == 'parse' and any('SegmentSizes' in m for _, m in ds) and op not in SEG:   # 测试文本补段长属性（每组 1 个，与 phi_g 端口组一致）
        SEG[op] = [f'operandSegmentSizes = array<i32: {", ".join(["1"] * len(ins))}>'] + ([f'resultSegmentSizes = array<i32: {", ".join(["1"] * len(outs))}>'] if any('resultSegmentSizes' in m for _, m in ds) else [])
        tr, ds = OR.get().verify(text_seg(op, ins, outs))
    if tr == 'ok': return True
    if any(re.search(r'expects parent op|must be the last operation in the parent block|terminator|SymbolTable trait|does not reference a valid', m) for _, m in ds): return None   # 父 op / 终结子位置 / 符号引用属图结构（区域 op 由 sigreg_diff 测），单 op 文本不可判
    if tr in ('reject', 'crash'): return False
    if any(f"'{op}'" in m and not re.search(r'requires attribute|expected .*attribute|missing|property', m) for _, m in ds): return False      # 解析即校验：op 诊断 = 拒绝（缺属性不算）
    return None                                                # 文本 / 类型本身非法：不计
SC = ['i1', 'i8', 'i16', 'i32', 'i64', 'si32', 'ui16', 'index', 'f16', 'bf16', 'f32', 'f64', 'f8E4M3FN', 'complex<f32>', 'complex<i8>', '!shape.shape', '!shape.size', '!shape.witness', '!transform.any_op']   # 第 104 轮：加入 U 中的方言类型（此前随机元组从不含方言类型，漏测 sigcpp 的方言类型缺陷）
def rnd(rng, base=None):        # 只产生 MLIR 本身可构造的类型（方言类型作 vector/memref 元素不合法）
    for _ in range(30):
        t = _rnd(rng, base)
        try: TS.parse(t); return t
        except ValueError: pass
    return 'i32'
def _rnd(rng, base=None):
    if base is not None and rng.random() < 0.6:
        t = TS.parse(base); r = rng.random()
        if r < 0.3: return base
        e = TS.parse(rng.choice(SC[:13] + SC[15:]))
        if TS.shaped(t):
            if r < 0.7: return TS.show((t[0], t[1], e) + tuple(t[3:]))
            if r < 0.85 and t[1] is not None: return TS.show((t[0], tuple(rng.choice([2, 3, None if t[0] != 'vector' else 4]) for _ in t[1]), t[2]) + tuple(t[3:]))
            return TS.show(e) if rng.random() < 0.5 else TS.show(('tensor' if t[0] != 'tensor' else 'vector', t[1] if t[0] != 'vector' or t[1] else (2,), t[2]))
        if r < 0.7: return TS.show(e)
        return f'tensor<2x{base}>' if rng.random() < 0.5 and not base.startswith('complex') else f'vector<2x{base}>' if not base.startswith('complex') and base != 'index' or rng.random() < 0.5 else base
    k = rng.random(); e = rng.choice(SC)
    if k < 0.45: return e
    c = rng.choice(['tensor', 'vector', 'memref']); rkk = rng.choice([0, 1, 2]) if c != 'vector' else rng.choice([1, 2])
    if c == 'tensor' and rng.random() < 0.15: return f'tensor<*x{e}>'
    ds = [str(rng.choice([2, 3, 4])) if c == 'vector' else rng.choice(['2', '3', '?']) for _ in range(rkk)]
    if c == 'vector' and e.startswith('complex'): e = 'f32'
    mods = ''                                   # 12-12：修饰（可伸缩维、layout、内存空间、编码）也进入随机元组
    if c == 'vector' and rng.random() < 0.3: ds = [f'[{d}]' if rng.random() < 0.5 else d for d in ds]
    if c == 'memref' and rng.random() < 0.4:
        dd = [f'd{j}' for j in range(len(ds))]
        aff = [f', affine_map<({", ".join(dd)})[s0] -> ({" + ".join(f"{x} * {rng.choice([1, 3, 's0'])}" if x != dd[-1] else x for x in dd)} + s0)>',
               f', affine_map<({", ".join(dd)}) -> ({", ".join(reversed(dd))})>'] if ds else []
        mods = rng.choice([f', strided<[{", ".join(rng.choice(["?", "1", "4"]) for _ in ds)}], offset: {rng.choice(["?", "0", "2"])}>', ', 1', ', 3', f', strided<[{", ".join("?" for _ in ds)}]>, 1'] + aff)
    if c == 'tensor' and rng.random() < 0.15: mods = ', "enc"'
    return f'{c}<{"x".join(ds + [e])}{mods}>'
if __name__ == '__main__':
    st = collections.Counter(); bad = collections.defaultdict(list); untr = {}; nb = set()
    rng = random.Random(1)
    for op in [o for o in (J.ops(dia) if not ATTRS else [o for o in J.ops(dia) if o in ATTRS]) if not os.environ.get('SF_ONLY') or o in os.environ['SF_ONLY'].split(',')]:
        print("OP", op, file=sys.stderr, flush=True)
        S0 = SF.O.lookup(op)
        if S0 is None: untr[op] = 'no sig'; continue
        S0 = S0[1]
        ni, no = len(S0['ins']), len(S0['outs'])
        Pi = [z3.Const(f'{op}_i{j}', F.Ty) for j in range(ni)]; Po = [z3.Const(f'{op}_o{j}', F.Ty) for j in range(no)]
        try: Phi, S = SF.phi_g(dia, op, [[p] for p in Pi], [[p] for p in Po], U, attrs=ATTRS.get(op))
        except SF.Untranslated as e:
            Phi = None
            if CPP and e.args[0][0] == 'nf':
                import sigcpp as SCP
                try:
                    rl, why = SCP.translate(op, tlim=60, attrs=ATTRS.get(op))
                    if rl is not None:
                        Phi = z3.And(SF.phi_g(dia, op, [[p] for p in Pi], [[p] for p in Po], U, skip_cpp=True)[0], SCP.phi_cpp(op, U, Pi + Po, rl)); st['C++ 翻译'] += 1
                    else: e = SF.Untranslated(('cpp', why))
                except SF.Untranslated as e2: e = e2
            if Phi is None: untr[op] = str(e.args[0])[:160]; st['未翻译'] += 1; continue
        except Exception as e: untr[op] = 'EXC ' + repr(e)[:160]; st['未翻译'] += 1; continue
        st['已翻译'] += 1
        s = z3.Solver(); s.set('timeout', 20000); s.add(Phi)
        if SF.COL:   # 取样偏好（不属 Φ）：秩 ≤ 12、维 ≤ 4096，免得解码出天文数字的秩；并偏向秩 > 3 以越过旧有界 U
            def _sm(t, d=2):
                c = [z3.Implies(F.Ty.is_Sh(t), z3.And(F.Ty.rk(t) <= 12, *[D(t) <= 4096 for D in F.DIMS]))]
                c.append(z3.Implies(F.Ty.is_Fn(t), z3.And(F.Ty.ni(t) <= 3, F.Ty.no(t) <= 3)))      # 函数类型个数小（只影响取样）
                if d: c.append(z3.Implies(F.Ty.is_Sh(t), _sm(F.Ty.el(t), d - 1)))
                return z3.And(*c)
            s.add(*[_sm(P) for P in Pi + Po])
        # (1) 过宽：从 Φ 取模型交 MLIR
        seen = set(); okw = True
        for k in range(N):
            s.push()
            for P in Pi + Po:   # 随机偏好（不可满足则放弃该偏好）
                if rng.random() < 0.5: s.add(rng.choice([F.Ty.is_Sh(P), z3.Not(F.Ty.is_Sh(P))]))
                if SF.COL and rng.random() < 0.4: s.add(z3.Implies(F.Ty.is_Sh(P), F.Ty.rk(P) >= 5))
            if rng.random() < 0.5 and (Pi + Po): s.add(SF.isI(SF.elt((Pi + Po)[0])) if rng.random() < 0.5 else SF.isF(SF.elt((Pi + Po)[0])))
            r = s.check(); m = s.model() if r == z3.sat else None
            s.pop()
            if m is None:
                r = s.check()
                if r != z3.sat: st['Φ不可满足' if (r == z3.unsat and k == 0) else 'Φ耗尽' if r == z3.unsat else 'Φ超时'] += 1; break
                m = s.model()
            try: tup = [DEC(m, P) for P in Pi + Po]
            except ValueError:      # 样本无法写成类型文本（如函数类型个数过大）：排除后跳过，只影响取样
                s.add(z3.Or(*[P != m.eval(P, model_completion=True) for P in Pi + Po])); st['取样/不可写出'] += 1; continue
            s.add(z3.Or(*[P != m.eval(P, model_completion=True) for P in Pi + Po]))
            ts = [TS.show(t) for t in tup]
            if tuple(ts) in seen: continue
            seen.add(tuple(ts))
            mo = mlir(op, ts[:ni], ts[ni:])
            st[f'取样/MLIR {mo}'] += 1
            if mo is False: bad[op].append(('过宽', ts, mo))
            if mo is None: st['取样/不可判op'] += 0; nb.add(op)
        # (2) 双向：随机元组（输入相关，结果按基类型扰动）
        for k in range(N * 3):
            if ni + no == 0: break
            base = rnd(rng)
            ts = [base] + [rnd(rng, base) for _ in range(ni + no - 1)]
            try: tv = [F.conc(TS.parse(t)) for t in ts]
            except Exception: continue
            mo = mlir(op, ts[:ni], ts[ni:])
            if mo is None: st['随机/MLIR不可判'] += 1; continue
            s2 = z3.Solver(); s2.set('timeout', 20000); s2.add(Phi); s2.add(*[P == v for P, v in zip(Pi + Po, tv)])
            r = s2.check(); f = True if r == z3.sat else False if r == z3.unsat else None
            st[f'随机/MLIR{mo}/Φ{f}'] += 1
            if f is not mo: bad[op].append(('不一致', ts, mo, f))
        # (3) 边界：Φ 的模型扰动一个端口
        for k in range(N * 2):
            r = s.check()
            if r != z3.sat: break
            m = s.model(); ts = [TS.show(DEC(m, P)) for P in Pi + Po]
            j = rng.randrange(len(ts))
            try: ts[j] = rnd(rng, ts[j])
            except ValueError: continue
            try: tv = [F.conc(TS.parse(t)) for t in ts]
            except Exception: continue
            mo = mlir(op, ts[:ni], ts[ni:])
            if mo is None: st['扰动/MLIR不可判'] += 1; continue
            s2 = z3.Solver(); s2.set('timeout', 20000); s2.add(Phi); s2.add(*[P == v for P, v in zip(Pi + Po, tv)])
            r2 = s2.check(); f = True if r2 == z3.sat else False if r2 == z3.unsat else None
            st[f'扰动/MLIR{mo}/Φ{f}'] += 1
            if f is not mo: bad[op].append(('扰动不一致', ts, mo, f))
    print(json.dumps(st, ensure_ascii=False, indent=0))
    print('未翻译', len(untr)); [print(' ', k, v) for k, v in untr.items()]
    print('不一致 op', len(bad), '；取样无法独立构成合法 IR 的 op（终结符/必需属性）', sorted(nb))
    for k, v in bad.items(): print(' ', k, len(v), v[:3])
