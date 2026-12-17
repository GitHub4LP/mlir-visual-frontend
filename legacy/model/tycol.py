# 第 107 轮：秩无关的形状抽象（W 个见证列）。
# 形状 = (sk, rk, d0..d_{W-1}, el)，rk 无上界、维无上界。语义：rk ≤ W 时 d0..d_{rk-1} 就是各维（其余列为 0）；
# rk > W 时第 W 维起各维复制 d_{W-1}（全组同秩的逐点关系在复制列上自动成立；具名下标原子只用于下标 < W-1）。
# 定理（逐点片段）：签名中涉及维的原子若都是“同秩逐点”的（compat、dims_eq、static、维下界、dim(i) 且 i<W），
# 且否定原子（∃i）在同一秩组内不超过 W 个，则 Φ 在该抽象上可满足 ⇔ 在真实类型上可满足；具体成员判定在 rk ≤ W 时精确。
# 例外：numel（非线性，rk > W 时取 d0 的幂）。无量词、无序列 ⇒ 落在 ADT + 整数算术内。
import os, re, z3
import vocab as LZ, vocab as SS, vocab as _TF     # 12-13：只依赖无副作用的常量表（见 vocab.py）
W = int(os.environ.get('TYCOL_W', '8'))
_T = z3.Datatype('TyC')
_T.declare('I', ('iw', z3.IntSort()), ('isg', z3.IntSort()))
_T.declare('Idx')
_T.declare('F', ('fc', z3.IntSort()))
_T.declare('Cx', ('ci', _T))
_T.declare('NoneT')
# 第 12.1 节扩展（12-12）：可伸缩标志 s_i（vector）、layout（lk：0 恒等/无，1 strided 且 t_i/off 为步长/偏移，2 其他 affine_map 以 lx 标识）、
# 内存空间 ms、编码 en（0 = 无；其余为属性文本的驻留编号）。s_i、t_i 与 d_i 一样按列表示，rk > W 时复制第 W-1 列。
_T.declare('Sh', ('sk', z3.IntSort()), ('rk', z3.IntSort()), *[(f'd{i}', z3.IntSort()) for i in range(W)],
           *[(f's{i}', z3.IntSort()) for i in range(W)], ('lk', z3.IntSort()), *[(f't{i}', z3.IntSort()) for i in range(W)],
           ('off', z3.IntSort()), ('lx', z3.IntSort()), ('ls', z3.IntSort()), ('lso', z3.IntSort()), ('ms', z3.IntSort()), ('en', z3.IntSort()), ('el', _T))
# lk = 2（一般 affine_map）时：ls = 符号个数，lso = 1 表示可得步长/偏移（单结果线性式，值放在 t_i/off，符号处为 ?），0 表示不可得。
_T.declare('Fn', ('ni', z3.IntSort()), ('no', z3.IntSort()), *[(f'fi{i}', _T) for i in range(W)], *[(f'fo{i}', _T) for i in range(W)])   # 12-13：FunctionType（输入/结果个数无界，W 列见证；个数 > W 时尾部复制第 W-1 列；未用列为 NoneT）
_T.declare('Ext', ('xi', z3.IntSort()), ('ve', z3.BoolSort()))   # ve：实现 VectorElementTypeInterface（可作 vector 元素）
Ty = _T.create()
RMAX = W; DIMS = [getattr(Ty, f'd{i}') for i in range(W)]
SCAL = [getattr(Ty, f's{i}') for i in range(W)]; STR = [getattr(Ty, f't{i}') for i in range(W)]
FI = [getattr(Ty, f'fi{i}') for i in range(W)]; FO = [getattr(Ty, f'fo{i}') for i in range(W)]
KDYN = -(1 << 63)                     # ShapedType::kDynamic（步长 / 偏移的 ?）
def _cols(xs, fill):
    xs = list(xs)
    if len(xs) <= W: return xs + [fill] * (W - len(xs))
    if all(x == xs[W - 1] for x in xs[W:]): return xs[:W]
    raise ValueError(f'秩 {len(xs)} > W={W} 且尾部列不同：需加大 TYCOL_W')
def intern(kind, txt): return 0 if txt is None else 1 + ext_id(f'{kind}:{txt}')
def unintern(kind, i, r=1):
    """编号 → 属性文本；模型选出的未驻留编号代表“另一个不同的属性”，给出一个与已驻留者都不同的具体文本。"""
    if i == 0: return None
    if i - 1 < len(EXTN) and EXTN[i - 1].startswith(kind + ':'): return EXTN[i - 1].split(':', 1)[1]
    if kind == 'ms': return f'{100 + i} : i64'
    if kind == 'en': return f'"hark.e{i}"'
    v = [f'd{j}' for j in range(r)]
    return f'affine_map<({", ".join(v)}) -> ({", ".join([v[0] + f" + {i}"] + v[1:])})>'
def mk(sk, rk, ds, sc, lk, st, off, lx, ms, en, el, ls=0, lso=0): return Ty.Sh(sk, rk, *ds, *sc, lk, *st, off, lx, ls, lso, ms, en, el)
def with_el(t, e):
    """同一 shaped 类型换元素（getI1SameShape 等）：其余字段全部保留。"""
    return mk(Ty.sk(t), Ty.rk(t), [D(t) for D in DIMS], [S(t) for S in SCAL], Ty.lk(t), [T(t) for T in STR], Ty.off(t), Ty.lx(t), Ty.ms(t), Ty.en(t), e, Ty.ls(t), Ty.lso(t))
SK = _TF.SK; SKN = _TF.SKN; FRESH = _TF.FRESH; ext_id = _TF.ext_id; EXTN = _TF.EXTN
_PW = z3.RecFunction('cpow', z3.IntSort(), z3.IntSort(), z3.IntSort())
_b, _e = z3.Ints('b e')
z3.RecAddDefinition(_PW, [_b, _e], z3.If(_e <= 0, z3.IntVal(1), _b * _PW(_b, _e - 1)))
def numel(t):
    e = z3.IntVal(1)
    for i in range(W): e = e * z3.If(i < Ty.rk(t), DIMS[i](t), 1)
    return e * _PW(DIMS[W - 1](t), Ty.rk(t) - W)
def conc(t):
    k = t[0]
    if k == 'i' and isinstance(t[1], int) and t[2] in SS.SIGN: return Ty.I(t[1], SS.SIGN[t[2]])
    if k == 'index': return Ty.Idx
    if k == 'f' and t[1] in LZ.FLOATS: return Ty.F(LZ.FLOATS.index(t[1]))
    if k == 'complex': return Ty.Cx(conc(t[1]))
    if k == 'none': return Ty.NoneT
    if k in SK and len(t) in (3, 4):
        import typesig as TS
        md = TS.mods(t); d = t[1]
        if set(md) - {'scalable', 'layout', 'space', 'encoding'}: raise ValueError(f'未知修饰 {md}')
        ms, en = intern('ms', _norm_ms(md.get('space'))), intern('en', md.get('encoding'))
        lk, st, off, lx, ls, lso = 0, [0] * W, 0, 0, 0, 0
        ly = md.get('layout')
        if ly is not None and d is not None:
            sp = _strided(ly, len(d))
            if sp is None:
                lk = 2; ls, info = ly_parse(ly)
                if info is not None and len(info[0]) == len(d): lso, st, off = 1, _cols(info[0], 0), info[1]
                need = sum(x == KDYN for x in info[0]) + (info[1] == KDYN) if lso else 0   # 符号共用（如 d0 * s0 + d1 * s0）时非规范式
                canon = lso and need <= ls and _map_key(_fresh_map(0, len(d), ls, 1, info[0], info[1])) == _map_key(ly)   # 12-12 差分：和、积可交换（MLIR 解析即规范化项序）
                lx = 0 if canon else intern('ly', ly)
            elif sp is not True: lk, st, off = 1, _cols(sp[0], 0), sp[1]; ls = sum(x == KDYN for x in sp[0]) + (sp[1] == KDYN)
        if d is None: return mk(SK[k], -1, [0] * W, [0] * W, lk, st, off, lx, ms, en, conc(t[2]))
        ds = _cols([-1 if x is None else x for x in d], 0)
        sc = _cols([int(b) for b in (md.get('scalable') or (False,) * len(d))], 0)
        return mk(SK[k], len(d), ds, sc, lk, st, off, lx, ms, en, conc(t[2]), ls, lso)
    if k == 'fn':
        ins, outs = fn_split(t[1])
        col = lambda xs: [conc(x) for x in _cols(xs, ('none',))] if xs else [Ty.NoneT] * W
        return Ty.Fn(len(ins), len(outs), *col(ins), *col(outs))
    return Ty.Ext(ext_id(_TF._show(t)), z3.BoolVal(_ve(_TF._show(t))))
def fn_split(txt):
    """'(a, b) -> c' / '(a) -> (b, c)' → ([typesig], [typesig])。"""
    import typesig as TS
    def top(x):
        out, d, cur = [], 0, ''
        for i, ch in enumerate(x):
            if ch in '<([{': d += 1
            if ch in ')]}' or ch == '>' and x[i - 1:i] != '-': d -= 1
            if ch == ',' and d == 0: out.append(cur.strip()); cur = ''
            else: cur += ch
        if cur.strip(): out.append(cur.strip())
        return out
    x = txt.strip(); d = 0
    for i, ch in enumerate(x):
        if ch == '(': d += 1
        elif ch == ')':
            d -= 1
            if d == 0: a, b = x[1:i], x[i + 1:].strip(); break
    assert b.startswith('->'); b = b[2:].strip()
    if b.startswith('(') and b.endswith(')') and not TS_is_fn(b): b = b[1:-1]
    return [TS.parse(y) for y in top(a)], [TS.parse(y) for y in top(b)]
def TS_is_fn(b):   # 结果本身是函数类型 '(…) -> …' 时不剥括号
    d = 0
    for i, ch in enumerate(b):
        if ch == '(': d += 1
        elif ch == ')':
            d -= 1
            if d == 0: return b[i + 1:].strip().startswith('->')
    return False
def _ve(txt): return txt.startswith('!llvm.ptr')     # builtin 及其上方言中实现 VectorElementTypeInterface 的类型（9bae84b0：LLVMPointerType）
def _map_key(txt):
    """affine_map 文本的项序无关键：(维表, 符号表, 各结果的项多重集；项 = 因子排序后的元组)。"""
    m = re.fullmatch(r'\s*affine_map<\(([^)]*)\)(?:\[([^\]]*)\])?\s*->\s*\((.*)\)>\s*', txt)
    if not m: return txt
    sp = lambda x: tuple(y.strip() for y in x.split(',') if y.strip())
    term = lambda t: tuple(sorted(f.strip() for f in t.split('*')))
    res = tuple(tuple(sorted(term(t) for t in re.split(r'\s*\+\s*', r.replace('- ', '+ -').strip()) if t)) for r in m.group(3).split(','))
    return (sp(m.group(1)), sp(m.group(2) or ''), res)
def _fresh_map(i, r, ls, lso, st, off):
    """lk=2 的文本：lso=1 且 lx=0 时为由字段唯一确定的规范线性式（符号按出现顺序）；未驻留的 lso=0 编号给出互异的多结果式。"""
    d = [f'd{j}' for j in range(r)]; sy = [f's{j}' for j in range(ls)]; k = iter(sy)
    if lso:
        terms = []
        for j, x in enumerate(st):
            if x == KDYN: terms.append(f'{d[j]} * {next(k)}')
            elif x == 1: terms.append(d[j])
            elif x: terms.append(f'{d[j]} * {x}')
        if off == KDYN: terms.append(next(k))
        res = ' + '.join(terms) if terms else ''
        if off != KDYN and off: res = (res + (f' + {off}' if off > 0 else f' - {-off}')) if res else str(off)
        res = res or '0'
        return f'affine_map<({", ".join(d)})[{", ".join(sy)}] -> ({res})>' if sy else f'affine_map<({", ".join(d)}) -> ({res})>'
    return f'affine_map<({", ".join(d)})[{", ".join(sy)}] -> ({", ".join(d + [str(i)])})>' if sy else f'affine_map<({", ".join(d)}) -> ({", ".join(d + [str(i)])})>'
def ly_parse(txt):
    """affine_map 文本 → (符号数, (步长表, 偏移) 或 None)。仅单结果线性式可得步长；含符号的系数/常数为 ?。"""
    import re
    m = re.fullmatch(r'\s*affine_map<\(([^)]*)\)(?:\[([^\]]*)\])?\s*->\s*\((.*)\)>\s*', txt)
    if not m: return 0, None
    ds = [x.strip() for x in m.group(1).split(',') if x.strip()]; ss = [x.strip() for x in (m.group(2) or '').split(',') if x.strip()]
    res = m.group(3)
    if ',' in res or not res.strip(): return len(ss), None
    st = {x: 0 for x in ds}; off = 0; doff = False
    for term in re.split(r'\s*\+\s*', res.replace('- ', '+ -').strip()):
        f = [x.strip() for x in term.split('*')]
        dv = [x for x in f if x.lstrip('-') in st]; sv = [x for x in f if x.lstrip('-') in ss]; c = 1
        for x in f:
            if x in dv or x in sv: continue
            if not re.fullmatch(r'-?\d+', x): return len(ss), None
            c *= int(x)
        if any(x.startswith('-') for x in dv + sv): c = -c
        if len(dv) > 1: return len(ss), None
        if dv:
            v = dv[0].lstrip('-')
            if st[v] == KDYN or sv: st[v] = KDYN
            else: st[v] += c
        elif sv: doff = True
        else: off += c
    return len(ss), ([st[x] for x in ds], KDYN if doff else off)
def _norm_ms(s):
    if s is None: return None
    import re
    m = re.fullmatch(r'(\d+)\s*:\s*i64', s.strip()); return None if m and m.group(1) == '0' else s.strip()   # 0 : i64 与缺省等价（MLIR 打印时省略）
def _strided(ly, r):
    """layout 文本 → (步长列表, 偏移)；恒等 affine_map → True；其他 → None。"""
    import re
    m = re.fullmatch(r'strided<\[([^\]]*)\](?:,\s*offset:\s*([-?\d]+))?>', ly.strip())
    if m:
        cv = lambda x: KDYN if x.strip() == '?' else int(x)
        ss = [cv(x) for x in m.group(1).split(',')] if m.group(1).strip() else []
        return (ss, cv(m.group(2)) if m.group(2) else 0) if len(ss) == r else None
    v = [f'd{i}' for i in range(r)]
    if re.sub(r'\s', '', ly) == f'affine_map<({",".join(v)})->({",".join(v)})>': return True
    return None
def decode(v, m=None):
    import typesig as TS
    d = v.decl().name()
    if d == 'I': return ('i', v.arg(0).as_long(), SS.SNAME[v.arg(1).as_long()])
    if d == 'Idx': return ('index',)
    if d == 'F': return ('f', LZ.FLOATS[v.arg(0).as_long()])
    if d == 'Cx': return ('complex', decode(v.arg(0)))
    if d == 'NoneT': return ('none',)
    if d == 'Fn':
        ni, no = v.arg(0).as_long(), v.arg(1).as_long()
        if max(ni, no) > 4096: raise ValueError(f'函数类型输入/结果个数 {max(ni, no)} 过大，无法写出文本')
        g = lambda base, k: TS.show(decode(z3.simplify(v.arg(2 + base + min(k, W - 1)))))
        ins = [g(0, k) for k in range(ni)]; outs = [g(W, k) for k in range(no)]
        return TS.parse(f'({", ".join(ins)}) -> ({", ".join(outs)})')
    if d == 'Sh':
        k = SKN[v.arg(0).as_long()]; r = v.arg(1).as_long()
        g = lambda i: None if v.arg(2 + i).as_long() == -1 else v.arg(2 + i).as_long()
        ds = None if r < 0 else tuple(g(i) if i < W else g(W - 1) for i in range(r))
        A = lambda f: z3.simplify(f(v)).as_long()
        md = []
        if ds is not None and k == 'vector':
            sc = tuple(bool(A(SCAL[min(i, W - 1)])) for i in range(r))
            if any(sc): md.append(('scalable', sc))
        lk = A(Ty.lk)
        if lk == 1 and ds is not None:
            q = lambda x: '?' if x == KDYN else str(x)
            md.append(('layout', f'strided<[{", ".join(q(A(STR[min(i, W - 1)])) for i in range(r))}], offset: {q(A(Ty.off))}>'))
        elif lk == 2:
            i = A(Ty.lx); txt = unintern('ly', i, r) if i else None
            if not (i and i - 1 < len(EXTN) and EXTN[i - 1].startswith('ly:')): txt = _fresh_map(i, r, A(Ty.ls), A(Ty.lso), [A(STR[min(j, W - 1)]) for j in range(r)], A(Ty.off))
            md.append(('layout', txt))
        if A(Ty.ms): md.append(('space', unintern('ms', A(Ty.ms))))
        if A(Ty.en): md.append(('encoding', unintern('en', A(Ty.en))))
        e = decode(z3.simplify(Ty.el(v)))
        return (k, ds, e, ('mods', tuple(md))) if md else (k, ds, e)
    i = v.arg(0).as_long(); s = EXTN[i] if 0 <= i < len(EXTN) else FRESH     # 语境外编号 = 不透明的他方言类型
    if s == FRESH: return ('opaque', FRESH)
    try: return TS.parse(s)
    except ValueError: return ('opaque', FRESH)     # 编号与属性驻留表共用：非类型文本的编号亦按不透明他方言类型解码
_UN = [0]
class Univ:
    """类型全集：秩、维均无上界；整数位宽 ≤ 2^24-1（IntegerType::kMaxWidth）。"""
    def __init__(self, ctx_dialect, mem_ok=None):
        xs = list(ctx_dialect); self.ctx = xs
        ids = lambda ok, fr=True: [ext_id(_TF._show(d)) for d in xs if ok(d)] + ([ext_id(FRESH)] if fr else [])
        self.ext_any = ids(lambda d: d[0] != 'fn')   # 函数类型由 Fn 表示，不再作不透明类型
        self.ext_t = ids(lambda d: d[0] not in ('tensor', 'memref', 'none', 'function'))
        self.ext_m = ids(mem_ok or (lambda d: d[0] not in ('tensor', 'none', 'function')), False)
        t = z3.Const('t', Ty); _UN[0] += 1; u = _UN[0]
        mk = lambda n: z3.RecFunction(f'c{n}{u}', Ty, z3.BoolSort())
        self.wf_ssc, self.wf_sc, self.wf_any, self.wf_te, self.wf_me, self.wf_nf = map(mk, ['ssc', 'sc', 'any', 'te', 'me', 'nf'])
        IW = (1 << 24) - 1
        iok = lambda x: z3.And(Ty.is_I(x), Ty.iw(x) >= 0, Ty.iw(x) <= IW, Ty.isg(x) >= 0, Ty.isg(x) <= 2)
        fok = lambda x: z3.And(Ty.is_F(x), Ty.fc(x) >= 0, Ty.fc(x) < len(LZ.FLOATS))
        z3.RecAddDefinition(self.wf_ssc, [t], z3.Or(iok(t), Ty.is_Idx(t), fok(t)))
        z3.RecAddDefinition(self.wf_sc, [t], z3.Or(self.wf_ssc(t), z3.And(Ty.is_Cx(t), z3.Or(iok(Ty.ci(t)), fok(Ty.ci(t))))))
        def rank_ok(lo, unranked):
            r = Ty.rk(t)
            cols = [z3.If(i < r, (DIMS[i](t) >= lo) if lo else z3.Or(DIMS[i](t) == -1, DIMS[i](t) >= 0), DIMS[i](t) == 0) for i in range(W)]
            ok = z3.And(r >= 0, *cols)     # 12-12：0 维 vector（vector<f32>）合法
            return z3.Or(ok, z3.And(r == -1, *[D(t) == 0 for D in DIMS])) if unranked else ok
        r = Ty.rk(t)
        zero = lambda cs: z3.And(*[c(t) == 0 for c in cs])
        scal_ok = z3.And(*[z3.If(i < r, z3.Or(SCAL[i](t) == 0, SCAL[i](t) == 1), SCAL[i](t) == 0) for i in range(W)])
        lay_ok = z3.Or(z3.And(Ty.lk(t) == 0, zero(STR), Ty.off(t) == 0, Ty.lx(t) == 0),
                       z3.And(Ty.lk(t) == 1, r >= 0, r <= W, Ty.lx(t) == 0, *[z3.Implies(i >= r, STR[i](t) == 0) for i in range(W)]),
                       z3.And(Ty.lk(t) == 2, r >= 1, r <= W, Ty.lx(t) >= 0, z3.Or(Ty.lso(t) == 0, Ty.lso(t) == 1), z3.Implies(Ty.lso(t) == 0, Ty.lx(t) >= 1), z3.Not(z3.And(Ty.lso(t) == 1, r == 1, STR[0](t) == 1, Ty.off(t) == 0, Ty.ls(t) == 0)),   # (d0)->(d0) 即恒等，MLIR 规范为无 layout
                              z3.Implies(Ty.lso(t) == 0, z3.And(zero(STR), Ty.off(t) == 0)),
                              z3.Implies(Ty.lso(t) == 1, z3.And(*[z3.Implies(i >= r, STR[i](t) == 0) for i in range(W)],
                                  Ty.ls(t) >= z3.Sum([z3.If(STR[i](t) == KDYN, 1, 0) for i in range(W)]) + z3.If(Ty.off(t) == KDYN, 1, 0)))))
        nd = z3.Sum([z3.If(z3.And(i < r, STR[i](t) == KDYN), 1, 0) for i in range(W)]) + z3.If(Ty.off(t) == KDYN, 1, 0)
        lay_ok = z3.And(lay_ok, Ty.ls(t) >= 0, z3.Implies(Ty.lk(t) == 0, z3.And(Ty.ls(t) == 0, Ty.lso(t) == 0)),
                        z3.Implies(Ty.lk(t) == 1, z3.And(Ty.ls(t) == nd, Ty.lso(t) == 0)))
        def shaped(k):
            if k == 'vector': return z3.And(Ty.is_Sh(t), Ty.sk(t) == 2, rank_ok(1, False), scal_ok, Ty.lk(t) == 0, zero(STR), Ty.off(t) == 0, Ty.lx(t) == 0, Ty.ls(t) == 0, Ty.lso(t) == 0, Ty.ms(t) == 0, Ty.en(t) == 0,
                                              z3.Or(self.wf_ssc(Ty.el(t)), z3.And(self.wf_any(Ty.el(t)), Ty.is_Ext(Ty.el(t)), Ty.ve(Ty.el(t)))))   # VectorElementTypeInterface：builtin 语境内仅 !llvm.ptr 实现
            fix = z3.And(zero(SCAL), Ty.lk(t) == 0, zero(STR), Ty.off(t) == 0, Ty.lx(t) == 0, Ty.ls(t) == 0, Ty.lso(t) == 0, Ty.ms(t) == 0, Ty.en(t) >= 0, z3.Implies(r < 0, Ty.en(t) == 0)) if k == 'tensor' else \
                  z3.And(zero(SCAL), lay_ok, Ty.ms(t) >= 0, Ty.en(t) == 0)
            e = self.wf_te(Ty.el(t)) if k == 'tensor' else self.wf_me(Ty.el(t))
            return z3.And(Ty.is_Sh(t), Ty.sk(t) == SK[k], rank_ok(0, True), fix, e)
        known = ids(lambda d: True, False)
        # 12-12：语境之外的方言类型（如 !llvm.ptr）与 FRESH 同为不透明类型，可作 tensor 元素 / 任意类型；memref 元素仍只收语境内声明者（保守）
        ext = lambda ids_, open_=True: z3.And(Ty.is_Ext(t), *[z3.Implies(Ty.xi(t) == k, Ty.ve(t) == _ve(EXTN[k])) for k in known], z3.Or(*[Ty.xi(t) == i for i in ids_], *([z3.And(*[Ty.xi(t) != k for k in known])] if open_ else [])))
        # 函数类型的列只要求“非函数的良构类型或函数类型”（不递归）：凡被规则取用的列都等于某个值，值本身另有 wf_any，
        # 故更深层的列无须在此约束；递归定义会令 z3 在自由端口上沿嵌套函数类型发散（12-13 实测）。
        cols_ok = lambda n, C: z3.And(n >= 0, *[z3.Or(self.wf_nf(C[i](t)), Ty.is_Fn(C[i](t))) for i in range(W)], *[z3.Or(i < n, C[i](t) == Ty.NoneT) for i in range(W)])
        fn_ok = z3.And(Ty.is_Fn(t), cols_ok(Ty.ni(t), FI), cols_ok(Ty.no(t), FO))
        z3.RecAddDefinition(self.wf_nf, [t], z3.Or(self.wf_sc(t), Ty.is_NoneT(t), shaped('tensor'), shaped('memref'), shaped('vector'), ext(self.ext_any)))
        self.wf_fn = mk('fn'); z3.RecAddDefinition(self.wf_fn, [t], fn_ok)
        z3.RecAddDefinition(self.wf_any, [t], z3.Or(self.wf_nf(t), self.wf_fn(t)))
        z3.RecAddDefinition(self.wf_te, [t], z3.Or(self.wf_sc(t), shaped('vector'), ext(self.ext_t)))
        z3.RecAddDefinition(self.wf_me, [t], z3.Or(self.wf_sc(t), shaped('memref'), shaped('vector'), ext(self.ext_m, False)))
