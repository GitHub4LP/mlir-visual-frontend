"""复合 op 的符号签名：Φ = ∃内部. ⋀Φ_节点（Φ_节点 = sigform.phi_g，与 odssig/nfrules 同一签名数据）。
消元：内部值若被某原子 `v == e` 确定（e 不含 v），代入消去；剩余内部值保留为 ∃。
化简：去掉恒真原子、良构原子（类型全集约束，处处成立）、被其余原子蕴含的原子（z3 判定，unknown 则保留）。
结果是端口上的原子合取，用词汇（rank、dim、elt、kind…）呈现；端口最大范围 = Φ 在该端口上的投影，用 z3 判定成员与查询。"""
import os, z3
import typesig as _TS
os.environ.setdefault('TYCOL', '1')
import sigform as SF
Ty = SF.F.Ty
_U = [None]
def U():
    if _U[0] is None: _U[0] = SF.make_U()
    return _U[0]

def _atoms(f):
    if z3.is_and(f): return [a for c in f.children() for a in _atoms(c)]
    return [] if z3.is_true(f) else [f]
def _wf(a):
    return z3.is_app(a) and a.decl().kind() == z3.Z3_OP_UNINTERPRETED and a.num_args() == 1 and a.decl().range() == z3.BoolSort()

def derive(nodes, ports, attrs=None, dialect=None, prune=True, tmo=3000):
    """nodes：[(op, 输入组, 输出组, 属性 dict|None)]，组为值名列表的列表；ports：端口值名（按序）。"""
    names = {v for _, gi, go, *_ in nodes for g in gi + go for v in g}
    names |= {v for n in nodes if len(n) > 4 and n[4] for reg in n[4] for b in reg for v in b['args'] + b['term']}
    X = {v: z3.Const(v, Ty) for v in sorted(names)}
    A = []
    for k, (op, gi, go, *at) in enumerate(nodes):
        if op in COMPOSITE:                     # 复合 op 作节点：其 Sig 的公式，端口代换为实参，内部 ∃ 变量换新名
            S, _ = COMPOSITE[op]; act = [X[v] for g in gi + go for v in g]
            if len(act) != len(S.ports): raise SF.Untranslated(('复合端口数', op, len(act), len(S.ports)))
            sub = [(S.X[p], a) for p, a in zip(S.ports, act)]
            for v in S.inner:
                nv = z3.Const(f'{op.split(".")[-1]}{k}.{v}', Ty); sub.append((S.X[v], nv)); X[str(nv)] = nv
            A += [(('wf', []), z3.substitute(w, *sub)) for w in S.wf]
            A += [((o[0], [z3.substitute(t, *sub) for t in o[1]]), z3.substitute(a, *sub)) for o, a in S.atoms]
            continue
        rg = at[1] if len(at) > 1 else None
        rz = [[{'args': [X[v] for v in b['args']], 'last': b['last'], 'term': [X[v] for v in b['term']], 'nops': b.get('nops'),
                **({'first': {**b['first'], 'ins': [X[v] for v in b['first']['ins']], 'outs': [X[v] for v in b['first']['outs']],
                              'term_is_outs': list(b['term']) == list(b['first']['outs'])}} if b.get('first') else {})} for b in reg] for reg in rg] if rg else None
        SF.phi_g(dialect or op.split('.')[0], op, [[X[v] for v in g] for g in gi], [[X[v] for v in g] for g in go], U(),
                        attrs=(at[0] if at else None), regions=rz)
        sa = '' if not at or not at[0] else '[' + '; '.join(f'{k.replace("static_", "")}={_short(v)}' for k, v in at[0].items()) + ']'
        A += [((l[0] + (sa if l[0] in NF_ATTR else ''), l[1] or sorted(_consts(a), key=str)), a) for l, a in SF.LAB]
    A0 = list(A)
    wf = [a for lab, a in A if lab[0] == 'wf']
    A = [(o, a) for o, a in A if o[0] not in ('wf', 'arity')]
    inner = [v for v in X if v not in ports]; SUB = []
    changed = True
    while changed:                               # 等式代换消元
        changed = False
        for i, (o, a) in enumerate(A):
            if z3.is_eq(a):
                l, r = a.children()
                for v, e in ((l, r), (r, l)):
                    n = str(v)
                    if z3.is_const(v) and n in inner and n not in {str(x) for x in _consts(e)}:
                        A = [((o2[0], [z3.substitute(t, (v, e)) for t in o2[1]]), z3.simplify(z3.substitute(b, (v, e)))) for o2, b in A[:i] + A[i + 1:]]
                        wf = [z3.substitute(b, (v, e)) for b in wf]
                        SUB.append((v, e)); inner.remove(n); changed = True; break
                if changed: break
    A = [(o, a) for o, a in A if not z3.is_true(a)]
    seen, B = set(), []
    for o, a in A:
        k = lab(o) + a.sexpr()
        if k not in seen: seen.add(k); B.append((o, a))
    if prune:
        i = len(B) - 1
        while i >= 0:
            rest = [b for j, (_, b) in enumerate(B) if j != i]
            s = z3.Solver(); s.set('timeout', tmo); s.add(*wf, *rest, z3.Not(B[i][1]))
            if s.check() == z3.unsat: B.pop(i)
            i -= 1
    raw = z3.And(*[a for _, a in A0])
    S = Sig(ports, B, inner, wf, X); S.sub, S.raw = SUB, raw; return S

COMPOSITE = {}     # 名 → (Sig, 输入端口数)：compsym.register 登记
NF_ATTR = {'extract_slice', 'insert_slice', 'collapse_shape', 'expand_shape'}
def _short(v):
    import re
    v = re.sub(r'array<i64:\s*|>', '', str(v)).replace('-9223372036854775808', '?'); return '[' + v.replace(' ', '') + ']' if not v.startswith('[') else v.replace(' ', '')
def _consts(e):
    out, st = [], [e]
    while st:
        x = st.pop()
        if z3.is_const(x) and x.decl().kind() == z3.Z3_OP_UNINTERPRETED: out.append(x)
        else: st += list(x.children())
    return out

class Sig:
    def __init__(s, ports, atoms, inner, wf, X): s.ports, s.atoms, s.inner, s.wf, s.X = ports, atoms, inner, wf, X
    def value(s, m, v):
        """模型 m 下值 v 的类型项（被消去的内部值按代换式回代）。"""
        e = s.X[v]
        for x, t in reversed(s.sub): e = z3.substitute(e, (x, t))
        return m.eval(e, model_completion=True)
    def formula(s): return z3.And(*s.wf, *[a for _, a in s.atoms])
    def sat(s, *extra, tmo=60000):
        so = z3.Solver(); so.set('timeout', tmo); so.add(s.formula(), *extra); return so.check()
    def admits(s, **types):
        """端口取给定具体类型（typesig 文本）时是否有内部补全：最大范围的成员判定。"""
        import typesig as TS
        return s.sat(*[s.X[p] == SF.F.conc(TS.parse(t)) for p, t in types.items()])
    def facts(s, p, tmo=20000):
        """端口 p 的最大范围摘要（由 Φ 推出，非手写）：可取的种类、秩是否确定、元素种类、前若干维的确定值或下界。"""
        x = s.X[p]; T = Ty; ok = lambda *c: s.sat(*c, tmo=tmo) == z3.sat
        K = {'int': T.is_I(x), 'index': T.is_Idx(x), 'float': T.is_F(x), 'complex': T.is_Cx(x), 'none': T.is_NoneT(x), 'function': T.is_Fn(x),
             'tensor': z3.And(T.is_Sh(x), T.sk(x) == 0), 'memref': z3.And(T.is_Sh(x), T.sk(x) == 1), 'vector': z3.And(T.is_Sh(x), T.sk(x) == 2)}
        rs = {k: s.sat(c, tmo=tmo) for k, c in K.items() if k != 'function'}
        # function：先找一层见证（各列非函数类型；z3 在递归列上易发散），见证即可满足；否则再判一般情形
        fl = [z3.Not(T.is_Fn(C(x))) for C in SF.F.FI + SF.F.FO]
        rs['function'] = z3.sat if s.sat(K['function'], *fl, tmo=tmo) == z3.sat else s.sat(K['function'], tmo=tmo)
        ks = [k for k in K if rs[k] == z3.sat]
        out = [f'{p} ∈ ' + '|'.join(ks + [k + '(未判定)' for k in K if rs[k] == z3.unknown])]   # z3 对递归定义可能 unknown：如实标出
        sh = z3.And(T.is_Sh(x), T.rk(x) >= 0)
        if any(k in ks for k in ('tensor', 'memref', 'vector')):
            so = z3.Solver(); so.add(s.formula(), sh)
            if so.check() == z3.sat:
                r = so.model().eval(T.rk(x)).as_long()
                if not ok(sh, T.rk(x) != r):
                    out.append(f'rank={r}')
                    for i in range(min(r, SF.F.W - 1)):
                        D = SF.F.DIMS[i](x); dyn = ok(sh, D == -1)
                        so2 = z3.Solver(); so2.set('timeout', tmo); so2.add(s.formula(), sh, D >= 0)
                        if so2.check() == z3.sat:
                            hi = so2.model().eval(D).as_long(); lo = 0
                            while lo < hi:                       # 最小静态值：sat(D ≤ m) 对 m 单调
                                m = (lo + hi) // 2
                                if ok(sh, D >= 0, D <= m): hi = m
                                else: lo = m + 1
                            fixed = not ok(sh, D >= 0, D != lo)
                            out.append(f'd{i}' + (f'={lo}' if fixed else f'≥{lo}') + ('|?' if dyn else ''))
                        elif dyn: out.append(f'd{i}=?')
                else: out.append('rank 不定')
            EK = {'int': T.is_I, 'index': T.is_Idx, 'float': T.is_F, 'complex': T.is_Cx}
            out.append('elt ∈ ' + '|'.join(k for k, f in EK.items() if ok(T.is_Sh(x), f(T.el(x)))))
        return ', '.join(out)
    def _synth(s, Phi, v, X, chk, imp=None):
        """v 的每个字段若被 Φ 蕴含等于常量或某端口的对应字段，则合成类型项文本；有一字段定不出则返回 None。"""
        T = Ty; F_ = SF.F; W = F_.W; sh = T.is_Sh
        so = z3.Solver(); so.set('timeout', 10000); so.add(Phi)
        if so.check() != z3.sat: return None
        m = so.model(); ev = lambda e: m.eval(e, model_completion=True)
        imp = imp or (lambda c: chk(Phi, z3.Not(c)) == z3.unsat)
        E = lambda x: z3.If(sh(x), T.el(x), x)
        if not z3.is_true(ev(sh(v))):                         # 标量：整值等于常量、某端口或某端口的元素类型
            if imp(v == ev(v)): return _TS.show(F_.decode(ev(v)))
            for p, x in X.items():
                if imp(v == x): return p
                if imp(v == E(x)): return f'elt({p})'
            return None
        if not imp(sh(v)) or not imp(T.sk(v) == ev(T.sk(v))): return None
        kind = {0: 'tensor', 1: 'memref', 2: 'vector'}[ev(T.sk(v)).as_long()]
        for p, x in X.items():                                # 整值等于某端口
            if imp(v == x): return p
        el = None
        if imp(T.el(v) == ev(T.el(v))): el = _TS.show(F_.decode(ev(T.el(v))))
        else:
            for p, x in X.items():
                if imp(T.el(v) == E(x)): el = f'elt({p})'; break
        if el is None: return None
        rg = lambda i, f: (lambda y: z3.If(T.rk(y) > i, f(y), 0))   # 秩内字段（秩外视为 0）
        fl = [('layout', [T.lk, T.off, T.lx, T.ls, T.lso] + [rg(i, getattr(T, f't{i}')) for i in range(W)]), ('scalable', [rg(i, getattr(T, f's{i}')) for i in range(W)]),
              ('memspace', [T.ms]), ('encoding', [T.en])]
        ext = []                                              # 附加字段：全 0 省略；等于某端口则写 名(端口)；否则记 ∃ 变量 εk
        for nm, fs in fl:
            if imp(z3.And(*[f(v) == 0 for f in fs])): continue
            hit = next((p for p, x in X.items() if imp(z3.And(sh(x), *[f(v) == f(x) for f in fs]))), None)
            if hit: ext.append(f'{nm}({hit})'); continue
            if all(imp(f(v) == ev(f(v))) for f in fs): ext.append(f'{nm}={_TS.show(F_.decode(ev(v))) if False else "常量"}'); return None
            e = next((n for (w, n2, n) in _FREE if n2 == nm and imp(z3.And(*[f(v) == f(w) for f in fs]))), None)
            if e is None: EPS.append(f'ε{len(EPS) + 1}'); e = EPS[-1]
            _FREE.append((v, nm, e)); ext.append(f'{nm}={e}')   # 内部可任选的字段：记为 ∃ 变量；被 Φ 蕴含相等的字段共用一名
        tail = (', ' + ', '.join(ext)) if ext else ''
        r = ev(T.rk(v)).as_long()
        if imp(T.rk(v) == r) and r < W - 1:
            ds = []
            for i in range(r):
                D = F_.DIMS[i]; c = ev(D(v)).as_long()
                if imp(D(v) == c): ds.append('?' if c == -1 else str(c)); continue
                hit = None
                for p, x in X.items():
                    for j in range(W - 1):
                        if imp(z3.And(sh(x), T.rk(x) > j, D(v) == F_.DIMS[j](x))): hit = f'd{j}({p})'; break
                    if hit: break
                if hit is None: return None
                ds.append(hit)
            return f'{kind}<{"x".join(ds + [el])}{tail}>'
        for p, x in X.items():                                # 秩不定：整形状等于某端口
            if imp(z3.And(sh(x), SF.dims_eq(v, x))): return f'{kind}<shape({p}) x {el}{tail}>'
        return None
    def project(s, tmo=10000):
        """消去内部值：在端口上的候选原子中取 Φ 蕴含者（z3 判 Φ ∧ ¬c 不可满足），删去被其余蕴含者，得 Ψ；
        再判 Ψ ⊨ ∃内部值.Φ（z3 判 Ψ ∧ ∀内部值.¬Φ）。精确 ⇒ Ψ 即签名；否则保留最少的含内部值原子作 ∃ 残余（仍与 Φ 等价）。
        候选原子为固定词汇（种类、秩、维、元素、端口间相等），不足以表达者落入残余，如实标出。返回 (Ψ 原子 [(文本, 公式)], 端口上的残余原子, 含内部值的残余原子（∃）, 判定)。"""
        T = Ty; F_ = SF.F; W = F_.W; X = {p: s.X[p] for p in s.ports}
        def chk(*c, t=tmo):
            so = z3.Solver(); so.set('timeout', t); so.add(*c); return so.check()
        atoms, inner = list(s.atoms), list(s.inner)
        for v in list(inner):                                 # 被 Φ 蕴含等于某端口的内部值：代换消去
            Phi = z3.And(*s.wf, *[a for _, a in atoms])
            for p in s.ports:
                if chk(Phi, s.X[v] != X[p]) == z3.unsat:
                    atoms = [((o[0], [z3.substitute(t, (s.X[v], X[p])) for t in o[1]]), z3.substitute(a, (s.X[v], X[p]))) for o, a in atoms]
                    inner.remove(v); break
        Phi = z3.And(*s.wf, *[a for _, a in atoms])
        pool = []                                             # Φ 的模型池：候选在某模型下为假即非蕴含，免调求解器（反例缓存，只筛不判）
        def _solve(*c):
            so = z3.Solver(); so.set('timeout', tmo); so.add(Phi, *c); r = so.check()
            if r == z3.sat: pool.append(so.model())
            return r
        def pimp(c):
            if any(z3.is_false(m.eval(c, model_completion=True)) for m in pool): return False
            return _solve(z3.Not(c)) == z3.unsat
        def psat(c, unk=True):                               # unk：未判定时的取值（与原 chk(...) != unsat / == sat 对应）
            if any(z3.is_true(m.eval(c, model_completion=True)) for m in pool): return True
            r = _solve(c); return r == z3.sat or (unk and r == z3.unknown)
        defs = {}; EPS.clear(); _FREE.clear()
        for v in list(inner):                                 # 由端口唯一定出的内部值：逐字段合成类型项，记为定义（等价于代换）
            t = s._synth(Phi, s.X[v], X, chk, pimp)
            if t is not None: defs[v] = t; inner.remove(v)
        ALIAS.clear(); ALIAS.update(defs)
        triv = lambda c: chk(*s.wf, z3.Not(c)) == z3.unsat   # 不依赖 Φ 即成立者不列
        imp = lambda c: pimp(c) and not triv(c)
        sh = T.is_Sh; E = lambda x: z3.If(sh(x), T.el(x), x)
        K = lambda x: {'int': T.is_I(x), 'index': T.is_Idx(x), 'float': T.is_F(x), 'complex': T.is_Cx(x), 'none': T.is_NoneT(x), 'function': T.is_Fn(x),
                       'tensor': z3.And(sh(x), T.sk(x) == 0), 'memref': z3.And(sh(x), T.sk(x) == 1), 'vector': z3.And(sh(x), T.sk(x) == 2)}
        EK = lambda e: {'int': T.is_I(e), 'index': T.is_Idx(e), 'float': T.is_F(e), 'complex': T.is_Cx(e), 'vector': z3.And(sh(e), T.sk(e) == 2)}
        out = []
        for p, x in X.items():
            def kinds(D):                                     # 种类枚举可能不全（他方言类型、向量元素等）：补“其他”，使原子必被 Φ 蕴含
                ks = [k for k, c in D.items() if psat(c)]; oth = z3.Not(z3.Or(*D.values()))
                if psat(oth): ks.append('其他')
                return ks, z3.Or(*[D[k] if k != '其他' else oth for k in ks])
            ks, kc = kinds(K(x))
            out.append((f'{p} ∈ {"|".join(ks)}', kc))
            so = z3.Solver(); so.set('timeout', tmo); so.add(Phi)
            if so.check() == z3.sat:                          # 由一个模型取候选值，再判是否恒成立
                m = so.model(); ex = m.eval(E(x), model_completion=True)
                c = E(x) == ex
                if imp(c): out.append((f'elt({p}) = {_TS.show(F_.decode(ex))}' if any(k in ks for k in ('tensor', 'memref', 'vector')) else f'{p} = {_TS.show(F_.decode(ex))}', c))
                else:
                    eks, ec = kinds(EK(E(x)))
                    out.append((f'elt({p}) ∈ {"|".join(eks)}', ec))
                    if m.eval(T.is_I(E(x)), model_completion=True):
                        w = m.eval(T.iw(E(x)), model_completion=True); c = z3.Implies(T.is_I(E(x)), T.iw(E(x)) == w)
                        if imp(c): out.append((f'int 位宽(elt({p})) = {w}', c))
            if any(k in ks for k in ('tensor', 'memref', 'vector')):
                so = z3.Solver(); so.set('timeout', tmo); so.add(Phi, sh(x))
                if so.check() == z3.sat:
                    r = so.model().eval(T.rk(x)).as_long(); c = z3.Implies(sh(x), T.rk(x) == r)
                    if not imp(c): r = 0
                    else: out.append((f'rank({p}) = {r}', c))
                    for i in range(min(r, W - 1)):
                        D = F_.DIMS[i](x); g = z3.And(sh(x), T.rk(x) > i)
                        so2 = z3.Solver(); so2.set('timeout', tmo); so2.add(Phi, g, D >= 0)
                        if so2.check() == z3.sat:
                            hi = so2.model().eval(D).as_long(); lo = 0
                            while lo < hi:                    # 最小静态值（sat(D ≤ m) 对 m 单调）
                                mid = (lo + hi) // 2
                                if psat(z3.And(g, D >= 0, D <= mid), False): hi = mid
                                else: lo = mid + 1
                            for nm, c in ((f'd{i}({p}) = {lo}', z3.Implies(g, D == lo)), (f'd{i}({p}) ∈ {{{lo}, ?}}', z3.Implies(g, z3.Or(D == -1, D == lo))),
                                          (f'd{i}({p}) ≥ {lo} 或 ?', z3.Implies(g, z3.Or(D == -1, D >= lo)))):
                                if imp(c): out.append((nm, c)); break
                        elif imp(z3.Implies(g, D == -1)): out.append((f'd{i}({p}) = ?', z3.Implies(g, D == -1)))
        ps = list(X)
        for a in range(len(ps)):
            for b in range(a + 1, len(ps)):
                x, y, pa, pb = X[ps[a]], X[ps[b]], ps[a], ps[b]
                if imp(x == y): out.append((f'{pa} = {pb}', x == y)); continue
                cs = [(f'elt({pa}) = {pb}', z3.And(sh(x), T.el(x) == y)), (f'{pa} = elt({pb})', z3.And(sh(y), T.el(y) == x)),
                      (f'elt({pa}) = elt({pb})', E(x) == E(y)), (f'rank({pa}) = rank({pb})', z3.Implies(z3.And(sh(x), sh(y)), T.rk(x) == T.rk(y))),
                      (f'shape({pa}) = shape({pb})', z3.Implies(z3.And(sh(x), sh(y)), SF.dims_eq(x, y)))]
                for i in range(3):
                    for j in range(3):
                        g = z3.And(sh(x), sh(y), T.rk(x) > i, T.rk(y) > j)
                        if psat(g, False): cs.append((f'd{i}({pa}) = d{j}({pb})', z3.Implies(g, F_.DIMS[i](x) == F_.DIMS[j](y))))
                for nm, c in cs:
                    if imp(c): out.append((nm, c))
        i = len(out) - 1                                      # 删被其余蕴含者（后加的先删：保留种类、秩等基本项）
        while i >= 0:
            if chk(*[c for j, (_, c) in enumerate(out) if j != i], z3.Not(out[i][1])) == z3.unsat: out.pop(i)
            i -= 1
        Psi = z3.And(*[c for _, c in out]); iv = [s.X[v] for v in s.inner if v in inner or v in defs]
        neg = z3.ForAll(iv, z3.Not(Phi)) if iv else z3.Not(Phi)
        r = chk(Psi, neg, t=3 * tmo)
        if r == z3.unsat: return out, [], [], '精确'
        q = set(inner)
        hasq = lambda a: any(str(c) in q for c in _consts(a))
        res = [(o, a) for o, a in atoms if not hasq(a)]
        i = len(res) - 1                                      # 端口（及已定内部值）上的原子：被 Ψ 与其余者蕴含则删（无量词）
        while i >= 0:
            if chk(*s.wf, Psi, *[a for j, (_, a) in enumerate(res) if j != i], z3.Not(res[i][1])) == z3.unsat: res.pop(i)
            i -= 1
        rqs = [(o, a) for o, a in atoms if hasq(a)]
        if r == z3.sat:                                       # 含内部值的原子：删后 Ψ ∧ 其余 ∧ ∃残余 仍 ⊨ ∃Φ 者（∀ 检验，未判定即保留）
            i = len(rqs) - 1
            while i >= 0:
                rest = [a for j, (_, a) in enumerate(rqs) if j != i]
                if chk(Psi, *[a for _, a in res], *rest, neg, t=tmo) == z3.unsat: rqs.pop(i)
                i -= 1
        res = res + rqs
        rp = [(o, a) for o, a in res if not any(str(c) in q for c in _consts(a))]
        rq = [(o, a) for o, a in res if any(str(c) in q for c in _consts(a))]
        return out, rp, rq, ('与 Φ 等价' if r == z3.sat else '与 Φ 等价（残余是否可删：z3 未判定）')
    def show(s):
        q = f'∃ {", ".join(s.inner)}. ' if s.inner else ''
        return f'({", ".join(s.ports)}): {q}\n  ' + '\n  ∧ '.join(lab(o) for o, _ in s.atoms)
REL = {  # ODS 关系 → §2/§12 词汇记法
    'same': lambda xs: ' = '.join(xs), 'same_ops': lambda xs: ' = '.join(xs),
    'samec_all': lambda xs: ' = '.join(f'elt({x})' for x in xs) + ' ∧ ' + ' ~ '.join(f'shape({x})' for x in xs),
    'shape_ops': lambda xs: ' ~ '.join(f'shape({x})' for x in xs), 'shape_all': lambda xs: ' ~ '.join(f'shape({x})' for x in xs),
    'elt_ops': lambda xs: ' = '.join(f'elt({x})' for x in xs), 'elt_all': lambda xs: ' = '.join(f'elt({x})' for x in xs),
    'elt_eq': lambda xs: ' = '.join(f'elt({x})' for x in xs),
    'rank_eq': lambda xs: ' = '.join(f'rank({x})' for x in xs), 'shape_eq': lambda xs: ' = '.join(f'shape({x})' for x in xs),
    'cond_shape': lambda xs: f'({xs[0]} = i1 ∨ shape({xs[0]}) = shape({xs[1]}))',
    'load': lambda xs: f'rank({xs[0]}) = #{xs[1]}' if len(xs) == 2 else 'rank = 0', 'store': lambda xs: f'rank({xs[0]}) = #{xs[1]}' if len(xs) == 2 else 'rank = 0',
    'bcast': lambda xs: f'broadcastable({xs[0]} → {xs[1]})', 'shape_cast': lambda xs: f'numel({xs[0]}) = numel({xs[1]}) ∧ nscalable({xs[0]}) = nscalable({xs[1]})',
    'tdims': lambda xs: ' = '.join(f'shape({x})' for x in xs),
}
def lab(o):
    n, ts = o; xs = list(dict.fromkeys(pp(t) for t in ts))
    if n in ('load', 'store') and len(xs) == 1: return f'rank({xs[0]}) = 0'
    if n in REL and len(xs) > 1: return REL[n](xs)
    if n in REL: return '⊤'
    if n == '=': return f'{xs[0]} = {xs[-1]}'
    if n == 'match': return f'{pp(ts[-1])} = xf({pp(ts[0])})'
    if n.startswith('wcast:'):
        _, c, k = n.split(':'); a, b = pp(ts[0]), pp(ts[1])
        return f'elt({a}),elt({b}) ∈ {k} ∧ width(elt({b})) {c} width(elt({a}))'
    if n.startswith('doc:G') and '|' in n:
        sz, txt = n[5:].split('|', 1); sz = [int(x) for x in sz.split(',') if x]; k = 0; gn = []
        for c in sz:
            g = [pp(t) for t in ts[k:k + c]]; k += c
            gn.append('∅' if not g else g[0] if len(g) == 1 else '(' + ', '.join(g) + ')')
        for i in sorted(range(len(gn)), reverse=True): txt = txt.replace(f'#${i}', str(sz[i])).replace(f'${i}', gn[i])
        return txt
    if n.startswith('doc:'):
        names = list(dict.fromkeys(pp(t) for t in ts)); txt = n[4:]
        for i in sorted(range(len(names)), reverse=True): txt = txt.replace(f'${i}', names[i])
        return txt
    if n.startswith('xf:'): return f'{pp(ts[-1])} = {n[3:]}({pp(ts[0])})' if n[3:] else f'{pp(ts[-1])} = {pp(ts[0])}'
    return f'{n}({", ".join(xs)})'

KIND = {'I': 'int', 'Idx': 'index', 'F': 'float', 'Cx': 'complex', 'NoneT': 'none', 'Sh': 'shaped', 'Ext': 'ext'}
SKN = {0: 'tensor', 1: 'memref', 2: 'vector'}
def _hasfree(e):
    if z3.is_const(e) and e.decl().kind() == z3.Z3_OP_UNINTERPRETED: return True
    return any(_hasfree(x) for x in e.children())
ALIAS = {}     # 被定出的内部值 → 其类型项记法（Sig.project 设置）
EPS = []       # 定出时仍可任选的字段变量 εk（签名头部 ∃）
_FREE = []
def pp(e):
    """z3 项 → 词汇记法。"""
    if z3.is_true(e): return '⊤'
    if z3.is_false(e): return '⊥'
    if z3.is_int_value(e): return str(e.as_long())
    if not z3.is_expr(e): return str(e)
    if z3.is_const(e) and e.decl().kind() == z3.Z3_OP_UNINTERPRETED: return ALIAS.get(str(e), str(e))
    if e.sort() == SF.F.Ty and not _hasfree(e):           # 具体类型项 → MLIR 文本
        try: return SF.TS.show(SF.F.decode(z3.simplify(e)))
        except Exception: pass
    k, d, c = e.decl().kind(), e.decl().name(), e.children()
    if z3.is_and(e): return '(' + ' ∧ '.join(pp(x) for x in c) + ')'
    if z3.is_or(e): return '(' + ' ∨ '.join(pp(x) for x in c) + ')'
    if z3.is_not(e): return '¬' + pp(c[0])
    if z3.is_implies(e): return f'({pp(c[0])} ⇒ {pp(c[1])})'
    if k == z3.Z3_OP_DT_IS: return f'{pp(c[0])}:{KIND.get(e.decl().params()[0].name(), d)}'
    if z3.is_eq(e):
        a, b = c
        for x, y in ((a, b), (b, a)):
            if z3.is_app(x) and x.decl().name() == 'sk' and z3.is_int_value(y): return f'{pp(x.children()[0])}:{SKN.get(y.as_long(), y)}'
        return f'{pp(a)} = {pp(b)}'
    if z3.is_app_of(e, z3.Z3_OP_ITE):
        a, b, cc = c
        if z3.is_app(a) and a.decl().kind() == z3.Z3_OP_DT_IS and b.decl().name() == 'el' and cc.eq(c[0].children()[0]): return f'elt({pp(cc)})'
        return f'({pp(a)} ? {pp(b)} : {pp(cc)})'
    OPS = {z3.Z3_OP_LE: '≤', z3.Z3_OP_GE: '≥', z3.Z3_OP_LT: '<', z3.Z3_OP_GT: '>', z3.Z3_OP_ADD: '+', z3.Z3_OP_MUL: '·', z3.Z3_OP_SUB: '−', z3.Z3_OP_DISTINCT: '≠'}
    if k in OPS: return '(' + f' {OPS[k]} '.join(pp(x) for x in c) + ')'
    if d == 'rk': return f'rank({pp(c[0])})'
    if d == 'el': return f'elt({pp(c[0])})'
    if d.startswith('d') and d[1:].isdigit(): return f'dim({pp(c[0])},{d[1:]})'
    if d == 'iw': return f'width({pp(c[0])})'
    return f'{d}(' + ', '.join(pp(x) for x in c) + ')'
