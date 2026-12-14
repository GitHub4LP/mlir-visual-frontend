# 第 100 轮：公式抽取（需求 2 / 4 的声明式表示）。
# 复合 op 的 Φ_comp 本身就是 ∃内部值.⋀_原子（内部类型由推断代换消去，odscomp.derive），按构造即最大范围；
# 缺的只是每个原子（ODS 谓词 / ODS 关系 / C++ verify / 属性层）的显式形式。本模块：
#   1. 把类型全集 U 编码为 z3 代数数据类型 Ty（递归函数给出 U 的良构谓词，嵌套不设深度上界）；
#   2. 逐原子做惰性洞符号执行（rangeform.enumerate_range，只读该原子引用的端口 ⇒ 不再有原子间的路径乘积），
#      把接受叶 / 未定叶编码为端口变量 P_j 上的公式：Acc_a、Unk_a；
#   3. 复合范围 Φ = ⋀_a Acc_a（精确，相对 U）；未定区 = ⋀_a (Acc_a ∨ Unk_a) ∧ ¬Φ。端口间关系 = 共享的 P_j / 洞变量 / 维度变量。
# 与逐点求值同语义：_all 在全部原子 True 时接受、任一 False 拒绝、否则 Unknown。
import z3, itertools
import concolic as CC
import lazy as LZ
import symscalar as SS
from lazy import Hole

RMAX = 4
_T = z3.Datatype('Ty')
_T.declare('I', ('iw', z3.IntSort()), ('isg', z3.IntSort()))
_T.declare('Idx')
_T.declare('F', ('fc', z3.IntSort()))
_T.declare('Cx', ('ci', _T))
_T.declare('NoneT')
_T.declare('Sh', ('sk', z3.IntSort()), ('rk', z3.IntSort()), *[(f'd{i}', z3.IntSort()) for i in range(RMAX)], ('el', _T))
_T.declare('Ext', ('xi', z3.IntSort()))
Ty = _T.create()
from vocab import SK, SKN
DIMS = [getattr(Ty, f'd{i}') for i in range(RMAX)]

# ── 外部（方言 / U 外）类型登记：show 串 ↔ 编号 ──
from vocab import EXT, EXTN, ext_id, FRESH, _show

def conc(t):
    """具体类型（typesig 元组）→ Ty 值。U 外的一律成为 Ext（不在任何洞的定义域内 ⇒ 不是成员）。"""
    k = t[0]
    if k == 'i' and isinstance(t[1], int) and t[2] in SS.SIGN: return Ty.I(t[1], SS.SIGN[t[2]])
    if k == 'index': return Ty.Idx
    if k == 'f' and t[1] in LZ.FLOATS: return Ty.F(LZ.FLOATS.index(t[1]))
    if k == 'complex': return Ty.Cx(conc(t[1]))
    if k == 'none': return Ty.NoneT
    if k in SK and len(t) == 3:
        d = t[1]
        if d is None: return Ty.Sh(SK[k], -1, *([0] * RMAX), conc(t[2]))
        if len(d) <= RMAX: return Ty.Sh(SK[k], len(d), *[(-1 if x is None else x) for x in d], *([0] * (RMAX - len(d))), conc(t[2]))
    return Ty.Ext(ext_id(_show(t)))

def decode(v):
    """模型中的 Ty 值 → typesig 元组。"""
    import typesig as TS
    d = v.decl().name()
    if d == 'I': return ('i', v.arg(0).as_long(), SS.SNAME[v.arg(1).as_long()])
    if d == 'Idx': return ('index',)
    if d == 'F': return ('f', LZ.FLOATS[v.arg(0).as_long()])
    if d == 'Cx': return ('complex', decode(v.arg(0)))
    if d == 'NoneT': return ('none',)
    if d == 'Sh':
        k = SKN[v.arg(0).as_long()]; r = v.arg(1).as_long()
        ds = None if r < 0 else tuple(None if v.arg(2 + i).as_long() == -1 else v.arg(2 + i).as_long() for i in range(r))
        return (k, ds, decode(v.arg(2 + RMAX)))
    s = EXTN[v.arg(0).as_long()]
    return ('opaque', FRESH) if s == FRESH else TS.parse(s)

# ── U 的良构谓词（递归函数；与 lazy.refine 的展开同一定义）──
_UN = [0]
class Univ:
    def __init__(self, R, ctx_dialect, mem_ok=None):
        self.R = min(R, RMAX)
        xs = [d for d in ctx_dialect]
        self.ctx = xs
        ids = lambda ok, fr=True: [ext_id(_show(d)) for d in xs if ok(d)] + ([ext_id(FRESH)] if fr else [])   # 第 102 轮：FRESH 不作 memref 元素
        # 方言类型按元素位置过滤（与 refine 相同）
        self.ext_any = ids(lambda d: True)
        self.ext_t = ids(lambda d: d[0] not in ('tensor', 'memref', 'none', 'function'))
        self.ext_m = ids(mem_ok or (lambda d: d[0] not in ('tensor', 'none', 'function')), False)   # 第 104 轮：mem_ok 可收紧（MemRefElementTypeInterface）
        t = z3.Const('t', Ty); _UN[0] += 1; u = _UN[0]
        self.wf_ssc = z3.RecFunction(f'wf_ssc{u}', Ty, z3.BoolSort())    # i / index / f
        self.wf_sc = z3.RecFunction(f'wf_sc{u}', Ty, z3.BoolSort())      # 标量（含 complex<i|f>）
        self.wf_any = z3.RecFunction(f'wf_any{u}', Ty, z3.BoolSort())
        self.wf_te = z3.RecFunction(f'wf_te{u}', Ty, z3.BoolSort())      # tensor 元素
        self.wf_me = z3.RecFunction(f'wf_me{u}', Ty, z3.BoolSort())      # memref 元素
        I_ok = z3.And(Ty.is_I(t), Ty.iw(t) >= 1, Ty.iw(t) <= 65535, Ty.isg(t) >= 0, Ty.isg(t) <= 2)
        F_ok = z3.And(Ty.is_F(t), Ty.fc(t) >= 0, Ty.fc(t) < len(LZ.FLOATS))
        z3.RecAddDefinition(self.wf_ssc, [t], z3.Or(I_ok, Ty.is_Idx(t), F_ok))
        ci = Ty.ci(t)
        cin = z3.Or(z3.And(Ty.is_I(ci), Ty.iw(ci) >= 1, Ty.iw(ci) <= 65535, Ty.isg(ci) >= 0, Ty.isg(ci) <= 2),
                    z3.And(Ty.is_F(ci), Ty.fc(ci) >= 0, Ty.fc(ci) < len(LZ.FLOATS)))
        z3.RecAddDefinition(self.wf_sc, [t], z3.Or(self.wf_ssc(t), z3.And(Ty.is_Cx(t), cin)))
        def rank_ok(lo_dim, allow_unranked):
            rs = []
            if allow_unranked: rs.append(z3.And(Ty.rk(t) == -1, *[D(t) == 0 for D in DIMS]))
            for r in range(self.R + 1):
                c = [Ty.rk(t) == r]
                for i in range(RMAX):
                    if i < r: c.append(z3.And(DIMS[i](t) >= lo_dim, DIMS[i](t) <= LZ.DIMHI) if lo_dim >= 1 else z3.Or(DIMS[i](t) == -1, z3.And(DIMS[i](t) >= 0, DIMS[i](t) <= LZ.DIMHI)))
                    else: c.append(DIMS[i](t) == 0)
                rs.append(z3.And(*c))
            return z3.Or(*rs)
        def shaped(k):
            if k == 'vector': return z3.And(Ty.is_Sh(t), Ty.sk(t) == 2, rank_ok(1, False), self.wf_ssc(Ty.el(t)))
            el = self.wf_te(Ty.el(t)) if k == 'tensor' else self.wf_me(Ty.el(t))
            return z3.And(Ty.is_Sh(t), Ty.sk(t) == SK[k], rank_ok(0, True), el)
        ext = lambda ids_: z3.And(Ty.is_Ext(t), z3.Or(*[Ty.xi(t) == i for i in ids_]))
        z3.RecAddDefinition(self.wf_any, [t], z3.Or(self.wf_sc(t), Ty.is_NoneT(t), shaped('tensor'), shaped('memref'), shaped('vector'), ext(self.ext_any)))
        z3.RecAddDefinition(self.wf_te, [t], z3.Or(self.wf_sc(t), shaped('vector'), ext(self.ext_t)))
        z3.RecAddDefinition(self.wf_me, [t], z3.Or(self.wf_sc(t), shaped('memref'), shaped('vector'), ext(self.ext_m)))
    def hole_wf(self, h, v):
        """未细化类型洞 h 的定义域（与 refine(h) 的全部展开之并相同）。"""
        if h.kind == 'sscalar': return None
        if h.scalar: return self.wf_ssc(v)
        if h.vec_ok == 'tensor-elem': return self.wf_te(v)
        if h.vec_ok == 'memref-elem': return self.wf_me(v)
        return self.wf_any(v)

class Unsupported(Exception): pass

class LeafEnc:
    """把一个叶（洞赋值 A + 路径条件 + 变量集）编码为端口 Ty 项上的公式。洞变量按洞 id 命名（同一洞 ⇒ 同一变量）。"""
    def __init__(self, U, A, LO, tag):
        self.U, self.A, self.LO, self.tag = U, A, LO, tag; self.need = set()
        self.side, self.done, self.vars = [], set(), set()
    def hv(self, h):
        return z3.Const(f'H{h.id}', Ty)
    def z(self, x):
        if isinstance(x, CC.SymInt):
            for v in z3.z3util.get_vars(x.e): self.vars.add(str(v))
            return x.e
        if isinstance(x, bool) or not isinstance(x, int): raise Unsupported(f'维度值 {x!r}')
        return z3.IntVal(x)
    def _hole_side(self, h, v):
        if h.id in self.done: return
        self.done.add(h.id)
        if h.kind == 'sscalar':
            n = SS.names(h); self.vars.update(LZ.SSV.get(h.id, []))
            K, W, S, C = (z3.Int(n[x]) for x in ('k', 'w', 's', 'c'))
            IK, IW, IS, IC = (z3.Int(n[x]) for x in ('ik', 'iw', 'is_', 'ic'))
            inner = z3.If(IK == 0, Ty.I(IW, IS), Ty.F(IC))
            self.side.append(z3.And(z3.Implies(K == 0, v == Ty.I(W, S)), z3.Implies(K == 1, v == Ty.Idx),
                                    z3.Implies(K == 2, v == Ty.F(C)), z3.Implies(K == 3, v == Ty.Cx(inner))))
        else:
            w = self.U.hole_wf(h, v)
            if w is not None: self.side.append(w)
        for e in h.excl:
            # 排除项：与 rangeform.member 相同语义（排除项中的叶变量在叶层存在量化）
            self.side.append(z3.Not(self.enc(e, v)))
    def enc(self, x, t):
        if type(x) is Hole:
            y = LZ._chase(x, self.A)
            if type(y) is not Hole: return self.enc(y, t)
            if y.kind in ('type', 'sscalar'):
                v = self.hv(y); self._hole_side(y, v); return t == v
            raise Unsupported(f'洞种类 {y.kind} 出现在类型位置')
        if isinstance(x, tuple) and x and isinstance(x[0], str):
            k = x[0]
            if k == 'i':
                if not isinstance(x[2], str) or x[2] not in SS.SIGN: raise Unsupported('符号性')
                return z3.And(Ty.is_I(t), Ty.iw(t) == self.z(x[1]), Ty.isg(t) == SS.SIGN[x[2]])
            if k == 'index': return Ty.is_Idx(t)
            if k == 'f':
                f = x[1]
                if type(f) is Hole:
                    f = LZ._chase(f, self.A)
                if type(f) is Hole:
                    c = z3.Int(f'fc{f.id}')
                    if f.id not in self.done:
                        self.done.add(f.id)
                        self.side.append(z3.And(c >= 0, c < len(LZ.FLOATS)))
                        for e in f.excl:
                            if isinstance(e, str) and e in LZ.FLOATS: self.side.append(c != LZ.FLOATS.index(e))
                        if f.id in LZ.FW:
                            wn = LZ.FW[f.id]; self.vars.add(wn)
                            self.side.append(z3.Int(wn) == SS._fw_expr(c))
                    return z3.And(Ty.is_F(t), Ty.fc(t) == c)
                if isinstance(f, str) and f in LZ.FLOATS: return z3.And(Ty.is_F(t), Ty.fc(t) == LZ.FLOATS.index(f))
                raise Unsupported(f'浮点名 {f!r}')
            if k == 'complex': return z3.And(Ty.is_Cx(t), self.enc(x[1], Ty.ci(t)))
            if k == 'none': return Ty.is_NoneT(t)
            if k in SK and len(x) == 3:
                c = [Ty.is_Sh(t), Ty.sk(t) == SK[k]]
                d = x[1]
                if type(d) is Hole:
                    d2 = LZ._chase(d, self.A)
                    d = d2
                if d is None:
                    c += [Ty.rk(t) == -1] + [D(t) == 0 for D in DIMS]
                elif type(d) is Hole:
                    # 未细化维度洞：秩与各维为洞变量（同一洞 ⇒ 同一形状）
                    rk = z3.Int(f'R{d.id}'); dv = [z3.Int(f'D{d.id}_{i}') for i in range(RMAX)]
                    if d.id not in self.done:
                        self.done.add(d.id)
                        lo = 1 if d.vec_ok == 'vec' else 0
                        alts = []
                        for r in range(self.U.R + 1):
                            cc = [rk == r]
                            for i in range(RMAX):
                                if i < r: cc.append(z3.And(dv[i] >= lo, dv[i] <= LZ.DIMHI) if lo else z3.Or(dv[i] == -1, z3.And(dv[i] >= 0, dv[i] <= LZ.DIMHI)))
                                else: cc.append(dv[i] == 0)
                            alts.append(z3.And(*cc))
                        self.side.append(z3.Or(*alts))
                        for e in d.excl:
                            if type(e) is Hole: e = LZ._chase(e, self.A)
                            if type(e) is Hole:
                                # 第 104 轮：维洞 ≠ 维洞（同叶另一端口的形状）：两洞变量不相等；e 须在本叶编码（否则其变量无域约束），leaf_formula 末尾检查
                                if e.kind != 'dims': raise Unsupported('维度洞排除项')
                                rk2 = z3.Int(f'R{e.id}'); dv2 = [z3.Int(f'D{e.id}_{i}') for i in range(RMAX)]
                                self.need.add(e.id)
                                self.side.append(z3.Not(z3.And(rk == rk2, *[dv[i] == dv2[i] for i in range(RMAX)])))
                                continue
                            if isinstance(e, (tuple, list)) and len(e) <= RMAX:
                                self.side.append(z3.Not(z3.And(rk == len(e), *[dv[i] == (-1 if e[i] is None else self.z(e[i])) for i in range(len(e))])))
                            else: raise Unsupported('维度洞排除项')
                    c += [Ty.rk(t) == rk] + [DIMS[i](t) == dv[i] for i in range(RMAX)]
                else:
                    if len(d) > RMAX: return z3.BoolVal(False)
                    c.append(Ty.rk(t) == len(d))
                    for i in range(RMAX):
                        c.append(DIMS[i](t) == (z3.IntVal(0) if i >= len(d) else z3.IntVal(-1) if d[i] is None else self.z(d[i])))
                c.append(self.enc(x[2], Ty.el(t)))
                return z3.And(*c)
            if k in SK: raise Unsupported('带修饰的形状类型')
            return t == Ty.Ext(ext_id(_show(x)))
        raise Unsupported(f'类型位置 {type(x).__name__}')

def leaf_formula(U, base, A, p, vset, LO, P, tag):
    """叶 → (公式, 叶变量名集合)。p 为 None（预算截断的未定叶）时只取模式。"""
    E = LeafEnc(U, A, LO, tag)
    E.need = set()
    parts = [E.enc(b, P[j]) for j, b in enumerate(base)]
    if E.need - E.done: raise Unsupported('维度洞排除项指向未编码的洞')
    vs = set(vset) | E.vars
    dom = [LZ.dom_of(n, LO) for n in sorted(vs) if n in LO]
    return z3.And(*parts, *E.side, *dom, *(p or [])), vs

def atom_formulas(U, res, P, tag):
    acc, unk, bad = [], [], 0
    for i, (A, p, vset) in enumerate(res['acc']):
        try: f, _ = leaf_formula(U, res['base'], A, p, vset, res['LO'], P, f'{tag}a{i}'); acc.append(f)
        except Unsupported: bad += 1
    for i, (A, p, vset, w) in enumerate(res['unk']):
        try: f, _ = leaf_formula(U, res['base'], A, p, vset, res['LO'], P, f'{tag}u{i}'); unk.append(f)
        except Unsupported: bad += 1
    return (z3.Or(*acc) if acc else z3.BoolVal(False)), (z3.Or(*unk) if unk else z3.BoolVal(False)), bad

class Range:
    """复合 op 的范围公式：Acc = ⋀ Acc_a；Unk 区 = ⋀ (Acc_a ∨ Unk_a) ∧ ¬Acc。"""
    def __init__(self, U, P, parts, complete):
        self.U, self.P, self.parts, self.complete = U, P, parts, complete
        self.acc = z3.And(*[a for a, _ in parts]) if parts else z3.BoolVal(True)
        self.loose = z3.And(*[z3.Or(a, u) for a, u in parts]) if parts else z3.BoolVal(True)
    def in_u(self, tup):
        s = z3.Solver(); s.set('timeout', 20000); s.add(*[self.U.wf_any(conc(t)) for t in tup]); return s.check() == z3.sat
    def unk_empty(self, to=60000):
        """未定区 ⋀(Acc_a ∨ Unk_a) ∧ ¬Acc 是否为空（在 U 上）：True / False / None(z3 未决)。"""
        s = z3.Solver(); s.set('timeout', to); s.add(*[self.U.wf_any(Pj) for Pj in self.P], self.loose, z3.Not(self.acc)); r = s.check()
        return True if r == z3.unsat else False if r == z3.sat else None
    def member(self, tup, to=20000):
        fix = [self.P[j] == conc(t) for j, t in enumerate(tup)]
        s = z3.Solver(); s.set('timeout', to); s.add(*fix, self.acc); r = s.check()
        if r == z3.sat: return 'acc'
        if r == z3.unknown: return 'z3?'
        s = z3.Solver(); s.set('timeout', to); s.add(*fix, self.loose); r = s.check()
        return 'unk' if r == z3.sat else 'z3?' if r == z3.unknown else None
    def sample(self, rng, n, to=20000):
        """取至多 n 个不同的接受元组（逐次排除已得者，并对端口形状加随机偏置）。"""
        out = []; s = z3.Solver(); s.set('timeout', to); s.add(self.acc)
        for _ in range(n):
            s.push()
            for Pj in self.P:
                if rng.random() < 0.5:
                    v = rng.choice([1, 2, 3, 4, 7, 8, 64])
                    s.add(z3.Implies(Ty.is_Sh(Pj), z3.Or(Ty.rk(Pj) < 1, Ty.d0(Pj) == v)))
            r = s.check()
            if r != z3.sat:
                s.pop(); r = s.check()
                if r != z3.sat: break
                m = s.model()
            else:
                m = s.model(); s.pop()
            vals = [m.eval(Pj, model_completion=True) for Pj in self.P]
            out.append(tuple(decode(v) for v in vals))
            s.add(z3.Or(*[Pj != v for Pj, v in zip(self.P, vals)]))
        return out
