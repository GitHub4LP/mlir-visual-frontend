# 第 106 轮（11-19 纠偏）：无界类型项。形状 = 维序列（z3 Seq(Int)），秩 = 序列长度，无 RMAX、无 DIMHI。
# 目的：签名公式表示“最大类型范围”本身，而不是相对有界 U（秩 ≤ R、维 ≤ 64）的近似。
# 接口与 tyform 对齐（Ty / conc / decode / Univ / ext_id / FRESH），另给秩无关的形状词汇：
#   rk(t)、dim(t, i)、dims_eq、compat、static、numel、with_elt —— sigform 只经这些词汇读形状。
import z3
import lazy as LZ, symscalar as SS
import tyform as _TF                       # 只复用方言 / U 外类型的编号登记（EXT），不复用其有界 Ty

_T = z3.Datatype('TyS')
_T.declare('I', ('iw', z3.IntSort()), ('isg', z3.IntSort()))
_T.declare('Idx')
_T.declare('F', ('fc', z3.IntSort()))
_T.declare('Cx', ('ci', _T))
_T.declare('NoneT')
_T.declare('Sh', ('sk', z3.IntSort()), ('ur', z3.BoolSort()), ('ds', z3.SeqSort(z3.IntSort())), ('el', _T))
_T.declare('Ext', ('xi', z3.IntSort()))
Ty = _T.create()
SK = _TF.SK; SKN = _TF.SKN; FRESH = _TF.FRESH; ext_id = _TF.ext_id; EXTN = _TF.EXTN
DYN = -1                                   # kDynamic

# ── 秩无关的形状词汇 ──
def rk(t): return z3.If(Ty.ur(t), z3.IntVal(-1), z3.Length(Ty.ds(t)))
def dim(t, i): return Ty.ds(t)[i]
def forall_dims(t, f):
    i = z3.FreshInt('i'); return z3.ForAll([i], z3.Implies(z3.And(i >= 0, i < z3.Length(Ty.ds(t))), f(i)))
def dims_eq(a, b): return z3.And(Ty.ur(a) == Ty.ur(b), Ty.ds(a) == Ty.ds(b))
def compat_dims(a, b):
    return z3.And(z3.Length(Ty.ds(a)) == z3.Length(Ty.ds(b)),
                  forall_dims(a, lambda i: z3.Or(dim(a, i) == DYN, dim(b, i) == DYN, dim(a, i) == dim(b, i))))
def static(t): return forall_dims(t, lambda i: dim(t, i) != DYN)
_PROD = z3.RecFunction('seqprod', z3.SeqSort(z3.IntSort()), z3.IntSort())
_s = z3.Const('s', z3.SeqSort(z3.IntSort()))
z3.RecAddDefinition(_PROD, [_s], z3.If(z3.Length(_s) == 0, z3.IntVal(1), _s[0] * _PROD(z3.SubSeq(_s, 1, z3.Length(_s) - 1))))
def numel(t): return _PROD(Ty.ds(t))
def with_elt(t, e): return Ty.Sh(Ty.sk(t), Ty.ur(t), Ty.ds(t), e)

def _seq(xs):
    if not xs: return z3.Empty(z3.SeqSort(z3.IntSort()))
    return z3.Concat(*[z3.Unit(z3.IntVal(x)) for x in xs]) if len(xs) > 1 else z3.Unit(z3.IntVal(xs[0]))

def conc(t):
    k = t[0]
    if k == 'i' and isinstance(t[1], int) and t[2] in SS.SIGN: return Ty.I(t[1], SS.SIGN[t[2]])
    if k == 'index': return Ty.Idx
    if k == 'f' and t[1] in LZ.FLOATS: return Ty.F(LZ.FLOATS.index(t[1]))
    if k == 'complex': return Ty.Cx(conc(t[1]))
    if k == 'none': return Ty.NoneT
    if k in SK and len(t) == 3:
        d = t[1]
        if d is None: return Ty.Sh(SK[k], True, _seq([]), conc(t[2]))
        return Ty.Sh(SK[k], False, _seq([DYN if x is None else x for x in d]), conc(t[2]))
    return Ty.Ext(ext_id(_TF._show(t)))

def _seqvals(m, s):
    n = m.eval(z3.Length(s), model_completion=True).as_long()
    return [m.eval(s[i], model_completion=True).as_long() for i in range(n)]
def decode(v, m):
    """模型中的 Ty 值 → typesig 元组（序列需在模型 m 中求值）。"""
    import typesig as TS
    d = v.decl().name()
    if d == 'I': return ('i', v.arg(0).as_long(), SS.SNAME[v.arg(1).as_long()])
    if d == 'Idx': return ('index',)
    if d == 'F': return ('f', LZ.FLOATS[v.arg(0).as_long()])
    if d == 'Cx': return ('complex', decode(v.arg(0), m))
    if d == 'NoneT': return ('none',)
    if d == 'Sh':
        k = SKN[v.arg(0).as_long()]
        if z3.is_true(m.eval(v.arg(1), model_completion=True)): return (k, None, decode(v.arg(3), m))
        return (k, tuple(None if x == DYN else x for x in _seqvals(m, v.arg(2))), decode(v.arg(3), m))
    s = EXTN[v.arg(0).as_long()]
    return ('opaque', FRESH) if s == FRESH else TS.parse(s)

_UN = [0]
class Univ:
    """类型全集的良构谓词：秩、维均无上界（维 ≥ 0 或 ?；vector 维 ≥ 1、秩 ≥ 1）。整数位宽按 MLIR 上限 2^24-1（IntegerType::kMaxWidth）。"""
    def __init__(self, ctx_dialect, mem_ok=None):
        xs = list(ctx_dialect); self.ctx = xs
        ids = lambda ok, fr=True: [ext_id(_TF._show(d)) for d in xs if ok(d)] + ([ext_id(FRESH)] if fr else [])
        self.ext_any = ids(lambda d: True)
        self.ext_t = ids(lambda d: d[0] not in ('tensor', 'memref', 'none', 'function'))
        self.ext_m = ids(mem_ok or (lambda d: d[0] not in ('tensor', 'none', 'function')), False)
        t = z3.Const('t', Ty); _UN[0] += 1; u = _UN[0]
        self.wf_ssc = z3.RecFunction(f'swf_ssc{u}', Ty, z3.BoolSort())
        self.wf_sc = z3.RecFunction(f'swf_sc{u}', Ty, z3.BoolSort())
        self.wf_any = z3.RecFunction(f'swf_any{u}', Ty, z3.BoolSort())
        self.wf_te = z3.RecFunction(f'swf_te{u}', Ty, z3.BoolSort())
        self.wf_me = z3.RecFunction(f'swf_me{u}', Ty, z3.BoolSort())
        IW = (1 << 24) - 1
        iok = lambda x: z3.And(Ty.is_I(x), Ty.iw(x) >= 1, Ty.iw(x) <= IW, Ty.isg(x) >= 0, Ty.isg(x) <= 2)
        fok = lambda x: z3.And(Ty.is_F(x), Ty.fc(x) >= 0, Ty.fc(x) < len(LZ.FLOATS))
        z3.RecAddDefinition(self.wf_ssc, [t], z3.Or(iok(t), Ty.is_Idx(t), fok(t)))
        z3.RecAddDefinition(self.wf_sc, [t], z3.Or(self.wf_ssc(t), z3.And(Ty.is_Cx(t), z3.Or(iok(Ty.ci(t)), fok(Ty.ci(t))))))
        def shape_ok(lo, unranked_ok):
            r = z3.And(z3.Not(Ty.ur(t)), forall_dims(t, lambda i: z3.Or(dim(t, i) >= lo, dim(t, i) == DYN) if lo == 0 else dim(t, i) >= lo))
            if lo >= 1: r = z3.And(r, z3.Length(Ty.ds(t)) >= 1)
            return z3.Or(r, z3.And(Ty.ur(t), z3.Length(Ty.ds(t)) == 0)) if unranked_ok else r
        def shaped(k):
            if k == 'vector': return z3.And(Ty.is_Sh(t), Ty.sk(t) == 2, shape_ok(1, False), self.wf_ssc(Ty.el(t)))
            e = self.wf_te(Ty.el(t)) if k == 'tensor' else self.wf_me(Ty.el(t))
            return z3.And(Ty.is_Sh(t), Ty.sk(t) == SK[k], shape_ok(0, True), e)
        ext = lambda ids_: z3.And(Ty.is_Ext(t), z3.Or(*[Ty.xi(t) == i for i in ids_]))
        z3.RecAddDefinition(self.wf_any, [t], z3.Or(self.wf_sc(t), Ty.is_NoneT(t), shaped('tensor'), shaped('memref'), shaped('vector'), ext(self.ext_any)))
        z3.RecAddDefinition(self.wf_te, [t], z3.Or(self.wf_sc(t), shaped('vector'), ext(self.ext_t)))
        z3.RecAddDefinition(self.wf_me, [t], z3.Or(self.wf_sc(t), shaped('memref'), shaped('vector'), ext(self.ext_m)))
