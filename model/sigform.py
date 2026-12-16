# 第 104 轮：签名 → 声明式公式 Φ_op（需求 2 / 4 / 5）。
# 输入是模型已有的声明式签名 odssig.sig（ODS 端口约束 Pred 树、关系词汇、推断规则、nf 规则组合子），
# 逐“词汇项”而非逐 op 编译成 z3 公式；类型是 tyform.Ty（z3 代数数据类型）。不做任何符号执行或枚举。
#   Φ_op(P_in, P_out) = ⋀ 端口约束 ∧ ⋀ 关系 ∧ ⋀ 推断等式 ∧ ⋀ C++ 规则（nf 组合子）∧ ⋀ U 良构
# 翻译不了的词汇项抛 Untranslated（列名单，不近似）。复合：Φ_graph = ∃内部值. ⋀ Φ_op[端口↦值变量]。
import re, z3
import odsjson as J, odssig as O, typesig as TS, nfrules as NF
import vocab as LZ, vocab as SS     # 12-13：常量表；旧的有界路径（tyform）仅在 TYCOL=0 时导入

import os as _os
SEQ = _os.environ.get('TYSEQ') == '1'          # 第 106 轮：无界形状（tyseq：维序列）；默认仍为有界 tyform
COL = _os.environ.get('TYCOL', '1') == '1'     # 12-12 起默认（模型即秩无界词汇）；第 107 轮：秩无关抽象（tycol，W 见证列）；沿用有界路径的逐列公式
if not COL: import tyform as F
if COL:
    import tycol as F
    Ty = F.Ty; DIMS = F.DIMS; RMAX = F.W
elif SEQ:
    import tyseq as F
    Ty = F.Ty; DIMS = None; RMAX = None
else:
    Ty = F.Ty; DIMS = F.DIMS; RMAX = F.RMAX
class Untranslated(Exception): pass

# ── 内建类型查询（z3）──
isI, isIdx, isF, isCx, isNone, isSh, isExt = Ty.is_I, Ty.is_Idx, Ty.is_F, Ty.is_Cx, Ty.is_NoneT, Ty.is_Sh, Ty.is_Ext
sk, el = Ty.sk, Ty.el
rk = F.rk if SEQ else Ty.rk
def isT(t): return z3.And(isSh(t), sk(t) == 0)
def isM(t): return z3.And(isSh(t), sk(t) == 1)
def isV(t): return z3.And(isSh(t), sk(t) == 2)
def ranked(t): return z3.And(isSh(t), rk(t) >= 0)
def elt(t): return z3.If(isSh(t), el(t), t)
SIGNLESS = SS.SIGN['']
def signless_int(t): return z3.And(isI(t), Ty.isg(t) == SIGNLESS)
_FWE = None
def fwidth(t):
    """浮点位宽（DataLayout 默认，与 cppverify._fwidth 同表）：fc 编号 → 位宽的 ITE。"""
    c = Ty.fc(t); e = z3.IntVal(LZ.FWIDTH[LZ.FLOATS[-1]])
    for j in range(len(LZ.FLOATS) - 2, -1, -1): e = z3.If(c == j, LZ.FWIDTH[LZ.FLOATS[j]], e)
    return e
def width(t):          # nfrules.width：i → w，f → 浮点位宽，其他无定义（调用方先判种类）
    return z3.If(isI(t), Ty.iw(t), fwidth(t))
def dims_eq(a, b):     # 秩相同且各维相同（含 ? = ?）
    if SEQ: return F.dims_eq(a, b)
    return z3.And(rk(a) == rk(b), *[z3.Implies(i < rk(a), DIMS[i](a) == DIMS[i](b)) for i in range(RMAX)])
def compat(a, b):      # typesig.compat_shape / nfrules.compat（U 无可伸缩维）
    if SEQ: return z3.Or(z3.And(z3.Not(isSh(a)), z3.Not(isSh(b))), z3.And(isSh(a), isSh(b), z3.Or(rk(a) < 0, rk(b) < 0, F.compat_dims(a, b))))
    return z3.Or(z3.And(z3.Not(isSh(a)), z3.Not(isSh(b))),
                 z3.And(isSh(a), isSh(b), z3.Or(rk(a) < 0, rk(b) < 0,
                        z3.And(rk(a) == rk(b), *[z3.Implies(i < rk(a), z3.Or(DIMS[i](a) == -1, DIMS[i](b) == -1, DIMS[i](a) == DIMS[i](b))) for i in range(RMAX)],
                               *([z3.Implies(z3.And(isV(a), isV(b)), z3.And(*[z3.Implies(i < rk(a), F.SCAL[i](a) == F.SCAL[i](b)) for i in range(RMAX)]))] if COL else [])))))   # typesig.compat_shape：vector 的可伸缩标志须一致
def i1same(t):
    if SEQ: return z3.If(isSh(t), F.with_elt(t, Ty.I(1, SIGNLESS)), Ty.I(1, SIGNLESS))
    return z3.If(isSh(t), F.with_el(t, Ty.I(1, SIGNLESS)), Ty.I(1, SIGNLESS))
def allpairs(ts, f): return z3.And(*[f(a, b) for i, a in enumerate(ts) for b in ts[i + 1:]]) if len(ts) > 1 else z3.BoolVal(True)

# ── ODS Pred 树原子（与 odsjson.ATOM_RE 同一张表的 z3 版本；登记一次，所有方言共用）──
ZATOM = [
    (r'\(true\)', lambda: lambda t: z3.BoolVal(True)),
    (r'\(\$_self\.hasTrait<::mlir::ValueSemantics>\(\)\)', lambda: lambda t: z3.Or(isT(t), isV(t))),
    (r'\(::llvm::isa<::mlir::FloatType>\(\$_self\)\)', lambda: isF),
    (r'\(::llvm::isa<::mlir::IndexType>\(\$_self\)\)', lambda: isIdx),
    (r'\(\$_self\.isSignlessIntOrIndex\(\)\)', lambda: lambda t: z3.Or(signless_int(t), isIdx(t))),
    (r'\(::llvm::isa<::mlir::VectorType>\(\$_self\)\)', lambda: isV),
    (r'\(::llvm::isa<::mlir::FixedVectorType>\(\$_self\)\)', lambda: lambda t: z3.And(isV(t), z3.Not(_any_scal(t)))),
    (r'\(::llvm::isa<::mlir::ScalableVectorType>\(\$_self\)\)', lambda: lambda t: z3.And(isV(t), _any_scal(t))),
    (r'\(::llvm::isa<::mlir::RankedTensorType>\(\$_self\)\)', lambda: lambda t: z3.And(isT(t), rk(t) >= 0)),
    (r'\(::llvm::isa<::mlir::UnrankedTensorType>\(\$_self\)\)', lambda: lambda t: z3.And(isT(t), rk(t) < 0)),
    (r'\(::llvm::isa<::mlir::TensorType>\(\$_self\)\)', lambda: isT),
    (r'\(::llvm::isa<::mlir::MemRefType>\(\$_self\)\)', lambda: lambda t: z3.And(isM(t), rk(t) >= 0)),
    (r'\(::llvm::isa<::mlir::UnrankedMemRefType>\(\$_self\)\)', lambda: lambda t: z3.And(isM(t), rk(t) < 0)),
    (r'\(::llvm::isa<::mlir::BaseMemRefType>\(\$_self\)\)', lambda: isM),
    (r'\(::llvm::isa<::mlir::ShapedType>\(\$_self\)\)', lambda: isSh),
    (r'\(::llvm::isa<::mlir::ComplexType>\(\$_self\)\)', lambda: isCx),
    (r'\(::llvm::isa<::mlir::IntegerType>\(\$_self\)\)', lambda: isI),
    (r'\(\$_self\.isSignlessInteger\(\)\)', lambda: signless_int),
    (r'\(\$_self\.isSignlessInteger\((\d+)\)\)', lambda n: lambda t: z3.And(signless_int(t), Ty.iw(t) == int(n))),
    (r'\(\$_self\.isUnsignedInteger\(\)\)', lambda: lambda t: z3.And(isI(t), Ty.isg(t) == SS.SIGN['u'])),
    (r'\(\$_self\.isSignedInteger\(\)\)', lambda: lambda t: z3.And(isI(t), Ty.isg(t) == SS.SIGN['s'])),
    (r'\(::llvm::cast<::mlir::ShapedType>\(\$_self\)\.hasRank\(\)\)', lambda: ranked),
    (r'\(::llvm::cast<::mlir::ShapedType>\(\$_self\)\.hasStaticShape\(\)\)',
     lambda: lambda t: z3.And(ranked(t), F.static(t)) if SEQ else z3.And(ranked(t), *[z3.Implies(i < rk(t), DIMS[i](t) != -1) for i in range(RMAX)])),
    (r'\(::llvm::cast<::mlir::(?:Shaped|Vector)Type>\(\$_self\)\.getRank\(\)(==|>=|>)(\d+)\)',
     lambda op, n: lambda t: z3.And(ranked(t), {'==': rk(t) == int(n), '>=': rk(t) >= int(n), '>': rk(t) > int(n)}[op])),
    (r'\(::llvm::cast<::mlir::MemRefType>\(\$_self\)\.isStrided\(\)\)', lambda: lambda t: _so(t)[0]),   # getStridesAndOffset 成功
]
def _fname(n): return lambda t: z3.And(isF(t), Ty.fc(t) == LZ.FLOATS.index(n))
ZATOM += [
    (r'\(\$_self\.isSignedInteger\((\d+)\)\)', lambda n: lambda t: z3.And(isI(t), Ty.isg(t) == SS.SIGN['s'], Ty.iw(t) == int(n))),
    (r'\(\$_self\.isUnsignedInteger\((\d+)\)\)', lambda n: lambda t: z3.And(isI(t), Ty.isg(t) == SS.SIGN['u'], Ty.iw(t) == int(n))),
    (r'\(\$_self\.isInteger\((\d+)\)\)', lambda n: lambda t: z3.And(isI(t), Ty.iw(t) == int(n))),
    (r'\(\$_self\.is(F16|F32|F64|BF16|TF32)\(\)\)', lambda n: _fname(n.lower())),
    (r'\(::llvm::isa<::mlir::FunctionType>\(\$_self\)\)', lambda: lambda t: Ty.is_Fn(t)),          # 12-13：FunctionType 入词汇（tycol.Fn）
    (r'\(::llvm::isa<::mlir::bufferization::TensorLikeType>\(\$_self\)\)', lambda: isT),               # U 内实现者：内建 tensor
    (r'\(::llvm::isa<::mlir::bufferization::BufferLikeType>\(\$_self\)\)', lambda: isM),               # U 内实现者：内建 memref
    (r'\(::llvm::cast<::mlir::VectorType>\(\$_self\)\.getNumElements\(\)==(\d+)\)',
     lambda n: lambda t: z3.And(isV(t), _numel(t) == int(n))),
    (r'\((?:::)?llvm::isa<::mlir::(\w+)::(\w+)>\(\$_self\)\)', lambda ns, c: _dialect_isa(ns, c)),
]
def _numel(t):
    if SEQ or COL: return F.numel(t)
    e = z3.IntVal(1)
    for i in range(RMAX): e = e * z3.If(i < rk(t), DIMS[i](t), 1)
    return e
def _dialect_isa(ns, cls):
    """方言 TypeDef：无参数的类型是单个值（Ext 编号）；有参数的类型未进 U ⇒ 不翻译。"""
    nm = J.typedefs().get(('mlir::' + ns, cls))
    if nm is None: raise Untranslated(('atom', f'isa<{ns}::{cls}>（C++ 手写类型）'))
    d = J.records(nm.split('.')[0]); r = next((v for v in d.values() if isinstance(v, dict) and v.get('typeName') == nm), None)
    if r is None or (r.get('parameters') or {}).get('args'): raise Untranslated(('atom', f'isa<{ns}::{cls}>（参数化方言类型）'))
    x = F.ext_id('!' + nm)
    return lambda t: z3.And(isExt(t), Ty.xi(t) == x)
ZATOM_C = [(re.compile(p), mk) for p, mk in ZATOM]
def atom(txt):
    k = J.norm(txt)
    for rx, mk in ZATOM_C:
        m = rx.fullmatch(k)
        if m: return mk(*m.groups())
    raise Untranslated(('atom', txt.strip()))
# 变换：返回 (值, 有定义条件)
ZXF = {'::llvm::cast<::mlir::ShapedType>($_self).getElementType()': lambda t: (el(t), isSh(t)),
       '::mlir::getElementTypeOrSelf($_self)': lambda t: (elt(t), z3.BoolVal(True)),
       '$_self': lambda t: (t, z3.BoolVal(True))}
ZXF = {J.norm(k): v for k, v in ZXF.items()}
def _xf(txt):
    k = J.norm(txt)
    if k in ZXF: return ZXF[k]
    m = re.fullmatch(r'::llvm::cast<(?:::mlir::)?(\w+)>\(\$_self\)\.getElementType\(\)', k)
    if m and m.group(1) in ('ShapedType', 'VectorType', 'TensorType', 'MemRefType', 'BaseMemRefType', 'RankedTensorType'): return ZXF[J.norm('::llvm::cast<::mlir::ShapedType>($_self).getElementType()')]
    if m and m.group(1) == 'ComplexType': return lambda t: (Ty.ci(t), isCx(t))
    raise Untranslated(('xform', txt.strip()))

def zinterp(d, name):
    """odsjson.interp 的 z3 版本：Pred 树 → (env → z3 Bool)。同一棵树、同一套组合规则。"""
    r = d[name]; sc = r['!superclasses']; ref = J.ref
    child = lambda: ref((r.get('children') or [r.get('child')])[0])
    if 'CPred' in sc:
        a = atom(r['predExpr']); return lambda env: a(env['$_self'])
    if 'And' in sc:
        cs = [zinterp(d, ref(c)) for c in r['children']]; return lambda env: z3.And(*[c(env) for c in cs])
    if 'Or' in sc:
        cs = [zinterp(d, ref(c)) for c in r['children']]; return lambda env: z3.Or(*[c(env) for c in cs])
    if 'Neg' in sc:
        c = zinterp(d, child()); return lambda env: z3.Not(c(env))
    if 'SubstLeaves' in sc:
        c = zinterp(d, child()); pat, rep = r['pattern'], r['replacement'].strip()
        if pat != '$_self': raise Untranslated(('subst', pat))
        if re.fullmatch(r'[A-Za-z_]\w*', rep): return lambda env: c({**env, '$_self': env[rep]})
        x = _xf(rep)
        return lambda env: (lambda vd: z3.And(vd[1], c({**env, '$_self': vd[0]})))(x(env['$_self']))
    if 'Concat' in sc:
        m = re.fullmatch(r'\[\]\(::mlir::Type(\w+)\)\{return', J.norm(r['prefix']))
        n = re.fullmatch(r';\}\((.*)\)', J.norm(r['suffix']))
        if not (m and n): raise Untranslated(('concat', r['prefix'].strip()))
        c = zinterp(d, child()); var, x = m.group(1), _xf(n.group(1))
        return lambda env: (lambda vd: z3.And(vd[1], c({**env, var: vd[0]})))(x(env['$_self']))
    if 'TruePred' in sc or name == 'TruePred': return lambda env: z3.BoolVal(True)
    raise Untranslated(('pred', name))

def port_pred(dialect, cname):
    d = J.records(dialect)
    if cname not in d: raise Untranslated(('constraint', cname))
    p = J.ref(d[cname].get('predicate'))
    if p is None: raise Untranslated(('noconstraint', cname))
    f = zinterp(d, p); return lambda t: f({'$_self': t})

# ── C++ verify 规则：按 nf 组合子翻译（读组合子闭包里的参数，不按 op 名登记）──
def _under(t, conts, kinds):
    """nfrules.under：t 为标量或 conts 中的容器，且元素种类 ∈ kinds。"""
    e = elt(t)
    kk = {'int': isI(e), 'float': isF(e), 'index': isIdx(e)}
    cont = z3.Or(z3.Not(isSh(t)), *[{'tensor': isT, 'vector': isV, 'memref': isM}[c](t) for c in conts])
    return z3.And(cont, z3.Or(*[kk[k] for k in kinds]))
def _valid(a, b):      # nfrules._valid：无无秩 tensor、编码相同（same_enc）、形状相容
    se = [z3.Implies(z3.And(isT(a), isT(b)), Ty.en(a) == Ty.en(b))] if COL else []
    return z3.And(z3.Not(z3.And(isT(a), rk(a) < 0)), z3.Not(z3.And(isT(b), rk(b) < 0)), compat(a, b), *se)
def _clo(f): return dict(zip(f.__code__.co_freevars, [c.cell_contents for c in f.__closure__ or ()]))
import operator as _op
_CMP = {_op.gt: lambda x, y: x > y, _op.lt: lambda x, y: x < y}
def nf_kind(f):
    """nf 规则是否属于已翻译的组合子（是 ⇒ 名字；cppverify 解释执行等 ⇒ None）。"""
    q = f.__qualname__.split('.<locals>')[0]
    if q == '_cast_rules': return nf_kind(f.__defaults__[0])
    return q if q in ('_width_change', '_int_float', '_index_cast', '_bitcast') else None
def nf_rule(f):
    q = f.__qualname__.split('.<locals>')[0]; c = _clo(f)
    if q == '_cast_rules':                       # 包装层：lambda A, B, fn=组合子实例
        g = nf_rule(f.__defaults__[0]); return lambda a, b: g(a, b)
    if q == '_width_change':
        k = c['kinds']; cmp = _CMP[c['cmp']]
        return lambda a, b: z3.And(_valid(a, b), _under(a, NF.VT, k), _under(b, NF.VT, k), cmp(width(elt(b)), width(elt(a))))
    if q == '_int_float':
        return lambda a, b: z3.And(_valid(a, b), _under(a, NF.VT, c['src']), _under(b, NF.VT, c['dst']))
    if q == '_index_cast':
        return lambda a, b: z3.And(_valid(a, b), _under(a, NF.VTM, ('int', 'index')), _under(b, NF.VTM, ('int', 'index')),
                                   z3.Or(z3.And(isIdx(elt(a)), signless_int(elt(b))), z3.And(signless_int(elt(a)), isIdx(elt(b)))))
    if q in _NFG: return _NFG[q](f)
    if q == '_bitcast':
        return lambda a, b: z3.And(_valid(a, b), _under(a, NF.VTM, ('int', 'float')), _under(b, NF.VTM, ('int', 'float')), width(elt(a)) == width(elt(b)))
    raise Untranslated(('nf', q))

# ── 关系词汇（odssig.check 的同一组关键字）──
XATOM = {}; _CUR_G = [[]]; _CUR_REGS = [None]; EXTRARULE = {}
def _xatom_hit(k, x):
    if _CUR_OP[0] not in XATOM: return False
    if k == 'count_types': return True
    if k == 'match': return _XF_TXT().get(id(x[3])) is None
    return k == 'nf' and x[4].__qualname__.split('.<locals>')[0] == 'rule_pred'
def rel(k, groups, opd, res, x):
    if _xatom_hit(k, x): return XATOM[_CUR_OP[0]](*_CUR_G[0])     # 12-12 B：ODS 中 C++ 片段（CPred/TypesMatchWith 构造器/计数）按 op 归类
    ts = [t for g in groups for t in g]
    if k == 'samec_all':
        r = (res or opd)[0]
        kind = lambda a: z3.If(z3.And(isSh(a), isSh(r)), sk(a) == sk(r), z3.And(z3.Not(isSh(a)), z3.Not(isSh(r))))
        enc = [allpairs(opd + res, lambda a, b: z3.Implies(z3.And(isT(a), isT(b)), Ty.en(a) == Ty.en(b)))] if COL else []   # odssig：编码须相同
        return z3.And(*[z3.And(elt(a) == elt(r), compat(a, r), kind(a)) for a in opd + res], *enc)
    if k == 'same_ops': return z3.And(*[a == opd[0] for a in opd])
    if k == 'same': return z3.And(*[t == ts[0] for t in ts])
    if k == 'shape_ops': return allpairs(opd, compat)
    if k == 'shape_all': return allpairs(opd + res, compat)
    if k == 'elt_ops': return z3.And(*[elt(a) == elt(opd[0]) for a in opd])
    if k == 'elt_all': return z3.And(*[elt(a) == elt((opd + res)[0]) for a in opd + res])
    if k == 'elt_eq': return z3.And(*[elt(t) == elt(ts[0]) for t in ts])
    if k == 'rank_eq': return z3.And(*[ranked(t) for t in ts], *[rk(t) == rk(ts[0]) for t in ts])
    if k == 'shape_eq': return z3.And(*[ranked(t) for t in ts], *[dims_eq(t, ts[0]) for t in ts])
    if k == 'elementwise':
        mp = lambda t: z3.And(isSh(t), z3.Or(sk(t) == 0, sk(t) == 2))
        base = lambda a, b: z3.And(sk(a) == sk(b), (rk(a) < 0) == (rk(b) < 0))
        al = opd + res
        none = z3.And(*[z3.Not(mp(t)) for t in al])
        some = z3.And(z3.Or(*[mp(t) for t in opd]) if opd else z3.BoolVal(False), *[mp(t) for t in res],
                      allpairs(al, lambda a, b: z3.Implies(z3.And(mp(a), mp(b)), z3.And(base(a, b), compat(a, b)))))
        return z3.Or(none, some)
    if k == 'tdims':
        tr = lambda t: z3.And(isT(t), rk(t) >= 0)
        rkp = lambda t: z3.If(tr(t), rk(t), 0)
        dp = lambda t, i: z3.If(tr(t), DIMS[i](t), 0)
        if SEQ: return z3.And(*[z3.Not(z3.And(isT(t), rk(t) < 0)) for t in ts], allpairs(ts, lambda a, b: z3.Implies(z3.And(tr(a), tr(b)), F.dims_eq(a, b))), allpairs(ts, lambda a, b: rkp(a) == rkp(b)))
        ok1 = z3.And(*[z3.Not(z3.And(isT(t), rk(t) < 0)) for t in ts])
        return z3.And(ok1, allpairs(ts, lambda a, b: z3.And(rkp(a) == rkp(b), *[z3.Implies(i < rkp(a), dp(a, i) == dp(b, i)) for i in range(RMAX)])))
    if k == 'match':
        a, b = groups
        if x[4] and (not a or not b): return z3.BoolVal(True)
        if not a: return z3.BoolVal(True)
        txt = _XF_TXT().get(id(x[3]))
        if txt is None: raise Untranslated(('match', getattr(x[3], 'xfname', getattr(x[3], '__name__', str(x[3])))))
        if txt.startswith('SmallVector<Type,2>('):          # [elt] * numel（b 是可变端口组，个数由图给定）
            t = a[0]; n = len(b)
            prod = z3.IntVal(1); cs = [isT(t), rk(t) >= 0]
            if SEQ: return z3.And(*cs, F.static(t), F.numel(t) == n, *[e == el(t) for e in b])
            for i in range(RMAX):
                cs.append(z3.Implies(i < rk(t), DIMS[i](t) >= 0)); prod = prod * z3.If(i < rk(t), DIMS[i](t), 1)
            if COL: prod = F.numel(t)
            return z3.And(*cs, prod == n, *[e == el(t) for e in b])
        v, g = _xf(txt)(a[0]) if txt not in ('$_self', '::llvm::cast<Type>($_self)') and txt != J.norm('::getI1SameShape($_self)') else \
            ((a[0], z3.BoolVal(True)) if txt != J.norm('::getI1SameShape($_self)') else (i1same(a[0]), z3.BoolVal(True)))
        return z3.And(g, z3.BoolVal(len(b) == 1), b[0] == v) if b else z3.BoolVal(False)
    if k == 'cond_shape':
        c, r = groups
        return z3.Or(c[0] == Ty.I(1, SIGNLESS), z3.And(ranked(c[0]), ranked(r[0]), dims_eq(c[0], r[0])))
    if k == 'nf':
        q = x[4].__qualname__.split('.<locals>')[0]
        if q in ('rule', 'rule_iface', 'rule_infer') and _CUR_OP[0] in OPRULE: return _oprule(_CUR_OP[0], OPRULE)(*groups)
        iface_ = getattr(x[4], '_iface', False) or q in {g.__name__ for g in NF.IFACE.values()}                          # 接口通用规则（nfrules.apply 经 IFACE 施加者）不随 op 的 C++ verify 替换
        if _NF_OFF[0] == _CUR_OP[0] and not iface_: return z3.BoolVal(True)         # 判等价用：关掉该 op 的 nf 人工规则
        if _NF_ODS[0] == _CUR_OP[0] and (iface_ or _NF_ODS[1]): return z3.BoolVal(True)   # 判等价用：关掉接口人工规则（[1] 为真时连同 C++ 人工规则）
        if not iface_ and _CUR_OP[0] in CPPCOMP_NF and _os.environ.get('CPPCOMP', '1') == '1': return _oprule(_CUR_OP[0], {})(*groups)   # nf 人工规则已由 C++ 编译取代的 op（双向判等价后）
        if q in _NFG: return _NFG[q](x[4])(*groups)          # 第 107 轮：端口组整体传入（可变组、属性参数）
        return nf_rule(x[4])(*[g[0] for g in groups])
    raise Untranslated(('rel', k))

_XFT = [None]
def _XF_TXT():
    if _XFT[0] is None: _XFT[0] = {id(f): k for k, f in O.XF_OP.items()}
    return _XFT[0]
def _build(txt):
    """builderCall 文本 → Ty 值（O.BUILD 之外的内建构造：getIntegerType(n)、getF32Type() 等）。"""
    w = O.BUILD.get(txt)
    if w is not None: return F.conc(w)
    k = J.norm(txt)
    m = re.fullmatch(r'\$_builder\.getIntegerType\((\d+)\)', k)
    if m: return Ty.I(int(m.group(1)), SIGNLESS)
    m = re.fullmatch(r'\$_builder\.get(F16|F32|F64|BF16)Type\(\)', k)
    if m: return Ty.F(LZ.FLOATS.index(m.group(1).lower()))
    raise Untranslated(('infer-build', txt))
def phi(dialect, opname, P_in, P_out, U):
    """单值端口的便捷形式：每端口一个 Ty 项。"""
    return phi_g(dialect, opname, [[t] for t in P_in], [[t] for t in P_out], U)

_ACTX = None
def _attr_type(txt):
    """图给定的 TypedAttr 文本 → 其类型（Ty 常量）。属性作图给定参数（第 105 轮）。"""
    global _ACTX
    from mlir import ir
    if _ACTX is None: _ACTX = ir.Context(); _ACTX.allow_unregistered_dialects = True
    import typesig as TS
    try:
        with _ACTX: a = ir.Attribute.parse(txt); t = str(a.type)
    except Exception as e: raise Untranslated(('typed-attr', 'parse', txt[:40]))
    return F.conc(TS.parse(t))
def _ints_attr(a, k):
    import nfrules as NR
    v = a.get(k)
    if v is None: raise Untranslated(('attrs', [k]))
    return NR.ints(v)
# 属性谓词中的 C++ 片段（ODS 无法求值的原子；属性由图给定，按具体值判定）。来源：CommonAttrConstraints.td DenseArrayStrictlyIncreasing（std::adjacent_find(>=) == end）
ATTRPRED_CPP = {('linalg.reduce', 'dimensions'): lambda a: (lambda x: all(p < q for p, q in zip(x, x[1:])))(_ints_attr(a, 'dimensions'))}
def _implicit_region(opname):
    """opdsl yaml 命名 linalg op：区域由构造器生成，图中不出现。"""
    if not opname.startswith('linalg.'): return False
    if opname in ('linalg.transpose', 'linalg.broadcast', 'linalg.matmul', 'linalg.batch_matmul', 'linalg.batch_reduce_matmul', 'linalg.contract', 'linalg.elementwise'): return True
    import nfrules as NR
    return opname.split('.', 1)[1] in NR.linalg_yaml()
def phi_g(dialect, opname, G_in, G_out, U, skip_cpp=False, allow_regions=False, attrs=None, regions=None):
    """Φ_op：G_in / G_out 为每个端口组的 Ty 项列表（可变端口的个数由图给定：图里每个节点的元数是确定的）。"""
    S = O.lookup(opname)[1]                      # 签名 + 已规范化的 C++ 规则（nfrules.apply）
    _CUR_ATTRS[0] = attrs or {}; _CUR_OP[0] = opname; _CUR_REGS[0] = regions
    extra = []
    castdecl = S['declared'] == ['接口 verify: CastOpInterface::Trait'] and opname in CASTDECL and opname not in DECLRULE
    if castdecl: extra = [CASTDECL[opname](G_in[0][0], G_out[0][0])]          # 第 107 轮：CastOpInterface 宽度变化类
    if opname in EXTRARULE: extra.append(EXTRARULE[opname](*G_in, *G_out))
    if S['declared'] and opname in DECLRULE:     # 12-12 B：ODS 未接入 nfrules 的 C++ verify，按族归类
        extra = [_oprule(opname, DECLRULE)(*G_in, *G_out)]
    elif S['declared'] and not castdecl: raise Untranslated(('declared', S['declared']))
    unk = [u for u in S['unknown'] if (opname, u.split(':')[0].replace('属性约束 ', '')) not in ATTRPRED_CPP]
    if unk: raise Untranslated(('unknown', str(unk)[:80]))
    for u in S['unknown']:                         # 属性由图给定 ⇒ 其 C++ 谓词按具体值判定
        if not ATTRPRED_CPP[(opname, u.split(':')[0].replace('属性约束 ', ''))](_CUR_ATTRS[0] if False else (attrs or {})): return z3.BoolVal(False), S
    if (S['regions'] or S['successors']) and not allow_regions and regions is None and not _implicit_region(opname): raise Untranslated(('regions',))   # 区域端口见 sigreg.py
    env = {}; cs = []; LAB.clear(); _CUR_G[0] = list(G_in) + list(G_out)
    def _a(f, lab): cs.append(f); LAB.append((lab, f))
    for a in S['attrs']:
        if a[3] and a[2] in ('AttrInterface',):
            if not attrs or a[0] not in attrs: raise Untranslated(('typed-attr', [a[0] for a in S['attrs']]))
            env[a[0]] = [_attr_type(attrs[a[0]])]          # 属性由图给定 ⇒ 其类型为常量
    for (nm, _, m, cn), g in zip(S['ins'] + S['outs'], list(G_in) + list(G_out)):
        env[nm] = list(g)
        if m == 'one' and len(g) != 1 or m == 'optional' and len(g) > 1: return z3.BoolVal(False), S
        p = port_pred(dialect, cn)
        for t in g: _a(p(t), (_cname(dialect, cn), [t])); _a(U.wf_any(t), ('wf', [t]))
    opd = [t for g in G_in for t in g]; res = [t for g in G_out for t in g]
    def get(a):
        if a[0] == 'name': return env.get(a[1], [])
        xs = opd if a[0] == 'opd' else res
        return [xs[a[1]]] if a[1] < len(xs) else []
    for x in S['rel']:
        if x[0] == 'nf' and skip_cpp and nf_kind(x[4]) is None: continue      # 由 sigcpp 另行翻译
        if x[0] == 'nf' and not (x[4].__qualname__.split('.<locals>')[0] in _NFG or x[4].__qualname__.split('.<locals>')[0] in ('rule', 'rule_iface', 'rule_infer') and opname in OPRULE) and any(len(get(a)) != 1 for a in x[1]): raise Untranslated(('nf-variadic', x[3][:40]))
        gs = [get(a) for a in x[1]]; _a(rel(x[0], gs, opd, res, x), _rlabel(x, opname, gs) or (((lambda q: opname.split('.', 1)[1] if q in ('rule', 'rule_iface') else q.lstrip('_'))(x[4].__qualname__.split('.<locals>')[0]) if x[0] == 'nf' else x[3] if x[0] == 'match' and isinstance(x[3], str) else x[0]), [t for g in gs for t in g]))
    for nm, rl in (S['infer'] or {}).items():
        if rl[0] == 'copy':
            for a, b in zip(env[nm], env[rl[1]]): _a(a == b, ('=', [a, b]))
            _a(z3.BoolVal(len(env[nm]) == len(env[rl[1]])), ('arity', []))
        elif rl[0] == 'xf': _a(rel('match', [env[rl[1]], env[nm]], opd, res, ('match', None, None, rl[2], False)), (str(rl[2]) if isinstance(rl[2], str) else 'infer', env[rl[1]] + env[nm]))
        elif rl[0] == 'build':
            w = _build(rl[1].strip())
            for t in env[nm]: _a(t == w, ('=', [t, w]))
        else: raise Untranslated(('infer', rl[0]))
    for e in extra:
        if opname in DECLRULE or opname in EXTRARULE: LAB.append((_gdoc(OPDOC.get(opname, 'C++ verify'), G_in + G_out), e))
        else: LAB.append((('cast', [G_in[0][0], G_out[0][0]]), e))
    return z3.And(*cs, *extra), S
def _oprule(op, tab):
    """C++ verify 规则：cppcomp 从 C++ 源编译的公式只在两种情形下取代人工归类条目 tab[op]：
    该 op 无人工条目，或已与人工条目判等价并删条目（CPPCOMP_ONLY）。未判等价者用人工条目（编译结果可能缺 verifyRegions 等）。
    CPPCOMP=0 关闭（只用人工条目，供对照）。CPPCOMP_SRC 记每个 op 实际用的来源。"""
    if _os.environ.get('CPPCOMP', '1') != '1' or op in tab and op not in CPPCOMP_ONLY: CPPCOMP_SRC[op] = 'manual'; return tab[op]
    def f(*g):
        import cppcomp
        try:
            r = cppcomp.compile_verify(op.split('.')[0], op)(*g); CPPCOMP_SRC[op] = 'compiled'; return r
        except Untranslated as e:
            if op not in tab: raise
            CPPCOMP_SRC[op] = ('manual', e.args[0]); return tab[op](*g)
    return f
CPPCOMP_SRC = {}
def _cname(dialect, cn):
    """端口约束的呈现名：具名约束用其名；匿名约束用其 summary。"""
    if not cn.startswith('anonymous_'): return cn
    sm = (J.records(dialect).get(cn) or {}).get('summary')
    return f'«{sm}»' if sm else cn
XFNAME = {'::getI1SameShape($_self)': 'i1same', '::mlir::getElementTypeOrSelf($_self)': 'elt'}
def _gdoc(txt, groups):
    """按端口组标注的说明文本：$k = 第 k 组（空组 ∅、单值、多值为元组），#$k = 第 k 组的个数。组大小编码在标签里，由 phisym.lab 还原。"""
    return ('doc:G' + ','.join(str(len(g)) for g in groups) + '|' + txt, [t for g in groups for t in g])
def _rlabel(x, opname, gs):
    ts = [t for g in gs for t in g]
    if x[0] == 'match':
        txt = _XF_TXT().get(id(x[3])) if not isinstance(x[3], str) else x[3]
        if txt is None and _xatom_hit(x[0], x): return _gdoc(OPDOC.get(opname, 'C++'), _CUR_G[0])
        if txt is None or len(ts) < 2: return None
        nm = next((v for k, v in XFNAME.items() if J.norm(k) == txt or k == txt), None) or (('complex_elt' if 'ComplexType' in txt else 'elt') if txt.replace(' ', '').endswith('getElementType()') or 'getElementType()' in txt and txt.count('(') <= 3 else None) or re.sub(r'\$_self|::|mlir|llvm|cast<Type>|\(\)', '', txt).strip('() ')
        return ('xf:' + nm, ts)
    if _xatom_hit(x[0], x): return _gdoc(OPDOC.get(opname, 'C++'), _CUR_G[0])
    if x[0] == 'nf':
        f = x[4]; q = f.__qualname__.split('.<locals>')[0]
        if q in ('rule', 'rule_iface', 'rule_infer') and opname in OPRULE: return _gdoc(OPDOC.get(opname, 'C++ verify'), gs)
        if q.startswith('_scf_'): return ('doc:' + SCFDOC.get(q, x[3]), ts + [t for reg in (_CUR_REGS[0] or []) for b in reg for t in b['args'] + b['term']])
        if q in ('_transfer_read', '_transfer_write'):
            return _gdoc(('#$1 = rank($0) ∧ ' if q == '_transfer_read' else '#$2 = rank($1) ∧ ') +
                    f"transfer[map={_CUR_ATTRS[0].get('permutation_map')}, in_bounds={_CUR_ATTRS[0].get('in_bounds')}]"
                    + ('(源 $0, padding $2, 掩码 $3, 向量 $4)' if q == '_transfer_read' else '(向量 $0, 目标 $1, 掩码 $3) ∧ ($1:tensor ⇔ 有结果 = $1)'), gs)
        if q == '_transpose': return (f"transpose[perm={NF.ints(_CUR_ATTRS[0].get('permutation'))}]", ts)
        if q == '_cast_rules':
            g = f.__defaults__[0]; q2 = g.__qualname__.split('.<locals>')[0]; c = _clo(g)
            if q2 == '_width_change': return ('wcast:' + ('>' if c['cmp'] is _op.gt else '<') + ':' + '|'.join(c['kinds']), ts)
            return (q2.lstrip('_'), ts)
    return None
LAB = []      # 最近一次 phi_g 的 [(标签(名, 项), 原子)]：呈现用词汇名，z3 只作语义

def nullary_types(skip=('llvm', 'nvvm', 'rocdl', 'spirv')):
    """范围内方言的无参数 TypeDef（!shape.shape 等）：作为 U 的方言类型成员。"""
    out = []
    for (ns, cls), nm in sorted(J.typedefs().items()):
        dia = nm.split('.')[0]
        if dia in skip or dia not in J.DIALECTS: continue
        d = J.records(dia); r = next((v for v in d.values() if isinstance(v, dict) and v.get('typeName') == nm), None)
        if r is None or (r.get('parameters') or {}).get('args'): continue
        try: out.append(TS.parse('!' + nm))
        except Exception: pass
    return out

def make_U(R=3):
    """U：内建类型（秩 ≤ R、维 ≤ DIMHI）+ 范围内方言的无参数类型 + FRESH。
    方言无参数类型只作 tensor 元素与独立值：它们都不实现 MemRefElementTypeInterface / VectorElementTypeInterface（披露：按 ODS 未见实现）。"""
    if SEQ or COL: return F.Univ(nullary_types(), mem_ok=lambda d: False)
    return F.Univ(R, nullary_types(), mem_ok=lambda d: False)


# ── 第 107 轮：C++ verify 组合子 → 词汇（按 nfrules 组合子，不按 op；属性为图给定参数）──
_CUR_ATTRS = [{}]
def _col(t, j):
    """秩无关抽象下第 j 维（j 为 z3 整数项）：j < W 取对应列，j ≥ W 取 d_{W-1}（复制语义）。"""
    e = DIMS[RMAX - 1](t)
    for i in range(RMAX - 2, -1, -1): e = z3.If(j == i, DIMS[i](t), e)
    return e
def _need_attrs(names):
    a = _CUR_ATTRS[0]
    if not all(k in a for k in names): raise Untranslated(('attrs', names))
    def ints(x):   # ArrayAttr "[1 : i64, …]" 去掉元素类型；DenseI64ArrayAttr 等交 NF.ints
        x = x.strip()
        return [int(v) for v in re.findall(r'-?\d+', re.sub(r':\s*[A-Za-z]\w*', '', x))] if x.startswith('[') else NF.ints(x)
    return [ints(a[k]) for k in names]
def _g_tcast(f):
    def r(A, B):
        if len(A) != 1 or len(B) != 1: return z3.BoolVal(False)
        a, b = A[0], B[0]; return z3.And(isT(a), isT(b), el(a) == el(b), compat(a, b))
    return r
def _g_dim(f):
    return lambda R: z3.BoolVal(False) if len(R) != 1 else R[0] == Ty.Idx
def _g_dps(f):
    def r(I, *Rg):
        R = [t for g in Rg for t in g]
        n = lambda ts: z3.Sum([z3.If(isT(t), 1, 0) for t in ts]) if ts else z3.IntVal(0)
        cs = [z3.Or(isT(t), isM(t)) for t in I] + [n(R) == n(I)]
        cs += [z3.Implies(isT(t), R[i] == t) if i < len(R) else z3.Not(isT(t)) for i, t in enumerate(I)]
        return z3.And(*cs)
    return r
def _rank_reduced(exp, ee, c):
    """nfrules.rank_reduced 的符号版：exp 为具体维表（None=?），c 为符号类型；贪心匹配逐维展开。"""
    if len(exp) > RMAX: raise Untranslated(('rank>W', len(exp)))
    cs = [isT(c), rk(c) >= 0, rk(c) <= len(exp), el(c) == ee]
    j = z3.IntVal(0)
    for d in exp:
        dv = -1 if d is None else d
        hit = z3.And(j < rk(c), _col(c, j) == dv)
        if d != 1: cs.append(hit)
        j = z3.If(hit, j + 1, j)
    cs.append(j == rk(c))
    return z3.And(*cs)
def _ost(src_rank_ok, nO, nS, nT):
    o, sz, st = _need_attrs(['static_offsets', 'static_sizes', 'static_strides'])
    D = NF.DYN
    if (nS, nT, nO) != (sz.count(D), st.count(D), o.count(D)) or not (len(o) == len(sz) == len(st)) or any(x < 0 and x != D for x in o + sz): return None
    return o, sz, st
def _in_bounds(t, o, sz, st):
    D = NF.DYN; cs = []
    for i in range(len(sz)):
        d = DIMS[i](t)
        if o[i] == D: continue
        c = [o[i] < d]
        if sz[i] != D and st[i] != D: c.append(o[i] + (sz[i] - 1) * st[i] < d)
        cs.append(z3.Implies(d != -1, z3.And(*c)))
    return z3.And(*cs)
# 下两条为 C++ verify 编译取代前的人工规则：tensor 两 op 已走 cppcomp（_NFG_CC）；_g_insert_slice 仍供 parallel_insert_slice 用
def _g_extract_slice(f):
    def r(Src, O_, Z, T, R):
        if len(Src) != 1 or len(R) != 1: return z3.BoolVal(False)
        x = _ost(None, len(O_), len(Z), len(T))
        if x is None: return z3.BoolVal(False)
        o, sz, st = x; s0 = Src[0]
        if len(sz) > RMAX: raise Untranslated(('rank>W', len(sz)))
        return z3.And(isT(s0), rk(s0) == len(sz), _rank_reduced(NF._dims_of(sz), el(s0), R[0]), _in_bounds(s0, o, sz, st))
    return r
def _g_insert_slice(f):
    def r(Src, Dd, O_, Z, T, R):
        if len(Src) != 1 or len(Dd) != 1 or len(R) != 1: return z3.BoolVal(False)
        x = _ost(None, len(O_), len(Z), len(T))
        if x is None: return z3.BoolVal(False)
        o, sz, st = x; d0 = Dd[0]
        if len(sz) > RMAX: raise Untranslated(('rank>W', len(sz)))
        return z3.And(isT(d0), rk(d0) == len(sz), R[0] == d0, _rank_reduced(NF._dims_of(sz), el(d0), Src[0]), _in_bounds(d0, o, sz, st))
    return r
_CUR_OP = [None]
_NF_OFF = [None]
_NF_ODS = [None, False]
def _numdyn(t):        # 动态维个数（计数原子；rk ≤ W 时精确，rk > W 时尾部按复制列计）
    e = z3.Sum([z3.If(z3.And(i < rk(t), DIMS[i](t) == -1), 1, 0) for i in range(RMAX)])
    return e + z3.If(rk(t) > RMAX, (rk(t) - RMAX) * z3.If(DIMS[RMAX - 1](t) == -1, 1, 0), 0)
def _static(t): return z3.And(*[z3.Implies(i < rk(t), DIMS[i](t) != -1) for i in range(RMAX)])
def _dc(a, b, i): return z3.Or(DIMS[i](a) == -1, DIMS[i](b) == -1, DIMS[i](a) == DIMS[i](b))
def _concat(I, R):
    a = _CUR_ATTRS[0]
    if 'dim' not in a: raise Untranslated(('attrs', ['dim']))
    d = int(str(a['dim']).split(':')[0])
    if d >= RMAX - 1: raise Untranslated(('dim≥W-1', d))
    r = R[0]
    if not I: return z3.BoolVal(False)
    cs = [rk(t) == rk(r) for t in I] + [el(t) == el(r) for t in I] + [z3.IntVal(d) < rk(r)]
    al = I + [r]
    for i in range(RMAX):
        if i != d: cs.append(z3.Implies(i < rk(r), z3.And(*[_dc(x, y, i) for k, x in enumerate(al) for y in al[k + 1:]])))
    anyd = z3.Or(*[DIMS[d](t) == -1 for t in I])
    cs.append(z3.Or(DIMS[d](r) == -1, anyd, DIMS[d](r) == z3.Sum([DIMS[d](t) for t in I])))
    return z3.And(*cs)
def _reshape(Src, Sh, R):
    s0, sh, r = Src[0], Sh[0], R[0]
    rr = z3.And(isT(r), rk(r) >= 0)
    both = z3.And(rk(s0) >= 0, _static(s0), _static(r))
    return z3.And(el(s0) == el(r), z3.Implies(rr, z3.And(z3.Implies(both, F.numel(s0) == F.numel(r)), DIMS[0](sh) != -1, DIMS[0](sh) == rk(r))))
def _bitcast_t(A, B):
    a, b = A[0], B[0]
    ok = lambda t: z3.Or(isI(el(t)), isF(el(t)))
    return z3.And(isT(a), isT(b), ok(a), ok(b), width(el(a)) == width(el(b)), compat(a, b))
def _reassoc():
    a = _CUR_ATTRS[0]
    if 'reassociation' not in a: raise Untranslated(('attrs', ['reassociation']))
    import ast; g = ast.literal_eval(re.sub(r'\s*:\s*i64', '', str(a['reassociation'])))
    return [list(x) for x in g]
def _reshape_like(E, C, grp):
    """verifyTensorReshapeOp（展开 E、折叠 C；分组 grp 为图给定参数）：分组连续覆盖 0..n-1，rk(E)=n，rk(C)=#组，
    elt 相同，C 第 k 维 = 组内乘积（组内有 ? 则为 ?）。分组乘积原子 = numel 的局部形式。"""
    flat = [i for x in grp for i in x]
    if flat != list(range(len(flat))) or any(not x for x in grp): return z3.BoolVal(False)
    n = len(flat)
    if n > RMAX or len(grp) > RMAX: raise Untranslated(('rank>W', n))
    cs = [isT(E), isT(C), rk(C) == len(grp), el(E) == el(C)] + ([rk(E) == n] if grp else [rk(E) >= 0])
    for k, x in enumerate(grp):
        dyn = z3.Or(*[DIMS[i](E) == -1 for i in x]); prod = 1
        for i in x: prod = prod * DIMS[i](E)
        cs.append(z3.If(dyn, DIMS[k](C) == -1, DIMS[k](C) == prod))
    return z3.And(*cs)
def _expand(Src, Os, R):
    so = _need_attrs(['static_output_shape'])[0]
    if len(so) > RMAX: raise Untranslated(('rank>W', len(so)))
    if len(Os) != so.count(NF.DYN): return z3.BoolVal(False)
    return z3.And(rk(R[0]) == len(so), _reshape_like(R[0], Src[0], _reassoc()))
def _gather_like(Src, Ind, Res, dims):
    """GatherOp::inferResultType（两种：保留为 1 / 降秩）+ verifyGatherOrScatterDims。结果形状 = ind[:-1] ++ 源维，
    拼接偏移为符号秩 ⇒ 仅在各秩 ≤ W 内精确；此处限定秩 ≤ W（欠近似，词汇缺口：符号偏移拼接）。"""
    if not dims or any(d < 0 for d in dims) or any(a >= b for a, b in zip(dims, dims[1:])): return z3.BoolVal(False)
    p = rk(Ind) - 1; nd = len(dims)
    cs = [isT(Src), isT(Ind), isT(Res), rk(Ind) >= 1, rk(Src) >= 0, rk(Src) >= nd, z3.IntVal(dims[-1]) < rk(Src),
          _col(Ind, p) == nd, el(Res) == el(Src)] + [rk(t) <= RMAX for t in (Src, Ind, Res)] + ([Ty.en(Res) == Ty.en(Src)] if COL else [])   # inferResultType 沿用源编码
    def E(c, red):
        m = c - p
        if red: m = m + z3.Sum([z3.If(d - t <= m, 1, 0) for t, d in enumerate(dims)])
        v = _col(Src, m)
        if not red: v = z3.If(z3.Or(*[m == d for d in dims]), 1, v)
        return z3.If(c < p, _col(Ind, c), v)
    alt = []
    for red in (False, True):
        rkE = p + rk(Src) - (nd if red else 0)
        alt.append(z3.And(rk(Res) == rkE, *[z3.Implies(c < rkE, DIMS[c](Res) == E(c, red)) for c in range(RMAX)]))
    return z3.And(*cs, z3.Or(*alt))
def _gather(Src, Ind, R): return _gather_like(Src[0], Ind[0], R[0], _need_attrs(['gather_dims'])[0])
def _scatter(Src, D, Ind, R):
    if 'unique' not in _CUR_ATTRS[0]: return z3.BoolVal(False)
    return _gather_like(D[0], Ind[0], Src[0], _need_attrs(['scatter_dims'])[0])
def _wchg(gt):          # checkWidthChangeCast<cmp, FloatType>：同 _width_change 组合子，种类 float
    return lambda a, b: z3.And(_valid(a, b), _under(a, NF.VT, ('float',)), _under(b, NF.VT, ('float',)),
                               (width(elt(b)) > width(elt(a))) if gt else (width(elt(b)) < width(elt(a))))
CASTDECL = {'arith.scaling_extf': _wchg(True), 'arith.scaling_truncf': _wchg(False)}
def _select(C, T, F_, R):
    c, r = C[0], R[0]
    return z3.Or(c == Ty.I(1, SIGNLESS), z3.And(z3.Or(isT(r), isV(r)), c == i1same(r)))
OPRULE = {
    'arith.constant': lambda *G: z3.And(*[z3.Implies(isI(t), signless_int(t)) for g in G for t in g]),   # 值属性种类由图给定（具体检查）
    'arith.scaling_extf': lambda *G: CASTDECL['arith.scaling_extf'](G[0][0], G[-1][0]),     # verifyExtOp ≡ 同一宽度规则
    'tensor.gather': _gather, 'tensor.scatter': _scatter,
    'tensor.reshape': _reshape, 'tensor.concat': _concat, 'tensor.bitcast': _bitcast_t,
}
SHIFT_OPS = set()      # 12-14：用到符号下标列（尾对齐/符号偏移拼接）的 op：秩 > W 时判定偏窄（误拒侧），秩 ≤ W 时精确（spec §12.5）
def _col(t, i, cols=None):
    """第 i 列（i 可为符号整数）：i ≥ W−1 时取复制列 W−1（tycol：秩 > W 的尾维都等于第 W−1 列）。"""
    if not isinstance(i, int) and not z3.is_int_value(z3.simplify(i)): SHIFT_OPS.add(_CUR_OP[0])
    cols = cols or DIMS; e = cols[RMAX - 1](t)
    for j in range(RMAX - 2, -1, -1): e = z3.If(i == j, cols[j](t), e)
    return e
def _g_load(f):        # LoadOp/StoreOp::verify：#indices = rank(memref)（端口个数由图给定）
    return lambda M, I: z3.BoolVal(False) if len(M) != 1 else z3.And(ranked(M[0]), rk(M[0]) == len(I))
def _g_bcast(f):       # vector::isBroadcastableTo（尾对齐：源第 k 维对目标第 dr−sr+k 维，偏移为符号，见 _col）
    def r(A, B):
        if len(A) != 1 or len(B) != 1: return z3.BoolVal(False)
        s0, d = A[0], B[0]; sr, dr = rk(s0), rk(d); SC = F.SCAL
        cs = []
        for k in range(RMAX):
            j = dr - sr + k
            a, b, fa, fb = DIMS[k](s0), _col(d, j), SC[k](s0) == 1, _col(d, j, SC) == 1
            cs.append(z3.Implies(k < sr, z3.And(z3.Or(a == 1, a == b), z3.Not(z3.And(a == 1, fa, b != 1)),
                                                z3.Not(z3.And(fa != fb, z3.Or(a != 1, fa))))))
        vec = z3.And(isV(s0), sr <= dr, *cs)
        return z3.And(isV(d), z3.If(isSh(s0), vec, s0 == el(d)))
    return r
def _nscal(t):
    SC = F.SCAL; e = z3.Sum([z3.If(i < rk(t), SC[i](t), 0) for i in range(RMAX)])
    return e + z3.If(rk(t) > RMAX, (rk(t) - RMAX) * SC[RMAX - 1](t), 0)
def _g_shape_cast(f):  # 元素相同 ∧ numel 相同（非线性）∧ 可伸缩维个数相同
    return lambda A, B: z3.BoolVal(False) if len(A) != 1 or len(B) != 1 else \
        z3.And(el(A[0]) == el(B[0]), F.numel(A[0]) == F.numel(B[0]), _nscal(A[0]) == _nscal(B[0]))
def _g_transpose(f):   # permutation 为图给定常量：rk 相同 = |p|，p 为排列，dim(result,i) = dim(vector,p[i])
    def r(A, B):
        p = NF.ints(_CUR_ATTRS[0].get('permutation'))
        if p is None: raise Untranslated(('attr', 'permutation'))
        if len(A) != 1 or len(B) != 1 or sorted(p) != list(range(len(p))): return z3.BoolVal(False)
        a, b = A[0], B[0]
        return z3.And(rk(a) == len(p), rk(b) == len(p), *[_col(b, i) == _col(a, p[i]) for i in range(len(p))])
    return r
_NFG = {'_load': _g_load, '_store': _g_load, '_bcast': _g_bcast, '_shape_cast': _g_shape_cast, '_transpose': _g_transpose,
        '_tcast': _g_tcast, '_dim': _g_dim, '_dps': _g_dps}
# nf 层人工规则（nfrules / _NFG）已与 cppcomp 编译结果双向判等价的 op：改用编译结果（CPPCOMP=0 时仍用人工规则作对照）
CPPCOMP_NF = ['arith.bitcast', 'arith.extf', 'arith.extsi', 'arith.extui', 'arith.fptosi', 'arith.fptoui', 'arith.index_cast', 'arith.index_castui',
              'arith.sitofp', 'arith.truncf', 'arith.trunci', 'arith.uitofp', 'memref.load', 'memref.store', 'tensor.cast', 'tensor.dim', 'tensor.extract_slice', 'tensor.insert_slice',
              'vector.broadcast', 'vector.shape_cast', 'vector.transpose', 'vector.transfer_read', 'vector.transfer_write', 'linalg.transpose', 'linalg.softmax', 'linalg.matmul', 'linalg.batch_matmul', 'linalg.batch_reduce_matmul', 'linalg.contract', 'linalg.winograd_filter_transform', 'linalg.winograd_input_transform', 'linalg.winograd_output_transform', 'linalg.pack', 'linalg.unpack']
CPPCOMP_NF += [x for x in _os.environ.get('CPPCOMP_NF_EXTRA', '').split(',') if x]   # 判等价试验用

# ── 12-12 B（按 C++ 校验函数分族归类，人工；每条注明来源函数）：memref 族 ──
# layout 查询：isIdentity ⇔ lk = 0；getStridesAndOffset：lk 0 为行主序规范步长，lk 1 为显式，lk 2 查驻留表（线性单结果 affine_map 可得，否则失败）。
import re as _re
def _is_id(t): return Ty.lk(t) == 0
def _isid_src(t):      # MemRefLayoutAttrInterface::isIdentity()：无 layout，或 strided<[1]>（1 维、偏移 0，其映射即 (d0)->(d0)）
    return z3.Or(Ty.lk(t) == 0, z3.And(Ty.lk(t) == 1, rk(t) == 1, F.STR[0](t) == 1, Ty.off(t) == 0))
def _nsym(t):          # getLayout().getAffineMap().getNumSymbols()（非恒等时）
    nd = lambda x: z3.If(x == F.KDYN, 1, 0)
    strided = z3.Sum([z3.If(i < rk(t), nd(F.STR[i](t)), 0) for i in range(RMAX)]) + nd(Ty.off(t))
    return Ty.ls(t)
def _canon_stride(t, i):   # makeCanonicalStridedLayoutExpr：行主序；内侧某维 ≤ 0（? 或 0）后各步长为符号（?）
    rest = [j for j in range(i + 1, RMAX)]
    dyn = z3.Or(*[z3.And(j < rk(t), DIMS[j](t) <= 0) for j in rest]) if rest else z3.BoolVal(False)
    prod = z3.IntVal(1)
    for j in rest: prod = prod * z3.If(j < rk(t), DIMS[j](t), 1)
    return z3.If(dyn, F.KDYN, prod)
def _so(t):
    """getStridesAndOffset：(成功?, 步长列, 偏移)。rk > W 的 strided 不在全集（tycol 复制列无法表示互异尾步长）。"""
    ok = z3.Or(Ty.lk(t) != 2, Ty.lso(t) == 1)
    def col(i): return z3.If(Ty.lk(t) == 0, _canon_stride(t, i), F.STR[i](t))
    off = z3.If(Ty.lk(t) == 0, 0, Ty.off(t))
    return ok, [col(i) for i in range(RMAX)], off
def _lay_eq(a, b): return z3.And(Ty.lk(a) == Ty.lk(b), Ty.off(a) == Ty.off(b), Ty.lx(a) == Ty.lx(b), Ty.ls(a) == Ty.ls(b), Ty.lso(a) == Ty.lso(b), *[F.STR[i](a) == F.STR[i](b) for i in range(RMAX)])
def _cc(x, y): return z3.Or(x == F.KDYN, y == F.KDYN, x == y)
def _ranked_m(t): return z3.And(isM(t), rk(t) >= 0)
def _unranked_m(t): return z3.And(isM(t), rk(t) < 0)
def _mcast(S, D):      # memref::CastOp::areCastCompatible
    a, b = S[0], D[0]
    oka, sa, oa = _so(a); okb, sb, ob = _so(b)
    both = z3.And(el(a) == el(b),
                  z3.Or(_lay_eq(a, b), z3.And(oka, okb, _cc(oa, ob), *[z3.Implies(i < rk(a), _cc(sa[i], sb[i])) for i in range(RMAX)])),
                  Ty.ms(a) == Ty.ms(b), rk(a) == rk(b),
                  *[z3.Implies(i < rk(a), z3.Or(DIMS[i](a) == -1, DIMS[i](b) == -1, DIMS[i](a) == DIMS[i](b))) for i in range(RMAX)])
    mixed = z3.And(isM(a), isM(b), z3.Not(z3.And(_unranked_m(a), _unranked_m(b))), el(a) == el(b), Ty.ms(a) == Ty.ms(b))
    return z3.If(z3.And(_ranked_m(a), _ranked_m(b)), both, mixed)
def _mscast(S, D):     # MemorySpaceCastOp::areCastCompatible（另一条接口 verify：内存空间可不同）
    a, b = S[0], D[0]
    return z3.Or(z3.And(_ranked_m(a), _ranked_m(b), el(a) == el(b), _lay_eq(a, b), dims_eq(a, b)),
                 z3.And(_unranked_m(a), _unranked_m(b), el(a) == el(b)))
def _attr(name):
    a = _CUR_ATTRS[0]
    if name not in a: raise Untranslated(('attr', name))
    return a[name]
_RMW_F = ('addf', 'maximumf', 'minimumf', 'mulf'); _RMW_I = ('addi', 'maxs', 'maxu', 'mins', 'minu', 'muli', 'ori', 'xori', 'andi')
def _rmw(V, M, Ix, R):  # AtomicRMWOp::verify
    a = _attr('kind').strip(); m = _re.match(r'(\d+)\s*:', a)
    k = CV_enum('AtomicRMWKind')[int(m.group(1))] if m else _re.sub(r'.*?(\w+)>?\s*$', r'\1', a)
    c = [rk(M[0]) == len(Ix)]
    if k in _RMW_F: c.append(isF(V[0]))
    if k in _RMW_I: c.append(isI(V[0]))
    return z3.And(*c)
def CV_enum(n):
    import cppverify as _CVm; return _CVm.enum_classes()[n][0]
def _pow2(n): return n > 0 and n & (n - 1) == 0
def _reinterpret(S, O_, Z, T, R):   # ReinterpretCastOp::verify
    o, sz, st = _need_attrs(['static_offsets', 'static_sizes', 'static_strides'])
    s, r = S[0], R[0]; okr, rs, ro = _so(r); D = NF.DYN
    if len(sz) > RMAX: raise Untranslated(('rank>W', len(sz)))
    c = [Ty.ms(s) == Ty.ms(r), el(s) == el(r), okr, z3.Or(ro == F.KDYN, ro == (F.KDYN if o[0] == D else o[0]))]
    # OffsetSizeAndStrideOpInterface：动态操作数个数 = 静态表中 ? 的个数；|offsets| = 1；|sizes| = |strides| = rank(结果)
    c += [z3.BoolVal(len(o) == 1 and sum(x == D for x in o) == len(O_) and sum(x == D for x in sz) == len(Z) and sum(x == D for x in st) == len(T) and len(sz) == len(st)), rk(r) == len(sz)]
    for i in range(RMAX):
        if i < len(sz): c.append(z3.Implies(i < rk(r), z3.Or(DIMS[i](r) == -1, DIMS[i](r) == (-1 if sz[i] == D else sz[i]))))
        if i < len(st): c.append(z3.Implies(i < rk(r), z3.Or(rs[i] == F.KDYN, rs[i] == (F.KDYN if st[i] == D else st[i]))))
    return z3.And(*c)
OPRULE.update({
    'memref.alloc': lambda Ds, Sy, M: z3.And(isM(M[0]), _numdyn(M[0]) == len(Ds), z3.If(_is_id(M[0]), len(Sy) == 0, _nsym(M[0]) == len(Sy))),   # verifyAllocLikeOp
    'memref.alloca': lambda Ds, Sy, M: z3.And(isM(M[0]), _numdyn(M[0]) == len(Ds), z3.If(_is_id(M[0]), len(Sy) == 0, _nsym(M[0]) == len(Sy))),  # 同上；祖先 AutomaticAllocationScope 为上下文条件，不在类型签名
    'memref.distinct_objects': lambda O_, R: z3.And(z3.BoolVal(len(O_) == len(R) and len(O_) > 0), *[a == b for a, b in zip(O_, R)]),   # verify + inferReturnTypes（结果类型 = 操作数类型）
    'memref.reshape': lambda S, Sh, R: z3.And(el(S[0]) == el(R[0]), z3.Implies(isM(S[0]), _is_id(S[0])),
                                              z3.Implies(_ranked_m(R[0]), z3.And(_is_id(R[0]), DIMS[0](Sh[0]) != -1, DIMS[0](Sh[0]) == rk(R[0])))),
    'memref.cast': _mcast, 'memref.memory_space_cast': _mscast,
    'memref.extract_strided_metadata': lambda S, B, O_, Z, T: z3.And(_ranked_m(S[0]), rk(S[0]) == len(Z), rk(S[0]) == len(T),
        isM(B[0]), rk(B[0]) == 0, el(B[0]) == el(S[0]), Ty.ms(B[0]) == Ty.ms(S[0]), _is_id(B[0]), *[t == Ty.Idx for t in O_ + Z + T]),
})

DECLRULE = {'memref.alloca': OPRULE['memref.alloca']}
LATE_DECL = ('vector.bitcast', 'vector.type_cast')
# 规则的词汇记法（签名呈现用；与上面的 z3 定义一一对应）。端口按 ODS 顺序以 $0、$1… 指代。
OPDOC = {
    'memref.alloc': 'ndyn($2) = #$0 ∧ (identity(layout($2)) ? #$1 = 0 : nsym(layout($2)) = #$1)',
    'memref.alloca': 'ndyn($2) = #$0 ∧ (identity(layout($2)) ? #$1 = 0 : nsym(layout($2)) = #$1)',
    'memref.prefetch': 'rank($0) = #$1',
    'memref.assume_alignment': 'alignment 为 2 的幂（属性）',
    'memref.atomic_rmw': 'rank($1) = #$2 ∧ kind∈浮点类 ⇒ $0:float ∧ kind∈整数类 ⇒ $0:int',
    'memref.realloc': 'identity(layout($0)) ∧ identity(layout($2)) ∧ space($0) = space($2) ∧ elt($0) = elt($2) ∧ (ndyn($2) > 0 ⇔ #$1 > 0)',
    'memref.distinct_objects': '#$0 = #$1 > 0 ∧ $0ᵢ = $1ᵢ',
    'memref.reshape': 'elt($0) = elt($2) ∧ identity(layout($0)) ∧ ($2 有秩 ⇒ identity(layout($2)) ∧ dim($1,0) = rank($2))',
    'memref.view': 'identity(layout($0)) ∧ identity(layout($3)) ∧ space($0) = space($3) ∧ ndyn($3) = #$2',
    'memref.cast': 'elt 同 ∧ space 同 ∧ (都有秩 ⇒ rank 同 ∧ 逐维相容 ∧ (layout 同 ∨ strides/offset 逐项相容)) ∧ 不可都无秩',
    'memref.memory_space_cast': 'elt 同 ∧ (都有秩 ∧ layout 同 ∧ shape 同 ∨ 都无秩)',
    'memref.dim': '$2 = index',
    'memref.extract_strided_metadata': '$1 = memref<elt($0), space($0)>（0 维、恒等 layout）∧ rank($0) = #$3 = #$4 ∧ $2,$3,$4 : index',
    'memref.reinterpret_cast': '#$1,#$2,#$3 = 各静态表中 ? 的个数 ∧ |static_sizes| = |static_strides| = rank($4) ∧ space、elt 同 ∧ dims($4) 与 static_sizes 相容 ∧ strides/offset($4) 可得且与 static_strides/offset 相容',
}
OPDOC.update({   # OPRULE 中 arith/tensor 条目 的可读记法（$k = 第 k 个端口组，按 ODS 顺序；来源：各 op 的 verify / inferResultType）
    'arith.select': '$0 = i1 ∨ ($3 为 tensor/vector ∧ $0 = 与 $3 同形的 i1 容器)',
    'arith.scaling_extf': 'elt($0)、elt($2) 为 float ∧ width(elt($2)) > width(elt($0)) ∧ 形状相容',
    'arith.scaling_truncf': 'elt($0)、elt($2) 为 float ∧ width(elt($2)) < width(elt($0)) ∧ 形状相容',
    'tensor.gather': 'gather_dims 严格递增且 < rank($0) ∧ dim($1, rank($1)−1) = #gather_dims ∧ $2 = tensor<dims($1)[:-1] ++ dims($0)（gather_dims 处为 1 或删去）, elt($0), enc($0)>',
    'tensor.scatter': 'unique ∧ scatter_dims 严格递增且 < rank($1) ∧ dim($2, rank($2)−1) = #scatter_dims ∧ $0 = tensor<dims($2)[:-1] ++ dims($1)（scatter_dims 处为 1 或删去）, elt($1), enc($1)>',
    'tensor.expand_shape': 'rank($2) = #static_output_shape ∧ #$1 = static_output_shape 中 ? 的个数 ∧ 按 reassociation：dim($0, k) = ∏ 组 k 内 dim($2)（组内有 ? 则为 ?）∧ elt 相同',
    'tensor.extract': 'rank($0) = #$1',
    'tensor.insert': 'rank($1) = #$2',
    'tensor.empty': 'ndyn($1) = #$0',
    'tensor.splat': 'ndyn($2) = #$1',
    'tensor.reshape': 'elt($0) = elt($2) ∧ ($2 有秩 ⇒ dim($1, 0) = rank($2) ∧ (两端静态 ⇒ numel($0) = numel($2)))',
    'tensor.concat': 'rank($0ᵢ) = rank($1) ∧ elt 相同 ∧ dim < rank($1) ∧ 非 dim 维两两相容 ∧ dim($1, dim) = Σᵢ dim($0ᵢ, dim)（有 ? 则不约束）',
})

# ── vector 访存/归约族（verifyLoadStoreMemRefLayout、isLastDimUnitStride、isSupportedCombiningKind 照 C++ 归类）──
def _any_scal(t): return z3.Or(*[z3.And(i < rk(t), F.SCAL[i](t) == 1) for i in range(RMAX)])
def _all_one(t): return z3.And(*[z3.Implies(i < rk(t), DIMS[i](t) == 1) for i in range(RMAX)])
def _last_unit(m):     # MemRefType::isLastDimUnitStride：步长可得 ∧ (0 维 ∨ 末步长 = 1)
    return z3.Or(Ty.lk(m) == 0, z3.And(_so(m)[0], z3.Or(rk(m) == 0, _col(m, rk(m) - 1, F.STR) == 1)))   # 恒等布局末步长恒为 1
def _ls_layout(v, m): return z3.Or(z3.And(z3.Not(_any_scal(v)), z3.Or(rk(v) == 0, _all_one(v))), _last_unit(m))
def _ls(v, m, ix):     # vector.load / vector.store
    me = el(m)
    return z3.And(_ls_layout(v, m), rk(m) >= rk(v), z3.If(isV(me), z3.And(me == v, el(me) == el(v)), el(v) == me), rk(m) == len(ix))
def _shape_eq(a, b): return dims_eq(a, b)
def _kind(): return _re.sub(r'.*?(\w+)>?\s*$', r'\1', _attr('kind').strip()).lower()
def _comb_ok(k, e):
    if k in ('add', 'mul'): return z3.Or(isI(e), isIdx(e), isF(e))
    if k in ('minui', 'minsi', 'maxui', 'maxsi', 'and', 'or', 'xor'): return z3.Or(isI(e), isIdx(e))
    if k in ('minnumf', 'maxnumf', 'minimumf', 'maximumf'): return isF(e)
    return z3.BoolVal(False)
OPRULE.update({
    'vector.gather': lambda B, O_, Iv, Mk, P, R: z3.And(z3.Or(isM(B[0]), z3.And(isT(B[0]), rk(B[0]) >= 0)), el(R[0]) == el(B[0]), rk(B[0]) == len(O_),
                                                       _shape_eq(R[0], Iv[0]), _shape_eq(R[0], Mk[0]), R[0] == P[0]),
    'vector.scatter': lambda B, O_, Iv, Mk, V, *R: z3.And(z3.Or(isM(B[0]), z3.And(isT(B[0]), rk(B[0]) >= 0)), el(V[0]) == el(B[0]), rk(B[0]) == len(O_),
                                                         _shape_eq(V[0], Iv[0]), _shape_eq(V[0], Mk[0])),
})
OPDOC.update({
    'vector.load': '(¬scalable($2) ∧ (rank($2)=0 ∨ numel($2)=1) ∨ lastUnitStride($0)) ∧ rank($0) ≥ rank($2) ∧ (elt($0):vector ? elt($0) = $2 : elt($2) = elt($0)) ∧ rank($0) = #$1',
    'vector.store': '(¬scalable($0) ∧ (rank($0)=0 ∨ numel($0)=1) ∨ lastUnitStride($1)) ∧ rank($1) ≥ rank($0) ∧ (elt($1):vector ? elt($1) = $0 : elt($0) = elt($1)) ∧ rank($1) = #$2',
    'vector.maskedload': 'elt($4) = elt($0) ∧ rank($0) = #$1 ∧ shape($4) = shape($2) ∧ $3 = $4',
    'vector.maskedstore': 'elt($3) = elt($0) ∧ rank($0) = #$1 ∧ shape($3) = shape($2)',
    'vector.compressstore': 'elt($3) = elt($0) ∧ rank($0) = #$1 ∧ dim($3,0) = dim($2,0)',
    'vector.expandload': 'elt($4) = elt($0) ∧ rank($0) = #$1 ∧ dim($4,0) = dim($2,0) ∧ $3 = $4',
    'vector.gather': '$0 : memref|ranked tensor ∧ elt($5) = elt($0) ∧ rank($0) = #$1 ∧ shape($5) = shape($2) = shape($3) ∧ $4 = $5',
    'vector.scatter': '$0 : memref|ranked tensor ∧ elt($4) = elt($0) ∧ rank($0) = #$1 ∧ shape($4) = shape($2) = shape($3)',
    'vector.reduction': 'rank($0) ≤ 1 ∧ combiningKind 支持 $2 的元素（属性给定）',
})

# ── vector 位置/掩码/形状族（照 C++ 归类；属性为图给定常量）──
def _vp(c, d): return z3.BoolVal(True) if c == -1 else z3.And(c >= 0, c < d)   # isValidPositiveIndexOrPoison
def _extract(S, Dp, R):
    pos, = _need_attrs(['static_position']); D = NF.DYN; s, r = S[0], R[0]
    if len(pos) > RMAX - 1: raise Untranslated(('rank>W', len(pos)))
    c = [z3.Implies(isV(r), rk(r) != 0), z3.BoolVal(sum(p == D for p in pos) == len(Dp)), len(pos) <= rk(s)]
    c += [_vp(p, DIMS[i](s)) for i, p in enumerate(pos) if p != D]
    # inferReturnTypes + isCompatibleReturnTypes：推断 I = (k = rank(s) ? elt(s) : vector<dims(s)[k:], scalable(s)[k:]>)；I 与结果相等，或一方为 shape [1] 的 vector 且其元素等于另一方
    k = len(pos); es = el(s)
    one = lambda t, e: z3.And(isV(t), rk(t) == 1, DIMS[0](t) == 1, el(t) == e)
    shifted = z3.And(isV(r), el(r) == es, rk(r) == rk(s) - k,
                     *[z3.Implies(j < rk(r), z3.And(DIMS[j](r) == _col(s, j + k), F.SCAL[j](r) == _col(s, j + k, F.SCAL))) for j in range(RMAX)])
    I_one = z3.And(rk(s) - k == 1, _col(s, k) == 1)
    c.append(z3.If(rk(s) == k, z3.Or(r == es, one(r, es)), z3.Or(shifted, z3.And(I_one, r == es))))
    return z3.And(*c)
def _insert(V, Dst, Dp, R):
    pos, = _need_attrs(['static_position']); D = NF.DYN; v, d = V[0], Dst[0]
    if len(pos) > RMAX - 1: raise Untranslated(('rank>W', len(pos)))
    c = [z3.Implies(isV(v), rk(v) != 0), z3.BoolVal(sum(p == D for p in pos) == len(Dp)), len(pos) <= rk(d),   # 计数不符时 getMixedPosition 断言崩溃 ⇒ 拒绝
         z3.If(isV(v), rk(v) + len(pos) == rk(d), rk(d) == len(pos))]
    c += [_vp(p, DIMS[i](d)) for i, p in enumerate(pos) if p != D]
    return z3.And(*c)
def _shuffle(A, B, R):
    m, = _need_attrs(['mask']); a, b, r = A[0], B[0], R[0]
    c = [z3.Or(z3.And(rk(a) == 0, rk(b) == 0, rk(r) == 1), z3.And(rk(a) == rk(r), rk(b) == rk(r)))]
    c += [z3.Implies(i < rk(a), z3.And(DIMS[i](r) == DIMS[i](a), DIMS[i](a) == DIMS[i](b))) for i in range(1, RMAX)]
    n = z3.If(rk(a) == 0, 1, DIMS[0](a)) + z3.If(rk(b) == 0, 1, DIMS[0](b))
    c += [z3.BoolVal(len(m) > 0), DIMS[0](r) == len(m)] + [_vp(p, n) for p in m]
    # inferReturnTypes：结果 = vector<max(1,|mask|) ++ dims(v1)[1:], elt(v1)>（无可伸缩维）
    c += [isV(r), el(r) == el(a), rk(r) == z3.If(rk(a) == 0, 1, rk(a)), z3.Not(_any_scal(r))]
    c += [z3.Implies(z3.And(i < rk(r), rk(a) > 0), DIMS[i](r) == DIMS[i](a)) for i in range(1, RMAX)]
    return z3.And(*c)
def _outer(L, Rh, Acc, R):
    l, h, r = L[0], Rh[0], R[0]
    vr = z3.And(rk(h) == 1, rk(r) == 2, DIMS[0](l) == DIMS[0](r), DIMS[0](h) == DIMS[1](r), z3.Not(z3.And(_any_scal(l), z3.Not(_any_scal(h)))))
    c = [rk(l) == 1, z3.If(isV(h), vr, z3.And(rk(r) == 1, DIMS[0](l) == DIMS[0](r)))]
    c += [Acc[0] == r] if Acc else []
    c.append(_comb_ok(_kind(), el(r)))
    return z3.And(*c)
def _cmask(R):
    m, = _need_attrs(['mask_dim_sizes']); r = R[0]
    if len(m) > RMAX - 1: raise Untranslated(('rank>W', len(m)))
    zero = 0 in m and not all(x == 0 for x in m)
    nd = z3.And(len(m) == rk(r), *[z3.And(x >= 0, x <= DIMS[i](r), z3.Implies(F.SCAL[i](r) == 1, z3.Or(x == 0, x == DIMS[i](r)))) for i, x in enumerate(m)],
                z3.BoolVal(not zero))
    return z3.If(rk(r) == 0, z3.BoolVal(len(m) == 1 and m[0] in (0, 1)), nd)
def _dlbits(e): return z3.If(isI(e), Ty.iw(e), z3.If(isIdx(e), 64, fwidth(e)))
def _p2c(x):           # llvm::PowerOf2Ceil（x ≤ 2^24 时精确；整数位宽上限 2^24 ⇒ 字节数 ≤ 2^21）
    e = z3.IntVal(1 << 24)
    for k in range(23, -1, -1): e = z3.If(x <= (1 << k), 1 << k, e)
    return z3.If(x <= 0, 0, e)
def dl_bits(e):
    """DataLayout 默认（无 DLTI 规格）下的 getTypeSizeInBits（DataLayoutInterfaces.cpp getDefaultTypeSizeInBits）；−1 表 reportMissingDataLayout（致命 ⇒ 拒绝）。
    complex<x>：alignTo(b, 8·P2C(⌈b/8⌉)) + b = 8·P2C(⌈b/8⌉) + b（b > 0 时对齐量 ≥ b）。实现 VectorElementTypeInterface 的外部类型（!llvm.ptr、!ptr.ptr）按其 DataLayoutTypeInterface 缺省 64 位；
    其他外部类型按缺布局计（个别实现 DataLayoutTypeInterface 的外部类型因此偏误拒，披露）。vector/shaped 等此处不用。"""
    def sc(t): return z3.If(isI(t), Ty.iw(t), z3.If(isIdx(t), 64, z3.If(isF(t), fwidth(t), -1)))
    ci = Ty.ci(e); b = sc(ci)
    return z3.If(Ty.is_Cx(e), z3.If(b < 0, -1, 8 * _p2c((b + 7) / 8) + b),
                 z3.If(z3.And(Ty.is_Ext(e), Ty.ve(e)), 64, sc(e)))
def _vbitcast(S, R):
    s, r = S[0], R[0]
    c = [z3.Implies(i < rk(s) - 1, DIMS[i](s) == DIMS[i](r)) for i in range(RMAX)]
    last = lambda t: _col(t, rk(t) - 1)
    c.append(z3.If(rk(s) == 0, _dlbits(el(s)) == _dlbits(el(r)), _dlbits(el(s)) * last(s) == _dlbits(el(r)) * last(r)))
    return z3.And(*c)
def _catdim(t, k):     # extractShape：memref 维接元素 vector 维
    e = el(t); inner = z3.If(isV(e), _col(e, k - rk(t)), 0)
    return z3.If(k < rk(t), _col(t, k), inner)
def _catrk(t): return rk(t) + z3.If(isV(el(t)), rk(el(t)), 0)
def _canon_id(t):      # canonicalizeStridedLayout 后为恒等：lk=0，或步长/偏移等于规范行主序（rk ≤ W）
    # 规范式的符号自内向外编号；strided 属性与 lx=0 的规范文本按维序编号 ⇒ 仅 ≤1 个符号步长时二者一致。驻留的非规范文本（lx ≥ 1）按非恒等计（披露）。
    nd = z3.Sum([z3.If(z3.And(i < rk(t), F.STR[i](t) == F.KDYN), 1, 0) for i in range(RMAX)])
    form = z3.Or(Ty.lk(t) == 1, z3.And(Ty.lk(t) == 2, Ty.lx(t) == 0, Ty.lso(t) == 1))
    # 恰 1 个符号步长（仅 d0）时：规范式的仿射部分若与平坦重构同构（秩 2；或秩 3 且 dim2 = 1，operator+ 把 d2 + d1 排成 d1 + d2），
    # simplifyAffineExpr 提前返回平坦式（d0*s0 在末），strided 侧走半仿射排序（d0*s0 在首）⇒ 不化为恒等（AffineExpr.cpp simplifyAffineExpr/orderCommutativeArgs）
    one_bad = z3.Or(rk(t) == 2, z3.And(rk(t) == 3, DIMS[2](t) == 1))
    return z3.Or(Ty.lk(t) == 0, z3.And(form, Ty.off(t) == 0, nd <= 1, z3.Or(nd == 0, z3.Not(one_bad)), *[z3.Implies(i < rk(t), F.STR[i](t) == _canon_stride(t, i)) for i in range(RMAX)]))
def _canon_ty_eq(a, b):
    """原语：a.canonicalizeStridedLayout() == b.canonicalizeStridedLayout()（MemRefType，BuiltinTypes.cpp）。
    非布局字段相同；布局：两侧都化为恒等，或都不化为恒等且规范后的单结果 affine_map 相同——
    同为 strided 属性（lk=1），或可转换形式（lk 1/2 规范文本 lx=0、lso=1）且偏移非 ?（符号编号方案一致，见 _mtranspose）时按步长/偏移/符号数比较；其余按布局字段全同。"""
    ca, cb = _canon_id(a), _canon_id(b)
    kc = lambda t: z3.Or(Ty.lk(t) == 1, z3.And(Ty.lk(t) == 2, Ty.lx(t) == 0, Ty.lso(t) == 1))
    _, sa, oa = _so(a); _, sb, ob = _so(b)
    same_map = z3.And(kc(a), kc(b), z3.Or(z3.And(Ty.lk(a) == 1, Ty.lk(b) == 1), oa != F.KDYN), oa == ob, Ty.ls(a) == Ty.ls(b),
                      *[z3.Implies(i < rk(a), sa[i] == sb[i]) for i in range(RMAX)])
    base = z3.And(Ty.sk(a) == Ty.sk(b), rk(a) == rk(b), el(a) == el(b), Ty.ms(a) == Ty.ms(b), *[z3.Implies(i < rk(a), DIMS[i](a) == DIMS[i](b)) for i in range(RMAX)])
    return z3.And(base, z3.If(ca, cb, z3.And(z3.Not(cb), z3.Or(_lay_eq(a, b), same_map))))
def _type_cast(M, R):
    s, r = M[0], R[0]
    sc = lambda t: z3.If(isV(el(t)), el(el(t)), el(t))
    pts = [z3.IntVal(j) for j in range(RMAX)] + [rk(s) + j for j in range(RMAX)] + [rk(r) + j for j in range(RMAX)]   # 分段常值的断点：逐点即精确
    eq = [z3.Implies(z3.And(k >= 0, k < _catrk(s)), _catdim(s, k) == _catdim(r, k)) for k in pts]
    return z3.And(_canon_id(s), _is_id(r), Ty.ms(r) == Ty.ms(s), sc(s) == sc(r), _catrk(s) == _catrk(r), *eq)
def _scan(S, I, D, A):
    rd, = _need_attrs(['reduction_dim']); rd = rd[0] if isinstance(rd, (list, tuple)) else rd
    s, i = S[0], I[0]
    if rd > RMAX - 2: raise Untranslated(('rank>W', rd))
    exp = lambda k: z3.If(k < rd, DIMS[k](s), _col(s, k + 1)) if isinstance(k, int) else None
    c = [rd < rk(s), rk(i) == rk(s) - 1] + [z3.Implies(k < rk(i), DIMS[k](i) == exp(k)) for k in range(RMAX)]
    c.append(_comb_ok(_kind(), el(D[0])))
    return z3.And(*c)
OPRULE.update({'vector.extract': _extract, 'vector.insert': _insert, 'vector.shuffle': _shuffle, 'vector.outerproduct': _outer,
               'vector.bitcast': _vbitcast, 'vector.type_cast': _type_cast, 'vector.scan': _scan})
OPDOC.update({
    'vector.extract': '$2 ≃ (k = rank($0) ? elt($0) : vector<dims($0)[k:], scalable($0)[k:]>)（≃：相等，或一方为 vector<1xT> 另一方为 T）∧ ($2:vector ⇒ rank($2) ≠ 0) ∧ #$1 = #动态位置 ∧ |position| ≤ rank($0) ∧ 静态位置 p_i ∈ [0, dim($0,i)) ∪ {−1}',
    'vector.insert': '($0:vector ⇒ rank($0) ≠ 0) ∧ #$2 = #动态位置 ∧ |position| ≤ rank($1) ∧ rank($1) = ($0:vector ? rank($0) : 0) + |position| ∧ 静态位置 p_i ∈ [0, dim($1,i)) ∪ {−1}',
    'vector.shuffle': '$2 = vector<|mask| ++ dims($0)[1:], elt($0)>（非可伸缩）∧ (rank($0)=rank($1)=0 ∧ rank($2)=1 ∨ rank 皆同) ∧ i≥1: dim 皆同 ∧ dim($2,0) = |mask| > 0 ∧ mask 元素 ∈ [0, n₀+n₁) ∪ {−1}',
    'vector.outerproduct': 'rank($0)=1 ∧ ($1:vector ? rank($1)=1 ∧ rank($3)=2 ∧ dim($3,0)=dim($0,0) ∧ dim($3,1)=dim($1,0) ∧ ¬(scalable($0) ∧ ¬scalable($1)) : rank($3)=1 ∧ dim($3,0)=dim($0,0)) ∧ $2 = $3 ∧ kind 支持 elt($3)',
    'vector.constant_mask': 'rank($0)=0 ? mask_dim_sizes ∈ {[0],[1]} : |mask_dim_sizes| = rank($0) ∧ 0 ≤ m_i ≤ dim($0,i) ∧ 可伸缩维 m_i ∈ {0, dim} ∧ 零则全零',
    'vector.create_mask': 'rank($1)=0 ? #$0 = 1 : #$0 = rank($1)',
    'vector.bitcast': 'i < rank−1: dim 同 ∧ (rank($0)=0 ? bits(elt) 同 : bits(elt($0))·末维($0) = bits(elt($1))·末维($1))',
    'vector.type_cast': 'canonicalIdentity(layout($0)) ∧ identity(layout($1)) ∧ space 同 ∧ 底层标量同 ∧ 拼接形状(memref 维 ++ 元素 vector 维)相同',
    'vector.scan': 'reduction_dim < rank($0) ∧ shape($1) = shape($0) 删去 reduction_dim ∧ kind 支持 elt($2)',
})

DECLRULE.update({k: OPRULE[k] for k in LATE_DECL})

# ── vector.transfer_read / transfer_write（verifyTransferOp、verifyPermutationMap、inferTransferOpMaskType 照 C++ 归类；permutation_map/in_bounds 为图给定）──
def _perm():
    a = _CUR_ATTRS[0]
    if 'permutation_map' not in a or 'in_bounds' not in a: raise Untranslated(('attrs', ['permutation_map', 'in_bounds']))
    m = _re.fullmatch(r'\s*affine_map<\(([^)]*)\)(?:\[([^\]]*)\])?\s*->\s*\((.*)\)>\s*', a['permutation_map'])
    if not m: raise Untranslated(('attr', 'permutation_map'))
    ds = [x.strip() for x in m.group(1).split(',') if x.strip()]; ns = len([x for x in (m.group(2) or '').split(',') if x.strip()])
    res = [x.strip() for x in m.group(3).split(',') if x.strip()]
    nib = len(_re.findall(r'true|false|\b[01]\b', a['in_bounds'].split(':')[0]))
    proj = all(r in ds or r == '0' for r in res) and len({r for r in res if r != '0'}) == len([r for r in res if r != '0'])
    pos = [ds.index(r) if r in ds else None for r in res]           # 结果 k 用到的输入维（0 常量为 None）
    return len(ds), ns, pos, nib, proj
def _transfer_common(S, V, Mk, write):
    n_in, ns, pos, nib, proj = _perm(); s, v = S[0], V[0]; et = el(s); nres = len(pos)
    if nres > RMAX - 1: raise Untranslated(('rank>W', nres))
    last = lambda t: _col(t, rk(t) - 1)
    c = [z3.Or(isM(s), z3.And(isT(s), rk(s) >= 0)), z3.BoolVal(ns == 0), rk(s) == n_in, z3.BoolVal(nres == nib), z3.BoolVal(proj)]
    U32 = 2 ** 32; u = lambda x: x % U32                      # C++ 以 unsigned 计算位宽乘积（回绕）；除数为 0 ⇒ 崩溃 ⇒ 拒绝
    B = dl_bits                                               # 缺布局（−1）⇒ 致命 ⇒ 拒绝
    sv = u(B(el(et)) * last(et))
    vecel = z3.And(B(el(et)) >= 0, B(el(v)) >= 0, sv != 0, u(B(el(v)) * last(v)) % sv == 0,   # 0 维元素 vector 上 back() 未定义（排除）
                   rk(et) > 0, rk(et) <= rk(v), rk(v) - rk(et) == nres, z3.BoolVal(not Mk))
    minor = z3.If(rk(v) == 0, 1, last(v))
    scal = z3.And(B(el(v)) >= 0, B(et) > 0, u(B(el(v)) * minor) % B(et) == 0, rk(v) == nres)
    c.append(z3.If(isV(et), vecel, scal))
    if Mk:   # 推断掩码：按所用输入维升序取其结果位置的向量维（含可伸缩标志）；为空时为 vector<1xi1>
        used = sorted((d, k) for k, d in enumerate(pos) if d is not None); m = Mk[0]
        if not used: c.append(z3.And(isV(m), rk(m) == 1, DIMS[0](m) == 1, F.SCAL[0](m) == 0, el(m) == Ty.I(1, SIGNLESS)))
        else: c.append(z3.And(isV(m), rk(m) == len(used), el(m) == Ty.I(1, SIGNLESS),
                              *[z3.And(DIMS[i](m) == DIMS[k](v), F.SCAL[i](m) == F.SCAL[k](v)) for i, (d, k) in enumerate(used)]))
    if write: c.append(z3.BoolVal(None not in pos))   # hasBroadcastDim
    return c
def _g_transfer_read(f):
    def r(S, Ix, P, Mk, V):
        c = _transfer_common(S, V, Mk, False) + [rk(S[0]) == len(Ix)]
        et = el(S[0]); p = P[0]
        c.append(z3.If(isV(et), et == p, z3.And(z3.Or(isI(p), isIdx(p), isF(p), z3.And(isExt(p), Ty.ve(p))), p == et)))   # VectorType::isValidElementType = isa<VectorElementTypeInterface>
        return z3.And(*c)
    return r
def _g_transfer_write(f):
    def r(V, S, Ix, Mk, R):   # DestinationStyle：base 为 tensor ⇔ 有结果且结果 = base
        dps = z3.If(isT(S[0]), z3.BoolVal(len(R) == 1) if len(R) != 1 else R[0] == S[0], z3.BoolVal(len(R) == 0))
        return z3.And(*_transfer_common(S, V, Mk, True), rk(S[0]) == len(Ix), dps)
    return r
_NFG.update({'_transfer_read': _g_transfer_read, '_transfer_write': _g_transfer_write})

# ── vector.mask（MaskOp::verify；期望掩码类型 = 被包裹 op 的 getExpectedMaskType，按 op 照 C++ 归类；被包裹 op 及其属性由图给定）──
_I1 = lambda: Ty.I(1, SIGNLESS)
def _mask_like(m, v):   # VectorType::get(shape(v), i1, scalable(v))
    return z3.And(isV(m), isV(v), rk(m) == rk(v), el(m) == _I1(), *[z3.Implies(i < rk(v), z3.And(DIMS[i](m) == DIMS[i](v), F.SCAL[i](m) == F.SCAL[i](v))) for i in range(RMAX)])
def _expected_mask(f, m):
    op, ins, outs = f['op'], f['ins'], f['outs']; save = _CUR_ATTRS[0]; _CUR_ATTRS[0] = f['attrs']
    try:
        if op in ('vector.multi_reduction', 'vector.reduction'): return _mask_like(m, ins[0])
        if op == 'vector.outerproduct': return _mask_like(m, outs[0])
        if op == 'vector.gather': return _mask_like(m, ins[-3])
        if op in ('vector.transfer_read', 'vector.transfer_write'):
            v = outs[0] if op == 'vector.transfer_read' else ins[0]
            n_in, ns, pos, nib, proj = _perm()
            used = sorted((d, k) for k, d in enumerate(pos) if d is not None)
            if not used: return z3.And(isV(m), rk(m) == 1, DIMS[0](m) == 1, F.SCAL[0](m) == 0, el(m) == _I1())
            return z3.And(isV(m), rk(m) == len(used), el(m) == _I1(), *[z3.And(DIMS[i](m) == DIMS[k](v), F.SCAL[i](m) == F.SCAL[k](v)) for i, (d, k) in enumerate(used)])
        if op == 'vector.contract':
            maps = _re.findall(r'affine_map<\(([^)]*)\)(?:\[[^\]]*\])?\s*->\s*\(([^)]*)\)>', f['attrs'].get('indexing_maps', ''))
            if len(maps) != 3: raise Untranslated(('attr', 'indexing_maps'))
            ds = [x.strip() for x in maps[0][0].split(',') if x.strip()]; src = {}
            for t, (_, res) in ((ins[0], maps[0]), (ins[1], maps[1])):     # rhs 覆盖 lhs
                for k, x in enumerate(r.strip() for r in res.split(',') if r.strip()): src[ds.index(x)] = (t, k)
            if len(ds) > RMAX - 1: raise Untranslated(('rank>W', len(ds)))
            if len(src) != len(ds): return z3.BoolVal(False)               # 未定维 = kDynamic，vector 不容
            return z3.And(isV(m), rk(m) == len(ds), el(m) == _I1(), *[z3.And(DIMS[i](m) == DIMS[k](t), F.SCAL[i](m) == F.SCAL[k](t)) for i, (t, k) in sorted(src.items())])
        return z3.BoolVal(False)                                           # 非 MaskableOpInterface
    finally: _CUR_ATTRS[0] = save
_PASSTHRU = ('vector.transfer_read',)
def _vmask(Mk, Pt, R):
    regs = _regs()
    if len(regs) != 1 or len(regs[0]) != 1: return z3.BoolVal(False)
    b = regs[0][0]
    if b['last'] != 'vector.yield' or len(b['term']) != len(R) or (b.get('nops') or 0) > 2: return z3.BoolVal(False)
    if 'first' not in b: return z3.BoolVal(True)                          # 空 mask：仅个数
    f = b['first']
    if len(f['outs']) != len(R) or not f['term_is_outs']: return z3.BoolVal(False)
    cs = [_seq_eq(list(f['outs']), list(R)), z3.Sum([z3.If(isV(t), 1, 0) for t in R] + [z3.IntVal(0)]) <= 1, _expected_mask(f, Mk[0])]
    if Pt:
        if f['op'] not in _PASSTHRU or len(R) != 1: return z3.BoolVal(False)
        cs.append(Pt[0] == R[0])
    return z3.And(*cs)
OPRULE['vector.mask'] = _vmask; DECLRULE['vector.mask'] = _vmask
OPDOC['vector.mask'] = '单块、至多一个被包裹 op、以 vector.yield 结尾且 #yield = #results ∧（有被包裹 op 时）yield 即其结果、results 类型 = 其结果类型、至多一个 vector 结果、mask = 其期望掩码类型（multi_reduction/reduction/outerproduct/gather：shape×i1；transfer：按 permutation_map 逆；contract：按迭代维）∧ passthru = 结果（仅 transfer_read）'

# ── vector 跨步切片族（isIntegerArrayAttr* 与 inferStridedSliceOpResultType 照 C++）──
def _ess(S, R):
    o, z, st = _need_attrs(['offsets', 'sizes', 'strides']); s, r = S[0], R[0]; k = len(o)
    if not (k == len(z) == len(st)): return z3.BoolVal(False)
    if k > RMAX - 1: raise Untranslated(('rank>W', k))
    c = [k <= rk(s)]
    c += [z3.And(o[i] >= 0, o[i] < DIMS[i](s), z[i] >= 1, z[i] < DIMS[i](s) + 1, o[i] + z[i] >= 0, o[i] + z[i] < DIMS[i](s) + 1) for i in range(k)]
    c += [z3.BoolVal(all(x == 1 for x in st))]
    # 结果 = vector<sizes ++ dims(source)[k:], elt, scalable(source)>
    c += [isV(r), el(r) == el(s), rk(r) == rk(s)] + [DIMS[i](r) == z[i] for i in range(k)]
    c += [z3.Implies(i < rk(s), DIMS[i](r) == DIMS[i](s)) for i in range(k, RMAX)]
    c += [z3.Implies(i < rk(s), F.SCAL[i](r) == F.SCAL[i](s)) for i in range(RMAX)]
    c += [z3.Implies(F.SCAL[i](s) == 1, DIMS[i](s) == z[i]) for i in range(k)]
    return z3.And(*c)
def _iss(V, D, R):
    o, st = _need_attrs(['offsets', 'strides']); s, d = V[0], D[0]; k = len(o)
    if k > RMAX - 1 or len(st) > RMAX - 1: raise Untranslated(('rank>W', k))
    c = [rk(d) == k, rk(s) == len(st), rk(s) <= rk(d), z3.BoolVal(all(x == 1 for x in st))]
    diff = k - len(st)
    for i in range(k):
        sd = DIMS[i - diff](s) if i >= diff else z3.IntVal(0)
        c += [o[i] >= 0, o[i] < DIMS[i](d), o[i] + sd >= 0, o[i] + sd < DIMS[i](d) + 1]
    for j in range(len(st)):
        c += [F.SCAL[j](s) == F.SCAL[j + diff](d), z3.Implies(F.SCAL[j](s) == 1, DIMS[j](s) == DIMS[j + diff](d))]
    return z3.And(*c)
OPRULE.update({'vector.extract_strided_slice': _ess, 'vector.insert_strided_slice': _iss})
OPDOC.update({
    'vector.extract_strided_slice': '|offsets|=|sizes|=|strides|=k ≤ rank($0) ∧ 0≤off_i<dim_i ∧ 1≤size_i≤dim_i ∧ off_i+size_i≤dim_i ∧ strides 全 1 ∧ $1 = vector<sizes ++ dims($0)[k:], elt($0), scalable($0)> ∧ 可伸缩维 size_i = dim_i',
    'vector.insert_strided_slice': '|offsets| = rank($1) ∧ |strides| = rank($0) ≤ rank($1) ∧ strides 全 1 ∧ 0≤off_i<dim($1,i) ∧ off_i + (0…0 ++ dims($0))_i ≤ dim($1,i) ∧ 尾对齐处 scalable 同、可伸缩维 dim 同',
})

# ── vector：ODS 内 C++ 片段（PredOpTrait CPred、TypesMatchWith 构造器、元素计数）──
def _pos_mult(t):      # (pos % getNumElements(t)) == 0；可伸缩 vector 上 getNumElements 断言、除 0 均崩溃 ⇒ 拒绝
    p = int(_re.match(r'\s*(-?\d+)', _attr('pos')).group(1))
    return z3.And(DIMS[0](t) != 0, p % DIMS[0](t) == 0)     # 12-12 差分：可伸缩时按最小长度（MLIR 接受 [4] 入 [8] 位置 4）
def _half(s, r):       # ResultIsHalfSourceVectorType：末维 /2（≤0 则原样）
    last = _col(s, rk(s) - 1); h = last / 2
    return z3.And(rk(r) == rk(s), el(r) == el(s), *[F.SCAL[i](r) == F.SCAL[i](s) for i in range(RMAX)],
                  *[z3.Implies(i < rk(s), DIMS[i](r) == z3.If(z3.Or(i == rk(s) - 1, z3.And(i == RMAX - 1, rk(s) > RMAX)), z3.If(h <= 0, last, h), DIMS[i](s))) for i in range(RMAX)],
                  z3.Implies(rk(s) > RMAX, h <= 0))        # 秩 > W 时复制列不能单独改末维（tycol 限制，披露）
def _double(s, r):     # ResultIsDoubleSourceVectorType：0 维 → [2]；否则末维 ×2
    last = _col(s, rk(s) - 1)
    nd = z3.And(rk(r) == rk(s), rk(s) <= RMAX, *[F.SCAL[i](r) == F.SCAL[i](s) for i in range(RMAX)],
                *[z3.Implies(i < rk(s), DIMS[i](r) == z3.If(i == rk(s) - 1, 2 * last, DIMS[i](s))) for i in range(RMAX)])
    zd = z3.And(rk(r) == 1, DIMS[0](r) == 2, F.SCAL[0](r) == 0)
    return z3.And(el(r) == el(s), z3.If(rk(s) == 0, zd, nd))
def _count_types(V, E):    # ShapedTypeMatchesElementCountAndTypes：numel = #elements（可伸缩时断言 ⇒ 拒绝）∧ 各元素 = elt
    v = V[0]; return z3.And(z3.Not(_any_scal(v)), F.numel(v) == len(E), *[e == el(v) for e in E])
def _mred(S, A, D):
    rd, = _need_attrs(['reduction_dims']); Dset = sorted(set(rd)); s, d = S[0], D[0]
    m = max(Dset) if Dset else -1
    if m > RMAX - 2: raise Untranslated(('rank>W', m))
    def case(r):           # 源秩为具体 r（r ≤ m+1）或泛化（r = None：rk > m）
        keep = [i for i in range(r if r is not None else m + 1) if i not in Dset]
        nk = len(keep)
        if r is not None and nk == 0: return d == el(s)
        cs = [isV(d), el(d) == el(s)]
        if r is not None: cs.append(rk(d) == nk)
        else: cs.append(rk(d) == rk(s) - len(Dset))
        cs += [z3.And(DIMS[j](d) == DIMS[i](s), F.SCAL[j](d) == F.SCAL[i](s)) for j, i in enumerate(keep)]
        if r is None:   # 其后各维平移 |D|
            k = len(Dset)
            cs += [z3.Implies(i < rk(s), z3.And(_col(d, i - k) == DIMS[min(i, RMAX - 1)](s), _col(d, i - k, F.SCAL) == F.SCAL[min(i, RMAX - 1)](s))) for i in range(m + 1, RMAX + k)]   # i ≥ W：源为复制列 d_{W-1}
        return z3.And(*cs)
    return z3.Or(*[z3.And(rk(s) == r, case(r)) for r in range(1, m + 2)], z3.And(rk(s) > m + 1, case(None)))
XATOM.update({
    'vector.scalable.extract': lambda S, R: _pos_mult(R[0]),
    'vector.scalable.insert': lambda V, Dst, R: _pos_mult(V[0]),
    'vector.deinterleave': lambda S, R1, R2: z3.And(_col(S[0], rk(S[0]) - 1) % 2 == 0, _half(S[0], R1[0])),
    'vector.interleave': lambda L, Rh, R: _double(L[0], R[0]),
    'vector.from_elements': lambda E, D: _count_types(D, E),
    'vector.print': lambda *G: z3.BoolVal('stringLiteral' not in _CUR_ATTRS[0] or (not G[0] and 'punctuation' not in _CUR_ATTRS[0])),
})
OPRULE.update({'vector.to_elements': lambda S, E: _count_types(S, E), 'vector.multi_reduction': _mred})
OPDOC.update({
    'vector.scalable.extract': '¬scalable($1) ∧ pos mod dim($1,0) = 0',
    'vector.scalable.insert': '¬scalable($0) ∧ pos mod dim($0,0) = 0',
    'vector.deinterleave': '末维($0) 偶 ∧ $1 = $0 末维减半（≤0 则不变）∧ $2 = $1',
    'vector.interleave': '$2 = ($0 为 0 维 ? vector<2xelt> : $0 末维翻倍)',
    'vector.from_elements': '¬scalable($1) ∧ numel($1) = #$0 ∧ $0ᵢ = elt($1)',
    'vector.to_elements': '¬scalable($0) ∧ numel($0) = #$1 ∧ $1ᵢ = elt($0)',
    'vector.print': 'stringLiteral 存在 ⇒ 无 $0 ∧ punctuation = NewLine（属性）',
    'vector.multi_reduction': '$2 = vector<dims($0) 删去 reduction_dims, elt($0), scalable 随之>（全删则为 elt($0)）',
})
DECLRULE['vector.multi_reduction'] = _mred

# ── vector.contract（ContractionOp::verify + verifyOutputShape + IndexingMapOpInterface::verifyImpl；映射、迭代类型、kind 为图给定）──
def _contract(L, Rh, Acc, R):
    a = _CUR_ATTRS[0]
    if 'indexing_maps' not in a or 'iterator_types' not in a: raise Untranslated(('attrs', ['indexing_maps', 'iterator_types']))
    maps = _re.findall(r'affine_map<\(([^)]*)\)(\[[^\]]*\])?\s*->\s*\(([^)]*)\)>', a['indexing_maps'])
    its = _re.findall(r'(parallel|reduction)', a['iterator_types']); n = len(its)
    km = _re.search(r'kind<\s*(\w+)\s*>', a.get('kind', '') or ''); kind = km.group(1) if km else 'add'
    if len(maps) != 3: return z3.BoolVal(False)
    M = []
    for dims, sym, res in maps:
        ds = [x.strip() for x in dims.split(',') if x.strip()]; rs = [x.strip() for x in res.split(',') if x.strip()]
        if (sym and sym.strip('[] ')) or len(ds) != n: return z3.BoolVal(False)
        if any(x not in ds for x in rs) or len(set(rs)) != len(rs): return z3.BoolVal(False)   # isProjectedPermutation
        M.append([ds.index(x) for x in rs])
    l, r_, acc, res = L[0], Rh[0], Acc[0], R[0]
    if len(M[0]) > RMAX or len(M[1]) > RMAX or len(M[2]) > RMAX: raise Untranslated(('rank>W', max(map(len, M))))
    red = {i for i, t in enumerate(its) if t == 'reduction'}; par = {i for i, t in enumerate(its) if t == 'parallel'}
    contr = [(M[0].index(d), M[1].index(d)) for d in sorted(red) if d in M[0] and d in M[1]]
    batch = [(M[0].index(d), M[1].index(d)) for d in sorted(par) if d in M[0] and d in M[1]]
    if not contr: return z3.BoolVal(False)
    cs = [isV(l), isV(r_), rk(l) == len(M[0]), rk(r_) == len(M[1]), z3.Implies(isI(el(l)), Ty.isg(el(l)) == SIGNLESS)]
    cs += [DIMS[i](l) == DIMS[j](r_) for i, j in contr + batch]                       # verifyDimMap
    lc = {i for i, _ in contr}; rcb = {j for _, j in contr} | {j for _, j in batch}
    nexp = (len(M[0]) - len(lc)) + (len(M[1]) - len(rcb))
    if nexp == 0:
        cs += [z3.Not(isV(acc)), z3.Not(isV(res))]
    else:
        if set(range(n)) - set(M[0]) - set(M[1]): return z3.BoolVal(False)          # 未用维
        ext = {}
        for t, mp in ((l, M[0]), (r_, M[1])):
            for k, d in enumerate(mp): ext.setdefault(d, DIMS[k](t))
        cs += [isV(res), isV(acc), rk(res) == len(M[2]), *[DIMS[k](res) == ext[d] for k, d in enumerate(M[2])],
               acc == res]                                                            # expected = vector<ext∘M2, elt(res), scalable(res)>
    if set(range(n)) - set(M[0]) - set(M[1]) - set(M[2]): return z3.BoolVal(False)  # getShapesToLoopsMap 不可逆
    first = {}                                                                        # getStaticLoopRanges：首次出现
    for t, mp in ((l, M[0]), (r_, M[1]), (acc, M[2])):
        for k, d in enumerate(mp): first.setdefault(d, (t, k))
    for t, mp in ((l, M[0]), (r_, M[1]), (acc, M[2])):
        for k, d in enumerate(mp):
            ft, fk = first[d]
            c = DIMS[k](t) == DIMS[fk](ft)
            cs.append(z3.Implies(isV(t), c) if t is acc else c)
    e = z3.If(isV(res), el(res), res)
    ok = {'add': z3.Or(isI(e), isIdx(e), isF(e)), 'mul': z3.Or(isI(e), isIdx(e), isF(e))}
    for k in ('minui', 'minsi', 'maxui', 'maxsi', 'and', 'or', 'xor'): ok[k] = z3.Or(isI(e), isIdx(e))
    for k in ('minnumf', 'maxnumf', 'minimumf', 'maximumf'): ok[k] = isF(e)
    if kind not in ok: raise Untranslated(('attr', 'kind'))
    cs.append(ok[kind])
    return z3.And(*cs)
OPRULE['vector.contract'] = _contract; DECLRULE['vector.contract'] = _contract
XATOM['vector.contract'] = lambda L, Rh, Acc, R: el(L[0]) == el(Rh[0])     # PredOpTrait: lhs and rhs have same element type
OPDOC['vector.contract'] = '映射为无符号的投影排列且各有 #迭代 个输入 ∧ rank($0)、rank($1) = 映射结果数 ∧ 至少一对收缩维 ∧ 同一迭代维在 $0、$1、$2 上的维相等 ∧ 无自由/批维时 $2、$3 非 vector，否则 $2 = $3 = vector<ext∘M2, elt($3), scalable($3)> ∧ kind 支持 elt($3) ∧ elt($0) 为整数则无符号性'

# ── memref.transpose（inferTransposeResultType + canonicalizeStridedLayout 比较；秩由 permutation 定为具体 n ≤ W）──
def _canon_list(ds, st, off):     # (dims, strides, offset) 是否为规范行主序（符号步长 ≤ 1 个，见 _canon_id）
    n = len(ds); cs = [off == 0]; ndyn = 0
    for i in range(n):
        rest = ds[i + 1:]; poison = z3.Or(*[d <= 0 for d in rest]) if rest else z3.BoolVal(False)
        prod = z3.IntVal(1)
        for d in rest: prod = prod * d
        cs.append(st[i] == z3.If(poison, F.KDYN, prod))
    nd_ = z3.Sum([z3.If(x == F.KDYN, 1, 0) for x in st] or [z3.IntVal(0)])
    cs.append(z3.Or(nd_ == 0, z3.And(nd_ == 1, *([z3.BoolVal(False)] if n == 2 else [z3.Not(ds[2] == 1)] if n == 3 else []))))   # 1 个符号步长时的例外同 _canon_id
    return z3.And(*cs)
def _mtranspose(S, R):
    a = _CUR_ATTRS[0]
    if 'permutation' not in a: raise Untranslated(('attr', 'permutation'))
    m = _re.fullmatch(r'\s*affine_map<\(([^)]*)\)\s*->\s*\(([^)]*)\)>\s*', a['permutation'])
    if not m: raise Untranslated(('attr', 'permutation'))
    ds = [x.strip() for x in m.group(1).split(',') if x.strip()]; res = [x.strip() for x in m.group(2).split(',') if x.strip()]
    n = len(ds)
    if not (sorted(res) == sorted(ds)): return z3.BoolVal(False)          # isPermutation
    if n > RMAX: raise Untranslated(('rank>W', n))
    p = [ds.index(x) for x in res]; s, r = S[0], R[0]
    ok, st, off = _so(s)
    Id = [DIMS[p[i]](s) for i in range(n)]; Is = [st[p[i]] for i in range(n)]
    okr, rs, ro = _so(r)
    I_id = _canon_list(Id, Is, off)
    r_id = _canon_id(r)
    nd = lambda xs, o: z3.Sum([z3.If(x == F.KDYN, 1, 0) for x in xs] or [z3.IntVal(0)]) + z3.If(o == F.KDYN, 1, 0)
    # 非规范时二者都化为单结果 affine_map：步长/偏移/符号数相同且符号编号方案一致（strided 属性：偏移符号在前；lx=0 规范文本：偏移符号在后 ⇒ 仅偏移非 ? 时一致；驻留文本按不等计）
    scheme = z3.Or(Ty.lk(r) == 1, z3.And(Ty.lk(r) == 2, Ty.lx(r) == 0, Ty.lso(r) == 1, ro != F.KDYN))
    same_map = z3.And(okr, scheme, ro == off, Ty.ls(r) == nd(Is, off), *[rs[i] == Is[i] for i in range(n)])
    return z3.And(ok, rk(s) == n, isM(r), rk(r) == n, el(r) == el(s), Ty.ms(r) == Ty.ms(s),
                  *[DIMS[i](r) == Id[i] for i in range(n)],
                  z3.If(I_id, r_id, z3.And(z3.Not(r_id), same_map)))
DECLRULE['memref.transpose'] = _mtranspose
OPDOC['memref.transpose'] = 'permutation 为 n 维排列 ∧ rank($0) = n ∧ strided($0) ∧ $1 与 memref<perm(dims($0)), elt, strided<perm(strides($0)), offset($0)>, space> 规范化后相同'
OPRULE['memref.transpose'] = _mtranspose

# ── memref.dma_start / dma_wait（DmaStartOp::verify：操作数表按各 memref 的秩切分；个数由图给定 ⇒ 枚举具体切分）──
def _dma_start(O_):
    n = len(O_); alts = []
    isidx = lambda ts: z3.And(*[t == Ty.Idx for t in ts]) if ts else z3.BoolVal(True)
    if n < 4: return z3.BoolVal(False)
    for a in range(0, n - 3):
        for b in range(0, n - 3 - a):
            for c in range(0, n - 3 - a - b):
                tot = a + b + c + 4
                if n not in (tot, tot + 2): continue
                src, dst, num, tag = O_[0], O_[a + 1], O_[a + b + 2], O_[a + b + 3]
                cs = [isM(src), rk(src) == a, isidx(O_[1:a + 1]), isM(dst), rk(dst) == b, isidx(O_[a + 2:a + b + 2]),
                      num == Ty.Idx, isM(tag), rk(tag) == c, isidx(O_[a + b + 4:a + b + 4 + c])]
                if n == tot + 2: cs.append(isidx(O_[tot:]))
                alts.append(z3.And(*cs))
    return z3.Or(*alts) if alts else z3.BoolVal(False)
OPRULE.update({'memref.dma_start': _dma_start, 'memref.dma_wait': lambda T, I, N: rk(T[0]) == len(I)})
OPDOC.update({'memref.dma_start': '操作数 = [src:memref, idx×rank(src), dst:memref, idx×rank(dst), n:index, tag:memref, idx×rank(tag), (stride, perStride: index)?]',
              'memref.dma_wait': 'rank($0) = #$1'})

# ── memref.collapse_shape / expand_shape（verifyCollapsedShape、computeCollapsedLayoutMap、computeExpandedType 照 C++；分组为图给定，秩随之具体）──
def _smul(a, b): return z3.If(z3.Or(a == 0, b == 0), 0, z3.If(z3.Or(a == F.KDYN, b == F.KDYN), F.KDYN, a * b))   # SaturatedInteger 乘法：0 吸收优先，其次 ? 吸收（12-12 差分修正）
def _dsat(d): return z3.If(d == -1, F.KDYN, d)     # 维的 ?（−1）→ SaturatedInteger::wrap(kDynamic)
def _dynd(d): return d == -1
def _vcollapsed(Cd, Ed, grp, allow_multi=True):
    """verifyCollapsedShape(collapsed, expanded)：Cd/Ed 为具体长度的维表（z3 项）。"""
    if len(Cd) != len(grp): return z3.BoolVal(False)
    nxt = 0; cs = []
    for k, g in enumerate(grp):
        for e in g:
            if e != nxt or e >= len(Ed): return z3.BoolVal(False)
            nxt += 1
        dyn = z3.Or(*[_dynd(Ed[e]) for e in g]) if g else z3.BoolVal(False)
        prod = z3.IntVal(1)
        for e in g: prod = prod * Ed[e]
        cs += [_dynd(Cd[k]) == dyn, z3.Implies(z3.Not(dyn), prod == Cd[k])]
    if not Cd: cs += [d == 1 for d in Ed]
    elif nxt != len(Ed): return z3.BoolVal(False)
    return z3.And(*cs)
def _strided_eq(r, st, off):   # r 的布局 = strided<st, offset: off>（StridedLayoutAttr，非恒等）
    return z3.And(Ty.lk(r) == 1, Ty.off(r) == off, *[F.STR[i](r) == st[i] for i in range(len(st))])
def _unit_all(t): return z3.And(*[z3.Implies(i < rk(t), DIMS[i](t) == 1) for i in range(RMAX)])
def _rank0_layout(s, r):   # 折叠到 / 由 0 维：恒等 ↔ 恒等；strided 源 ⇒ strided<[], offset: off>（0 维侧）
    ok, st, off = _so(s)
    return z3.If(_isid_src(s), _is_id(r), z3.And(ok, Ty.lk(r) == 1, Ty.off(r) == off))
def _mcollapse(S, R):
    grp = _reassoc(); s, r = S[0], R[0]; n = sum(len(g) for g in grp); k = len(grp)
    if not grp:                                  # 12-12 差分：空分组 = 全部单位维折叠为 0 维，源秩任意
        return z3.And(isM(s), isM(r), rk(s) >= 0, rk(r) == 0, _unit_all(s), el(r) == el(s), Ty.ms(r) == Ty.ms(s), _rank0_layout(s, r))
    if n > RMAX or k > RMAX: raise Untranslated(('rank>W', n))
    Sd = [DIMS[i](s) for i in range(n)]; Rd = [DIMS[i](r) for i in range(k)]
    ok, st, off = _so(s)
    # computeCollapsedLayoutMap
    rs = []; fail = []
    for g in grp:
        # 去掉尾部大小为 1 的维（至少留一个），取末维步长；末维动态且组长 > 1 ⇒ ?
        alts = None
        for m in range(len(g), 0, -1):    # m = 保留长度
            ref = g[:m]; last = ref[-1]
            cond = z3.And(*[Sd[x] == 1 for x in g[m:]], z3.Or(m == 1, Sd[last] != 1)) if m < len(g) or m > 1 else z3.BoolVal(True)
            if m == len(g): cond = z3.Or(m == 1, Sd[last] != 1)
            val = z3.If(z3.Or(z3.Not(_dynd(Sd[last])), m == 1), st[last], F.KDYN)
            alts = val if alts is None else z3.If(cond, val, alts)
            if m == len(g): first = (cond, val)
        rs.append(alts)
    ri = len(rs) - 1
    for gi in range(len(grp) - 1, -1, -1):
        g = grp[gi]; stride = rs[ri]; ri -= 1
        for idx in reversed(g[1:]):
            stride = _smul(stride, _dsat(Sd[idx]))
            fail.append(z3.And(Sd[idx - 1] != 1, stride != F.KDYN, st[idx - 1] != F.KDYN, stride != st[idx - 1]))
    layout_ok = z3.Or(_isid_src(s), z3.And(ok, z3.Not(z3.Or(*fail)) if fail else z3.BoolVal(True)))
    exp_layout = z3.If(_isid_src(s), _is_id(r), _strided_eq(r, rs, off))
    return z3.And(isM(s), isM(r), rk(s) == n, rk(r) == k, rk(s) >= rk(r), _vcollapsed(Rd, Sd, grp),
                  layout_ok, el(r) == el(s), Ty.ms(r) == Ty.ms(s), exp_layout)
def _mexpand(S, Os, R):
    grp = _reassoc(); sos, = _need_attrs(['static_output_shape']); s, r = S[0], R[0]
    k = len(grp); n = sum(len(g) for g in grp)
    if not grp:                                  # 12-12 差分：0 维展开为全单位维（秩 = |static_output_shape|），strided 源 ⇒ 步长全 1
        m = len(sos)
        if m > RMAX: raise Untranslated(('rank>W', m))
        ok, st, off = _so(s)
        lay = z3.If(_isid_src(s), _is_id(r), z3.And(ok, _strided_eq(r, [1] * m, off)))
        return z3.And(isM(s), isM(r), rk(s) == 0, rk(r) == m, _unit_all(r), el(r) == el(s), Ty.ms(r) == Ty.ms(s), lay,
                      z3.BoolVal(all(x == 1 for x in sos) and not Os))
    if n > RMAX or k > RMAX: raise Untranslated(('rank>W', n))
    Sd = [DIMS[i](s) for i in range(k)]; Rd = [DIMS[i](r) for i in range(n)]
    ok, st, off = _so(s)
    # computeExpandedLayoutMap：自后向前，每组内步长依次乘以结果维
    rev = []; si = n - 1
    for gi in range(k - 1, -1, -1):
        cur = st[gi]
        for _ in grp[gi]:
            rev.append(cur); cur = _smul(cur, _dsat(Rd[si])); si -= 1
    rst = list(reversed(rev))
    exp_layout = z3.If(_isid_src(s), _is_id(r), z3.And(ok, _strided_eq(r, rst, off)))
    D = NF.DYN
    return z3.And(isM(s), isM(r), rk(s) == k, rk(r) == n, rk(s) <= rk(r), _vcollapsed(Sd, Rd, grp),
                  el(r) == el(s), Ty.ms(r) == Ty.ms(s), exp_layout,
                  z3.BoolVal(len(sos) == n and sum(x == D for x in sos) == len(Os)),
                  *[z3.Or(_dynd(Rd[i]), Rd[i] == (sos[i] if sos[i] != D else -2)) for i in range(min(n, len(sos)))])
OPRULE.update({'memref.collapse_shape': _mcollapse, 'memref.expand_shape': _mexpand})
OPDOC.update({'memref.collapse_shape': 'rank($0) = |∪组| ≥ rank($1) = #组 ∧ 组连续 ∧ 折叠维 = 组积（组内有 ? 则 ?）∧ $1 = memref<…, elt($0), space($0), layout = identity($0) ? identity : collapsedStrided($0, 组)>（不可折叠非连续维）',
              'memref.expand_shape': 'rank($0) = #组 ≤ rank($2) = |static_output_shape| ∧ 组积关系同 collapse ∧ $2 布局 = identity($0) ? identity : expandedStrided($0) ∧ #$1 = static_output_shape 中 ? 个数 ∧ 静态维与之相符'})

# ── memref.subview（SubViewOp::verify + OffsetSizeAndStrideOpInterface；静态 offsets/sizes/strides 为图给定 ⇒ 源秩 k 具体）──
def _sadd(a, b): return z3.If(z3.Or(a == F.KDYN, b == F.KDYN), F.KDYN, a + b)
def _rrmask_paths(E, Rd, rr):
    """computeRankReductionMask(E 具体, Rd 符号, 结果秩 rr 具体)：贪心匹配的各路径 → [(条件, 丢弃集)]。"""
    out = []
    def go(i, ri, cond, dropped):
        if i == len(E):
            if ri == rr: out.append((z3.And(*cond) if cond else z3.BoolVal(True), dropped))
            return
        e = E[i]
        if ri < rr:
            eq = Rd[ri] == e
            go(i + 1, ri + 1, cond + [eq], dropped)
            if e == 1: go(i + 1, ri, cond + [z3.Not(eq)], dropped + [i])
        elif e == 1: go(i + 1, ri, cond, dropped + [i])
    go(0, 0, [], []); return out
def _msubview(S, Oo, Zo, To, R):
    o, z, t = _need_attrs(['static_offsets', 'static_sizes', 'static_strides']); D = NF.DYN; s, r = S[0], R[0]; k = len(z)
    if k > RMAX: raise Untranslated(('rank>W', k))
    KD = F.KDYN; cv = lambda x: KD if x == D else x
    if not (len(o) == len(t) == k): return z3.BoolVal(False)
    iface = z3.BoolVal(sum(x == D for x in o) == len(Oo) and sum(x == D for x in z) == len(Zo) and sum(x == D for x in t) == len(To))
    ok, st, off = _so(s)
    E = [-1 if x == D else x for x in z]                              # 期望形状（? 记 −1）
    est = [_smul(st[i], cv(t[i])) for i in range(k)]
    eoff = off
    for i in range(k): eoff = _sadd(eoff, _smul(cv(o[i]), st[i]))
    okr, rs, ro = _so(r)
    alts = []
    for rr in range(0, k + 1):
        Rd = [DIMS[i](r) for i in range(rr)]
        paths = _rrmask_paths(E, Rd, rr)
        if not paths: continue
        shape_ok = z3.Or(*[c for c, _ in paths])
        # computeMemRefRankReductionMask
        unit = [x == 1 for x in z]
        if rr == k: drop = [z3.BoolVal(False)] * k; fail = z3.BoolVal(False)
        elif sum(unit) + rr == k: drop = [z3.BoolVal(u) for u in unit]; fail = z3.BoolVal(False)
        else:
            cnt = lambda x, xs: z3.Sum([z3.If(y == x, 1, 0) for y in xs] or [z3.IntVal(0)])
            dec = {}; drop = []; fails = []
            for i in range(k):
                if not unit[i]: drop.append(z3.BoolVal(False)); continue
                cur = cnt(est[i], est) - z3.Sum([z3.If(z3.And(dec[j], est[j] == est[i]), 1, 0) for j in dec] or [z3.IntVal(0)])
                cand = cnt(est[i], rs[:rr])
                dec[i] = cur > cand; drop.append(dec[i]); fails.append(cur < cand)
            fail = z3.Or(z3.Not(okr), *fails)
        nd = z3.Sum([z3.If(d, 1, 0) for d in drop] or [z3.IntVal(0)])
        # haveCompatibleStrides：保留维 i 对应结果第 j = i − #(之前丢弃) 维
        strides_ok = []
        for i in range(k):
            j = z3.Sum([z3.If(drop[l], 0, 1) for l in range(i)] or [z3.IntVal(0)])
            rsj = rs[rr - 1] if rr else z3.IntVal(0)
            for jj in range(rr - 2, -1, -1): rsj = z3.If(j == jj, rs[jj], rsj)
            strides_ok.append(z3.Implies(z3.Not(drop[i]), z3.And(j < rr, rsj == est[i])))
        alts.append(z3.And(rk(r) == rr, shape_ok, z3.Not(fail), nd == k - rr, okr, *strides_ok))
    inb = []
    for i in range(k):
        if o[i] == D: continue
        di = DIMS[i](s)
        last = None if z[i] == D or t[i] == D else o[i] + (z[i] - 1) * t[i]
        inb.append(z3.Implies(di != -1, z3.And(o[i] < di, *( [last < di] if last is not None else []))))
    return z3.And(iface, isM(s), rk(s) == k, isM(r), Ty.ms(s) == Ty.ms(r), ok, el(r) == el(s),
                  okr, ro == eoff, z3.Or(*alts) if alts else z3.BoolVal(False), *inb)
OPRULE['memref.subview'] = _msubview; DECLRULE['memref.subview'] = _msubview
OPDOC['memref.subview'] = ('#$1,#$2,#$3 = 静态表中 ? 个数 ∧ rank($0) = k ∧ strided($0) ∧ space、elt 同 ∧ $4 为 memref<sizes, strided<strides($0)·static_strides, '
                           'offset($0)+Σoff·stride>> 的降秩形式（贪心去 1 维、步长按出现次数归属、保留维步长相同、偏移相同）∧ 静态切片不越界')

# ── scf 区域 op（nfrules 的 _scf_* 同一归类，z3 版）：区域结构（块数、各块参数个数、终结子名与操作数个数）由图给定；
#    块参数类型、终结子操作数类型是 Φ 的额外端口（复合图中即体内的值）。REGS = [[{'args': [Ty], 'last': op 名, 'term': [Ty]}]]。
_RBT = ('scf.yield', 'scf.condition')
def _seq_eq(*ls):
    if len({len(l) for l in ls}) != 1: return z3.BoolVal(False)
    return z3.And(*[a == b for l in ls[1:] for a, b in zip(ls[0], l)])
def _regs():
    r = _CUR_REGS[0]
    if r is None: raise Untranslated(('regions',))
    return r
def _g_scf_for(f):
    def r(LB, I, R):
        regs = _regs()
        if len(regs) != 1 or len(regs[0]) != 1: return z3.BoolVal(False)
        b = regs[0][0]; a = b['args']
        if not a or len(LB) != 1 or b['last'] != 'scf.yield': return z3.BoolVal(False)
        return z3.And(a[0] == LB[0], _seq_eq(list(I), list(R), a[1:], b['term']))
    return r
def _g_scf_if(f):
    def r(R):
        regs = _regs()
        if len(regs) != 2: return z3.BoolVal(False)
        th, el_ = regs
        if not th or th[0]['last'] != 'scf.yield' or (R and not el_): return z3.BoolVal(False)
        cs = [_seq_eq(th[0]['term'], list(R))]
        for reg in regs:
            for b in reg:
                if b['last'] in _RBT: cs.append(_seq_eq(b['term'], list(R)))
        return z3.And(*cs)
    return r
def _g_scf_while(f):
    def r(I, R):
        regs = _regs()
        if len(regs) != 2 or len(regs[0]) != 1 or len(regs[1]) != 1: return z3.BoolVal(False)
        bb, ab = regs[0][0], regs[1][0]
        if bb['last'] != 'scf.condition' or ab['last'] != 'scf.yield' or not bb['term']: return z3.BoolVal(False)
        C = bb['term'][1:]
        return z3.And(_seq_eq(list(I), bb['args']), _seq_eq(C, list(R), ab['args']), _seq_eq(ab['term'], bb['args']))
    return r
def _g_scf_exec(f):
    def r(R):
        regs = _regs()
        if len(regs) != 1 or not regs[0] or regs[0][0]['args']: return z3.BoolVal(False)
        return z3.And(*[_seq_eq(b['term'], list(R)) for b in regs[0] if b['last'] in _RBT])
    return r
def _g_scf_switch(f):
    def r(R):
        regs = _regs(); cs = _need_attrs(['cases'])[0]
        if len(cs) != len(regs) - 1 or len(set(cs)) != len(cs): return z3.BoolVal(False)
        out = []
        for reg in regs:
            if not reg or reg[0]['last'] != 'scf.yield': return z3.BoolVal(False)
            out.append(_seq_eq(reg[0]['term'], list(R)))
        return z3.And(*out)
    return r
_NFG.update({'_scf_for': _g_scf_for, '_scf_if': _g_scf_if, '_scf_while': _g_scf_while, '_scf_exec': _g_scf_exec, '_scf_switch': _g_scf_switch})
# scf.parallel（ParallelOp::verify）、scf.reduce（ReduceOp::verifyRegions）、scf.reduce.return（ReduceReturnOp::verify，在外层 reduce 的区域规则中表达）
def _scf_parallel(LB, UB, St, Ini, R):
    regs = _regs()
    if len(regs) != 1 or len(regs[0]) != 1 or not St: return z3.BoolVal(False)
    b = regs[0][0]
    if len(b['args']) != len(St) or b['last'] != 'scf.reduce' or len(R) != len(Ini): return z3.BoolVal(False)
    return z3.And(*[isIdx(a) for a in b['args']], _seq_eq(b['term'], list(R)))
def _scf_reduce(Ops):
    regs = _regs()
    if len(regs) != len(Ops): return z3.BoolVal(False)
    cs = []
    for t, reg in zip(Ops, regs):
        if len(reg) != 1: return z3.BoolVal(False)
        b = reg[0]
        if len(b['args']) != 2 or b['last'] != 'scf.reduce.return' or len(b['term']) != 1: return z3.BoolVal(False)
        cs += [b['args'][0] == t, b['args'][1] == t, b['term'][0] == b['args'][0]]
    return z3.And(*cs)
for _k, _f in (('scf.parallel', _scf_parallel), ('scf.reduce', _scf_reduce), ('scf.reduce.return', lambda *G: z3.BoolVal(True))):
    OPRULE[_k] = _f; DECLRULE[_k] = _f
OPDOC.update({'scf.parallel': '#step ≥ 1 ∧ body.iv… = #step 个 index ∧ 终结子为 scf.reduce ∧ body.red… ≡ results ∧ #initVals = #results（MLIR 不比较 #lowerBound、#upperBound 与 #step；常量 step > 0 为值约束，不入类型词汇）',
              'scf.reduce': '区域个数 = #operands ∧ 第 i 区域单块、red.lhs = red.rhs = operands[i] ∧ 以 scf.reduce.return 结尾且 red.ret = red.lhs',
              'scf.reduce.return': '（操作数 = 所在 reduce 块参数类型，由 scf.reduce 的区域规则表达）'})
# scf.forall（ForallOp::verify）、scf.forall.in_parallel、tensor.parallel_insert_slice（ParallelInsertSliceOp::verify = verifyInsertSliceOp + 越界）
def _toplev(x):
    x = x.strip()
    if x.startswith('[') and x.endswith(']'): x = x[1:-1]
    d, n, cur = 0, 0, ''
    for ch in x:
        if ch in '<([{': d += 1
        if ch in '>)]}': d -= 1
        if ch == ',' and d == 0: n += 1; cur = ''
        else: cur += ch
    return n + (1 if cur.strip() else 0)
def _scf_forall(DL, DU, DS, Outs, R):
    lb, ub, st = _need_attrs(['staticLowerBound', 'staticUpperBound', 'staticStep']); D = NF.DYN; n = len(lb)
    if len(ub) != n or len(st) != n or (lb.count(D), ub.count(D), st.count(D)) != (len(DL), len(DU), len(DS)): return z3.BoolVal(False)
    mp = _CUR_ATTRS[0].get('mapping')
    if mp and _toplev(mp) and _toplev(mp) != n: return z3.BoolVal(False)
    regs = _regs()
    if len(R) != len(Outs) or len(regs) != 1 or len(regs[0]) != 1: return z3.BoolVal(False)
    b = regs[0][0]
    if len(b['args']) != n + len(Outs) or b['last'] != 'scf.forall.in_parallel': return z3.BoolVal(False)
    return z3.And(*[isIdx(a) for a in b['args'][:n]], _seq_eq(b['args'][n:], list(Outs)))
def _ppis(Src, Dd, O_, Z, T):
    if len(Dd) != 1: return z3.BoolVal(False)
    return _g_insert_slice(None)(Src, Dd, O_, Z, T, [Dd[0]])
for _k, _f in (('scf.forall', _scf_forall), ('scf.forall.in_parallel', lambda *G: z3.BoolVal(True)), ('tensor.parallel_insert_slice', _ppis)):
    OPRULE[_k] = _f; DECLRULE[_k] = _f
OPDOC.update({'scf.forall': '#dynamicLowerBound、#dynamicUpperBound、#dynamicStep 各 = 对应静态表中 kDynamic 个数 ∧ 三个静态表等长（= 循环维数 n）∧ mapping 为空或 n 项 ∧ #results = #outputs ∧ (body.iv…, body.out…) = (n 个 index, outputs) ∧ 终结子为 scf.forall.in_parallel',
              'scf.forall.in_parallel': '（体内仅 ParallelCombiningOpInterface op，其 dest 须为外层 forall 的输出块参数：图结构约束，非类型约束）',
              'tensor.parallel_insert_slice': '同 tensor.insert_slice 的 verifyInsertSliceOp 与越界判定（无结果；dest 即被更新者）'})
# memref 区域 / 符号 op：generic_atomic_rmw（+ atomic_yield，在外层区域规则中表达）、alloca_scope（RegionBranch）、global（属性闭式判定）、get_global（符号引用）
def _m_gatomic(Mm, Ix, R):
    regs = _regs()
    if len(regs) != 1 or len(regs[0]) != 1: return z3.BoolVal(False)
    b = regs[0][0]
    if len(b['args']) != 1 or b['last'] != 'memref.atomic_yield' or len(b['term']) != 1: return z3.BoolVal(False)
    return z3.And(b['args'][0] == R[0], b['term'][0] == R[0])
def _m_ascope(R):
    regs = _regs()
    if len(regs) != 1 or not regs[0] or regs[0][0]['args']: return z3.BoolVal(False)
    return z3.And(*[_seq_eq(b['term'], list(R)) for b in regs[0] if b['last'] == 'memref.alloca_scope.return'])
def _m_global(*G):
    import typesig as TS
    t = F.conc(TS.parse(_attr('type').strip()))
    cs = [isSh(t), sk(t) == 1, rk(t) >= 0, _static(t)]
    iv = (_CUR_ATTRS[0].get('initial_value') or '').strip()
    if iv and iv != 'unit':
        it = _attr_type(iv); cs += [isT(it), el(it) == el(t), rk(it) == rk(t), *[z3.Implies(i < rk(t), DIMS[i](it) == DIMS[i](t)) for i in range(RMAX)]]
    return z3.And(*cs)
def _m_getglobal(R):
    a = _CUR_ATTRS[0]
    if 'global_type' not in a: raise Untranslated(('attr', 'global_type（被引用 memref.global 的 type，经符号引用取得）'))
    import typesig as TS
    return R[0] == F.conc(TS.parse(a['global_type'].strip()))
for _k, _f in (('memref.generic_atomic_rmw', _m_gatomic), ('memref.atomic_yield', lambda *G: z3.BoolVal(True)), ('memref.alloca_scope', _m_ascope), ('memref.global', _m_global)):
    OPRULE[_k] = _f; DECLRULE[_k] = _f
EXTRARULE['memref.get_global'] = _m_getglobal
OPDOC.update({'memref.generic_atomic_rmw': '单区域单块、一个块参数 = result ∧ 以 memref.atomic_yield 结尾且其操作数 = result（体内 op 无副作用：op 性质，非类型约束）',
              'memref.atomic_yield': '（操作数 = 外层 generic_atomic_rmw 的 result，由其区域规则表达）',
              'memref.alloca_scope': '入口块无参数 ∧ 各 alloca_scope.return 操作数 ≡ results',
              'memref.global': 'type 为静态形状 memref ∧ initial_value 为 elements 时其类型元素、形状与 type 相同（属性由图给定，闭式判定）',
              'memref.get_global': 'result = 被引用 memref.global 的 type（global_type 由图给定）'})
SCFDOC = {
    '_scf_for': 'body 块参数 = (body.iv, body.iter…) ∧ body.iv = lowerBound ∧ initArgs ≡ results ≡ body.iter… ≡ body.yield…（≡：个数同、逐个相等；x… 指该区域端口组）∧ 终结子为 scf.yield',
    '_scf_if': 'then.yield… ≡ results ∧ else.yield… ≡ results ∧ (results 非空 ⇒ 有 else 区域) ∧ then 以 scf.yield 结尾',
    '_scf_while': 'inits ≡ before.arg… ≡ after.yield… ∧ before.cond0… ≡ results ≡ after.arg… ∧ before 以 scf.condition 结尾（before.cond 为其条件）',
    '_scf_exec': 'body 入口块无参数 ∧ body.yield… ≡ results',
    '_scf_switch': '#cases = case 区域个数 ∧ cases 互异 ∧ default.yield… ≡ results ∧ 各 caseK.yield… ≡ results',
}

# ── func：function_type / callee_type 为图给定（func.func 自身属性；func.call 为被调 func 的 function_type，经符号引用取得）──
def _fn_type(name):
    a = _attr(name).strip()
    m = _re.fullmatch(r'\((.*)\)\s*->\s*(.*)', a)
    if not m: raise Untranslated(('attr', name))
    def split(x):
        x = x.strip()
        if x.startswith('(') and x.endswith(')'): x = x[1:-1]
        out, d, cur = [], 0, ''
        for ch in x:
            if ch in '<([{': d += 1
            if ch in '>)]}': d -= 1
            if ch == ',' and d == 0: out.append(cur.strip()); cur = ''
            else: cur += ch
        if cur.strip(): out.append(cur.strip())
        return [F.conc(TS.parse(t)) for t in out]
    return split(m.group(1)), split(m.group(2))
def _func_func(*G):
    ins, outs = _fn_type('function_type'); regs = _regs()
    if len(regs) != 1: return z3.BoolVal(False)
    if not regs[0]: return z3.BoolVal(True)                     # 外部声明：无函数体
    cs = [_seq_eq(regs[0][0]['args'], ins)]
    cs += [_seq_eq(b['term'], outs) for b in regs[0] if b['last'] == 'func.return']
    return z3.And(*cs)
def _func_call(Ops, R):
    ins, outs = _fn_type('callee_type')
    return z3.And(_seq_eq(list(Ops), ins), _seq_eq(list(R), outs))
OPRULE.update({'func.func': _func_func, 'func.return': lambda *G: z3.BoolVal(True)})
DECLRULE.update({'func.func': _func_func, 'func.return': lambda *G: z3.BoolVal(True)})
EXTRARULE['func.call'] = _func_call
OPDOC.update({'func.func': '入口块参数 ≡ inputs(function_type) ∧ 各 func.return 操作数 ≡ results(function_type)',
              'func.return': '（操作数 ≡ 外层 func 的 results，由 func.func 的区域规则表达）',
              'func.call': 'operands ≡ inputs(callee_type) ∧ results ≡ results(callee_type)（callee_type = 被调 func 的 function_type）'})

def _fn_cols(c, xs, n_attr, C):
    if len(xs) > RMAX: raise Untranslated(('arity>W', len(xs)))
    return z3.And(n_attr(c) == len(xs), *[C[k](c) == x for k, x in enumerate(xs)])
def _func_constant(R):   # ConstantOp::verifySymbolUses：结果类型 = 被引用 func 的 function_type（由图给定）
    a = _CUR_ATTRS[0]
    if 'function_type' not in a: raise Untranslated(('attr', 'function_type（被引用 func 的 function_type，经符号引用取得）'))
    return R[0] == F.conc(TS_parse(a['function_type'].strip()))
def TS_parse(x):
    import typesig as TS; return TS.parse(x)
def _call_indirect(Cl, Ops, R):   # TypesMatchWith：operands ≡ inputs(callee)、results ≡ results(callee)
    c = Cl[0]
    return z3.And(Ty.is_Fn(c), _fn_cols(c, list(Ops), Ty.ni, F.FI), _fn_cols(c, list(R), Ty.no, F.FO))
EXTRARULE['func.constant'] = _func_constant
XATOM['func.call_indirect'] = _call_indirect
OPDOC.update({'func.constant': '$0 = function_type（被引用 func 的函数类型，图给定）',
              'func.call_indirect': 'FunctionType($0) ∧ $1 ≡ inputs($0) ∧ $2 ≡ results($0)'})

# ── tensor.generate / tensor.pad（verify + verifyRegions；区域结构由图给定）──
def _body1():
    regs = _regs()
    if len(regs) != 1 or not regs[0] or regs[0][0]['last'] != 'tensor.yield' or len(regs[0][0]['term']) != 1: return None
    return regs[0][0]
def _tgenerate(Ds, R):
    b = _body1(); r = R[0]
    if b is None: return z3.BoolVal(False)
    return z3.And(_numdyn(r) == len(Ds), *[a == Ty.Idx for a in b['args']], rk(r) == len(b['args']), b['term'][0] == el(r))
def _tpad(S, Lo, Hi, R):
    lo, hi = _need_attrs(['static_low', 'static_high']); D = NF.DYN; s, r = S[0], R[0]; b = _body1()
    if b is None: return z3.BoolVal(False)
    n = len(lo)
    if n > RMAX: raise Untranslated(('rank>W', n))
    cs = [z3.BoolVal(len(hi) == n), rk(s) == n, rk(r) == n, *[a == Ty.Idx for a in b['args']], z3.BoolVal(len(b['args']) == n) if True else None,
          b['term'][0] == el(r)]
    for i in range(n):
        dyn = z3.Or(DIMS[i](s) == -1, z3.BoolVal(lo[i] == D or hi[i] == D))
        exp = z3.If(dyn, -1, DIMS[i](s) + (0 if lo[i] == D else lo[i]) + (0 if hi[i] == D else hi[i]))
        cs.append(z3.Or(DIMS[i](r) == exp, exp == -1))
    return z3.And(*cs)
OPRULE.update({'tensor.generate': _tgenerate, 'tensor.pad': _tpad})
DECLRULE.update({'tensor.generate': _tgenerate, 'tensor.pad': _tpad})
OPDOC.update({'tensor.generate': 'ndyn($1) = #$0 ∧ 块参数皆 index 且个数 = rank($1) ∧ yield = elt($1)',
              'tensor.pad': '|static_low| = |static_high| = rank($0) = rank($3) ∧ 块参数皆 index 且个数 = rank ∧ yield = elt($3) ∧ dim($3,i) = dim($0,i)+low_i+high_i（任一为 ? 则不限）'})
# 12-13：index / complex 方言的 C++ 校验（人工归类，来源注明 C++ 函数）
def _cx_bitcast(A, R):      # ComplexOps.cpp BitcastOp::verify：同型；否则恰一端 complex，另一端 int/float，位宽 = 2 × complex 元素位宽
    a, r = A[0], R[0]; ok = lambda t: z3.Or(isI(t), isF(t), isCx(t))
    return z3.Or(a == r, z3.And(ok(a), ok(r), isCx(a) != isCx(r),
                                z3.If(isCx(a), 2 * width(Ty.ci(a)) == width(r), 2 * width(Ty.ci(r)) == width(a))))
def _cx_const(R):           # ComplexOps.cpp ConstantOp::verify：value 为两项 FloatAttr/IntegerAttr 数组，两项类型 = 结果的元素类型
    import re, typesig as TS
    v = _CUR_ATTRS[0].get('value')
    if v is None: raise Untranslated(('attr', 'complex.constant 需 value 属性'))
    its = [x.strip() for x in v.strip().strip('[]').split(',')]
    if len(its) != 2: return z3.BoolVal(False)
    ts = [x.rsplit(':', 1)[1].strip() if ':' in x else ('i64' if re.fullmatch(r'[-+]?\d+|true|false', x) else 'f64') for x in its]    # 无类型后缀：整数默认 i64、浮点默认 f64（MLIR 解析默认）
    return z3.And(*[z3.And(isCx(R[0]), Ty.ci(R[0]) == F.conc(TS.parse(t))) for t in ts])
OPRULE.update({'index.casts': lambda A, R: isIdx(A[0]) != isIdx(R[0]),        # IndexOps.cpp CastSOp::areCastCompatible
               'index.castu': lambda A, R: isIdx(A[0]) != isIdx(R[0]),        # IndexOps.cpp CastUOp::areCastCompatible
               'complex.bitcast': _cx_bitcast, 'complex.constant': _cx_const})
OPDOC.update({'index.casts': '恰一端为 index', 'index.castu': '恰一端为 index',
              'complex.bitcast': '同型，或恰一端 complex<e> 且另一端 int/float 位宽 = 2·width(e)', 'complex.constant': 'value 两项的类型 = 结果元素类型'})
# 12-13：linalg 结构化 op（nfrules._linalg_iface / _dps / _body_rule 的符号化）。映射由图给定（indexing_maps 属性，或命名 op 的 opdsl yaml 默认映射），
# 故映射的形状（维数、结果、可逆性）为具体量；操作数类型为符号。来源：IndexingMapOpInterface::verifyImpl、verifyStructuredOpInterface、
# verifyDestinationStyleOpInterface、linalg verifyYield（LinalgOps.cpp）。
def _aff_z3(e, dv):
    """affine 表达式在符号循环下标 dv 上的 z3 值；除数须为正常量（否则未译）。"""
    if e[0] == 'lin':
        if any(k[0] != 'd' for k in e[1]): raise Untranslated(('affine', '求值时仍有符号'))
        return z3.Sum([z3.IntVal(e[2])] + [v * dv[k[1]] for k, v in e[1].items()])
    _, kind, a, b = e; x, y = _aff_z3(a, dv), _aff_z3(b, dv)
    if kind == '+': return x + y
    if kind == '*': return x * y
    if not (b[0] == 'lin' and not b[1] and b[2] > 0): raise Untranslated(('affine', f'{kind} 除数非正常量'))
    if kind == 'floordiv': return x / y                       # z3 整除对正除数即向下取整
    if kind == 'ceildiv': return -((-x) / y)
    return x % y
def _lin_shaped(t): return z3.Or(isT(t), isM(t))
def _lrank(t): return z3.If(_lin_shaped(t), rk(t), 0)       # LinalgOp getRank：vector 等非 tensor/memref 计 0
def _linalg_struct(ops, maps, nit, bb):
    """nfrules.structured_ok 的符号版：ops 为符号类型，maps 为 (维数, 符号数, 表达式表)，nit 为迭代器个数，bb 为块参数（None ⇒ 无区域）。"""
    import affine as AF
    tens, mems = [isT(t) for t in ops], [isM(t) for t in ops]
    cs = [z3.Or(z3.And(z3.Not(z3.Or(*mems)), z3.Or(*tens)), z3.And(z3.Not(z3.Or(*tens)), z3.Or(*mems)))] if ops else []
    if len(maps) != len(ops) or any(ns for _, ns, _ in maps): return z3.BoolVal(False)
    nd = max([m[0] for m in maps], default=0)
    if any(m[0] != nd for m in maps) or nd != nit: return z3.BoolVal(False)
    cs += [z3.Implies(_lin_shaped(t), rk(t) >= 0) for t in ops]                       # 无秩：getRank 断言，按拒绝
    cs += [_lrank(t) == len(es) for t, (_, _, es) in zip(ops, maps)]
    if any(len(es) >= RMAX for _, _, es in maps): raise Untranslated(('rank>W', max(len(es) for _, _, es in maps)))
    pos = [None] * nd
    for k, (_, _, es) in enumerate(maps):
        for j, e in enumerate(es):
            d = AF.is_dim(e)
            if d is not None and pos[d] is None: pos[d] = (k, j)
    if any(p is None for p in pos): return z3.BoolVal(False)                            # 不可逆
    rng = [DIMS[j](ops[k]) for k, j in pos]
    hi = [r - 1 for r in rng]; lo = [z3.IntVal(0)] * nd
    st = []
    for t, (_, _, es) in zip(ops, maps):
        for j, e in enumerate(es):
            s = DIMS[j](t); a, b = _aff_z3(e, lo), _aff_z3(e, hi)
            mx, mn = z3.If(a > b, a, b), z3.If(a < b, a, b)
            ok = z3.And(mn >= 0, (mx + 1 == s) if AF.is_dim(e) is not None else (mx + 1 <= s))
            st.append(z3.Or(s == -1, s == 0, ok))
    cs.append(z3.Implies(z3.And(*[r != -1 for r in rng]), z3.And(*st)))
    if bb is None or len(bb) != len(ops): return z3.BoolVal(False)
    cs += [a == z3.If(z3.Or(isM(t), z3.And(isT(t), rk(t) >= 0)), el(t), t) for t, a in zip(ops, bb)]
    return z3.And(*cs)
def _lin_maps():
    import affine as AF, nfrules as NR
    txt = _CUR_ATTRS[0].get('indexing_maps')
    if txt is None: raise Untranslated(('attr', 'linalg 需 indexing_maps'))
    try: return [AF.parse_map(x) for x in NR._split_maps(txt)]
    except AF.AffineError as e: raise Untranslated(('affine', str(e)))
def _lin_block():
    regs = _regs()
    if len(regs) != 1 or len(regs[0]) != 1: return None
    return regs[0][0]
def _g_linalg_iface(f):
    import re
    def r(I, O, *R):
        b = _lin_block()
        if _CUR_OP[0] != 'linalg.generic': raise Untranslated(('linalg', '命名 op 的映射（opdsl）尚未符号化'))
        nit = len(re.findall(r'(parallel|reduction)', _CUR_ATTRS[0].get('iterator_types') or ''))
        return _linalg_struct(list(I) + list(O), _lin_maps(), nit, None if b is None else b['args'])
    return r
def _g_dps(f):
    if getattr(f, '_noinit', False): return lambda *R: z3.And(*[z3.Not(isT(t)) for g in R for t in g])   # 无 init（getDpsInitsMutable 长度 0）
    def r(I, *R):
        res = [t for g in R for t in g]
        cs = [z3.Or(isT(t), isM(t)) for t in I]
        cs.append(z3.Sum([z3.If(isT(t), 1, 0) for t in res] + [z3.IntVal(0)]) == z3.Sum([z3.If(isT(t), 1, 0) for t in I] + [z3.IntVal(0)]))
        cs += [z3.Implies(isT(t), (res[i] == t) if i < len(res) else z3.BoolVal(False)) for i, t in enumerate(I)]
        return z3.And(*cs)
    return r
def _g_body_rule(f):
    def r(*G):
        if _implicit_region(_CUR_OP[0]): return z3.BoolVal(True)      # 构造器生成的体：yield 类型已在 _named_body 中约束
        b = _lin_block(); O = list(G[1]) if _CUR_OP[0] in ('linalg.generic', 'linalg.map', 'linalg.reduce') else None   # 组序：inputs, outputs, result_tensors
        if O is None: raise Untranslated(('linalg', '体规则仅译 generic/map/reduce'))
        if b is None or b['last'] != 'linalg.yield': return z3.BoolVal(False)
        if len(b['term']) != len(O): return z3.BoolVal(False)
        return z3.And(*[y == z3.If(z3.Or(isM(t), z3.And(isT(t), rk(t) >= 0)), el(t), t) for y, t in zip(b['term'], O)])
    return r
_NFG.update({'_linalg_iface': _g_linalg_iface, '_dps': _g_dps, '_body_rule': _g_body_rule})
_NFG['_yield_rules'] = lambda f: (lambda *G: z3.BoolVal(True))   # linalg.yield：父 op 结构（恰一区域、LinalgOp）由图给定；值个数与类型由父 op 的体规则（_g_body_rule）约束
# 12-13：opdsl yaml 命名 linalg op。区域由 op 自身的区域构造器生成（图中不可见）：块参数 = 各操作数的元素类型（自动满足），
# 体 = yaml 标量表达式按 RegionBuilderHelper（LinalgOps.cpp）的分派选出的原生 op；其可构造性与这些原生 op 的 Φ 即体的约束，
# yield 类型 = 输出元素类型（verifyYield）。分派表抄自 buildUnaryFn/buildBinaryFn/buildTernaryFn 与 convertScalarToDtype（Arith/Utils/Utils.cpp）。
_UNARY = {'exp': 'math.exp', 'log': 'math.log', 'abs': 'math.absf', 'ceil': 'math.ceil', 'floor': 'math.floor', 'negf': 'arith.negf',
          'reciprocal': 'arith.divf', 'round': 'math.round', 'sqrt': 'math.sqrt', 'rsqrt': 'math.rsqrt', 'square': 'arith.mulf', 'tanh': 'math.tanh', 'erf': 'math.erf'}
_BINARY = {   # fn → (complex, float, bool, int)；None = 构造器报错；'crash' = 断言（按拒绝）
    'add': ('complex.add', 'arith.addf', 'arith.ori', 'arith.addi'), 'sub': ('complex.sub', 'arith.subf', None, 'arith.subi'),
    'mul': ('complex.mul', 'arith.mulf', 'arith.andi', 'arith.muli'), 'div': ('complex.div', 'arith.divf', None, 'arith.divsi'),
    'div_unsigned': (None, None, None, 'arith.divui'),
    'max_signed': ('crash', 'arith.maximumf', 'arith.maxsi', 'arith.maxsi'), 'min_signed': ('crash', 'arith.minimumf', 'arith.minsi', 'arith.minsi'),
    'max_unsigned': ('crash', 'arith.maximumf', 'arith.maxui', 'arith.maxui'), 'min_unsigned': ('crash', 'arith.minimumf', 'arith.minui', 'arith.minui'),
    'powf': ('crash', 'math.powf', 'crash', 'crash')}
def _phi_nested(op, ins, outs):
    """在规则内部取原生 op 的 Φ（保存/恢复 phi_g 的全局状态）。"""
    import phisym as PS
    sv = (list(LAB), _CUR_ATTRS[0], _CUR_OP[0], _CUR_REGS[0], _CUR_G[0])
    try: return phi_g(op.split('.')[0], op, [[t] for t in ins], [[t] for t in outs], PS.U())[0]
    finally: LAB[:] = sv[0]; _CUR_ATTRS[0], _CUR_OP[0], _CUR_REGS[0], _CUR_G[0] = sv[1:]
def _bbty(t): return z3.If(z3.Or(isM(t), z3.And(isT(t), rk(t) >= 0)), el(t), t)
def _cast(to, a, uns):
    """convertScalarToDtype：返回 (结果类型项, 有效性)。无法转换时原样返回操作数（MLIR 只发警告）。"""
    P = _phi_nested; w = width
    toI = [(isF(a), P('arith.fptoui' if uns else 'arith.fptosi', [a], [to])), (isIdx(a), P('arith.index_cast', [a], [to])),
           (z3.And(isI(a), Ty.iw(to) > Ty.iw(a)), P('arith.extui' if uns else 'arith.extsi', [a], [to])),
           (z3.And(isI(a), Ty.iw(to) < Ty.iw(a)), P('arith.trunci', [a], [to]))]
    toF = [(isI(a), P('arith.uitofp' if uns else 'arith.sitofp', [a], [to])), (z3.And(isF(a), w(to) > w(a)), P('arith.extf', [a], [to])),
           (z3.And(isF(a), w(to) < w(a)), P('arith.truncf', [a], [to]))]
    ce = Ty.ci(to)
    def cx_from(x):     # complex.create(to, x, zero)
        return z3.And(isF(ce), P('complex.create', [x, ce], [to]))
    ca = Ty.ci(a)
    toC = [(z3.And(isCx(a), isF(ce), isF(ca)), z3.And(P('complex.re', [a], [ca]), P('complex.im', [a], [ca]),
                                                       z3.If(w(ce) < w(ca), P('arith.truncf', [ca], [ce]), P('arith.extf', [ca], [ce])), P('complex.create', [ce, ce], [to]))),
           (isF(a), z3.And(isF(ce), z3.If(w(a) < w(ce), P('arith.extf', [a], [ce]), z3.If(w(a) > w(ce), P('arith.truncf', [a], [ce]), a == ce)), cx_from(ce))),
           (isI(a), z3.And(isF(ce), P('arith.uitofp' if uns else 'arith.sitofp', [a], [ce]), cx_from(ce)))]
    def chain(br):
        conv = z3.Or(*[c for c, _ in br]); ok = z3.BoolVal(True)
        for c, v in reversed(br): ok = z3.If(c, v, ok)
        return conv, ok
    (ci, oi), (cf, of), (cc, oc) = chain(toI), chain(toF), chain(toC)
    conv = z3.Or(z3.And(isI(to), ci), z3.And(isF(to), cf), z3.And(isCx(to), cc))
    ok = z3.If(isI(to), oi, z3.If(isF(to), of, z3.If(isCx(to), oc, z3.BoolVal(True))))
    same = a == to
    return z3.If(same, a, z3.If(conv, to, a)), z3.Or(same, ok)
def _body_eval(e, env, tv, fnattr):
    """yaml 标量表达式 → (类型项, 有效性)。env：参数名 → 块参数类型；tv：类型变量 → 类型。"""
    if 'scalar_arg' in e: return env[e['scalar_arg']], z3.BoolVal(True)
    if 'scalar_const' in e:      # RegionBuilderHelper::constant：arith.constant，类型取自常量文本（"N : i64"）⇒ 固定类型
        import typesig as TS
        m = re.fullmatch(r'\s*\S+\s*:\s*(\w+)\s*', str(e['scalar_const']))
        if not m: raise Untranslated(('linalg-yaml', '标量常量', str(e['scalar_const'])[:30]))
        return F.conc(TS.parse(m.group(1))), z3.BoolVal(True)
    if 'scalar_index' in e:      # RegionBuilderHelper::index：linalg.index（index 类型；dim < 循环数为图层约束）
        import typesig as TS
        return F.conc(TS.parse('index')), z3.BoolVal(True)
    f = e['scalar_fn']; xs = [_body_eval(o, env, tv, fnattr) for o in f['operands']]
    ok = z3.And(*[v for _, v in xs]); a = [t for t, _ in xs]
    name = fnattr.get(f.get('attr_name'), f.get('fn_name'))
    if f['kind'] == 'type':
        r, v = _cast(tv[f['type_var']], a[0], name == 'cast_unsigned')
        if name not in ('cast_signed', 'cast_unsigned'): raise Untranslated(('linalg-yaml', name))
        return r, z3.And(ok, v)
    if f['kind'] == 'unary':
        op = _UNARY[name]; x = a[0]
        return x, z3.And(ok, isF(x), _phi_nested(op, [x, x] if name in ('reciprocal', 'square') else [x], [x]))
    if f['kind'] == 'binary':
        x, y = a; ac, af, ai = z3.And(isCx(x), isCx(y)), z3.And(isF(x), isF(y)), z3.And(isI(x), isI(y))
        ab = z3.And(ai, Ty.iw(x) == 1, Ty.iw(y) == 1)
        cx, fl, bo, it = _BINARY[name]
        g = lambda op: z3.BoolVal(False) if op in (None, 'crash') else _phi_nested(op, [x, y], [x])
        return x, z3.And(ok, z3.If(ac, g(cx), z3.If(af, g(fl), z3.If(ab, g(bo), z3.If(ai, g(it), z3.BoolVal(False))))))
    if f['kind'] == 'ternary':
        c, x, y = a
        return x, z3.And(ok, _phi_nested('arith.select', [c, x, y], [x]))
    raise Untranslated(('linalg-yaml', f['kind']))
def _named_body(so, I, O):
    args = [x for x in so['args'] if x['kind'] in ('input_tensor', 'output_tensor', 'scalar')]
    ops = list(I) + list(O)
    if len(args) != len(ops): return z3.BoolVal(False)
    env = {x['name']: _bbty(t) for x, t in zip(args, ops)}
    import typesig as TS     # mlir-linalg-ods-yaml-gen findTypeValue：类型变量名 I32/I64/F32/F64 是固定内建类型，不由参数绑定
    tv = {k: F.conc(TS.parse(k.lower())) for k in ('I32', 'I64', 'F32', 'F64')}
    for x, t in zip(args, ops): tv.setdefault(x.get('type_var'), _bbty(t))
    fnattr = {}
    for x in so['args']:
        if x['kind'].endswith('_fn_attr'):
            v = _CUR_ATTRS[0].get(x['name']); import re
            m = re.search(r'<\s*(\w+)\s*>', v) if v else None
            fnattr[x['name']] = m.group(1) if m else x['default_fn']
    cs = []
    for asg in so['assignments']:
        t, v = _body_eval(asg['value'], env, tv, fnattr); cs += [v, t == env[asg['arg']]]
    return z3.And(*cs)
def _rankpoly_struct(ops, O):
    """秩多态命名 op（映射为 () -> ()）：n = rank(outs[0])，每个操作数映射为空（秩 0）或 n 维恒等。"""
    if not O: return z3.BoolVal(False)
    n = _lrank(O[0])
    tens, mems = [isT(t) for t in ops], [isM(t) for t in ops]
    cs = [z3.Or(z3.And(z3.Not(z3.Or(*mems)), z3.Or(*tens)), z3.And(z3.Not(z3.Or(*tens)), z3.Or(*mems)))]
    cs += [z3.Implies(_lin_shaped(t), rk(t) >= 0) for t in ops] + [z3.Or(_lrank(t) == 0, _lrank(t) == n) for t in ops]
    def rng(k):
        e = z3.IntVal(-1)
        for t in reversed(ops): e = z3.If(_lrank(t) == n, DIMS[k](t), e)
        return e
    R = [rng(k) for k in range(RMAX)]
    allst = z3.And(*[z3.Implies(k < n, R[k] != -1) for k in range(RMAX)])
    st = [z3.Implies(z3.And(_lrank(t) == n, k < n), z3.Or(DIMS[k](t) == -1, DIMS[k](t) == 0, DIMS[k](t) == R[k])) for t in ops for k in range(RMAX)]
    return z3.And(*cs, z3.Implies(allst, z3.And(*st)))
def _named_iface(I, O):
    import nfrules as NR
    nm = _CUR_OP[0].split('.', 1)[1]; so = NR.linalg_yaml().get(nm); p = NR._yaml_provider(nm)
    if so is None or p is None: raise Untranslated(('linalg', f'{nm} 非 yaml 命名 op 或映射用到非属性符号'))
    prov, rankpoly, nops = p; ops = list(I) + list(O)
    if rankpoly: st = _rankpoly_struct(ops, list(O))
    else:
        try: maps, nit = prov([], dict(_CUR_ATTRS[0]))
        except NR.NFUnknown as e: raise Untranslated(('linalg-attr', str(e)))
        st = _linalg_struct(ops, maps, nit, [_bbty(t) for t in ops])      # 块参数由构造器按元素类型生成
    return z3.And(st, _named_body(so, I, O))
_LIN_IMPLICIT = set()
def _g_linalg_iface(f):
    import re
    def r(I, O, *R):
        if _CUR_OP[0] != 'linalg.generic': return _named_iface(I, O)
        b = _lin_block()
        nit = len(re.findall(r'(parallel|reduction)', _CUR_ATTRS[0].get('iterator_types') or ''))
        return _linalg_struct(list(I) + list(O), _lin_maps(), nit, None if b is None else b['args'])
    return r
_NFG['_linalg_iface'] = _g_linalg_iface
# yaml 命名 op 的 Contraction/ConvolutionOpInterface：只看映射与迭代器（由 yaml 与属性给定，具体量）与端口个数；
# 体形状（isContractionBody）见 _contr_body：按构造器体与 convertScalarToDtype 的 op 选择符号化（12-13 差分抓到 complex 目标的 complex.create 断链）。
def _g_yaml_iface(kind):
    def mk(f):
        def r(I, O, *R):
            import nfrules as NR
            nm = _CUR_OP[0].split('.', 1)[1]
            try: maps, iters = NR._yaml_maps(nm, I, O, dict(_CUR_ATTRS[0]))
            except NR.NFUnknown as e: raise Untranslated(('linalg-attr', str(e)))
            if kind == 'conv': return z3.BoolVal(NR.conv_ok(len(I), len(O), maps, iters))
            if not (len(I) == 2 and len(O) == 1 and 'reduction' in iters and all(NR._proj_perm(m) for m in maps)): return z3.BoolVal(False)
            return _contr_body(NR.linalg_yaml()[nm], I, O)
        return r
    return mk
def _contr_body(so, I, O):
    """isContractionBody（LinalgInterfaces.cpp detail::isContractionBody）对构造器体 C = add(C, mul(cast(A), cast(B)))：
    ⊗ 的两操作数须经一元 op 链回到块参数 0/1。convertScalarToDtype 转到 complex 用 complex.create（二元）⇒ 断链；
    其余转换（ext/trunc/itofp/fptoi/index_cast、同类型不转）为一元。故：目标元素为 complex 时输入元素须与之相同。体形状不符 ⇒ 未译。"""
    a = so.get('assignments') or []
    def is_arg(e, n): return e.get('scalar_arg') == n
    def strip(e):
        f = e.get('scalar_fn')
        return strip(f['operands'][0]) if f and f.get('kind') == 'type' else e
    ok = False
    if len(a) == 1:
        v = a[0]['value'].get('scalar_fn') or {}
        if v.get('kind') == 'binary' and v.get('fn_name') == 'add' and len(v['operands']) == 2:
            ops2 = [strip(x) for x in v['operands']]; out = a[0]['arg']
            m = next((x for x in ops2 if not is_arg(x, out)), None)
            ok = any(is_arg(x, out) for x in ops2) and m is not None and (m.get('scalar_fn') or {}).get('fn_name') == 'mul'
    if not ok: raise Untranslated(('linalg', 'contraction 体形状非 add(C, mul(A, B))'))
    U = _bbty(O[0])
    return z3.And(*[z3.Or(z3.Not(isCx(U)), _bbty(t) == U) for t in I])
_NFG.update({'_contr_iface0': _g_yaml_iface('contr'), '_contr_iface': _g_yaml_iface('contr'), '_conv_iface': _g_yaml_iface('conv')})
# LinalgInterfaces.cpp verifyFillInterface / isFillInterfaceImpl：恰 1 输入 1 init，输入非 tensor/memref（DestinationStyleOpInterface::isScalar）
OPRULE['linalg.fill'] = lambda I, O, R: z3.BoolVal(False) if len(I) != 1 or len(O) != 1 else z3.Not(z3.Or(isT(I[0]), isM(I[0])))
OPDOC['linalg.fill'] = '#$0 = #$1 = 1 ∧ $0 非 tensor/memref'
# 12-13：linalg.map / reduce / transpose / broadcast（nfrules._hand 系的符号版；C++ 校验人工归类，来源 LinalgOps.cpp MapOp/ReduceOp/TransposeOp/BroadcastOp::verify
# 与其 getIndexingMaps）。在这些校验成立时，各操作数维与循环范围逐一相等（精确相等，含 ?），故 verifyStructuredOpInterface 的静态范围检查自动成立，
# 只剩：纯 tensor/纯 buffer、有秩 tensor/memref、块参数 = 元素类型（map/reduce 区域可见；transpose/broadcast 构造器生成，体为 yield 输入 ⇒ 输入元素 = init 元素）。
def _shpd(t): return z3.And(_lin_shaped(t), rk(t) >= 0)
def _pure(ops):
    tens, mems = [isT(t) for t in ops], [isM(t) for t in ops]
    return z3.Or(z3.And(z3.Not(z3.Or(*mems)), z3.Or(*tens)), z3.And(z3.Not(z3.Or(*tens)), z3.Or(*mems)))
def _compl(D, n):
    """补集的前 n 个下标（D 具体）。"""
    out, i = [], 0
    while len(out) < n:
        if i not in D: out.append(i)
        i += 1
    return out
def _lin_attr_ints(name):
    return _need_attrs([name])[0]
def _g_hand(f):
    def r(*G):
        op = _CUR_OP[0]
        if op == 'linalg.map':
            I, Init, R = G; b = _lin_block()
            if len(Init) != 1 or b is None or len(b['args']) != len(I) + 1: return z3.BoolVal(False)
            ops = list(I) + list(Init); o = Init[0]
            return z3.And(_pure(ops), *[_shpd(t) for t in ops], *[dims_eq(t, o) for t in I], *[a == el(t) for a, t in zip(b['args'], ops)])
        if op == 'linalg.reduce':
            I, Ini, R = G; b = _lin_block()
            if not I or not Ini or b is None or len(b['args']) != len(I) + len(Ini): return z3.BoolVal(False)
            D = sorted(set(_lin_attr_ints('dimensions'))); s0, o0 = I[0], Ini[0]
            if any(d < 0 for d in D): return z3.BoolVal(False)
            if D and max(D) >= RMAX - 1: raise Untranslated(('rank>W', max(D)))
            ops = list(I) + list(Ini); C = _compl(set(D), RMAX)
            cs = [_pure(ops), *[_shpd(t) for t in ops], *[dims_eq(t, s0) for t in I[1:]], *[dims_eq(t, o0) for t in Ini[1:]],
                  *[d < rk(s0) for d in D], rk(o0) == rk(s0) - len(D)]
            cs += [z3.Implies(j < rk(o0), DIMS[j](o0) == _col(s0, C[j])) for j in range(RMAX)]
            cs += [a == el(t) for a, t in zip(b['args'], ops)]
            return z3.And(*cs)
        raise Untranslated(('linalg', op))
    return r
def _g_transpose(f):
    def r(A, B, R):
        if len(A) != 1 or len(B) != 1: return z3.BoolVal(False)
        a, b = A[0], B[0]; p = _lin_attr_ints('permutation'); n = len(p)
        if sorted(p) != list(range(n)): return z3.BoolVal(False)
        if n >= RMAX: raise Untranslated(('rank>W', n))
        return z3.And(_pure([a, b]), _shpd(a), _shpd(b), rk(a) == n, rk(b) == n, *[DIMS[i](b) == DIMS[p[i]](a) for i in range(n)], el(a) == el(b))
    return r
def _g_broadcast(f):
    def r(A, B, R):
        if len(A) != 1 or len(B) != 1: return z3.BoolVal(False)
        a, b = A[0], B[0]; Dl = _lin_attr_ints('dimensions'); D = set(Dl)
        if len(D) != len(Dl) or any(d < 0 for d in Dl): return z3.BoolVal(False)
        if D and max(D) >= RMAX - 1: raise Untranslated(('rank>W', max(D)))
        cs = [_pure([a, b]), _shpd(a), _shpd(b), rk(a) + len(Dl) == rk(b), *[d < rk(b) for d in Dl], el(a) == el(b)]
        k = 0
        for i in range(RMAX + len(Dl)):     # i ≥ W：目标为复制列 d_{W-1}，仍须约束源的后续列（否则源秩 > W−|D| 时尾列无约束）
            if i in D: continue
            cs.append(z3.Implies(i < rk(b), _col(b, i) == _col(a, k))); k += 1
        return z3.And(*cs)
    return r
def _g_hand_iface(f):
    def r(A, B, R):
        if len(A) != 1 or len(B) != 1: return z3.BoolVal(False)
        a, b = A[0], B[0]
        return z3.And(_pure([a, b]), _shpd(a), _shpd(b), el(a) == el(b))
    return r
_NFG.update({'_hand': _g_hand, '_transpose_rules': _g_transpose, '_broadcast_rules': _g_broadcast, '_hand_iface': _g_hand_iface})
# 12-13：linalg.matmul / batch_matmul / batch_reduce_matmul / contract（nfrules HAND5 的符号版）。映射取自 indexing_maps 属性或 C++ 默认映射（具体量）；
# C++ 校验（_matmul_cxx：verifyExtendedMatmulSemantic 等，只看映射 ⇒ 具体判定；_contract_cxx：ContractOp::verify，映射结果数 = shaped 秩 ⇒ 符号）；
# 体由 regionBuilder 生成：out = add(out, mul(cast(a→out), cast(b→out)))（MatmulOp/BatchMatmulOp/BatchReduceMatmulOp/ContractOp::regionBuilder），复用 _named_body。
_MM_BODY = {'args': [{'name': 'A', 'kind': 'input_tensor', 'type_var': 'T1'}, {'name': 'B', 'kind': 'input_tensor', 'type_var': 'T2'},
                     {'name': 'C', 'kind': 'output_tensor', 'type_var': 'U'}, {'name': 'cast', 'kind': 'type_fn_attr', 'default_fn': 'cast_signed'}],
            'assignments': [{'arg': 'C', 'value': {'scalar_fn': {'kind': 'binary', 'fn_name': 'add', 'operands': [{'scalar_arg': 'C'}, {'scalar_fn': {
                'kind': 'binary', 'fn_name': 'mul', 'operands': [{'scalar_fn': {'kind': 'type', 'attr_name': 'cast', 'type_var': 'U', 'operands': [{'scalar_arg': 'A'}]}},
                                                                 {'scalar_fn': {'kind': 'type', 'attr_name': 'cast', 'type_var': 'U', 'operands': [{'scalar_arg': 'B'}]}}]}}]}}}]}
def _hand_maps_sym():
    import nfrules as NR, affine as AF
    op = _CUR_OP[0]
    try: return NR._hand_maps(op, [], [], dict(_CUR_ATTRS[0]))
    except NR._Crash: return None
    except NR.NFUnknown as e: raise Untranslated(('linalg-attr', str(e)))
def _elementwise(I, O):
    """ElementwiseOp：映射取自 indexing_maps 属性（自定义语法由解析器填默认恒等映射；通用形式缺省为空数组），迭代器 = parallel × rank(result)
    （getIteratorTypesArray）；体 = regionBuilder：kind 按 UnaryFn/BinaryFn/TernaryFn 分组（getArityGroupAndKind），#块参数 ≠ 元数 + 1 ⇒ 报错。"""
    import re
    k = re.search(r'<\s*(\w+)\s*>', _CUR_ATTRS[0].get('kind') or '')
    if not k: raise Untranslated(('attrs', 'kind'))
    k = k.group(1)
    kind, n = ('unary', 1) if k in _UNARY else ('binary', 2) if k in _BINARY else ('ternary', 3) if k == 'select' else (None, None)
    if kind is None: raise Untranslated(('linalg', f'elementwise kind {k}'))
    if len(I) != n or len(O) != 1: return z3.BoolVal(False)
    maps = _lin_maps() if _CUR_ATTRS[0].get('indexing_maps') else []
    ops = list(I) + list(O)
    if len(maps) != len(ops): return z3.BoolVal(False)
    nd = maps[0][0]
    so = {'args': [{'name': f'a{i}', 'kind': 'input_tensor', 'type_var': f'T{i}'} for i in range(n)] + [{'name': 'o', 'kind': 'output_tensor', 'type_var': 'U'}],
          'assignments': [{'arg': 'o', 'value': {'scalar_fn': {'kind': kind, 'fn_name': k, 'operands': [{'scalar_arg': f'a{i}'} for i in range(n)]}}}]}
    return z3.And(ranked(O[0]), rk(O[0]) == nd, _linalg_struct(ops, maps, nd, [_bbty(t) for t in ops]), _named_body(so, I, O))
def _g_hand_linalg(f):
    def r(I, O, *R):
        if _CUR_OP[0] == 'linalg.elementwise': return _elementwise(I, O)
        mi = _hand_maps_sym()
        if mi is None: return z3.BoolVal(False)
        maps, its = mi; ops = list(I) + list(O)
        return z3.And(_linalg_struct(ops, maps, len(its), [_bbty(t) for t in ops]), _named_body(_MM_BODY, I, O))
    return r
def _g_hand_contr(f):
    def r(I, O, *R):
        import nfrules as NR
        if len(I) != 2 or len(O) != 1: return z3.BoolVal(False)
        mi = _hand_maps_sym()
        if mi is None: return z3.BoolVal(False)
        maps, its = mi
        if not ('reduction' in its and all(NR._proj_perm(m) for m in maps)): return z3.BoolVal(False)
        return _contr_body(_MM_BODY, I, O)
    return r
def _g_matmul_cxx(f):
    return lambda I, O, *R: z3.BoolVal(bool(f([], [], *R[:0], dict(_CUR_ATTRS[0]))))
def _g_contract_cxx(f):
    def r(I, O, *R):
        import nfrules as NR, affine as AF
        txt = _CUR_ATTRS[0].get('indexing_maps')
        if txt is None: return z3.BoolVal(False)
        maps = _lin_maps(); ops = list(I) + list(O)
        if len(maps) < len(ops): return z3.BoolVal(False)
        cs = []; nd = -1; inn = out = None
        for m, t, isin in zip(maps, ops, (True, True, False)):
            if not NR._proj_perm(m): return z3.BoolVal(False)
            n = len(m[2]); shp = z3.Or(isT(t), isM(t), isV(t))
            cs.append(z3.If(shp, z3.And(rk(t) >= 0, rk(t) == n), z3.BoolVal(n == 0)))
            if nd == -1: nd = m[0]; inn = [0] * nd; out = [0] * nd
            elif nd != m[0]: return z3.BoolVal(False)
            for e in m[2]:
                if isin: inn[AF.is_dim(e)] += 1
                else: out[AF.is_dim(e)] += 1
        has = False
        for i in range(max(nd, 0)):
            has |= inn[i] == 2 and out[i] == 0
            if inn[i] == 0 and out[i] == 0 or inn[i] == 1 and out[i] != 1: return z3.BoolVal(False)
        return z3.And(z3.BoolVal(has), *cs)
    return r
_NFG.update({'_hand_linalg': _g_hand_linalg, '_hand_contr': _g_hand_contr, '_matmul_cxx': _g_matmul_cxx, '_contract_cxx': _g_contract_cxx})
# 12-13：linalg.index / softmax / winograd_*（nfrules _index_rules/_softmax_rules/_wf/_wi/_wo_rules 的符号版；C++ 校验人工归类，
# 来源 LinalgOps.cpp IndexOp/SoftmaxOp/WinogradFilterTransformOp/WinogradInputTransformOp/WinogradOutputTransformOp::verify）。
# linalg.index：父 op 结构与 dim < 父循环数只涉及图结构与属性（图给定），不约束端口类型 ⇒ 恒真（结果为 index 由 ODS 给出）。
def _cdim(e, o):     # _cmp_shape 的一维：期望 e（None = 动态）与实际 o 相容
    return z3.BoolVal(True) if e is None else z3.Or(e == -1, o == -1, e == o)
def _fmr_sym():
    import nfrules as NR
    try: return NR._fmr(dict(_CUR_ATTRS[0]))
    except NR.NFUnknown as e: raise Untranslated(('attrs', str(e)))
def _tdiv_z(x, m): return z3.If(x >= 0, x / m, -((-x) / m))
def _g_softmax(f):
    def r(I, O, R=None):
        if len(I) != 1 or len(O) != 1: return z3.BoolVal(False)
        if R is None: return z3.And(isSh(I[0]), isSh(O[0]), el(I[0]) == el(O[0]))      # TCopVTEtIsSameAs<0,1>
        a, b = I[0], O[0]; d = _lin_attr_ints('dimension')
        if not d: raise Untranslated(('attrs', 'dimension'))
        return z3.And(ranked(a), ranked(b), rk(a) == rk(b), *[z3.Implies(i < rk(a), _dc(a, b, i)) for i in range(RMAX)], 0 <= d[0], d[0] < rk(a))
    return r
def _g_wf(f):
    def r(F_, O, R):
        if len(F_) != 1 or len(O) != 1: return z3.BoolVal(False)
        m, rr = _fmr_sym(); a = m + rr - 1; t, o = F_[0], O[0]; h, w = DIMS[1](t), DIMS[2](t)
        return z3.And(ranked(t), ranked(o), rk(t) == 4, rk(o) == 4, z3.Or(h == rr, h == 1), z3.Or(w == rr, w == 1), z3.Not(z3.And(h == 1, w == 1)),
                      _cdim(z3.If(h == rr, a, 1), DIMS[0](o)), _cdim(z3.If(w == rr, a, 1), DIMS[1](o)), _cdim(DIMS[3](t), DIMS[2](o)), _cdim(DIMS[0](t), DIMS[3](o)))
    return r
def _g_wi(f):
    def r(I, O, R):
        if len(I) != 1 or len(O) != 1: return z3.BoolVal(False)
        m, rr = _fmr_sym(); a = m + rr - 1; t, o = I[0], O[0]
        cs = [ranked(t), ranked(o), rk(t) == 4, rk(o) == 6, _cdim(DIMS[0](t), DIMS[4](o)), _cdim(DIMS[3](t), DIMS[5](o))]
        for k, (src, ao, to) in enumerate(((1, 0, 2), (2, 1, 3))):
            hh = DIMS[src](t); side = DIMS[ao](o) != 1
            cs.append(z3.If(hh == -1, _cdim(a, DIMS[ao](o)),
                            z3.And(_cdim(z3.If(side, a, 1), DIMS[ao](o)), _cdim(z3.If(side, _tdiv_z(hh - (rr - 1), m), hh), DIMS[to](o)))))
        return z3.And(*cs)
    return r
def _g_wo(f):
    def r(V, O, R):
        if len(V) != 1 or len(O) != 1: return z3.BoolVal(False)
        m, rr = _fmr_sym(); a = m + rr - 1; v, o = V[0], O[0]
        cs = [ranked(v), ranked(o), rk(v) == 6, rk(o) == 4, _cdim(DIMS[4](v), DIMS[0](o)), _cdim(DIMS[5](v), DIMS[3](o))]
        for vi, ti, oi in ((0, 2, 1), (1, 3, 2)):
            vh, th = DIMS[vi](v), DIMS[ti](v); side = vh != 1
            st = z3.And(vh != -1, th != -1)
            cs.append(z3.Implies(st, z3.And(vh == z3.If(side, a, 1), _cdim(z3.If(side, m, 1) * th, DIMS[oi](o)))))
        return z3.And(*cs)
    return r
_NFG.update({'_index_rules': lambda f: (lambda *a: z3.BoolVal(True)), '_softmax_rules': _g_softmax, '_wf_rules': _g_wf, '_wi_rules': _g_wi, '_wo_rules': _g_wo})
# 12-13：linalg.pack / unpack（nfrules _pack_common/_pack_rules/_unpack_rules 的符号版；来源 LinalgOps.cpp commonVerifierPackAndUnPackOp、PackOp::verify、
# requirePaddingValue）。inner_tiles 操作数是 index 值：它的取值（是否为 0、能否整除）属值层约束，不在类型词汇内 ⇒ 按非常量处理（tile 为 0 的拒绝不入模型，披露）。
def _pack_sym(unp, pk, ntiles, nodiv=False):
    import nfrules as NR
    a = dict(_CUR_ATTRS[0]); st = NR.ints(a.get('static_inner_tiles')); inner = NR.ints(a.get('inner_dims_pos'))
    outer = NR.ints(a.get('outer_dims_perm')) or []
    if st is None or inner is None: return z3.BoolVal(False)
    KD = NR.DYN
    mixed = [('c', s) if s != KD else ('v', None) for s in st]
    if sum(k == 'v' for k, _ in mixed) > ntiles: return z3.BoolVal(False)          # getInnerTiles()[j] 越界：断言
    if any(v == 0 for k, v in mixed if k == 'c'): return z3.BoolVal(False)
    def bad(ds): return len(set(ds)) != len(ds) or any(d < 0 for d in ds)
    if bad(inner) or bad(outer) or len(mixed) != len(inner): return z3.BoolVal(False)
    k = len(mixed); mx = max(inner + outer + [-1])
    if mx + 1 >= RMAX - 1 or (outer and len(outer) + k >= RMAX): raise Untranslated(('rank>W', mx))
    r = rk(unp)
    cs = [isT(unp), isT(pk), rk(unp) >= 0, rk(pk) == r + k, r > mx, r >= k, r >= len(inner)]
    if outer: cs.append(r == len(outer))
    def res(i):                       # 打包后第 i 个外层维的期望（未置换），None = 不检查
        d = DIMS[i](unp)
        if i in inner:
            kk, v = mixed[inner.index(i)]
            if kk == 'v': return None
            return z3.If(d == -1, -1, (d + v - 1) / v)
        return d
    n = len(outer) if outer else RMAX
    for i in range(n):
        e = res(outer[i]) if outer else res(i)
        if e is None: continue
        cs.append(z3.Implies(i < r, z3.Or(e == -1, DIMS[i](pk) == -1, e == DIMS[i](pk))))
    for j, (kk, v) in enumerate(mixed):
        d = _col(pk, r + j)
        cs.append(d == v if kk == 'c' else d == -1)
    if nodiv:                          # PackOp::verify：无 padding_value 时须整除（requirePaddingValue 的反面）
        for pos, (kk, v) in zip(inner, mixed):
            d = DIMS[pos](unp)
            if kk == 'c': cs.append(z3.Or(d == -1, d % v == 0))
            else:
                q = DIMS[outer.index(pos)](pk) if outer else DIMS[pos](pk)
                cs.append(z3.Or(d == -1, q == -1, q == 0, d % q == 0))   # ots 为 0 时 C++ 取模除零（UB）——按拒绝？nfrules 捕获 ZeroDivisionError ⇒ 拒绝
    return z3.And(*cs)
def _g_pack(f):
    def r(Src, Dst, Pad, Tiles, Res):
        if len(Src) != 1 or len(Dst) != 1: return z3.BoolVal(False)
        if Pad: return z3.And(_pack_sym(Src[0], Dst[0], len(Tiles)), Pad[0] == elt(Src[0]))
        return _pack_sym(Src[0], Dst[0], len(Tiles), nodiv=True)
    return r
def _g_unpack(f):
    def r(Src, Dst, Tiles, Res):
        if len(Src) != 1 or len(Dst) != 1: return z3.BoolVal(False)
        return _pack_sym(Dst[0], Src[0], len(Tiles))
    return r
_NFG.update({'_pack_rules': _g_pack, '_unpack_rules': _g_unpack})
# ── 12-14 affine（C++ verify 人工归类，来源 AffineOps.cpp：AffineApplyOp/AffineLoadOp/AffineStoreOp/AffineVectorLoadOp/AffineVectorStoreOp/AffinePrefetchOp/
#    AffineIfOp/AffineParallelOp/AffineYieldOp::verify、AffineForOp::verifyRegions、verifyAffineMinMaxOp、verifyMemoryOpIndexing、verifyVectorMemoryOp、
#    isResultTypeMatchAtomicRMWKind）。映射/整数集为图给定属性（具体量）⇒ 端口个数与 map 维 + 符号数、结果数与 memref 秩等为具体或线性约束。
#    verifyDimAndSymbolIdentifiers / isValidDim / isValidSymbol 中“类型为 index”一项入模型；其余约束的是值的来源（affine 作用域、常量、循环变量），不是类型 ⇒ 属图层检查，不入类型词汇（披露）。
#    delinearize/linearize_index 的规则来自旧解释执行路径（rule），此处同样归类。
def _amap(name):
    import affine as AF
    v = _CUR_ATTRS[0].get(name)
    if v is None: raise Untranslated(('attrs', [name]))
    try: return AF.parse_map(v)
    except AF.AffineError as e: raise Untranslated(('affine-map', str(e)))
def _aset(name):
    v = _CUR_ATTRS[0].get(name)
    if v is None: raise Untranslated(('attrs', [name]))
    m = re.search(r'\(([^()]*)\)\s*(?:\[([^\]]*)\])?\s*:', v)
    if not m: raise Untranslated(('integer-set', v))
    cnt = lambda s: len([x for x in (s or '').split(',') if x.strip()])
    return cnt(m.group(1)), cnt(m.group(2))
def _aidx(I): return z3.And(*[isIdx(t) for t in I])
def _amem(Mr, I, mapname='map'):
    nd, ns, es = _amap(mapname)
    return z3.And(isM(Mr), rk(Mr) == len(es), z3.BoolVal(nd + ns == len(I)), _aidx(I))
_RMW = {0: isF, 1: isI, 2: isI, 3: lambda t: z3.BoolVal(True), 4: isF, 6: lambda t: z3.And(isI(t), Ty.isg(t) == SS.SIGN['s']),
        7: lambda t: z3.And(isI(t), Ty.isg(t) == SS.SIGN['u']), 8: isF, 10: lambda t: z3.And(isI(t), Ty.isg(t) == SS.SIGN['s']),
        11: lambda t: z3.And(isI(t), Ty.isg(t) == SS.SIGN['u']), 12: isF, 13: isI, 14: isI}       # 5 maxnumf、9 minnumf、15 xori：default ⇒ false
def _aff_apply(M, R):
    nd, ns, es = _amap('map'); return z3.BoolVal(len(M) == nd + ns and len(es) == 1)
def _aff_minmax(M, R):
    nd, ns, es = _amap('map'); return z3.BoolVal(len(M) == nd + ns and len(es) >= 1)
def _aff_load(Mr, I, R): return z3.And(R[0] == elt(Mr[0]), _amem(Mr[0], I)) if len(Mr) == len(R) == 1 else z3.BoolVal(False)
def _aff_store(V, Mr, I): return z3.And(V[0] == elt(Mr[0]), _amem(Mr[0], I)) if len(Mr) == len(V) == 1 else z3.BoolVal(False)
def _aff_vload(Mr, I, R): return z3.And(el(R[0]) == elt(Mr[0]), _amem(Mr[0], I)) if len(Mr) == len(R) == 1 else z3.BoolVal(False)
def _aff_vstore(V, Mr, I): return z3.And(el(V[0]) == elt(Mr[0]), _amem(Mr[0], I)) if len(Mr) == len(V) == 1 else z3.BoolVal(False)
def _aff_prefetch(Mr, I):
    if len(Mr) != 1: return z3.BoolVal(False)
    if 'map' not in _CUR_ATTRS[0]: return z3.BoolVal(len(I) == 0)
    return _amem(Mr[0], I)
def _aff_if(Ops, R):
    nd, ns = _aset('condition'); regs = _regs()
    if len(Ops) != nd + ns or len(regs) != 2: return z3.BoolVal(False)
    th, el_ = regs
    if not th or th[0]['last'] != 'affine.yield' or (R and not el_): return z3.BoolVal(False)
    return z3.And(_aidx(Ops), *[_seq_eq(b['term'], list(R)) for reg in regs for b in reg if b['last'] == 'affine.yield'])   # isValidDim/Symbol 先要求 index 类型
def _aff_for(LB, UB, I, R):
    l, u = _amap('lowerBoundMap'), _amap('upperBoundMap'); regs = _regs()
    if len(regs) != 1 or len(regs[0]) != 1: return z3.BoolVal(False)
    b = regs[0][0]; a = b['args']
    if not a or b['last'] != 'affine.yield': return z3.BoolVal(False)
    if len(LB) != l[0] + l[1] or len(UB) != u[0] + u[1] or not l[2] or not u[2]: return z3.BoolVal(False)
    return z3.And(isIdx(a[0]), _aidx(list(LB) + list(UB)), _seq_eq(list(I), list(R), a[1:], b['term']))
def _aff_parallel(M, R):
    import nfrules as NR
    l, u = _amap('lowerBoundsMap'), _amap('upperBoundsMap'); regs = _regs(); A = dict(_CUR_ATTRS[0])
    def dense(v):                      # DenseIntElementsAttr：dense<1> : tensor<2xi32>（splat）或 dense<[1, 2]> : tensor<2xi32>
        if v is None: return None
        m = re.fullmatch(r'\s*dense<(.*)>\s*:\s*tensor<(\d+)x\w+>\s*', v)
        if not m: return None
        xs = [int(x) for x in re.findall(r'-?\d+', m.group(1))]
        return xs * int(m.group(2)) if not m.group(1).strip().startswith('[') else xs
    lg, ug = dense(A.get('lowerBoundsGroups')), dense(A.get('upperBoundsGroups'))
    st = [int(x) for x in re.findall(r'-?\d+', re.sub(r':\s*i64', '', A.get('steps', '')))] if 'steps' in A else None
    red = [int(x) for x in re.findall(r'-?\d+', re.sub(r':\s*i64', '', A.get('reductions', '[]')))]
    if lg is None or ug is None or st is None or len(regs) != 1 or len(regs[0]) != 1: raise Untranslated(('attrs', 'affine.parallel'))
    b = regs[0][0]; n = len(lg)
    if not (len(ug) == len(st) == len(b['args']) == n) or 0 in lg or 0 in ug or sum(lg) != len(l[2]) or sum(ug) != len(u[2]): return z3.BoolVal(False)
    if len(red) != len(R) or b['last'] != 'affine.yield': return z3.BoolVal(False)     # #mapOperands 与 map 输入数：verify 不查（MLIR 实测接受不符者）
    if len(M) < l[0] + l[1] + u[0] + u[1]: raise Untranslated(('affine.parallel', 'map 操作数少于 map 输入：取值依访问器切片'))
    return z3.And(_aidx(M), *[_RMW.get(k, lambda t: z3.BoolVal(False))(r) for k, r in zip(red, R)], _seq_eq(b['term'], list(R)))
_AFF = {'affine.apply': _aff_apply, 'affine.min': _aff_minmax, 'affine.max': _aff_minmax, 'affine.load': _aff_load, 'affine.store': _aff_store,
        'affine.vector_load': _aff_vload, 'affine.vector_store': _aff_vstore, 'affine.prefetch': _aff_prefetch, 'affine.if': _aff_if,
        'affine.for': _aff_for, 'affine.parallel': _aff_parallel, 'affine.yield': lambda *g: z3.BoolVal(True)}
for _o, _f in _AFF.items():
    DECLRULE[_o] = _f; OPRULE[_o] = lambda *g: z3.BoolVal(True)       # 旧路径的同一 C++ verify 由 DECLRULE 表达
    OPDOC[_o] = f'C++ verify（{_o}，见 sigform._AFF：端口数 = map 维 + 符号数、memref 秩 = map 结果数、元素类型一致、区域终结子 ≡ 结果）'
def _aff_basis(nidx, ndyn, delin):
    import nfrules as NR
    sb = NR.ints(_CUR_ATTRS[0].get('static_basis'))
    if sb is None: raise Untranslated(('attrs', ['static_basis']))
    ok = nidx in (len(sb), len(sb) + 1) and sum(v == NR.DYN for v in sb) == ndyn
    if delin: ok = ok and all(v > 0 or v == NR.DYN for v in sb)
    return z3.BoolVal(ok)
_AFF2 = {'affine.delinearize_index': lambda L, D, M: _aff_basis(len(M), len(D), True),      # AffineDelinearizeIndexOp::verify
         'affine.linearize_index': lambda M, D, L: _aff_basis(len(M), len(D), False)}       # AffineLinearizeIndexOp::verify
for _o, _f in _AFF2.items(): OPRULE[_o] = _f; OPDOC[_o] = '#结果(输入)索引 ∈ {#static_basis, #static_basis+1} ∧ #dynamic_basis = static_basis 中 ? 的个数'
ATTRPRED_CPP[('affine.linearize_index', 'disjoint')] = lambda a: True     # UnitProp：仅有无，无谓词

# 12-14 cppcomp：以下 op 的 C++ verify 由 cppcomp 从 C++ 源编译（dev/sig/cppcomp_eq.py 判定与原人工条目 z3 等价后删去人工条目）。
# 编译失败即 Untranslated，不退回人工。说明文本 OPDOC 仍为人工记法（待由编译结果生成）。
_CPP_WAS_O = ['affine.delinearize_index', 'affine.linearize_index', 'affine.max', 'affine.min', 'arith.constant', 'arith.scaling_extf', 'arith.scaling_truncf', 'arith.select', 'complex.constant', 'memref.assume_alignment', 'memref.dma_wait', 'memref.prefetch', 'memref.realloc', 'memref.reshape', 'memref.view', 'tensor.empty', 'tensor.extract', 'tensor.insert', 'tensor.reshape', 'tensor.splat', 'vector.compressstore', 'vector.create_mask', 'vector.expandload', 'vector.gather', 'vector.load', 'vector.maskedload', 'vector.maskedstore', 'vector.reduction', 'vector.scatter', 'vector.store', 'vector.shuffle', 'index.casts', 'index.castu', 'memref.cast', 'memref.memory_space_cast', 'tensor.bitcast', 'vector.to_elements', 'memref.extract_strided_metadata', 'vector.extract', 'vector.insert', 'vector.outerproduct', 'vector.constant_mask', 'complex.bitcast', 'vector.extract_strided_slice', 'vector.insert_strided_slice', 'tensor.expand_shape', 'tensor.collapse_shape', 'memref.dma_start', 'affine.load', 'affine.store', 'affine.vector_load', 'affine.vector_store', 'affine.apply', 'vector.bitcast', 'affine.prefetch', 'memref.transpose', 'vector.type_cast', 'memref.reinterpret_cast', 'memref.subview', 'memref.atomic_rmw', 'tensor.concat', 'memref.dim', 'memref.distinct_objects', 'vector.contract', 'memref.alloc', 'memref.collapse_shape', 'memref.expand_shape']
_CPP_WAS_D = ['affine.max', 'affine.min', 'affine.load', 'affine.store', 'affine.vector_load', 'affine.vector_store', 'affine.apply', 'vector.bitcast', 'affine.prefetch', 'memref.transpose', 'vector.type_cast', 'memref.subview', 'vector.contract']
CPPCOMP_ONLY = ['affine.apply', 'affine.delinearize_index', 'affine.linearize_index', 'affine.load', 'affine.max', 'affine.min', 'affine.prefetch', 'affine.store', 'affine.vector_load', 'affine.vector_store', 'arith.constant', 'arith.scaling_extf', 'arith.scaling_truncf', 'arith.select', 'complex.bitcast', 'complex.constant', 'index.casts', 'index.castu', 'memref.alloc', 'memref.assume_alignment', 'memref.atomic_rmw', 'memref.cast', 'memref.collapse_shape', 'memref.dim', 'memref.distinct_objects', 'memref.dma_start', 'memref.dma_wait', 'memref.expand_shape', 'memref.extract_strided_metadata', 'memref.memory_space_cast', 'memref.prefetch', 'memref.realloc', 'memref.reinterpret_cast', 'memref.reshape', 'memref.subview', 'memref.transpose', 'memref.view', 'tensor.bitcast', 'tensor.collapse_shape', 'tensor.concat', 'tensor.empty', 'tensor.expand_shape', 'tensor.extract', 'tensor.insert', 'tensor.reshape', 'tensor.splat', 'vector.bitcast', 'vector.compressstore', 'vector.constant_mask', 'vector.contract', 'vector.create_mask', 'vector.expandload', 'vector.extract', 'vector.extract_strided_slice', 'vector.gather', 'vector.insert', 'vector.insert_strided_slice', 'vector.load', 'vector.maskedload', 'vector.maskedstore', 'vector.outerproduct', 'vector.reduction', 'vector.scatter', 'vector.shuffle', 'vector.store', 'vector.type_cast']
def _compiled_only(op):
    def f(*g):
        import cppcomp
        CPPCOMP_SRC[op] = 'compiled'; return cppcomp.compile_verify(op.split('.')[0], op)(*g)
    return f
for _k in CPPCOMP_ONLY:
    if _k in OPRULE or _k in _CPP_WAS_O: OPRULE[_k] = _compiled_only(_k)
    if _k in DECLRULE or _k in _CPP_WAS_D: DECLRULE[_k] = _compiled_only(_k)
