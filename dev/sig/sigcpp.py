# 第 104 轮：C++ verify 规则（cppverify 解释执行的 nf 原子）→ 公式。每 op 一次、缓存。
# 方法：只对这一个原子做惰性洞符号执行（端口全为洞），接受叶 / 未定叶编码为 Ty 上的公式（tyform.atom_formulas）。
# 只有“完备且无未定叶”才算翻译成功；否则列名单（不近似）。Φ_op = Φ_ods（sigform，精确）∧ Acc_cpp。
import os, json, time, z3
import odscomp_open as D, sys as _s; _s.modules.setdefault('odscomp', D)
import symproj as SP, lazy as LZ, rangeform as RF, tyform as F, sigform as SF, nfrules as NF
CACHE = 'work/dev97/sigcpp_cache'
MAXLEAVES = 20000   # 叶数上限只为防失控；400 的旧上限会把可完备的规则（shape.add 968 叶、26s）误判为超预算
_DIAL = []
def _dial():
    # 第 104 轮修正：洞细化必须包含 U 中的方言无参数类型（原先传 [] ⇒ 公式静默排除全部方言类型，过窄；shape.const_shape 的 !shape.shape 被拒即此缺陷）
    if not _DIAL: _DIAL.extend(SF.nullary_types())
    return _DIAL
def cpp_atoms(S):
    return [x for x in S['rel'] if x[0] == 'nf' and SF.nf_kind(x[4]) is None]
def translate(op, tlim=120.0, R=3, attrs=None):   # attrs：图中给定的属性（名→MLIR 文本），复合 op 定图后已知
    S = SF.O.lookup(op)[1]
    names = [nm for nm, *_ in S['ins'] + S['outs']]
    H = [LZ.Hole() for _ in names]
    out = []
    for x in cpp_atoms(S):
        idx = [names.index(a[1]) if a[0] == 'name' else None for a in x[1]]
        if None in idx: return None, ('ref', str(x[1]))
        def f(TT, x=x, idx=idx):
            try: r = x[4](*[[TT[i]] for i in idx], attrs) if x[5] else x[4](*[[TT[i]] for i in idx])
            except NF.NFUnknown: return D.UNK
            except (IndexError, TypeError, KeyError): return False
            return bool(r) if r is not D.UNK else D.UNK
        SP._in_lazy[0] = True
        try: res = RF.enumerate_range(f, H, R, _dial(), D.UNK, tlim=tlim, maxleaves=MAXLEAVES)
        finally: SP._in_lazy[0] = False
        if res['status'] != 'complete' or res['unk']:
            return None, (res['status'], len(res['acc']), len(res['unk']), str([u[3] for u in res['unk']][:3])[:200])
        out.append((x[3], res))
    return out, None
def phi_cpp(op, U, P, res_list):
    fs = []
    for k, (desc, res) in enumerate(res_list):
        acc, unk, bad = F.atom_formulas(U, res, P, f'{op}_c{k}_')
        if bad: raise SF.Untranslated(('cpp-encode', bad))
        fs.append(acc)
    return z3.And(*fs)

def translate_g(op, sizes, tlim=120.0, R=3, attrs=None):
    """端口为组（个数 sizes 由图给定），属性 attrs 由图给定。返回 (结果列表, 原因)；结果对扁平端口序。"""
    S = SF.O.lookup(op)[1]
    names = [nm for nm, *_ in S['ins'] + S['outs']]
    H = [LZ.Hole() for _ in range(sum(sizes))]
    off = [0]
    for n in sizes: off.append(off[-1] + n)
    out = []
    for x in cpp_atoms(S):
        ni = len(S['ins'])
        def gref(a):
            if a[0] == 'name' and a[1] in names: return (off[names.index(a[1])], off[names.index(a[1]) + 1])
            if a[0] == 'name' and a[1] == 'operands': return (0, off[ni])
            if a[0] == 'name' and a[1] == 'results': return (off[ni], off[-1])
            if a[0] == 'res': return (off[ni + a[1]], off[ni + a[1] + 1])
            return None
        gi = [gref(a) for a in x[1]]
        if None in gi: return None, ('ref', str(x[1]))
        def f(TT, x=x, gi=gi):
            gs = [list(TT[a:b]) for a, b in gi]
            try: r = x[4](*gs, attrs) if x[5] else x[4](*gs)
            except NF.NFUnknown: return D.UNK
            except (IndexError, TypeError, KeyError): return False
            return bool(r) if r is not D.UNK else D.UNK
        SP._in_lazy[0] = True
        try: res = RF.enumerate_range(f, H, R, _dial(), D.UNK, tlim=tlim, maxleaves=MAXLEAVES)
        finally: SP._in_lazy[0] = False
        if res['status'] != 'complete' or res['unk']:
            return None, (res['status'], len(res['acc']), len(res['unk']), str([u[3] for u in res['unk']][:3])[:200])
        out.append((x[3], res))
    return out, None

# 第 104 轮：isa<方言无参数 TypeDef>(洞) 二分细化 —— 洞 = 该类型 / 洞 ≠ 该类型（排除集），
# 不再把洞按全部类型构造子展开（shape.add 等因此 3 端口 × ~20 构造子 ⇒ 数千叶）。语义不变：无参数类型的 isa 等价于与其唯一实例相等。
import cppverify as _CV, re as _re, typesig as _TS
_orig_isa = _CV._isa
_ISA_CACHE = {}
def _nullary_inst(cls):
    m_ = _re.fullmatch(r'(?:::)?(?:mlir::)?(\w+)::(\w+)', cls)
    ns = m_.group(1) if m_ else _CV.CUR.get('dia')
    if (cls, ns) in _ISA_CACHE: return _ISA_CACHE[(cls, ns)]
    b = _CV._base(cls); r = None
    if b in ('IndexType', 'NoneType'): r = _TS.parse('index' if b == 'IndexType' else 'none'); _ISA_CACHE[(cls, ns)] = r; return r
    fl = _CV.builtin_float_classes().get(b)
    if fl is not None: _ISA_CACHE[(cls, ns)] = fl; return fl
    import odsjson as _J
    f = _J._typedef_isa(ns, b) if ns and b not in _CV.TYPE_CLASSES else None
    if f is not None:
        c = [t for t in _dial() if f(t if t[0] == 'opaque' else ('opaque', _TS.show(t)))]
        if len(c) == 1: r = c[0]
    _ISA_CACHE[(cls, ns)] = r; return r
def _isa(cls, x):
    if type(x) is _CV.V and type(x.t) is LZ.Hole and _CV._base(cls) not in ('Value', 'OpFoldResult') and not _CV._base(cls).endswith('Attr'): x = x.t
    if type(x) is LZ.Hole and _CV._base(cls) not in ('Value', 'OpFoldResult', 'Attribute', 'Type'):
        t = _nullary_inst(cls)
        if t is not None: return x == t
    return _orig_isa(cls, x)
_CV._isa = _isa
_orig_space = _CV._space_attr
def _space_attr(x):
    # isinstance(洞, Space) 会经 __class__ 触发洞的全构造子细化；洞绝不是 Space（Space 只来自 getMemorySpace()），直接返回
    if type(x) is LZ.Hole: return x
    return _orig_space(x)
_CV._space_attr = _space_attr
_orig_eq2 = _CV._eq
def _eq2(a, b):
    # 类型相等中一边是洞：交给 Hole.__eq__ 二分（相等 / 加入排除集），不经 isinstance 触发全构造子细化
    if type(a) is _CV.V and type(a.t) is LZ.Hole: a = a.t
    if type(b) is _CV.V and type(b.t) is LZ.Hole: b = b.t
    # 只在另一边不含洞时二分：洞=洞 的等式分支（合一）在后续 cast/isa 中曾致全拒（vector.compressstore 0 接受叶），留给原路径全细化
    if type(a) is LZ.Hole and type(b) is not LZ.Hole and not LZ._has_hole(b): return a == b
    if type(b) is LZ.Hole and type(a) is not LZ.Hole and not LZ._has_hole(a): return b == a
    return _orig_eq2(a, b)
_CV._eq = _eq2
# 局部变量声明 T x = <洞>：原实现对值做 isinstance(Diag/V/list) 检查与 _conv，会经 __class__ 触发全细化；洞跳过这些检查（洞只代表类型，均不适用）
import inspect as _ins, textwrap as _tw
def _patch_decl():
    src = _tw.dedent(_ins.getsource(_CV.Interp.exec))
    a = src.index("        if h[0] == 'var':"); b = src.index("            env[h[1]] = v\n", a)
    seg = src[a:b].replace("isinstance(v, ", "_nh(v) and isinstance(v, ").replace("v = _conv(h[2], v)", "v = _conv(h[2], v) if _nh(v) else v")
    src = src[:a] + seg + src[b:]
    g = _CV.__dict__; g['_nh'] = lambda v: type(v) is not LZ.Hole
    ns = {}; exec(compile(src, _CV.__file__ + '<decl-patch>', 'exec'), g, ns)
    _CV.Interp.exec = ns['exec']
_patch_decl()
_orig_is_it = _CV._is_it
# _CV._is_it 补丁已撤（洞=洞 等式分支在 lazy._eq_ok 处丢“相等”分支 ⇒ 过窄，vector.compressstore 全拒；保留原路径：先全细化）
# 第 105 轮：值层冻结 ⇒ 类型层 Φ 中 getConstantIntValue(SSA 值) 一律视为“非常量”（std::nullopt）。
# 只放宽值层前提（如 scf.parallel 常量步长须 > 0），不影响类型；该值层条款在类型模型之外，须披露。
def _patch_cst():
    src = _tw.dedent(_ins.getsource(_CV.Interp.fcall))
    old = "raise CppUnknown('getConstantIntValue（值前提）')"
    assert src.count(old) == 1
    src = src.replace(old, "return None   # 值层冻结：类型层视为非常量")
    ns = {}; exec(compile(src, _CV.__file__ + '<cst-patch>', 'exec'), _CV.__dict__, ns)
    _CV.Interp.fcall = ns['fcall']
_patch_cst()
