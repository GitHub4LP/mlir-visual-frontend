# C++ verify → 词汇公式的编译器（12-14）：不执行 C++，逐句把 verify 体（cppverify 解析器的 AST）译成 tycol 词汇上的 z3 公式。
#   类型方法、helper 函数按名字查表（与 op 无关，登记一次全体共用）；秩始终是符号。
#   if (c) return emitOpError/failure → 当前路径条件下 ¬c；return success → 路径接受。Φ = ⋁ 接受路径的路径条件。
#   译不了的语句/方法抛 sigform.Untranslated（列缺口，不近似）。
import os as _os
import functools
import z3, re
import sigform as SF, cppverify as C, odsjson as J
from sigform import Ty, rk, el, isI, isIdx, isF, isV, isM, isT, isSh, DIMS, Untranslated
F = SF.F

class TyV:            # 类型值（z3 Ty 项）
    def __init__(s, t): s.t = t
class ShapeV:         # getShape() 的结果
    def __init__(s, t): s.t = t
class StridesV:       # getStridesAndOffset 的步长输出（列表示，长度 = 秩）
    def __init__(s, t, cols): s.t, s.cols = t, cols
class EnumV:          # llvm::enumerate 的元素
    def __init__(s, i, x): s.i, s.x = i, x
class ListL:          # 构造中的形状（brace 字面量）：[(列值)]
    def __init__(s, xs): s.xs = xs
class ShapeL:         # 构造中的符号形状：秩 + W 列（词汇约定：动态为 −1，秩外为 0，秩 > W 时第 W−1 列代表其后各维）
    def __init__(s, r, cols, raw=None): s.r, s.cols, s.raw = r, list(cols), (list(raw) if raw is not None else None)   # raw：push_back 构造时的原值列（kDynamic 不折成 −1；作步长等非形状用）
class ScalL:          # 构造中的可伸缩标志列
    def __init__(s, r, cols): s.r, s.cols = r, list(cols)
def _shift(r, cols, n):
    """drop_front(n)：新列 j = 旧列 min(j+n, W−1)，秩外置 0。n 可为符号。"""
    W = SF.RMAX; nr = r - n; out = []
    for j in range(W):
        if isinstance(n, int): v = cols[min(j + n, W - 1)]
        else:
            v = cols[W - 1]
            for k in reversed(range(W)): v = z3.If(n == k, cols[min(j + k, W - 1)], v)
        out.append(z3.If(j < nr, v, 0))
    return nr, out
class AMapV:          # 由属性构造的仿射映射（reassociation 映射等）：维数、符号数、结果（('d', 位置) 表维表达式）
    def __init__(s, nd, ns, res): s.nd, s.ns, s.res = nd, ns, res
class DimE:
    def __init__(s, p): s.p = p
class ConstE:         # AffineConstantExpr
    def __init__(s, v): s.v = v
class OtherE:         # 其他仿射表达式（二元式、符号）
    pass
class OpdV:           # OpOperand：操作数下标 + 类型
    def __init__(s, i, t): s.i, s.t = i, t
class ZipV:           # llvm::zip / zip_first / zip_equal 的值：[(守卫, 元组)]
    def __init__(s, items): s.items = items
class SegList:        # inferReturnTypes 的输出：[(个数, 类型)] 段，个数可为符号
    def __init__(s): s.segs = []
class MixA:           # OpFoldResult 中的静态值（来自图给定属性）
    def __init__(s, v): s.v = v
class ScalV:          # getScalableDims()
    def __init__(s, t): s.t = t
UTIL_SRC = ('Utils_IndexingUtils.cpp', 'Utils_StaticValueUtils.cpp')
HDR_BOOL_FALSE = {'computeRankReductionMask'}     # 头文件声明的 bool 缺省实参 = false（BuiltinTypes.h matchDynamic）
class StructV:        # 结果结构体（如 SliceBoundsVerificationResult）：字段 → 值；诊断文本字段不求值
    def __init__(s, f=None): s.f = dict(f or {})
class MapV:           # std::map<int64_t, unsigned> 计数表：键为符号值；条目 (键, 增量)，m[k] = Σ 键等于 k 的增量
    def __init__(s, es=()): s.es = list(es)
    def get(s, k): return z3.Sum([z3.IntVal(0)] + [z3.If(k_ == k, d_, 0) for k_, d_ in s.es])
class SetV:           # llvm::SmallDenseSet<unsigned>（元素为具体下标）：下标 → 属于集合的条件
    def __init__(s, m=None): s.m = dict(m or {})
    def has(s, i): return s.m.get(i, z3.BoolVal(False))
    n = None
class SatV:           # SaturatedInteger：值 v（饱和时为 kDynamic）
    def __init__(s, v): s.v = v
class BldV:           # MemRefType::Builder(t)：在 t 上替换形状/布局
    def __init__(s, t, shape=None, lay=None): s.t, s.shape, s.lay = t, shape, lay
def _bld_build(b):
    t = b.t; W = SF.RMAX
    r, ds = (Ty.rk(t), [D(t) for D in DIMS]) if b.shape is None else b.shape
    if b.lay is None: lk, st, off, lx, ls, lso = Ty.lk(t), [T(t) for T in F.STR], Ty.off(t), Ty.lx(t), Ty.ls(t), Ty.lso(t)
    else:
        off, sr, sc = b.lay                       # StridedLayoutAttr::get(ctx, offset, strides)：lk=1，ls = ? 的个数
        st = [z3.If(j < sr, sc[j], 0) for j in range(W)]; lk, lx, lso = 1, 0, 0
        ls = z3.Sum([z3.If(z3.And(j < sr, sc[j] == F.KDYN), 1, 0) for j in range(W)]) + z3.If(off == F.KDYN, 1, 0)
    return F.mk(Ty.sk(t), r, ds, [S(t) for S in F.SCAL], lk, st, off, lx, Ty.ms(t), Ty.en(t), Ty.el(t), ls, lso)
BldV.build = _bld_build
class CanonV:         # canonicalizeStridedLayout() 的结果：底层类型 t，布局取规范形（原语 SF._canon_id 判是否化为恒等）
    def __init__(s, t): s.t = t
class LayoutV:
    def __init__(s, t): s.t = t
class PoisonV: pass       # 分支后不可再用的值
class RangeV(list): pass      # 端口组（个数由图给定）
class AttrV:          # 图给定的属性（具体值文本）
    def __init__(s, name, v): s.name, s.v = name, v
class OpV: pass       # *this
# ── 图给定属性：属性是图的常量参数（模型里不是变量），用 MLIR Python 绑定解析其文本（只作输入解码，不调用 verifier）
def _ir():
    from mlir import ir
    SF._attr_type('0 : i32') if SF._ACTX is None else None
    return ir, SF._ACTX
def _parse_attr(txt):
    ir, cx = _ir()
    try:
        with cx: return ir.Attribute.parse(txt)
    except Exception: raise Untranslated(('cppcomp-attr-parse', str(txt)[:40]))
def _down(a):
    ir, cx = _ir()
    with cx:
        for c in ('DenseI64ArrayAttr', 'DenseI32ArrayAttr', 'DenseBoolArrayAttr', 'ArrayAttr', 'IntegerAttr', 'BoolAttr', 'FloatAttr', 'AffineMapAttr',
                  'DenseIntElementsAttr', 'DenseFPElementsAttr', 'DenseElementsAttr', 'TypeAttr', 'StringAttr', 'SymbolRefAttr', 'FlatSymbolRefAttr', 'UnitAttr'):
            K = getattr(ir, c, None)
            if K is not None and K.isinstance(a): return c, K(a)
    return 'Attribute', a
ATTR_ISA = {'ComplexType': Ty.is_Cx, 'IntegerAttr': ('IntegerAttr', 'BoolAttr'), 'FloatAttr': ('FloatAttr',), 'ArrayAttr': ('ArrayAttr',), 'AffineMapAttr': ('AffineMapAttr',),
            'ElementsAttr': ('DenseIntElementsAttr', 'DenseFPElementsAttr', 'DenseElementsAttr'), 'DenseElementsAttr': ('DenseIntElementsAttr', 'DenseFPElementsAttr', 'DenseElementsAttr'),
            'DenseIntElementsAttr': ('DenseIntElementsAttr',), 'DenseFPElementsAttr': ('DenseFPElementsAttr',), 'TypeAttr': ('TypeAttr',), 'StringAttr': ('StringAttr',),
            'UnitAttr': ('UnitAttr',), 'BoolAttr': ('BoolAttr',), 'DenseI64ArrayAttr': ('DenseI64ArrayAttr',), 'DenseI32ArrayAttr': ('DenseI32ArrayAttr',),
            'TypedAttr': ('IntegerAttr', 'BoolAttr', 'FloatAttr', 'DenseIntElementsAttr', 'DenseFPElementsAttr', 'DenseElementsAttr')}
class AV:             # 解析后的属性值
    def __init__(s, a): s.kind, s.a = _down(a)
def _attr_isa(v, X):
    if X == 'SplatElementsAttr': return v.kind.startswith('Dense') and v.kind.endswith('ElementsAttr') and _with(lambda: v.a.is_splat)
    if X not in ATTR_ISA: raise Untranslated(('cppcomp-attr-isa', X))
    return v.kind in ATTR_ISA[X]
def _with(f):
    ir, cx = _ir()
    with cx: return f()
def _items(v):
    if v.kind in ('DenseI64ArrayAttr', 'DenseI32ArrayAttr', 'DenseBoolArrayAttr'): return _with(lambda: [int(x) for x in v.a])
    if v.kind == 'ArrayAttr': return _with(lambda: [AV(x) for x in v.a])
    raise Untranslated(('cppcomp-attr-items', v.kind))
def _attr_type_of(v):
    import typesig as TS
    if v.kind == 'TypeAttr': return TyV(F.conc(TS.parse(_with(lambda: str(v.a.value)))))
    return TyV(F.conc(TS.parse(_with(lambda: str(v.a.type)))))
def _set_counts(txt):
    """affine_set<(d0, …)[s0, …] : (…)> 的维数、符号数（按文本）。"""
    m = re.match(r'\s*affine_set<\(([^)]*)\)(?:\[([^\]]*)\])?', txt)
    n = lambda x: len([y for y in (x or '').split(',') if y.strip()])
    return n(m.group(1)), n(m.group(2))
def ir_dim_pos(e):
    ir, _ = _ir()
    return ir.AffineDimExpr(e).position
def _attr_meth(v, m, av):
    k = v.kind
    if m == 'getValue' and not av:                                   # 方言枚举属性 #dia.name<x>（如 IteratorTypeAttr）：取枚举值，与 Enum::x 比较
        mm_ = re.fullmatch(r'#(\w+)\.(\w+)<(\w+)>', _with(lambda: str(v.a)).strip())
        if mm_:
            ev_ = _enum_value(mm_.group(1), ''.join(x.capitalize() for x in mm_.group(2).split('_')) + '::' + mm_.group(3))
            if ev_ is not None: return ev_
    if k == 'Attribute' and _with(lambda: str(v.a).lstrip().startswith('[')): v.kind = k = 'ArrayAttr'   # 未标类别的数组属性
    if m == 'getValue' and str(v.a).lstrip().startswith('affine_set<'): return ('set', _set_counts(str(v.a)))
    if m in ('getValue', 'getMap', 'getAffineMap') and k == 'AffineMapAttr': return ('map', _with(lambda: v.a.value))
    if m in ('getValue', 'getInt', 'getSExtValue', 'getZExtValue') and k in ('IntegerAttr', 'BoolAttr'): return _with(lambda: int(v.a.value))
    if m == 'getValue' and k in ('ArrayAttr', 'DenseI64ArrayAttr', 'DenseI32ArrayAttr', 'TypeAttr'): return v if k != 'TypeAttr' else _attr_type_of(v)
    if k == 'AffineMapAttr' and m == 'getResult' and len(av) == 1 and isinstance(av[0], int): return _map_meth(_with(lambda: v.a.value), 'getResults')[av[0]]
    if k == 'AffineMapAttr' and (m.startswith(('getNum', 'is')) or m in ('getResults', 'isEmpty')): return _map_meth(_with(lambda: v.a.value), m)
    if m == 'getContext': return ('ctx',)
    if m == 'getNumElements' and k.endswith('ElementsAttr'): return _with(lambda: len(v.a))
    if m == 'getAsValueRange' and v.kind == 'ArrayAttr':                      # getAsValueRange<AffineMapAttr>：元素取映射值
        xs_ = _items(v)
        if xs_ and all(x.kind == 'AffineMapAttr' for x in xs_): return [('map', _with(lambda x=x: x.a.value)) for x in xs_]
        return xs_
    if m in ('asArrayRef', 'getAsValueRange', 'getAsRange', 'vec'): return _items(v)
    if m in ('size',): return len(_items(v))
    if m == 'empty': return len(_items(v)) == 0
    if m in ('front', 'back') and _items(v): return _items(v)[0 if m == 'front' else -1]
    if m == 'getType': return _attr_type_of(v)
    raise Untranslated(('cppcomp-attr-meth', k, m))
class ESetV:         # DenseSet<AffineExpr>（属性常量映射的结果集合）：元素键 ('d', p) / ('c', v)
    def __init__(s, keys): s.k = set(keys)
def _ekey(x):
    if isinstance(x, DimE): return ('d', x.p)
    if isinstance(x, ConstE): return ('c', x.v)
    raise Untranslated(('cppcomp', '复合仿射表达式集合'))
class PMap:           # 内部构造的仿射映射（compressUnusedDims / inversePermutation 的结果）：维数、符号数、结果 [('d',p)|('c',v)|('x',None)]
    def __init__(s, nd, ns, res): s.nd, s.ns, s.res = nd, ns, list(res)
def _map_res(mp):
    """映射结果 → [('d', 位置) | ('c', 常数) | ('x', 用到的维集合)]（属性常量，具体求值）。"""
    if isinstance(mp, PMap): return mp.res
    ir, _ = _ir()
    def one(e):
        if ir.AffineDimExpr.isinstance(e): return ('d', ir.AffineDimExpr(e).position)
        if ir.AffineConstantExpr.isinstance(e): return ('c', ir.AffineConstantExpr(e).value)
        return ('x', frozenset(int(x) for x in re.findall(r'\bd(\d+)\b', str(e))))
    return _with(lambda: [one(e) for e in mp.results])
def _map_nds(mp): return (mp.nd, mp.ns) if isinstance(mp, PMap) else _with(lambda: (mp.n_dims, mp.n_symbols))
def _map_inv(mp):          # mlir::inversePermutation（AffineMap.cpp）：空映射原样；带符号 ⇒ 断言；某输入维未被结果覆盖 ⇒ 空 AffineMap（None）
    if mp is None: return None
    nd, ns = _map_nds(mp); R = _map_res(mp)
    if nd == 0 and ns == 0 and not R: return mp
    if ns: return 'assert'
    ex = [None] * nd
    for i, (k, v) in enumerate(R):
        if k == 'd' and ex[v] is None: ex[v] = ('d', i)
    seen = [x for x in ex if x is not None]
    return None if len(seen) != nd + ns else PMap(len(R), 0, seen)
def _map_compress(mp):     # mlir::compressUnusedDims：删去所有结果都未用到的维并重编号（getUnusedDimsBitVector + projectDims）
    R = _map_res(mp); nd, ns = _map_nds(mp)
    used = sorted({v for k, v in R if k == 'd'} | {d for k, v in R if k == 'x' for d in v}); ren = {d: i for i, d in enumerate(used)}
    return PMap(len(used), ns, [('d', ren[v]) if k == 'd' else ('x', frozenset(ren[d] for d in v)) if k == 'x' else (k, v) for k, v in R])
def _map_proj_perm(mp, zero_ok=False):   # AffineMap::isProjectedPermutation
    R = _map_res(mp); ds = [v for k, v in R if k == 'd']
    if _map_nds(mp)[1] or len(ds) != len(set(ds)): return False
    return all(k == 'd' or (zero_ok and k == 'c' and v == 0) for k, v in R)
def _map_meth(mp, m):
    if m == 'getContext': return ('ctx',)
    if m == 'getResults': return [DimE(v) if k == 'd' else ConstE(v) if k == 'c' else OtherE() for k, v in _map_res(mp)]
    if m == 'isProjectedPermutation': return _map_proj_perm(mp)
    if m == 'isEmpty': return _map_nds(mp) == (0, 0) and not _map_res(mp)
    if isinstance(mp, PMap):
        if m == 'getNumDims': return mp.nd
        if m == 'getNumSymbols': return mp.ns
        if m == 'getNumResults': return len(mp.res)
        if m == 'getNumInputs': return mp.nd + mp.ns
        raise Untranslated(('cppcomp-map-meth', m))
    if m == 'getNumDims': return _with(lambda: mp.n_dims)
    if m == 'getNumSymbols': return _with(lambda: mp.n_symbols)
    if m == 'getNumResults': return _with(lambda: len(mp.results))
    if m == 'getNumInputs': return _with(lambda: mp.n_dims + mp.n_symbols)
    if m == 'isPermutation': return _with(lambda: mp.is_permutation)
    if m == 'isIdentity': return _with(lambda: mp.is_identity)
    raise Untranslated(('cppcomp-map-meth', m))
class OptV:           # dyn_cast<X>(v)：值 + 成功条件
    def __init__(s, v, c): s.v, s.c = v, c

def _camel_get(n): return 'get' + ''.join(p[:1].upper() + p[1:] for p in n.split('_'))

def _elem(t): return z3.If(isSh(t), el(t), t)
# 类型方法表：名字 → (接收者 Ty 项, 实参) → 值。语义即 MLIR 同名方法；登记一次。
TMETH = {
    'getEncoding': lambda t: Ty.en(t),
    'getRank': lambda t: rk(t),
    'getElementType': lambda t: TyV(z3.If(Ty.is_Cx(t), Ty.ci(t), el(t))),     # ShapedType / ComplexType::getElementType
    'getShape': lambda t: ShapeV(t),
    'getNumDynamicDims': lambda t: SF._numdyn(t),
    'hasStaticShape': lambda t: SF._static(t),
    'getDimSize': lambda t, k: SF._dsat(SF._col(t, k)),           # 动态维返回 ShapedType::kDynamic（词汇列里记 −1）
    'isDynamicDim': lambda t, k: SF._col(t, k) == -1,
    'getLayout': lambda t: LayoutV(t),
    'getMemorySpace': lambda t: Ty.ms(t),
    'getNumElements': lambda t: SF._numel(t),
    'isIndex': lambda t: isIdx(t),
    'isSignlessInteger': lambda t, *w: z3.And(SF.signless_int(t), *( [Ty.iw(t) == w[0]] if w else [])),
    'isIntOrFloat': lambda t: z3.Or(isI(t), isF(t)),
    'isIntOrIndex': lambda t: z3.Or(isI(t), isIdx(t)),
    'isSignless': lambda t: Ty.isg(t) == SF.SIGNLESS,          # IntegerType::isSignless（接收者已 cast 为 IntegerType）
    'getWidth': lambda t: SF.width(t),                          # IntegerType/FloatType::getWidth
    'isScalable': lambda t: SF._any_scal(t),                    # VectorType::isScalable
    'getScalableDims': lambda t: ScalV(t),
    'getNumScalableDims': lambda t: SF._nscal(t),               # VectorType::getNumScalableDims = count(scalableDims)；rk > W 尾列按复制计
    'getElementTypeBitWidth': lambda t: SF.width(el(t)),         # ShapedType::getElementTypeBitWidth（int/float；其他类型 MLIR 断言）
    'getIntOrFloatBitWidth': lambda t: SF.width(t),
    'isLastDimUnitStride': lambda t: SF._last_unit(t),          # MemRefType::isLastDimUnitStride
    'isStrided': lambda t: SF._so(t)[0],                        # MemRefType::isStrided（getStridesAndOffset 成功）
}
ISA = {'ComplexType': Ty.is_Cx, 'ScalableVectorType': lambda t: z3.And(isV(t), SF._any_scal(t)), 'FixedVectorType': lambda t: z3.And(isV(t), z3.Not(SF._any_scal(t))), 'VectorType': isV, 'MemRefType': lambda t: z3.And(isM(t), rk(t) >= 0), 'BaseMemRefType': isM,
       'UnrankedMemRefType': lambda t: z3.And(isM(t), rk(t) < 0), 'RankedTensorType': lambda t: z3.And(isT(t), rk(t) >= 0),
       'TensorType': isT, 'ShapedType': isSh, 'IntegerType': isI, 'IndexType': isIdx, 'FloatType': isF,
       'VectorElementTypeInterface': lambda t: z3.Or(isI(t), isIdx(t), isF(t), z3.And(Ty.is_Ext(t), Ty.ve(t)))}     # BuiltinTypes.td：Integer、Index、FloatTypeInterface 的浮点类型；外部类型按 ve 标记（如 !llvm.ptr）
# helper 函数表：MLIR 自由函数 → 词汇原语（注明来源）
def _helper(name, args):
    if name == 'isSupportedCombiningKind':           # VectorOps.cpp isSupportedCombiningKind
        return SF._comb_ok(SF._kind(), _ty(args[1]))
    if name == 'getElementTypeOrSelf': return TyV(_elem(_ty(args[0])))      # IR/TypeUtilities.cpp
    if name in ('isPowerOf2_32', 'isPowerOf2_64'):                          # llvm/MathExtras.h；实参为图给定常量
        if not isinstance(args[0], int): raise Untranslated(('cppcomp-helper', name))
        return args[0] > 0 and args[0] & (args[0] - 1) == 0
    if name in ('static_cast', 'size_t', 'int64_t', 'unsigned', 'int', 'uint64_t') and len(args) == 1: return args[0]    # 函数式转换
    if name in ('get',) and False: pass
    if name == 'verifyCompatibleShape' and len(args) == 2 and all(isinstance(x, ShapeV) for x in args):   # IR/TypeUtilities.cpp verifyCompatibleShape(ArrayRef<int64_t>, ArrayRef<int64_t>)
        a, b = args[0].t, args[1].t
        return LR(z3.And(rk(a) == rk(b), *[z3.Implies(j < rk(a), SF._dc(a, b, j)) for j in range(SF.RMAX)]))
    if name == 'verifyCompatibleShape' and len(args) == 2:        # IR/TypeUtilities.cpp verifyCompatibleShape(Type, Type)
        a, b = _ty(args[0]), _ty(args[1])
        dims_ok = z3.Or(rk(a) < 0, rk(b) < 0, z3.And(rk(a) == rk(b), *[z3.Implies(j < rk(a), SF._dc(a, b, j)) for j in range(SF.RMAX)]))
        return LR(z3.If(isSh(a), z3.And(isSh(b), dims_ok), z3.Not(isSh(b))))     # 都非 shaped 为真；恰一个 shaped 为假；有无秩者为真
    if name == 'verifyCompatibleShapes' and len(args) == 2:      # IR/TypeUtilities.cpp verifyCompatibleShapes(TypeRange, TypeRange)；单个 Type 隐式转为一元范围
        xs = [list(a) if isinstance(a, RangeV) else [a] for a in args]
        if len(xs[0]) != len(xs[1]): return LR(z3.BoolVal(False))
        return LR(z3.And(*[_helper('verifyCompatibleShape', [x, y]).c for x, y in zip(*xs)]))
    if name == 'getNumElements' and len(args) == 1: return SF._numel(_ty(args[0]))   # ShapedType::getNumElements / 同名本地 helper
    if name == 'getI1SameShape': return TyV(SF.i1same(_ty(args[0])))        # IR/TypeUtilities.cpp
    if name == 'isDynamic': return z3.IntVal(F.KDYN) == args[0]                # ShapedType::isDynamic
    if name == 'isStatic': return z3.IntVal(F.KDYN) != args[0]
    if name == 'failed' and isinstance(args[0], LR): return z3.Not(args[0].c)
    if name == 'failed' and isinstance(args[0], OptV): return z3.Not(args[0].c)
    if name == 'succeeded' and isinstance(args[0], OptV): return args[0].c
    if name == 'succeeded' and isinstance(args[0], LR): return args[0].c
    raise Untranslated(('cppcomp-helper', name))

def _ty(v):
    if isinstance(v, OptV): return _ty(v.v)
    if isinstance(v, BldV): return v.build()
    if isinstance(v, TyV): return v.t
    if isinstance(v, RangeV) and len(v) == 1: return _ty(v[0])
    raise Untranslated(('cppcomp-type', type(v).__name__))

class Comp:
    def __init__(s, dia, opname, groups):
        s.dia, s.op = dia, opname
        S0 = SF.O.lookup(opname)[1]; s.S0 = S0
        s.ports = {}; s.opd, s.res = [], []
        for (nm, *_), g in zip(S0['ins'], groups[:len(S0['ins'])]): s.ports[nm] = RangeV(TyV(t) for t in g); s.opd += list(g)
        for (nm, *_), g in zip(S0['outs'], groups[len(S0['ins']):]): s.ports[nm] = RangeV(TyV(t) for t in g); s.res += list(g)
        s.own = C.inline_methods(dia, opname); s.inl = {**C.iface_methods(dia, opname), **s.own}; s.depth = 0; s.crash = []   # 接口方法缺省体（op 自己的定义优先）
        s.cls = C.verify_source(dia, opname)[0]                                # op 的 C++ 类名：out-of-line 方法 Cls::m 优先于接口缺省体
    # ── 表达式
    def ex(s, e, env):
        k = e[0]
        if k == 'lit': return e[1]
        if k == 'this': return OpV()
        if k == 'id':
            if e[1] in env: return env[e[1]]
            if e[1] in ('true', 'false'): return z3.BoolVal(e[1] == 'true')
            if e[1] == 'this': return OpV()
            if e[1] in ('ShapedType::kDynamic', 'kDynamic'): return z3.IntVal(F.KDYN)
            if e[1].endswith('kPoisonIndex'): return z3.IntVal(-1)
            if e[1] in ('std::nullopt', 'nullopt'): return ('nullopt',)
            ev_ = _enum_value(s.dia, e[1])
            if ev_ is not None: return ev_
            if e[1].split('::')[0] in CENUMS and e[1].count('::') == 1:        # 头文件里的 C++ 枚举（取其次序值）
                return z3.IntVal(CENUMS[e[1].split('::')[0]].index(e[1].split('::')[1]))
            if e[1] == 'isExpansion': return 'expand_shape' in s.op     # ReshapeOps 模板形参 isExpansion = std::is_same<Op, ExpandShapeOp>
            if e[1] in ('ShapedType::isDynamic', 'ShapedType::isStatic'): return ('fn', e[1].split('::')[-1])    # 词汇中动态维记 −1（getDimSize 同此约定）
            if e[1] in ('isZeroInteger', 'mlir::isZeroInteger', 'isOneInteger', 'mlir::isOneInteger'): return ('fn', e[1].split('::')[-1])
            raise Untranslated(('cppcomp-id', e[1]))
        if k == 'post' and e[1][0] == 'idx' and e[1][1][0] == 'id' and isinstance(env.get(e[1][1][1]), MapV):   # m[k]++ / m[k]--
            m_ = env[e[1][1][1]]; key = s.num(s.ex(e[1][2], env)); old = m_.get(key)
            env[e[1][1][1]] = MapV(m_.es + [(key, z3.IntVal(e[2]))]); return old
        if k == 'post' and e[1][0] == 'id' and e[1][1] in env:          # x++ / x--：返回旧值
            old = env[e[1][1]]; env[e[1][1]] = s.num(old) + e[2] if not isinstance(old, int) else old + e[2]; return old
        if k == 'un' and e[1] in ('++', '--') and e[2][0] == 'id' and e[2][1] in env:
            v = env[e[2][1]]; v = v + (1 if e[1] == '++' else -1); env[e[2][1]] = v; return v
        if k == 'un' and e[1] == '&' and e[2][0] == 'id' and isinstance(env.get(e[2][1]), OpdV): return env[e[2][1]]   # &opOperand
        if k == 'un' and e[1] == '&' and e[2][0] == 'id': return ('ref', e[2][1])     # 取址（只作诊断输出参数）
        if k == 'un':
            a = s.ex(e[2], env)
            if isinstance(a, OpV) and e[1] == '*': return a
            if isinstance(a, OpdV) and e[1] in ('&', '*'): return a
            if isinstance(a, tuple) and a[:1] == ('it',) and e[1] == '*':     # *it
                if 0 <= a[2] < len(a[1]): return a[1][a[2]]
                s.crash.append(s.pc_now); return a[1][0] if a[1] else None
            if isinstance(a, OptV) and e[1] == '*': return a.v            # FailureOr/Optional 解引用（调用方先判 failed）
            if isinstance(a, (TyV, SatV)) and e[1] == '*': return a
            if e[1] == '!': return z3.Not(s.b(a))
            if e[1] == '-': return -a
            raise Untranslated(('cppcomp-un', e[1]))
        if k == 'bin':
            op = e[1]
            if op in ('+', '-') and e[2][0] in ('call', 'id'):                # 迭代器算术 it ± k
                a_ = s.ex(e[2], env)
                if isinstance(a_, tuple) and a_[:1] == ('it',):
                    k_ = s.concrete(s.ex(e[3], env)); return ('it', a_[1], a_[2] + (k_ if op == '+' else -k_))
            if op == '<<':                       # 诊断流：emitOpError(...) << x 仍是错误
                a = s.ex(e[2], env)
                if _is_err(a): return a
                if isinstance(a, tuple) and a[:1] == ('str',): return a           # 文本流 os << x
                s.no('<<')
            if op in ('&&', '||'):
                a = s.b(s.ex(e[2], env)); a_s = z3.simplify(a)          # 短路：左边已定时不求右边（右边可能越界）
                if op == '&&' and z3.is_false(a_s) or op == '||' and z3.is_true(a_s): return a_s
                b = s.b(s.ex(e[3], env)); return z3.And(a, b) if op == '&&' else z3.Or(a, b)
            a, b = s.ex(e[2], env), s.ex(e[3], env)
            if isinstance(a, SatV) or isinstance(b, SatV):          # SaturatedInteger 运算（mlir/Support/SaturatedInteger.h；? 为饱和值）
                x, y = (a.v if isinstance(a, SatV) else s.num(a)), (b.v if isinstance(b, SatV) else s.num(b))
                if op == '+': return SatV(z3.If(z3.Or(x == F.KDYN, y == F.KDYN), F.KDYN, x + y))
                if op == '*': return SatV(SF._smul(x, y))
                if op in ('==', '!='): r = x == y; return r if op == '==' else z3.Not(r)
                s.no('Saturated ' + op)
            if op in ('==', '!='):
                r = s.eq(a, b); return r if op == '==' else z3.Not(r)
            if op in ('|', '&', '^'):                                     # 按位运算：只支持布尔（bool |= …）
                isb = lambda x: isinstance(x, bool) or z3.is_expr(x) and z3.is_bool(x)
                if not (isb(a) and isb(b)): s.no('整数按位 ' + op)
                a, b = s.b(a), s.b(b); return z3.Or(a, b) if op == '|' else z3.And(a, b) if op == '&' else z3.Xor(a, b)
            a, b = s.num(a), s.num(b)
            if op in ('%', '/'):                 # C++ 向零截断；除数为 0 ⇒ 崩溃（计入拒绝）
                s.crash.append(z3.And(s.pc_now, b == 0))
                q = z3.If(a >= 0, z3.If(b > 0, a / b, -(a / -b)), z3.If(b > 0, -((-a) / b), (-a) / (-b)))
                return a - b * q if op == '%' else q
            return {'<': lambda: a < b, '>': lambda: a > b, '<=': lambda: a <= b, '>=': lambda: a >= b,
                    '+': lambda: a + b, '-': lambda: a - b, '*': lambda: a * b}.get(op, lambda: s.no('bin ' + op))()
        if k == '__v': return e[1]
        if k == 'call': return s.call(e[1], [x for x in e[2]], env)
        if k == 'idx':
            b, i = s.ex(e[1], env), s.ex(e[2], env)
            if not isinstance(i, int) and not isinstance(b, (ShapeV, MapV)): i = s.concrete(i, must=False)
            if isinstance(i, bool): i = int(i)
            if isinstance(b, MapV): return b.get(s.num(i))
            if isinstance(b, (ShapeV, ShapeL)) and s.depth == 0 and not getattr(s, 'sym_branch', False):   # ArrayRef::operator[] 越界 ⇒ 断言失败（崩溃，计入拒绝）；仅 op 自身 verify 体；内联 helper 与符号展开分支内路径条件不全，不计（同 AV 越界）
                r0_ = rk(b.t) if isinstance(b, ShapeV) else b.r; i0_ = s.num(i)
                s.crash.append(z3.And(s.pc_now, z3.Or(i0_ < 0, i0_ >= r0_)))
            if isinstance(b, OptV) and isinstance(b.v, SetV): b = b.v
            if isinstance(b, SetV) and isinstance(i, int): return b.has(i)
            if isinstance(b, (StridesV, ShapeL)) and not isinstance(i, int):      # 符号下标：按列选择（秩 > W 时不精确，记入 rank_window）
                SF.SHIFT_OPS.add(SF._CUR_OP[0]); cs_ = b.cols; r_ = cs_[SF.RMAX - 1]
                for q in range(SF.RMAX - 2, -1, -1): r_ = z3.If(s.num(i) == q, cs_[q], r_)
                return SF._dsat(r_) if isinstance(b, ShapeL) else r_
            if isinstance(b, ShapeV): return SF._dsat(SF._col(b.t, i))
            if isinstance(b, ScalV) and not isinstance(i, int): return SF._col(b.t, i, F.SCAL) == 1
            if isinstance(b, ShapeL) and isinstance(i, int): return SF._dsat(b.cols[min(i, SF.RMAX - 1)])
            if isinstance(b, RangeV) and isinstance(i, int): return b[i]
            if isinstance(b, AV) and isinstance(i, int):
                xs_ = _items(b)
                if i < len(xs_): return xs_[i]
                if s.depth > 0 or getattr(s, 'sym_branch', False): return z3.FreshInt('oob')   # 越界下标只出现在被路径条件排除的展开分支（如接口 verify 已要求个数 = 秩）；取任意值
                return xs_[i]
            if isinstance(b, list) and isinstance(i, int): return b[i]
            if isinstance(b, ListL) and isinstance(i, int): return b.xs[i]
            if isinstance(b, ScalV) and isinstance(i, int): return F.SCAL[min(i, SF.RMAX - 1)](b.t) == 1
            if isinstance(b, StridesV) and isinstance(i, int): return b.cols[min(i, SF.RMAX - 1)]
            s.no('下标')
        if k == 'lambda': return ('lambda', e[1], e[2], env)
        if k == 'tid' and e[1].split('::')[-1] == 'IsaPred': return ('isapred', list(e[2]))   # llvm::IsaPred<X>：谓词对象
        if k == 'ctor' and re.match(r'SmallVector<\s*int64_t', e[1]) and len(e[2]) == 2:   # SmallVector<int64_t>(n, v)
            n = s.concrete(s.ex(e[2][0], env), must=False); v = s.num(s.ex(e[2][1], env))
            if n is None or not isinstance(n, int):                   # 符号长度（如 getOutputOperandRank()）：秩外列为 0
                n = s.num(s.ex(e[2][0], env)); vv = z3.If(v == F.KDYN, -1, v)
                s.crash.append(z3.And(s.pc_now, n > SF.RMAX - 1))      # 秩 ≥ W 不精确：保守计入拒绝
                return ShapeL(n, [z3.If(j < n, vv, 0) for j in range(SF.RMAX)])
            if n > SF.RMAX: s.no('构造形状过长')
            return ShapeL(n, [z3.If(v == F.KDYN, -1, v)] * n + [z3.IntVal(0)] * (SF.RMAX - n), [v] * n + [z3.IntVal(0)] * (SF.RMAX - n))
        if k == 'ctor' and re.match(r'SmallVector<\s*int64_t', e[1]) and len(e[2]) == 1:   # SmallVector<int64_t>(shape)：拷贝
            v = s.ex(e[2][0], env)
            if isinstance(v, (ShapeV, ShapeL)): r_, c_ = s.shape_cols(v); return ShapeL(r_, list(c_))
            if isinstance(v, int) or z3.is_expr(v) and z3.is_int(v):          # SmallVector<int64_t>(n)：n 个 0
                return ShapeL(v, [z3.IntVal(0)] * SF.RMAX, [z3.IntVal(0)] * SF.RMAX)
        if k == 'ctor' and re.match(r'(llvm::)?(Small)?DenseSet<\s*int64_t\s*>', e[1]) and len(e[2]) == 2 and e[2][0] == ('id', 'llvm::from_range'):   # DenseSet<int64_t>(from_range, xs)：元素须为常数（属性）
            v_ = s.ex(e[2][1], env)
            xs_ = _items(v_) if isinstance(v_, AV) else list(v_) if isinstance(v_, list) else None
            if xs_ is None and isinstance(v_, ShapeL) and isinstance(v_.r, int): xs_ = v_.cols[:v_.r]
            if xs_ is None: s.no('DenseSet 构造')
            return ESetV(s.concrete(x) for x in xs_)
        if k == 'ctor' and re.match(r'(llvm::)?DenseSet<\s*AffineExpr\s*>', e[1]) and len(e[2]) == 2:   # DenseSet<AffineExpr>(first, last)
            a_, b_ = s.ex(e[2][0], env), s.ex(e[2][1], env)
            if not (isinstance(a_, tuple) and a_[:1] == b_[:1] == ('it',) and a_[1] is b_[1]): s.no('DenseSet 构造')
            return ESetV(_ekey(x) for x in a_[1][a_[2]:b_[2]])
        if k == 'ctor' and re.match(r'SmallVector<\s*(AffineMap|AffineExpr|OpFoldResult|Value|Type)\b', e[1]) and len(e[2]) == 1:   # SmallVector<X>(range)：拷贝；SmallVector<X>(n)：n 个空元素
            v_ = s.ex(e[2][0], env)
            if isinstance(v_, (list, RangeV)): return list(v_)
            if isinstance(v_, ListL): return list(v_.xs)
            return [None] * s.concrete(v_)
        if k == 'ctor' and (e[1] or '').split('::')[-1] in ('raw_string_ostream', 'raw_svector_ostream'): return ('str', 'os')   # 诊断文本流
        if k == 'ctor' and (e[1] or '').split('::')[-1] in ('Builder', 'OpBuilder') and len(e[2]) == 1: return ('builder',)   # Builder b(op)：只用于构造属性
        if k == 'ctor' and re.match(r'(llvm::)?SmallBitVector', e[1]) and len(e[2]) == 1:   # llvm::SmallBitVector(n)：全 0
            v_ = SetV(); v_.n = s.concrete(s.ex(e[2][0], env)); return v_
        if k == 'ctor' and re.match(r'SmallVector<\s*bool', e[1]) and len(e[2]) == 2:   # SmallVector<bool>(n, false)：位集（下标须为常数）
            if not z3.is_false(z3.simplify(s.b(s.ex(e[2][1], env)))): s.no('bool 向量初值')
            v_ = SetV(); v_.n = s.concrete(s.ex(e[2][0], env), must=False); return v_
        if k == 'cast_c': return s.ex(e[2], env)
        if k == 'brace':
            if re.match(r'(llvm::)?SmallVector$', e[1] or ''): return [s.ex(x, env) for x in e[2]]   # SmallVector<标量>{…}
            if e[1] == 'enum' and all(x[0] == 'id' for x in e[2]):                    # 局部 enum E { a, b, … }：枚举量依次取 0, 1, …
                for i_, x in enumerate(e[2]): env[x[1]] = i_
                return None
            if e[1] in (None,) and len(e[2]) == 2:                                      # {first, last} 迭代器区间构造
                a_, b_ = s.ex(e[2][0], env), s.ex(e[2][1], env)
                if isinstance(a_, tuple) and isinstance(b_, tuple) and a_[:1] == b_[:1] == ('it',) and a_[1] is b_[1]: return list(a_[1][a_[2]:b_[2]])
            if e[1] in (None,) : return ListL([s.ex(x, env) for x in e[2]])
            if e[1].split('::')[-1] == 'MemRefLayoutAttrInterface' and not e[2]: return ('idlayout',)
            s.no(f'brace {e[1]!r}')
        if k == 'mem':
            b_ = s.ex(e[1], env)
            if isinstance(b_, StructV) and e[2] in b_.f and b_.f[e[2]] is not None: return b_.f[e[2]]
            if isinstance(b_, tuple) and len(b_) == 2 and e[2] in ('first', 'second') and not (b_ and isinstance(b_[0], str)): return b_[0 if e[2] == 'first' else 1]   # std::pair
            if isinstance(b_, SatV) and e[2] == 'saturated': return b_.v == F.KDYN
            raise Untranslated(('cppcomp-field', e[2]))
        if k == '?':
            c = s.b(s.ex(e[1], env)); cs = z3.simplify(c)
            if z3.is_true(cs): return s.ex(e[2], env)          # 条件由图给定（如可选端口是否给出）：只求所取分支
            if z3.is_false(cs): return s.ex(e[3], env)
            a, b = s.ex(e[2], env), s.ex(e[3], env)
            if isinstance(a, OptV) or isinstance(b, OptV):
                ca = a.c if isinstance(a, OptV) else z3.BoolVal(True); cb = b.c if isinstance(b, OptV) else z3.BoolVal(True)
                return OptV(TyV(z3.If(c, _ty(a), _ty(b))), z3.If(c, ca, cb))
            if isinstance(a, (TyV, RangeV, OptV)) or isinstance(b, (TyV, RangeV, OptV)): return TyV(z3.If(c, _ty(a), _ty(b)))
            if isinstance(a, ShapeV) or isinstance(b, ShapeV): s.no('?: 形状')
            return z3.If(c, s.b(a), s.b(b)) if (z3.is_expr(a) and z3.is_bool(a)) or isinstance(a, bool) else z3.If(c, s.num(a), s.num(b))
        s.no(k if not _os.environ.get('DBG_NO') else str(e)[:200])
    def no(s, what): raise Untranslated(('cppcomp', str(what)[:60]))
    def b(s, v):
        if v is None: return z3.BoolVal(False)                          # nullptr
        if isinstance(v, str) or isinstance(v, tuple) and v and v[0] == 'str': return z3.BoolVal(True)   # 字符串字面量（assert 消息）
        if isinstance(v, OptV): return v.c
        if isinstance(v, LR): s.no('LogicalResult 作条件')
        if isinstance(v, AV): return z3.BoolVal(True)                  # 属性存在（图给定）
        if isinstance(v, TyV): return z3.BoolVal(True)                 # 非空类型
        if isinstance(v, (DimE, ConstE, OtherE)): return z3.BoolVal(True)   # 非空 AffineExpr
        if isinstance(v, tuple) and v and v[0] == 'ref': return z3.BoolVal(True)
        if isinstance(v, tuple) and v and v[0] == 'map': return z3.BoolVal(v[1] is not None)   # AffineMap 的 bool：非空映射
        if isinstance(v, RangeV): return z3.BoolVal(len(v) > 0)       # 可选端口：是否给出由图定
        if isinstance(v, bool): return z3.BoolVal(v)
        if isinstance(v, int): return z3.BoolVal(v != 0)
        if isinstance(v, z3.ArithRef): return v != 0
        if z3.is_bool(v): return v
        s.no('非布尔条件')
    def cbool(s, g, pc):
        """路径条件下 g 恒真/恒假时给 True/False，否则 None。"""
        gs = z3.simplify(s.b(g))
        if z3.is_true(gs): return True
        if z3.is_false(gs): return False
        P = z3.And(*pc)
        for want in (True, False):
            sv = z3.Solver(); sv.set(timeout=5000); sv.add(P, z3.Not(gs) if want else gs)
            if sv.check() == z3.unsat: return want
        return None
    sym_branch = 0
    def concrete(s, x, must=True):
        """在当前路径条件下 x 恒为某常数时取该常数（如属性个数已定出秩）；否则 must 时不译、非 must 时原样返回。"""
        if isinstance(x, int): return x
        xs = z3.simplify(s.num(x))
        if z3.is_int_value(xs): return xs.as_long()
        sv = z3.Solver(); sv.set(timeout=5000); sv.add(getattr(s, 'pc_now', z3.BoolVal(True)), *SF.wf_all(xs) if hasattr(SF, 'wf_all') else [])
        if sv.check() == z3.sat:
            v = sv.model().eval(xs, model_completion=True); sv.add(xs != v)
            if sv.check() == z3.unsat: return v.as_long()
        if must: s.no('非常数')
        return x
    def num(s, v):
        if isinstance(v, bool): return z3.IntVal(int(v))
        if isinstance(v, int): return z3.IntVal(v)
        if isinstance(v, z3.ArithRef): return v
        s.no('非整数 ' + type(v).__name__ + ' ' + repr(v)[:30])
    def eq(s, a, b):
        if isinstance(a, OpV) and isinstance(b, OpV): return z3.BoolVal(True)   # 同一 op
        if isinstance(a, (DimE, ConstE)) and isinstance(b, (DimE, ConstE)):   # AffineExpr ==（唯一化：同类同值即同一表达式）
            if type(a) is not type(b): return z3.BoolVal(False)
            return z3.BoolVal(a.p == b.p) if isinstance(a, DimE) else s.num(a.v) == s.num(b.v)
        if isinstance(a, ShapeV) and isinstance(b, ShapeV): return SF._shape_eq(a.t, b.t)
        if isinstance(a, LayoutV) and isinstance(b, LayoutV): return SF._lay_eq(a.t, b.t)
        if isinstance(a, CanonV) and isinstance(b, CanonV): return SF._canon_ty_eq(a.t, b.t)
        if isinstance(a, (ShapeV, ShapeL)) and isinstance(b, (ShapeV, ShapeL)):
            r1, c1 = s.shape_cols(a); r2, c2 = s.shape_cols(b)
            return z3.And(r1 == r2, *[z3.Implies(j < r1, c1[j] == c2[j]) for j in range(SF.RMAX)])
        if isinstance(a, RangeV) and isinstance(b, RangeV):
            return z3.BoolVal(False) if len(a) != len(b) else z3.And(*[_ty(x) == _ty(y) for x, y in zip(a, b)])
        if isinstance(a, (TyV, RangeV, OptV)) or isinstance(b, (TyV, RangeV, OptV)): return _ty(a) == _ty(b)
        if isinstance(a, ESetV) and isinstance(b, ESetV): return z3.BoolVal(a.k == b.k)
        ismap = lambda x: isinstance(x, tuple) and x[:1] == ('map',)
        if isinstance(a, list) and isinstance(b, list) and all(ismap(x) for x in a + b):    # SmallVector<AffineMap> 逐元素相等
            return z3.BoolVal(len(a) == len(b) and all(z3.is_true(s.eq(x, y)) for x, y in zip(a, b)))
        if ismap(a) and ismap(b):                                                           # AffineMap ==（属性常量）：维数、符号数、结果逐项
            if a[1] is None or b[1] is None: return z3.BoolVal(a[1] is None and b[1] is None)
            ra, rb = _map_res(a[1]), _map_res(b[1])
            if any(k == 'x' for k, _ in ra + rb): s.no('复合仿射表达式比较')
            return z3.BoolVal(_map_nds(a[1]) == _map_nds(b[1]) and ra == rb)
        if isinstance(a, AV) or isinstance(b, AV): s.no('属性比较')
        if a is None or b is None:                     # 与 nullptr 比较：&局部变量 非空
            if (a is None) == (b is None): return z3.BoolVal(True)
            if isinstance(a if b is None else b, tuple) and (a if b is None else b)[0] == 'ref': return z3.BoolVal(False)
        return s.num(a) == s.num(b) if not (z3.is_expr(a) and z3.is_bool(a)) else a == b
    def call(s, f, args, env):
        if f[0] == 'mem':                       # 接收者.方法(实参)
            recv = s.ex(f[1], env); m = f[2]
            if isinstance(recv, OpV): return s.call(('id', m), args, env)
            if isinstance(recv, OptV): recv = recv.v
            if isinstance(recv, AV): return _attr_meth(recv, m, [s.ex(a, env) for a in args])
            if isinstance(recv, (ShapeV, ShapeL, ScalV, ScalL)) and m == 'drop_front':
                n = s.ex(args[0], env) if args else 1; n = n if isinstance(n, int) else s.num(n)
                if isinstance(recv, ShapeV): return ShapeL(*_shift(rk(recv.t), [D(recv.t) for D in DIMS], n))
                if isinstance(recv, ScalV): return ScalL(*_shift(rk(recv.t), [F.SCAL[j](recv.t) for j in range(SF.RMAX)], n))
                return type(recv)(*_shift(recv.r, recv.cols, n))
            if isinstance(recv, ShapeL) and m == 'push_back' and isinstance(recv.r, int) and recv.r < SF.RMAX:
                x = s.num(s.ex(args[0], env))
                if s.sym_branch:                     # 符号分支内：写时复制（两支各自追加，分支后按条件合并）
                    if f[1][0] != 'id': s.no('分支内形状追加')
                    recv = ShapeL(recv.r, recv.cols, recv.raw); env[f[1][1]] = recv
                if recv.raw is not None and isinstance(recv.r, int): recv.raw[recv.r] = x
                recv.cols[recv.r] = z3.If(x == F.KDYN, -1, x); recv.r += 1; return None
            if isinstance(recv, (ShapeL, ScalL)) and m == 'push_back' and len(args) == 1 and (not isinstance(recv.r, int) or isinstance(recv, ScalL)):
                # 秩为符号（前面的追加带路径条件）：第 r 列写入（r ≥ W 时丢弃，秩 > W 不精确，记入 rank_window）
                if f[1][0] != 'id': s.no('符号追加接收者')
                x = s.ex(args[0], env); SF.SHIFT_OPS.add(SF._CUR_OP[0]) if not isinstance(recv.r, int) else None
                r0 = recv.r if not isinstance(recv.r, int) else z3.IntVal(recv.r)
                if isinstance(recv, ScalL): xv = s.b(x); nc = [z3.If(r0 == j, xv, recv.cols[j]) for j in range(SF.RMAX)]; env[f[1][1]] = ScalL(r0 + 1, nc); return None
                xv = s.num(x); nc = [z3.If(r0 == j, z3.If(xv == F.KDYN, -1, xv), recv.cols[j]) for j in range(SF.RMAX)]
                nr = [z3.If(r0 == j, xv, recv.raw[j]) for j in range(SF.RMAX)] if recv.raw is not None else None
                env[f[1][1]] = ShapeL(r0 + 1, nc, nr); return None
            if isinstance(recv, ShapeL) and m == 'reserve': return None
            if isinstance(recv, (ShapeV, ShapeL)) and m in ('begin', 'end') and not args: return (m, recv)
            if isinstance(recv, ShapeL) and m == 'append' and len(args) == 2:
                a0, a1 = s.ex(args[0], env), s.ex(args[1], env)
                if not (isinstance(a0, tuple) and a0[0] == 'begin' and isinstance(a1, tuple) and a1[0] == 'end' and (a0[1] is a1[1] or z3.eq(a0[1].t, a1[1].t))): s.no('append 形式')
                if isinstance(recv.r, int): return s.call(('id', 'append_range'), [('__v', recv), ('__v', a0[1])], env)
                if f[1][0] != 'id': s.no('append 接收者')
                k0 = recv.r; r2, c2 = s.shape_cols(a0[1]); W = SF.RMAX       # 前段秩为符号：拼接列 j = j < k0 ? 旧列 : 新列[j−k0]（秩 > W 时不精确，记入 rank_window）
                SF.SHIFT_OPS.add(SF._CUR_OP[0])
                def sel(i):
                    r_ = z3.IntVal(0)
                    for q in range(W - 1, -1, -1): r_ = z3.If(i == q, c2[q], r_)
                    return r_
                env[f[1][1]] = ShapeL(k0 + r2, [z3.If(j < k0, recv.cols[j], z3.If(j - k0 < r2, sel(j - k0), 0)) for j in range(W)]); return None
            if isinstance(recv, (ShapeV, ShapeL)) and m == 'equals' and len(args) == 1:
                r1, c1 = s.shape_cols(recv); r2, c2 = s.shape_cols(s.ex(args[0], env))
                return z3.And(r1 == r2, *[c1[j] == c2[j] for j in range(SF.RMAX)])
            if isinstance(recv, SegList) and m == 'push_back': recv.segs.append((z3.If(s.pc_now, 1, 0), _ty(s.ex(args[0], env)))); return None   # 段个数带路径条件
            if isinstance(recv, SegList) and m == 'append' and len(args) == 2: recv.segs.append((z3.If(s.pc_now, s.num(s.ex(args[0], env)), 0), _ty(s.ex(args[1], env)))); return None
            if isinstance(recv, MixA) and m in ('getInt', 'getValue', 'getSExtValue'): return recv.v
            if isinstance(recv, tuple) and recv and recv[0] == 'set' and m in ('getNumInputs', 'getNumDims', 'getNumSymbols'):
                nd_, ns_ = recv[1]; return {'getNumInputs': nd_ + ns_, 'getNumDims': nd_, 'getNumSymbols': ns_}[m]
            if recv == ('dl',) and m == 'getTypeSizeInBits' and len(args) == 1:      # 默认布局下的位宽；缺布局 ⇒ 致命（计入拒绝）
                b_ = SF.dl_bits(_ty(s.ex(args[0], env))); s.crash.append(z3.And(s.pc_now, b_ < 0)); return b_
            if isinstance(recv, list) and m == 'empty' and not args: return len(recv) == 0
            if type(recv) is list and m in ('drop_front', 'drop_back') and len(args) <= 1:   # 常量列表视图
                k_ = s.concrete(s.ex(args[0], env)) if args else 1
                return recv[k_:] if m == 'drop_front' else recv[:len(recv) - k_]
            if isinstance(recv, RangeV) and m in ('drop_front', 'drop_back'):
                k_ = s.concrete(s.ex(args[0], env)) if args else 1
                return RangeV(list(recv)[k_:] if m == 'drop_front' else list(recv)[:len(recv) - k_])
            if isinstance(recv, ListL) and m in ('empty', 'size') and not args: return len(recv.xs) == 0 if m == 'empty' else len(recv.xs)
            if isinstance(recv, ShapeL) and m == 'push_back' and not isinstance(recv.r, int):   # 秩为符号：写入第 r 列（r ≥ W−1 时写代表列，不精确）
                x = s.num(s.ex(args[0], env)); W = SF.RMAX
                if s.sym_branch:
                    if f[1][0] != 'id': s.no('分支内形状追加')
                    recv = ShapeL(recv.r, recv.cols, recv.raw); env[f[1][1]] = recv
                v_ = z3.If(x == F.KDYN, -1, x); r0 = recv.r
                recv.cols = [z3.If(r0 == j, v_, c) for j, c in enumerate(recv.cols[:W - 1])] + [z3.If(r0 >= W - 1, v_, recv.cols[W - 1])]
                recv.raw = None; recv.r = r0 + 1; SF.SHIFT_OPS.add(SF._CUR_OP[0]); return None
            if isinstance(recv, tuple) and recv[:1] == ('tbld',) and m == 'setShape' and len(args) == 1:   # Builder(t).setShape(形状)：保留元素类型与编码
                t_ = recv[1].t; return s.construct('RankedTensorType', [s.ex(args[0], env), TyV(Ty.el(t_)), Ty.en(t_)])
            if isinstance(recv, ShapeL) and m == 'resize' and len(args) == 2:   # resize(n, x)：截断或以 x 补齐（n 可为符号）
                n_ = s.num(s.ex(args[0], env)); x_ = s.num(s.ex(args[1], env)); r0 = recv.r
                if s.sym_branch: s.no('分支内 resize')
                recv.cols = [z3.If(j < n_, z3.If(j < r0, c, z3.If(x_ == F.KDYN, -1, x_)), 0) for j, c in enumerate(recv.cols)]
                if recv.raw is not None: recv.raw = [z3.If(j < n_, z3.If(j < r0, c, x_), 0) for j, c in enumerate(recv.raw)]
                recv.r = n_; SF.SHIFT_OPS.add(SF._CUR_OP[0]); return None
            if isinstance(recv, ShapeV) and m == 'drop_back':                # 去掉后 n 维（n > 秩 ⇒ 断言）
                n_ = s.ex(args[0], env) if args else 1; n_ = n_ if isinstance(n_, int) else s.num(n_)
                r_ = rk(recv.t); s.crash.append(z3.And(s.pc_now, r_ < n_))
                return ShapeL(r_ - n_, [z3.If(j < r_ - n_, D(recv.t), 0) for j, D in enumerate(DIMS)])
            if isinstance(recv, ShapeV) and m in ('back', 'front') and not args:
                s.pc_now = s.pc_now if hasattr(s, 'pc_now') else z3.BoolVal(True)
                i_ = 0 if m == 'front' else s.concrete(rk(recv.t) - 1, must=False)
                return SF._dsat(SF._col(recv.t, i_))
            if isinstance(recv, ShapeV) and m == 'take_back' and len(args) == 1:   # 后 k 个维（k 常数；秩 < k ⇒ 断言；列下标为符号，秩 > W 时不精确）
                k_ = s.concrete(s.ex(args[0], env)); r_ = rk(recv.t); cs_ = [D(recv.t) for D in DIMS]
                if k_ >= SF.RMAX: s.no('take_back 过长')
                s.crash.append(z3.And(s.pc_now, r_ < k_)); SF.SHIFT_OPS.add(SF._CUR_OP[0])
                def at_(i):
                    v_ = z3.IntVal(0)
                    for q in range(SF.RMAX - 1, -1, -1): v_ = z3.If(i == q, cs_[q], v_)
                    return z3.If(i >= SF.RMAX - 1, cs_[SF.RMAX - 1], v_)
                return ShapeL(k_, [at_(r_ - k_ + j) for j in range(k_)] + [z3.IntVal(0)] * (SF.RMAX - k_))
            if isinstance(recv, ShapeV) and m == 'take_front' and len(args) == 1 and s.concrete(s.ex(args[0], env), must=False) is None or isinstance(recv, ShapeV) and m == 'take_front' and len(args) == 1 and not isinstance(s.concrete(s.ex(args[0], env), must=False), int):   # 符号个数：前 n 维（n > 秩 ⇒ 断言）
                n_ = s.num(s.ex(args[0], env)); s.crash.append(z3.And(s.pc_now, z3.Or(n_ > rk(recv.t), n_ < 0)))
                return ShapeL(n_, [z3.If(j < n_, D(recv.t), 0) for j, D in enumerate(DIMS)])
            if isinstance(recv, ShapeV) and m in ('slice', 'take_front') and args:
                a_ = [s.concrete(s.ex(x, env)) for x in args]; st_, n_ = (a_[0], a_[1]) if m == 'slice' else (0, a_[0])
                if n_ > SF.RMAX: s.no('slice 过长')
                return ShapeL(n_, [SF._col(recv.t, st_ + j) for j in range(n_)] + [z3.IntVal(0)] * (SF.RMAX - n_))
            if isinstance(recv, (ShapeV, ShapeL)) and m in ('empty', 'size') and not args:
                r_ = rk(recv.t) if isinstance(recv, ShapeV) else recv.r
                return r_ == 0 if m == 'empty' else r_
            if isinstance(recv, list) and m == 'size' and not args: return len(recv)
            if isinstance(recv, list) and m == 'getAsValueRange' and not args and all(isinstance(x, tuple) and x[:1] == ('map',) for x in recv): return recv   # 缺省值已是映射列表
            if isinstance(recv, list) and m == 'emplace_back' and len(args) == 2:   # vector<pair> 追加
                if s.sym_branch: s.no('符号分支内列表追加')
                recv.append(tuple(s.ex(a, env) for a in args)); return None
            if isinstance(recv, list) and m in ('push_back', 'emplace_back') and len(args) == 1:
                if s.sym_branch: s.no('符号分支内列表追加')
                recv.append(s.ex(args[0], env)); return None
            if isinstance(recv, OpdV) and not args and m in ('getOperandNumber', 'get', 'getOwner'):
                return recv.i if m == 'getOperandNumber' else _VAL(recv.t) if m == 'get' else OpV()
            if isinstance(recv, OpV) and m == 'verifyImpl' and not args and s.depth < 8:   # cast<IndexingMapOpInterface>(op).verifyImpl()（延迟调用的接口 verify）：编译 Interfaces/IndexingMapOpInterface.cpp
                fs_ = [f_ for f_ in C.find_functions('', 'verifyImpl', extra=('Interfaces_IndexingMapOpInterface.cpp',))]
                if len(fs_) != 1: s.no('verifyImpl 源')
                s.depth += 1
                try: return s.run(C.parse_body(fs_[0][2]), {'this': OpV()}, value=True)
                finally: s.depth -= 1
            if recv == ('builder',) and m in ('getI64IntegerAttr', 'getIndexAttr') and len(args) == 1: return MixA(s.ex(args[0], env))   # 常量属性作 OpFoldResult
            if isinstance(recv, ESetV) and m == 'size' and not args: return len(recv.k)
            if isinstance(recv, ESetV) and m == 'insert' and len(args) == 1:     # 整数集合（元素须为常数）
                if s.sym_branch: s.no('符号分支内集合插入')
                recv.k.add(s.concrete(s.ex(args[0], env))); return None
            if isinstance(recv, ESetV) and m in ('count', 'contains') and len(args) == 1:
                x_ = s.ex(args[0], env)
                if isinstance(x_, (DimE, ConstE)): return z3.BoolVal(_ekey(x_) in recv.k) if m == 'contains' else int(_ekey(x_) in recv.k)
                x_ = s.num(x_); hit = z3.Or(z3.BoolVal(False), *[x_ == k_ for k_ in recv.k if isinstance(k_, int)])
                return hit if m == 'contains' else z3.If(hit, 1, 0)
            if isinstance(recv, RangeV) and m == 'getTypes' and not args: return recv
            if m in ('getSExtValue', 'getZExtValue') and not args and (isinstance(recv, int) or z3.is_expr(recv) and z3.is_int(recv)): return recv   # APInt 取值（已是整数）
            if isinstance(recv, list) and m in ('begin', 'end') and not args: return ('it', recv, 0 if m == 'begin' else len(recv))
            if isinstance(recv, list) and m == 'front' and recv: return recv[0]
            if isinstance(recv, list) and m == 'back' and recv: return recv[-1]
            if isinstance(recv, AMapV) and m == 'getNumDims': return recv.nd
            if isinstance(recv, AMapV) and m == 'getNumSymbols': return recv.ns
            if isinstance(recv, AMapV) and m == 'getNumResults': return len(recv.res)
            if isinstance(recv, AMapV) and m == 'getResults': return [DimE(p_) for p_ in recv.res]
            if isinstance(recv, DimE) and m == 'getPosition': return recv.p
            if isinstance(recv, ConstE) and m == 'getValue': return recv.v
            if isinstance(recv, EnumV) and m == 'index': return recv.i
            if isinstance(recv, EnumV) and m == 'value': return recv.x
            if isinstance(recv, StridesV) and m == 'size': return rk(recv.t)
            if isinstance(recv, RangeV) and m == 'front' and len(recv): return recv[0]
            if isinstance(recv, (TyV, RangeV, OptV)) and m == 'getStridesAndOffset' and len(args) == 2 and all(a[0] == 'id' for a in args):
                t = _ty(recv); ok, cols, off = SF._so(t)
                env[args[0][1]] = StridesV(t, cols); env[args[1][1]] = off; return LR(ok)
            if isinstance(recv, tuple) and recv and recv[0] == 'map' and m == 'compose' and len(args) == 1 and isinstance(s.ex(args[0], env), tuple) and s.ex(args[0], env)[:1] == ('map',):   # AffineMap::compose(AffineMap)：参数为结果全是常数/维的映射
                B_ = s.ex(args[0], env)[1]; RB = _map_res(B_); R = _map_res(recv[1])
                if any(k == 'x' for k, _ in R + RB): s.no('compose 复合表达式')
                return ('map', PMap(_map_nds(B_)[0], _map_nds(B_)[1], [RB[p_] if k == 'd' else (k, p_) for k, p_ in R]))
            if isinstance(recv, tuple) and recv and recv[0] == 'map' and m == 'compose' and len(args) == 1:   # AffineMap::compose(ArrayRef<int64_t>)：结果须化为常数，否则 cast 断言
                if recv[1] is None: s.crash.append(s.pc_now); return ShapeL(0, [z3.IntVal(0)] * SF.RMAX)   # 空映射（断言失败）
                R = _map_res(recv[1]); r_, c_ = s.shape_cols(s.ex(args[0], env))
                if any(k == 'x' for k, _ in R): s.no('compose 非简单结果')
                s.crash.append(z3.And(s.pc_now, z3.Or(*[r_ <= p_ for k, p_ in R if k == 'd'], z3.BoolVal(False))))
                return ShapeL(len(R), [c_[p_] if k == 'd' else z3.IntVal(p_) for k, p_ in R] + [z3.IntVal(0)] * (SF.RMAX - len(R)))
            if isinstance(recv, tuple) and recv and recv[0] == 'map' and m == 'getDimPosition' and len(args) == 1:   # cast<AffineDimExpr>(getResult(i)).getPosition()：越界或非维 ⇒ 断言
                R = _map_res(recv[1]); i_ = s.concrete(s.ex(args[0], env))
                if 0 <= i_ < len(R) and R[i_][0] == 'd': return R[i_][1]
                s.crash.append(s.pc_now); return 0
            if isinstance(recv, tuple) and recv and recv[0] == 'map' and m == 'getResult' and len(args) == 1:   # AffineMap::getResult(i)：下标越界 ⇒ 断言
                rs_ = _map_meth(recv[1], 'getResults'); i_ = s.concrete(s.ex(args[0], env))
                if 0 <= i_ < len(rs_): return rs_[i_]
                s.crash.append(s.pc_now); return ConstE(0)                 # 断言失败路径（已计入拒绝）：返回占位值
            if isinstance(recv, (DimE, ConstE, OtherE)) and m == 'isFunctionOfDim' and len(args) == 1:      # AffineExpr::isFunctionOfDim
                if isinstance(recv, OtherE): s.no('复合仿射表达式 isFunctionOfDim')
                return z3.BoolVal(isinstance(recv, DimE) and recv.p == s.concrete(s.ex(args[0], env)))
            if isinstance(recv, tuple) and recv and recv[0] == 'map' and m == 'print': return None   # 诊断打印
            if isinstance(recv, tuple) and recv and recv[0] == 'map': return _map_meth(recv[1], m)
            if isinstance(recv, list) and m == 'size': return len(recv)
            if isinstance(recv, list) and m == 'empty': return len(recv) == 0
            av = [s.ex(a, env) for a in args]
            if isinstance(recv, (TyV, RangeV)) and m == 'getType': return recv if isinstance(recv, TyV) else TyV(_ty(recv))
            if isinstance(recv, RangeV) and m in ('size',): return len(recv)
            if isinstance(recv, RangeV) and m == 'empty': return len(recv) == 0
            if isinstance(recv, LayoutV) and m == 'isIdentity': return SF._isid_src(recv.t)
            if isinstance(recv, LayoutV) and m == 'getAffineMap' and not args: return ('laymap', recv.t)
            if isinstance(recv, tuple) and recv[:1] == ('laymap',) and m == 'getNumSymbols' and not args: return Ty.ls(recv[1])   # 词汇：ls 即布局映射符号数（strided 时 = 动态步长/偏移个数）
            if m == 'getContext' and not args: return ('ctx',)
            if isinstance(recv, SatV) and m == 'asInteger' and not args: return recv.v
            if isinstance(recv, OptV) and isinstance(recv.v, SetV) and m in ('contains', 'count', 'size', 'test'): recv = recv.v
            if isinstance(recv, SetV) and m in ('set', 'reset') and len(args) == 1:          # SmallBitVector
                if f[1][0] != 'id': s.no('集合接收者')
                i_ = s.concrete(s.ex(args[0], env)); nm = SetV(recv.m); nm.n = recv.n
                nm.m[i_] = z3.Or(recv.has(i_), s.pc_now) if m == 'set' else z3.And(recv.has(i_), z3.Not(s.pc_now)); env[f[1][1]] = nm; return None
            if isinstance(recv, SetV) and m == 'size' and not args and recv.n is not None: return recv.n      # SmallBitVector::size = 位数
            if isinstance(recv, SetV) and m in ('any', 'none', 'all') and not args:
                cs_ = list(recv.m.values()); return z3.Or(z3.BoolVal(False), *cs_) if m == 'any' else z3.Not(z3.Or(z3.BoolVal(False), *cs_)) if m == 'none' else z3.And(*cs_)
            if isinstance(recv, SetV) and m == 'test' and len(args) == 1: m = 'contains'
            if isinstance(recv, SetV) and m == 'count' and not args: m = 'size'
            if isinstance(recv, SetV) and m == 'insert' and len(args) == 1:
                if f[1][0] != 'id': s.no('集合接收者')
                i_ = s.concrete(s.ex(args[0], env)); nm = SetV(recv.m); nm.n = recv.n; nm.m[i_] = z3.Or(recv.has(i_), s.pc_now); env[f[1][1]] = nm; return None
            if isinstance(recv, SetV) and m in ('contains', 'count') and len(args) == 1:
                i_ = s.ex(args[0], env); i_ = s.concrete(i_, must=False)
                if isinstance(i_, int): return recv.has(i_) if m == 'contains' else z3.If(recv.has(i_), 1, 0)
                return z3.Or(*[z3.And(i_ == k_, c_) for k_, c_ in recv.m.items()]) if m == 'contains' else z3.If(z3.Or(*[z3.And(i_ == k_, c_) for k_, c_ in recv.m.items()]), 1, 0)
            if isinstance(recv, SetV) and m == 'size' and not args: return z3.Sum([z3.IntVal(0)] + [z3.If(c_, 1, 0) for c_ in recv.m.values()])
            if isinstance(recv, SatV) and m == 'desaturate' and len(args) == 1:    # 饱和者让位；两者皆具体则须相等，否则失败
                o = s.ex(args[0], env); x, y = recv.v, o.v
                return OptV(SatV(z3.If(x == F.KDYN, y, x)), z3.Or(x == F.KDYN, y == F.KDYN, x == y))
            if isinstance(recv, (TyV, OptV, BldV)) and m == 'canonicalizeStridedLayout' and not args: return CanonV(_ty(recv))
            if isinstance(recv, BldV) and m == 'setShape' and len(args) == 1:
                r_, c_ = s.shape_cols(s.ex(args[0], env)); return BldV(recv.t, (r_, [z3.If(x == -1, -1, x) for x in c_]), recv.lay)
            if isinstance(recv, BldV) and m == 'setLayout' and len(args) == 1:
                L = s.ex(args[0], env)
                if not (isinstance(L, tuple) and L[0] == 'strided'): s.no('Builder 布局')
                return BldV(recv.t, recv.shape, L[1:])
            if isinstance(recv, (TyV, OptV)) and m == 'getStridesAndOffset' and not args:
                t = _ty(recv); ok, cols, off = SF._so(t)
                return ('so', StridesV(t, cols), off, ok)          # 无参版本断言成功：失败即崩溃（按拒绝）
            if isinstance(recv, CanonV) and m == 'getLayout' and not args: return ('canonlayout', recv.t)
            if isinstance(recv, tuple) and recv and recv[0] == 'canonlayout' and m == 'isIdentity': return SF._canon_id(recv[1])
            if isinstance(recv, CanonV) and m in TMETH and m not in ('getLayout',): return TMETH[m](recv.t, *[s.num(a) if isinstance(a, int) else a for a in av])
            if isinstance(recv, ShapeV) and m == 'size': return rk(recv.t)
            if isinstance(recv, (TyV, RangeV, OptV)) and m in TMETH: return TMETH[m](_ty(recv), *[s.num(a) if isinstance(a, int) else a for a in av])
            s.no(f'方法 {m} ' + type(recv).__name__)
        if f[0] == 'tid' and f[1].split('::')[-1] == 'get' and f[2] and f[2][0].isdigit():   # std::get<k>(tuple)
            v = s.ex(args[0], env)
            if isinstance(v, tuple): return v[int(f[2][0])]
            s.no('std::get')
        if f[0] in ('tid', 'id') and f[1].split('::')[-1] == 'applyPermutationMap' and len(args) == 2:   # 结果 i = 源[映射第 i 个结果的维位置]；常数 0 结果取 0（AffineMap.h，映射由属性给定）
            mp = s.ex(args[0], env); src = s.ex(args[1], env)
            if isinstance(mp, AV): mp = _attr_meth(mp, 'getValue', [])
            if not (isinstance(mp, tuple) and mp[0] == 'map'): s.no('applyPermutationMap 映射')
            if mp[1] is None: s.crash.append(s.pc_now); return ListL([])
            R = _map_res(mp[1])
            if not _map_proj_perm(mp[1], zero_ok=True): s.crash.append(s.pc_now); return ListL([])     # assert(isProjectedPermutation) / 非 0 常数
            if isinstance(src, ScalV):
                c_ = [z3.If(F.SCAL[p_](src.t) == 1, True, False) if k == 'd' else z3.BoolVal(False) for k, p_ in R]
                s.crash.append(z3.And(s.pc_now, rk(src.t) != _map_nds(mp[1])[0]))           # assert(getNumInputs == source.size())
                return ScalL(len(R), [z3.If(x, 1, 0) for x in c_] + [z3.IntVal(0)] * (SF.RMAX - len(R)))
            r_, c_ = s.strides_cols(src) if isinstance(src, StridesV) else s.shape_cols(src)
            out_ = ShapeL(len(R), [c_[p_] if k == 'd' else z3.IntVal(0) for k, p_ in R] + [z3.IntVal(0)] * (SF.RMAX - len(R)))
            if isinstance(src, StridesV): out_.raw = list(out_.cols)          # 步长原值
            return out_
        if f[0] in ('tid', 'id') and f[1].split('::')[-1] == 'concatAffineMaps' and len(args) in (1, 2):   # IR/AffineMap.cpp：结果依次拼接，维数/符号数取最大（空列表 ⇒ 空映射）
            ms_ = s.ex(args[0], env); ms_ = ms_.xs if isinstance(ms_, ListL) else ms_
            ms_ = [_attr_meth(x, 'getValue', []) if isinstance(x, AV) else x for x in ms_]
            if not all(isinstance(x, tuple) and x[:1] == ('map',) and x[1] is not None for x in ms_): s.no('concatAffineMaps')
            if not ms_: return ('map', None)
            return ('map', PMap(max(_map_nds(x[1])[0] for x in ms_), max(_map_nds(x[1])[1] for x in ms_), [r_ for x in ms_ for r_ in _map_res(x[1])]))
        if f[0] in ('tid', 'id') and f[1].split('::')[-1] in ('inversePermutation', 'compressUnusedDims') and len(args) == 1:
            mp = s.ex(args[0], env)
            if isinstance(mp, AV): mp = _attr_meth(mp, 'getValue', [])
            if not (isinstance(mp, tuple) and mp[0] == 'map'): s.no(f[1])
            r_ = _map_inv(mp[1]) if f[1].endswith('inversePermutation') else _map_compress(mp[1])
            if r_ == 'assert': s.crash.append(s.pc_now); r_ = None
            return ('map', r_)
        if f[0] == 'tid' and f[1].split('::')[-1] == 'ArrayRef' and len(args) == 1: return s.ex(args[0], env)   # ArrayRef<T>(x) 视图
        if f[0] == 'tid' and f[1].split('::')[-1] == 'seq' and len(args) == 2:      # llvm::seq<T>(lo, hi)
            lo_, hi_ = s.concrete(s.ex(args[0], env)), s.ex(args[1], env)
            hc = s.concrete(hi_, must=False)
            if isinstance(hc, int): return list(range(lo_, hc))
            return ZipV([(z3.IntVal(j) < s.num(hi_), j) for j in range(lo_, SF.RMAX)])   # 上界为符号（秩）：W 列展开
        if f[0] == 'tid' and f[1].split('::')[-1] in ('min', 'max', 'static_cast'):   # std::min<T> / std::max<T> / static_cast<T>
            return s.call(('id', f[1]), args, env)
        if f[0] == 'tid' and not args and f[1].split('::')[-1] in ('greater', 'less', 'greater_equal', 'less_equal', 'equal_to', 'not_equal_to'): return ('functor', f[1].split('::')[-1])   # std::greater<T>() 等比较函子
        if f[0] == 'tid' and not args and f[1].split('::')[-1] == 'type_list': return ('tlist', list(f[2]))   # 类型列表标记（模板实参推导用）
        if f[0] == 'call':                      # 函子调用：std::greater<unsigned>()(a, b)
            fv = s.ex(f, env)
            if isinstance(fv, tuple) and fv[0] == 'functor' and len(args) == 2:
                a_, b_ = s.num(s.ex(args[0], env)), s.num(s.ex(args[1], env))
                return {'greater': a_ > b_, 'less': a_ < b_, 'greater_equal': a_ >= b_, 'less_equal': a_ <= b_, 'equal_to': a_ == b_, 'not_equal_to': a_ != b_}[fv[1]]
            s.no('调用表达式')
        if f[0] == 'tid':                       # llvm::cast<X>(v) / isa<X> / dyn_cast<X>
            if f[1].split('::')[-1] == 'SmallVector' and len(args) == 2:      # SmallVector<T>(n, v)（n 为常数）
                n_ = s.concrete(s.ex(args[0], env)); v_ = s.ex(args[1], env); return [v_] * n_
            nm = f[1].split('::')[-1]; X = f[2][0].split('::')[-1]; v = s.ex(args[0], env)
            if nm == 'cast': return v
            Xs = [x.split('::')[-1] for x in f[2]]
            if isinstance(v, OptV) and isinstance(v.v, (AV, MixA)): v = v.v
            if isinstance(v, DimE) and Xs == ['AffineDimExpr']:
                return z3.BoolVal(True) if nm == 'isa' else OptV(v, z3.BoolVal(True)) if nm.startswith('dyn_cast') else v
            if isinstance(v, (DimE, ConstE, OtherE)) and len(Xs) == 1 and Xs[0] in ('AffineDimExpr', 'AffineConstantExpr'):   # 仿射表达式种类（属性常量）
                yes = isinstance(v, DimE if Xs[0] == 'AffineDimExpr' else ConstE)
                if nm == 'isa': return z3.BoolVal(yes)
                if nm.startswith('dyn_cast'): return OptV(v, z3.BoolVal(yes))
                if yes: return v
                s.crash.append(s.pc_now); return v
            if isinstance(v, (MixA, TyV)) and Xs == ['Value'] and nm in ('isa', 'dyn_cast', 'dyn_cast_if_present', 'dyn_cast_or_null'):   # OpFoldResult 是动态值（端口）还是常量属性
                yes = isinstance(v, TyV)
                return z3.BoolVal(yes) if nm == 'isa' else OptV(v, z3.BoolVal(yes))
            if isinstance(v, (MixA, TyV)) and Xs == ['Attribute'] or isinstance(v, MixA) and Xs == ['IntegerAttr']:
                yes = isinstance(v, MixA)
                if nm in ('isa',): return z3.BoolVal(yes)
                if nm in ('dyn_cast', 'dyn_cast_if_present', 'dyn_cast_or_null'): return OptV(v, z3.BoolVal(yes))
                if nm == 'cast' and yes: return v
            if isinstance(v, OpV) and nm == 'isa' and all(x.endswith('Op') for x in Xs): return z3.BoolVal(s.cls in Xs)   # isa<XxxOp>(op)：op 的 C++ 类
            if isinstance(v, AV):
                if nm in ('isa', 'isa_and_nonnull'): return any(_attr_isa(v, x) for x in Xs)
                if nm in ('dyn_cast', 'dyn_cast_or_null'): return OptV(v, z3.BoolVal(any(_attr_isa(v, x) for x in Xs)))
            if nm in ('static_cast',): return v
            if nm in ('getAttrOfType',) and isinstance(v, tuple) and v[0] == 'attrname':
                txt = (SF._CUR_ATTRS[0] or {}).get(v[1]); return AV(_parse_attr(txt)) if txt is not None else RangeV()
            if nm in ('isa', 'isa_and_nonnull') and all(x in ISA for x in Xs): return z3.Or(*[ISA[x](_ty(v)) for x in Xs])
            if nm == 'dyn_cast' and X in ISA: return OptV(v, ISA[X](_ty(v)))
            if nm not in ('isa', 'dyn_cast', 'dyn_cast_or_null', 'isa_and_nonnull'):   # 模板自由函数：编译其体
                return s.inline_fn(nm, [s.ex(a, env) for a in args], f[2])
            s.no(f'{nm}<{X}>')
        if f[0] == 'id':
            n = f[1]; nb = n.split('::')[-1]
            if nb in ('emitOpError', 'emitError'): return ('err',)
            if n.endswith('::get') and n.split('::')[-2] in ('MemRefType', 'VectorType', 'RankedTensorType', 'IndexType', 'IntegerType'):
                return s.construct(n.split('::')[-2], [s.ex(a, env) for a in args])
            if nb == 'ArrayRef' and len(args) == 1: return s.ex(args[0], env)   # ArrayRef 视图：同值
            if n.endswith('RankedTensorType::Builder') and len(args) == 1: return ('tbld', s.ex(args[0], env))   # RankedTensorType::Builder(t)
            if nb in ('VectorType', 'MemRefType', 'RankedTensorType', 'TensorType', 'ShapedType', 'Type') and len(args) == 1:   # 类型的值拷贝构造
                return s.ex(args[0], env)
            if nb in ('VectorType', 'MemRefType', 'RankedTensorType', 'TensorType', 'ShapedType', 'Type') and not args:       # 空类型
                return OptV(TyV(Ty.NoneT), z3.BoolVal(False))
            if re.fullmatch(r'get\w+AttrName', nb) and not args: return ('str', nb)    # 属性名（只用于诊断文本）
            mm = re.fullmatch(r'getMixed(\w+)', nb)
            x_ = re.sub(r'(?<!^)([A-Z])', r'_\1', mm.group(1)).lower() if mm else None
            if mm and not args and not ((SF._CUR_ATTRS[0] or {}).get('static_' + x_) is None and C.find_methods(s.dia, s.cls, nb)):   # 属性名不合约定而 op 有自己的定义时，编译该定义
                x = x_
                st = (SF._CUR_ATTRS[0] or {}).get('static_' + x)
                dyn = s.ports.get('dynamic_' + x, s.ports.get(x))
                if st is None or dyn is None: s.no(f'getMixed{mm.group(1)}')
                vals = _items(AV(_parse_attr(st))); out = []; k_ = 0
                for v in vals:
                    if v == F.KDYN: out.append(dyn[k_] if k_ < len(dyn) else s.no('mixed 动态个数')); k_ += 1
                    else: out.append(MixA(v))
                return out
            if nb == 'decomposeMixedValues' and len(args) == 1:      # Dialect/Utils/StaticValueUtils.cpp：(静态值列，kDynamic 处为动态；动态值列)
                xs = s.ex(args[0], env)
                if not isinstance(xs, list) or len(xs) > SF.RMAX: s.no('decomposeMixedValues 实参')
                stv = [z3.IntVal(x.v) if isinstance(x, MixA) and isinstance(x.v, int) else (s.num(x.v) if isinstance(x, MixA) else z3.IntVal(F.KDYN)) for x in xs]
                pad = [z3.IntVal(0)] * (SF.RMAX - len(stv))
                return (ShapeL(len(stv), [z3.If(v == F.KDYN, -1, v) for v in stv] + pad, stv + pad), [x for x in xs if not isinstance(x, MixA)])
            if n in env and isinstance(env[n], tuple) and env[n][0] == 'lambda':
                _, ps, body, cenv = env[n]; av = [s.ex(a, env) for a in args]
                loc_ = {**env, **cenv, **dict(zip(ps, av))}
                r_ = s.run(body if body[0] == 'block' else ('block', [('return', body)]), loc_, value=True)
                for k_ in list(cenv):                                       # 按引用捕获 [&]：被捕获变量的重新赋值写回定义处（及调用处）
                    if k_ not in ps and k_ in loc_ and loc_[k_] is not cenv[k_]:
                        cenv[k_] = loc_[k_]
                        if k_ in env: env[k_] = loc_[k_]
                return r_
            if nb == 'getContext' and not args: return ('ctx',)
            if nb == 'getOperation' and not args: return OpV()
            if n.endswith('SaturatedInteger::wrap') and len(args) == 1: return SatV(s.num(s.ex(args[0], env)))
            if n.endswith('MemRefType::Builder') and len(args) == 1: return BldV(_ty(s.ex(args[0], env)))
            if n.endswith('StridedLayoutAttr::get') and len(args) == 3:          # (ctx, offset, strides)
                av_ = [s.ex(a, env) for a in args]; r_, c_ = s.strides_cols(av_[2]); return ('strided', s.num(av_[1]), r_, c_)
            if n.endswith('DataLayout::closest'): return ('dl',)
            if nb == 'getAffineConstantExpr' and len(args) == 2: return ConstE(s.ex(args[0], env))
            if nb == 'getAffineDimExpr' and len(args) == 2: return DimE(s.concrete(s.ex(args[0], env)))
            if nb == 'simplifyAffineMap' and len(args) == 1:                   # 结果全为维/常数的映射已是最简
                mv_ = s.ex(args[0], env)
                if isinstance(mv_, tuple) and mv_[:1] == ('map',) and all(k != 'x' for k, _ in _map_res(mv_[1])): return mv_
                s.no('simplifyAffineMap')
            if nb in ('map_range', 'map_to_vector') and len(args) == 2:         # 逐元素应用 lambda（元素个数须为常数）
                xs_ = s.ex(args[0], env); fn_ = s.ex(args[1], env)
                xs_ = xs_.xs if isinstance(xs_, ListL) else xs_
                if not isinstance(xs_, (list, RangeV)): s.no('map_range 源')
                if not (isinstance(fn_, tuple) and fn_[0] == 'lambda'): s.no('map_range 函数')
                _, ps_, body_, cenv_ = fn_
                return [s.run(body_ if body_[0] == 'block' else ('block', [('return', body_)]), {**env, **cenv_, ps_[0]: x_}, value=True) for x_ in xs_]
            if nb in ('make_first_range', 'make_second_range') and len(args) == 1:
                xs_ = s.ex(args[0], env)
                if not isinstance(xs_, list) or not all(isinstance(x, tuple) and len(x) == 2 for x in xs_): s.no(nb)
                return [x[0 if nb == 'make_first_range' else 1] for x in xs_]
            if nb == 'getUnusedDimsBitVector' and len(args) == 1:              # IR/AffineMap.cpp：各映射都未用到的维（映射为属性常量）
                ms_ = s.ex(args[0], env); ms_ = ms_.xs if isinstance(ms_, ListL) else ms_
                if not ms_ or not all(isinstance(x, tuple) and x[:1] == ('map',) and x[1] is not None for x in ms_): s.no(nb)
                nd_ = _map_nds(ms_[0][1])[0]; used = set()
                for x in ms_:
                    for k_, p_ in _map_res(x[1]):
                        if k_ == 'd': used.add(p_)
                        elif k_ == 'x': used |= set(p_)
                bv = SetV({i: z3.BoolVal(i not in used) for i in range(nd_)}); bv.n = nd_; return bv
            if nb in ('make_pair', 'make_tuple') and args: return tuple(s.ex(a, env) for a in args)
            if nb == 'back_inserter' and len(args) == 1: return ('bi', s.ex(args[0], env))
            if nb == 'copy' and len(args) == 2:                                # llvm::copy(range, back_inserter(out))
                src_, dst_ = s.ex(args[0], env), s.ex(args[1], env)
                if isinstance(src_, RangeV) and isinstance(dst_, tuple) and dst_[0] == 'bi' and isinstance(dst_[1], SegList):
                    for t_ in src_: dst_[1].segs.append((z3.If(s.pc_now, 1, 0), _ty(t_)))
                    return None
                s.no('copy 形式')
            if nb == 'to_vector' and len(args) == 1:                             # llvm::to_vector：拷贝
                v_ = s.ex(args[0], env)
                if isinstance(v_, ShapeV): return ShapeL(rk(v_.t), [D(v_.t) for D in DIMS])
                if isinstance(v_, ShapeL): return ShapeL(v_.r, list(v_.cols), list(v_.raw) if v_.raw is not None else None)
                if isinstance(v_, AV): return _items(v_)
                if isinstance(v_, list): return list(v_)
                s.no('to_vector ' + type(v_).__name__)
            if nb in ('divideCeilSigned', 'divideFloorSigned') and len(args) == 2:   # llvm::divideCeilSigned（除数为 0 ⇒ 断言）
                a_, b_ = s.num(s.ex(args[0], env)), s.num(s.ex(args[1], env)); s.crash.append(z3.And(s.pc_now, b_ == 0))
                q_ = z3.If(b_ > 0, a_ / b_, (-a_) / (-b_)) if nb == 'divideFloorSigned' else z3.If(b_ > 0, -((-a_) / b_), -((a_) / (-b_)))
                return q_
            if nb == 'getConstantIntValue' and len(args) == 1:                 # OpFoldResult 的常量值：属性给定为常数；端口值的取值属值来源，不入模型（按非常量）
                v_ = s.ex(args[0], env)
                if isinstance(v_, MixA): return OptV(s.num(v_.v), z3.BoolVal(True))
                if isinstance(v_, TyV): return OptV(z3.IntVal(0), z3.BoolVal(False))
                s.no('getConstantIntValue ' + type(v_).__name__)
            if nb == 'invertPermutationVector' and len(args) == 1:             # 常数置换的逆
                pv_ = s.ex(args[0], env)
                pl_ = _items(pv_) if isinstance(pv_, AV) else [s.concrete(x) for x in pv_.cols[:s.concrete(pv_.r)]] if isinstance(pv_, ShapeL) else [s.concrete(x) for x in pv_]
                if sorted(pl_) != list(range(len(pl_))): s.no('invertPermutationVector')
                inv_ = [0] * len(pl_)
                for i_, p_ in enumerate(pl_): inv_[p_] = i_
                return inv_
            if nb == 'applyPermutationToVector' and len(args) == 2:            # 就地按 perm 重排前 len(perm) 个元素（perm 为属性常数）
                v_ = s.ex(args[0], env); pv_ = s.ex(args[1], env)
                pl_ = _items(pv_) if isinstance(pv_, AV) else [s.concrete(x) for x in pv_.cols[:s.concrete(pv_.r)]] if isinstance(pv_, ShapeL) else [s.concrete(x) for x in pv_]
                if not isinstance(v_, ShapeL) or len(pl_) >= SF.RMAX or sorted(pl_) != list(range(len(pl_))): s.no('applyPermutationToVector')
                old_ = list(v_.cols)
                for i_, p_ in enumerate(pl_): v_.cols[i_] = old_[p_]
                if v_.raw is not None:
                    oraw_ = list(v_.raw)
                    for i_, p_ in enumerate(pl_): v_.raw[i_] = oraw_[p_]
                return None
            if nb == 'SmallVector' and len(args) == 2:                           # SmallVector<T>(n, v)（n 为常数）
                n_ = s.concrete(s.ex(args[0], env)); v_ = s.ex(args[1], env); return [v_] * n_
            if nb == 'set_union' and len(args) == 2:                            # llvm::set_union(S1, S2)：S1 ∪= S2，返回是否改变
                a_, b_ = s.ex(args[0], env), s.ex(args[1], env)
                if isinstance(a_, ESetV) and isinstance(b_, ESetV): n0_ = len(a_.k); a_.k |= b_.k; return z3.BoolVal(len(a_.k) != n0_)
            if nb == 'bindDims' and len(args) >= 2 and all(a[0] == 'id' for a in args[1:]):    # mlir::bindDims(ctx, d0, d1, …)：输出形参依次绑定维表达式
                for i_, a_ in enumerate(args[1:]): env[a_[1]] = DimE(i_)
                return None
            if n.endswith('AffineMap::get') and len(args) == 4:                 # AffineMap::get(dimCount, symbolCount, {exprs}, ctx)
                nd_, ns_ = s.concrete(s.ex(args[0], env)), s.concrete(s.ex(args[1], env)); xs_ = s.ex(args[2], env)
                xs_ = xs_.xs if isinstance(xs_, ListL) else list(xs_)
                if not all(isinstance(x, (DimE, ConstE)) for x in xs_): s.no('AffineMap::get 结果表达式')
                return ('map', PMap(nd_, ns_, [('d', x.p) if isinstance(x, DimE) else ('c', x.v) for x in xs_]))
            if n.endswith('VectorType::isValidElementType') and len(args) == 1: return ISA['VectorElementTypeInterface'](_ty(s.ex(args[0], env)))   # = isa<VectorElementTypeInterface>          # 默认数据布局（builtin 无 DLTI 时）
            if nb == 'getAffineScope': return None                       # affine 作用域：只用于值来源判定
            if nb in ('isValidDim', 'isValidSymbol'): return z3.BoolVal(nb == 'isValidSymbol')   # 值来源约束不入模型（12-14 用户决定）：按“不拒绝”处理
            if nb == 'getValueToStore' and not args and 'value' in s.ports and len(s.ports['value']) == 1: return s.ports['value'][0]   # 存储 op 的被存值端口
            if nb == 'getMapOperands' and not args and ('indices' in s.ports or 'mapOperands' in s.ports): return s.ports.get('indices', s.ports.get('mapOperands'))    # Affine 访存 op：map 操作数 = indices 端口
            if nb == 'verifyDimAndSymbolIdentifiers': return LR(z3.BoolVal(True))   # 值来源约束（dim/symbol 合法性）按 12-14 用户决定不入模型
            if nb == 'getReassociationMaps' and not args:                 # 由 reassociation 构造：第 k 个映射 (d0..d_{n−1}) → (d_i, i ∈ 组 k)
                ra = s.call(('id', 'getReassociationIndices'), [], env); n_ = sum(len(g) for g in ra)
                return [AMapV(n_, 0, list(g)) for g in ra]
            if nb == 'getReassociation' and not args: return s.call(('id', 'getReassociationIndices'), [], env)
            if nb == 'getReassociationIndices' and not args:             # 属性 reassociation（图给定）：[[i,…],…]
                ra = (SF._CUR_ATTRS[0] or {}).get('reassociation')
                if ra is None: s.no('reassociation 属性')
                import ast as _a; return [list(g) for g in _a.literal_eval(ra)]
            if nb == 'success': return ('ok',)
            if nb == 'failure': return ('err',)
            av = [s.ex(a, env) for a in args]
            if nb == 'getType' and not args and len(s.res) == 1: return TyV(s.res[0])
            if nb == 'getOperand' and av: return _VAL(s.opd[av[0]])
            if nb == 'getResult' and av: return _VAL(s.res[av[0]])
            if nb == 'getResult' and not av and len(s.res) == 1: return _VAL(s.res[0])
            if nb == 'getNumOperands': return len(s.opd)
            if nb == 'getOpOperands' and not av:
                return [OpdV(i_, t_) for i_, t_ in enumerate(s.opd)]
            if nb == 'getOperandTypes' and not av: return RangeV(TyV(t) for t in s.opd)
            if nb == 'getResultTypes' and not av: return RangeV(TyV(t) for t in s.res)
            if nb == 'getNumResults' and not av: return len(s.res)
            if nb == 'hasAttr' and len(av) == 1 and (isinstance(av[0], str) or isinstance(av[0], tuple) and av[0][:1] == ('str',)):   # 属性由图节点给定
                nm_ = av[0] if isinstance(av[0], str) else av[0][1]
                return z3.BoolVal(nm_.strip('"') in (SF._CUR_ATTRS[0] or {}))
            if nb == 'getOperand' and not av and len(s.opd) == 1: return _VAL(s.opd[0])
            m_ = re.fullmatch(r'get(\w+)AttrStrName', nb)
            if m_:
                for a in s.S0.get('attrs', []):
                    if _camel_get(a[0]) == 'get' + m_.group(1): return ('attrname', a[0])
            if nb in ('getAttrOfType', 'getAttr', 'getInherentAttr') and av and isinstance(av[0], tuple) and av[0][0] == 'attrname':
                txt = (SF._CUR_ATTRS[0] or {}).get(av[0][1])
                return AV(_parse_attr(txt)) if txt is not None else RangeV()
            if nb == 'size' and av: return len(av[0])
            for pn, g in s.ports.items():
                if pn and nb == _camel_get(pn): return g if len(g) != 1 or s._multi(pn) else g[0]
            for pn, g in s.ports.items():           # ODS 约定访问器 get<Port>Type() = 该端口的类型（如 getMemRefType）
                if pn and nb.lower() == (_camel_get(pn) + 'Type').lower() and nb not in s.inl and len(g) == 1: return g[0]
            if nb in s.inl and nb not in s.own and s.depth < 8:                     # 接口方法若 op 有自己的 out-of-line 定义（如 MatmulOp::hasUserDefinedMaps），以之覆盖接口缺省体
                om_ = [(ps_, b_) for ps_, b_ in C.find_methods(s.dia, s.cls, nb) if len([p for p in ps_.split(',') if p.strip()]) == len(av)]
                if om_:
                    ps, body = om_[0]; s.depth += 1
                    try: r = s.run(C.parse_body(body), dict(zip([p.split('=')[0].split()[-1].lstrip('*&') for p in ps.split(',') if p.strip()], av)), value=True)
                    finally: s.depth -= 1
                    return r
            if nb in s.inl and s.depth < 8 and len([p for p in s.inl[nb][0].split(',') if p.strip()]) == len(av):       # ODS extraClassDeclaration 里的内联方法（参数个数须符，否则是同名自由函数）
                ps, body = s.inl[nb]; s.depth += 1
                try: r = s.run(C.parse_body(body), dict(zip([p.split()[-1] for p in ps.split(',') if p.strip()], av)), value=True)
                finally: s.depth -= 1
                return r
            for a in s.S0.get('attrs', []):
                if nb in (_camel_get(a[0]), _camel_get(a[0]) + 'Attr'):
                    txt = (SF._CUR_ATTRS[0] or {}).get(a[0])
                    if txt is None:
                        import odsjson as O_
                        dv_ = (O_.records(s.dia).get(a[1]) or {}).get('defaultValue') if a[2] in ('DefaultValuedOptionalAttr', 'DefaultValuedAttr') else None
                        if dv_ is not None and dv_.strip() == '{}': return ShapeL(0, [z3.IntVal(0)] * SF.RMAX)   # 缺省为空数组（如 outer_dims_perm）
                        if dv_ and 'Op::' in dv_:                        # 缺省值为 op 静态方法调用（ODS defaultValue，如 getDefaultIndexingMaps）：编译该表达式
                            return s.run(C.parse_body('return ' + dv_.replace('$_builder.getContext()', 'getContext()') + ';'), dict(env), value=True)
                        raise Untranslated(('attrs', [a[0]]))   # 属性是图给定参数：未给出则不可判
                    v = AV(_parse_attr(txt))
                    if nb.endswith('Attr') or v.kind in ('ArrayAttr', 'AffineMapAttr', 'DenseI64ArrayAttr', 'DenseI32ArrayAttr') or v.kind.endswith('ElementsAttr'): return v
                    return _attr_meth(v, 'getValue', []) if v.kind in ('IntegerAttr', 'BoolAttr', 'TypeAttr') else v
            if nb in ('all_of', 'any_of', 'none_of') and len(av) == 2 and isinstance(av[1], tuple) and av[1][:1] == ('isapred',) and isinstance(av[0], list):   # 仿射表达式种类
                K_ = {'AffineConstantExpr': ConstE, 'AffineDimExpr': DimE}
                if not all(x in K_ for x in av[1][1]): s.no('IsaPred ' + str(av[1][1]))
                cs = [isinstance(x, tuple(K_[y] for y in av[1][1])) for x in av[0]]
                return z3.BoolVal(all(cs) if nb == 'all_of' else any(cs) if nb == 'any_of' else not any(cs))
            if nb in ('all_of', 'any_of', 'none_of') and len(av) == 2 and av[1] in (('fn', 'isZeroInteger'), ('fn', 'isOneInteger')) and isinstance(av[0], list):   # OpFoldResult 是否常量 0/1：动态值的取值属值来源，不入模型（按“否”）
                k_ = 0 if av[1][1] == 'isZeroInteger' else 1
                cs = [isinstance(x, MixA) and z3.is_true(z3.simplify(s.num(x.v) == k_)) for x in av[0]]
                return z3.BoolVal(any(cs) if nb == 'any_of' else all(cs) if nb == 'all_of' else not any(cs))
            if nb in ('all_of', 'any_of', 'none_of', 'count_if') and len(av) == 2 and isinstance(av[1], tuple) and av[1][0] == 'fn':
                g = {'isDynamic': lambda x: s.num(x) == F.KDYN, 'isStatic': lambda x: s.num(x) != F.KDYN}[av[1][1]]
                ps_ = s.elems(av[0])
                if nb == 'count_if': return z3.Sum([z3.If(z3.And(gd, g(x)), 1, 0) for gd, x in ps_]) if not any(isinstance(a, ShapeV) for a in av) else s.no('count_if 形状')
                cs = [(gd, g(x)) for gd, x in ps_]
                if nb == 'all_of': return z3.And(*[z3.Implies(gd, c) for gd, c in cs])
                if nb == 'any_of': return z3.Or(*[z3.And(gd, c) for gd, c in cs])
                return z3.And(*[z3.Implies(gd, z3.Not(c)) for gd, c in cs])
            if nb in ('all_of', 'any_of', 'none_of') and len(av) == 2 and isinstance(av[1], tuple) and av[1][0] == 'lambda':
                _, ps, body, cenv = av[1]
                cs = [s.b(s.run(body if body[0] == 'block' else ('block', [('return', body)]), {**env, **cenv, ps[0]: x}, value=True)) for g, x in s.elems(av[0])]
                gs = [g for g, x in s.elems(av[0])]
                if nb == 'all_of': return z3.And(*[z3.Implies(g, c) for g, c in zip(gs, cs)])
                if nb == 'any_of': return z3.Or(*[z3.And(g, c) for g, c in zip(gs, cs)])
                return z3.And(*[z3.Implies(g, z3.Not(c)) for g, c in zip(gs, cs)])
            if nb == 'append_range' and len(av) == 2 and isinstance(av[0], ShapeL) and not isinstance(av[0].r, int):   # 前段秩在路径条件下已定时取常数
                k_ = s.concrete(av[0].r, must=False)
                if isinstance(k_, int): av[0].r = k_
            if nb == 'append_range' and len(av) == 2 and isinstance(av[0], ShapeL) and not isinstance(av[0].r, int):   # 前段秩为符号：列 j = j < k0 ? 旧列 : 新列[j−k0]（秩和 ≥ W 时不精确，记入 rank_window）
                k0 = s.num(av[0].r); r2, c2 = s.shape_cols(av[1]); W = SF.RMAX; SF.SHIFT_OPS.add(SF._CUR_OP[0])
                def sel_(i):
                    v_ = z3.IntVal(0)
                    for q in range(W - 1, -1, -1): v_ = z3.If(i == q, c2[q], v_)
                    return v_
                av[0].cols = [z3.If(j < k0, av[0].cols[j], z3.If(j - k0 < r2, sel_(j - k0), 0)) for j in range(W)]; av[0].r = k0 + r2; av[0].raw = None; return None
            if nb == 'append_range' and len(av) == 2 and isinstance(av[0], ShapeL) and isinstance(av[0].r, int):
                k0 = av[0].r; r2, c2 = s.shape_cols(av[1]); W = SF.RMAX; r2 = s.concrete(r2, must=False)
                if isinstance(r2, int) and k0 + r2 >= W and r2 < W - 1:          # 秩已定的拼接超过 W 列：按具体列延长（各段秩 < W−1 时精确）
                    av[0].cols = av[0].cols[:k0] + list(c2[:r2]) + [z3.IntVal(0)] * max(0, W - k0 - r2); av[0].r = k0 + r2; return None
                if k0 >= W: s.no('append_range 越 W')
                av[0].cols = av[0].cols[:k0] + [z3.If(j - k0 < r2, c2[j - k0], 0) for j in range(k0, W)]; av[0].r = k0 + r2; return None
            if nb == 'makeI64ArrayAttr' and isinstance(av[0], ShapeL) and isinstance(av[0].r, int):
                return [MixA(SF._dsat(av[0].cols[j])) for j in range(av[0].r)]
            if nb in ('zip', 'zip_first', 'zip_equal') and len(av) >= 2:
                cols = [s.elems(a) for a in av]; n_ = min(len(c) for c in cols)
                return ZipV([(z3.And(*[c[j][0] for c in cols]), tuple(c[j][1] for c in cols)) for j in range(n_)])
            if nb == 'count' and len(av) == 2:                    # llvm::count(range, x)
                return z3.Sum([z3.IntVal(0)] + [z3.If(z3.And(g, s.eq(x, av[1])), 1, 0) for g, x in s.elems(av[0])])
            if nb in ('min', 'max') and len(av) == 2:          # std::min / std::max
                a_, b_ = s.num(av[0]), s.num(av[1]); return z3.If(a_ <= b_, a_, b_) if nb == 'min' else z3.If(a_ >= b_, a_, b_)
            if nb == 'reverse' and len(av) == 1 and isinstance(av[0], ShapeL) and isinstance(av[0].r, int):   # 构造中的整数向量（长度已定）
                v_ = av[0]; n_ = v_.r; Z = [z3.IntVal(0)] * (SF.RMAX - n_)
                if n_ > SF.RMAX: s.no('reverse 过长')
                return ShapeL(n_, v_.cols[:n_][::-1] + Z, v_.raw[:n_][::-1] + Z if v_.raw is not None else None)
            if nb == 'reverse' and len(av) == 1 and (type(av[0]) is list or isinstance(av[0], (RangeV, ZipV))):   # llvm::reverse：元素个数须已定
                it_ = s.elems(av[0])
                d_ = [s.cbool(g, [s.pc_now]) for g, _ in it_]               # 个数须在路径条件下已定
                if any(x is None for x in d_): s.no('reverse 个数为符号')
                return [x for d, (_, x) in reversed(list(zip(d_, it_))) if d]
            if nb in ('is_contained', 'binary_search') and len(av) == 2:   # llvm::is_contained(range, x)；binary_search 在有序范围上即成员判定（无序时调用前已被拒）
                return z3.Or(*[z3.And(g, s.eq(x, av[1])) for g, x in s.elems(av[0])])
            if nb == 'equal' and len(av) == 2 and all(isinstance(x, (ShapeV, ShapeL)) for x in av):   # llvm::equal(形状, 形状)
                r1, c1 = s.shape_cols(av[0]); r2, c2 = s.shape_cols(av[1])
                return z3.And(r1 == r2, *[c1[j] == c2[j] for j in range(SF.RMAX)])
            if nb == 'verifyCompatibleShape' and len(av) == 2 and any(isinstance(x, (ShapeL, ListL)) for x in av) and all(isinstance(x, (ShapeV, ShapeL, ListL)) for x in av):   # ArrayRef 形参：含构造中的形状
                def dc(v):                     # (秩, 值列, 动态列)：构造中的形状按原值判动态（算出的负静态值不当作 ?）
                    if isinstance(v, ShapeL) and v.raw is not None: return v.r, v.raw, [x == F.KDYN for x in v.raw]
                    r_, c_ = s.shape_cols(v); return r_, c_, [x == -1 for x in c_]
                (r1, c1, d1), (r2, c2, d2) = dc(av[0]), dc(av[1])
                return LR(z3.And(r1 == r2, *[z3.Implies(j < r1, z3.Or(d1[j], d2[j], c1[j] == c2[j])) for j in range(SF.RMAX)]))
            try: return _helper(nb, av)
            except Untranslated:
                return s.inline_fn(nb, av, [], qual=n.split('::')[-2] if n.count('::') >= 1 else None)
        s.no(f'调用 {f[0]}')
    def inline_fn(s, name, av, targs, qual=None):
        """同方言源中的自由 helper 函数：编译其体（形参绑定实参；模板类型形参只用于 cast，按恒等）。"""
        got = None
        if name in ('to_vector', 'to_vector_of') and len(av) == 1:      # llvm::to_vector<N>(x)：模板实参只定内联容量
            v_ = av[0]
            if isinstance(v_, ShapeV): return ShapeL(rk(v_.t), [D(v_.t) for D in DIMS])
            if isinstance(v_, ShapeL): return ShapeL(v_.r, list(v_.cols), list(v_.raw) if v_.raw is not None else None)
            if isinstance(v_, AV): return _items(v_)
            if isinstance(v_, (list, RangeV)): return list(v_)
        if s.depth < 8:
            fs = C.find_functions(s.dia, name) or C.find_functions('', name, extra=UTIL_SRC) or []   # 方言源找不到时查通用工具源（mlir/lib/Dialect/Utils）
            if qual and qual.endswith('Op'):           # Op::方法：只取该类的重载
                fs = [([], ps_, b_) for ps_, b_ in C.find_methods(s.dia, qual, name)] or fs
            elif not qual and s.cls:                   # 无限定调用：本 op 类的成员方法优先（C++ 成员名查找）
                fs = [([], ps_, b_) for ps_, b_ in C.find_methods(s.dia, s.cls, name)] or fs
            def fits(ps):                          # 重载选择：只按 AffineMap / ReassociationIndices 列表区分
                pl = _split_params(ps)
                if len(pl) < len(av) or any('=' not in p and '*' not in p and not re.match(r'\s*(ArrayRef|SmallVector)', p) for p in pl[len(av):]): return False
                for p_, v in zip(pl, av):
                    if 'AffineMap' in p_ and not (isinstance(v, list) and all(isinstance(x, AMapV) for x in v)): return False
                    if 'ReassociationIndices' in p_ and not (isinstance(v, list) and all(isinstance(x, list) for x in v)): return False
                return True
            cand = [f for f in fs if fits(f[1])]
            got = cand[0] if cand else C.find_function(s.dia, name, nargs=len(av))
        if not got: raise Untranslated(('cppcomp-helper', name))
        tps, ps, body = got; pl = _split_params(ps)
        names = [p.split('=')[0].split()[-1].lstrip('*&') for p in pl]
        if len(av) < len(names):                    # 缺省实参
            for p in pl[len(av):]:
                if '=' not in p and '*' in p: av = av + [None]; continue     # 缺省实参在头文件声明里（指针形参：nullptr）
                if '=' not in p and re.match(r'\s*(ArrayRef|SmallVector)', p): av = av + [ListL([])]; continue   # 头文件缺省 {}
                if '=' not in p and re.match(r'\s*bool\b', p) and name in HDR_BOOL_FALSE: av = av + [z3.BoolVal(False)]; continue
                if '=' not in p: raise Untranslated(('cppcomp-helper-arity', name))
                av = av + [s.ex(C.parse_body('auto __d = ' + p.split('=', 1)[1] + ';')[1][0][2], {})]
        if len(names) != len(av): raise Untranslated(('cppcomp-helper-arity', name))
        av = [RangeV([v]) if isinstance(v, (TyV, OptV)) and re.match(r'\s*(const\s+)?TypeRange\b', p) else v for p, v in zip(pl, av)]   # Type 隐式转为一元 TypeRange
        sub = {}                                    # 模板形参 → 实参文本（显式实参按序，形参包取余下；type_list<X...> 形参由实参推导）
        tl = list(targs or [])
        for i_, tp in enumerate(tps):
            if tp.endswith('...'): sub[tp] = ', '.join(tl[i_:]); break
            if i_ < len(tl): sub[tp] = tl[i_]
        for p_, v_ in zip(pl, av):
            mm_ = re.search(r'type_list<\s*(\w+)\s*\.\.\.\s*>', p_)
            if mm_ and isinstance(v_, tuple) and v_[0] == 'tlist': sub[mm_.group(1) + '...'] = ', '.join(v_[1])
        for p_, v_ in zip(pl, av):                  # 模板类型形参由 op 实参推导（OpTy op ← *this）
            mm_ = re.match(r'\s*(?:const\s+)?(\w+)\s*&?\s*\w+\s*$', p_)
            if mm_ and mm_.group(1) in tps and mm_.group(1) not in sub and isinstance(v_, OpV) and s.cls: sub[mm_.group(1)] = s.cls
        for tp, txt in sub.items():
            if not txt: continue
            if tp.endswith('...'): body = re.sub(r'\b' + re.escape(tp[:-3]) + r'\s*\.\.\.', txt, body)
            else: body = re.sub(r'\b' + re.escape(tp) + r'\b', txt, body)
        nb_ = lambda x: x.strip().split('::')[-1]
        body = re.sub(r'static_assert\s*\((?:[^;]*?)\)\s*;', ';', body)          # 编译期断言：实例化已通过
        body = re.sub(r'std::is_same<\s*([\w:]+)\s*,\s*([\w:]+)\s*>::value', lambda m: 'true' if nb_(m.group(1)) == nb_(m.group(2)) else 'false', body)
        body = re.sub(r'(?:llvm::)?is_one_of<\s*([\w:]+)\s*,([\w:,\s]+)>::value', lambda m: 'true' if nb_(m.group(1)) in [nb_(x) for x in m.group(2).split(',')] else 'false', body)
        if re.search(r'::value\b', body) and re.search(r'is_same|is_one_of', body): raise Untranslated(('cppcomp-helper-template', name))
        s.depth += 1
        try: return s.run(C.parse_body(body), dict(zip(names, av)), value=True)
        finally: s.depth -= 1
    def strides_cols(s, v):
        if isinstance(v, StridesV): return rk(v.t), list(v.cols)
        if isinstance(v, ShapeL) and v.raw is not None: return v.r, list(v.raw)
        if isinstance(v, ShapeL): s.no('步长列约定')       # 形状约定列（−1 为 ?）不能当步长原值
        return s.shape_cols(v)
    def shape_cols(s, v):
        """形状实参 → (秩, 维列)；维列用词汇约定（动态 −1）。"""
        if isinstance(v, ShapeV): return rk(v.t), [D(v.t) for D in DIMS]
        if isinstance(v, ShapeL): return v.r, v.cols
        if isinstance(v, ListL):
            if len(v.xs) > SF.RMAX: s.no('构造形状过长')
            cs = [z3.If(s.num(x) == F.KDYN, -1, s.num(x)) for x in v.xs]
            return z3.IntVal(len(cs)), cs + [z3.IntVal(0)] * (SF.RMAX - len(cs))
        if isinstance(v, AV): return s.shape_cols(ListL(_items(v)))
        if isinstance(v, list) and all(isinstance(x, int) or z3.is_expr(x) and z3.is_arith(x) for x in v): return s.shape_cols(ListL(v))   # 整数列表（如 map_range 求出的维长）
        if isinstance(v, list) and all(isinstance(x, MixA) or not isinstance(x, (ShapeV, ShapeL, list)) for x in v):   # OpFoldResult 列表按静态值（动态处 kDynamic），同 decomposeMixedValues
            return s.shape_cols(ListL([x.v if isinstance(x, MixA) else F.KDYN for x in v]))
        s.no('构造形状')
    def construct(s, K, a):
        """MLIR 类型构造（XType::get）→ tycol 项。"""
        Z = [z3.IntVal(0)] * SF.RMAX
        if K == 'IndexType': return TyV(Ty.Idx)
        if K == 'IntegerType': return TyV(Ty.I(s.num(a[-1]), SF.SIGNLESS))
        r, ds = s.shape_cols(a[0]); e = _ty(a[1])
        if K == 'VectorType':
            sc = ([F.SCAL[j](a[2].t) for j in range(SF.RMAX)] if isinstance(a[2], ScalV) else a[2].cols if isinstance(a[2], ScalL) else Z if isinstance(a[2], ListL) and not a[2].xs else s.no('可伸缩构造')) if len(a) > 2 else Z
            return TyV(F.mk(2, r, ds, sc, 0, Z, 0, 0, 0, 0, e))
        if K == 'RankedTensorType':
            en = s.num(a[2]) if len(a) > 2 else z3.IntVal(0)
            return TyV(F.mk(0, r, ds, Z, 0, Z, 0, 0, 0, en, e))
        if K == 'MemRefType':
            ly = a[2] if len(a) > 2 else ('idlayout',); ms = s.num(a[3]) if len(a) > 3 else z3.IntVal(0)
            if ly == ('idlayout',): return TyV(F.mk(1, r, ds, Z, 0, Z, 0, 0, ms, 0, e))
            if isinstance(ly, tuple) and ly[0] == 'strided':
                tmp = BldV(F.mk(1, r, ds, Z, 0, Z, 0, 0, ms, 0, e), None, ly[1:]); return TyV(tmp.build())
            if isinstance(ly, LayoutV):
                t = ly.t; return TyV(F.mk(1, r, ds, Z, Ty.lk(t), [T(t) for T in F.STR], Ty.off(t), Ty.lx(t), ms, 0, e, Ty.ls(t), Ty.lso(t)))
            s.no('memref 布局构造')
        s.no(f'构造 {K}')
    def elems(s, v):
        """可迭代值 → [(守卫, 元素)]：端口组按图给定个数展开；形状按 W 列展开（第 W−1 列代表其后各维，见 tycol）。"""
        if isinstance(v, RangeV): return [(z3.BoolVal(True), x) for x in v]
        if isinstance(v, ShapeV): return [(j < rk(v.t), SF._dsat(SF._col(v.t, j))) for j in range(SF.RMAX)]
        if isinstance(v, ShapeL): return [(j < v.r, SF._dsat(v.cols[j])) for j in range(SF.RMAX)]
        if isinstance(v, AV): return [(z3.BoolVal(True), x) for x in _items(v)]
        if isinstance(v, StridesV): return [(j < rk(v.t), v.cols[j]) for j in range(SF.RMAX)]
        if isinstance(v, ScalV): return [(j < rk(v.t), F.SCAL[j](v.t) == 1) for j in range(SF.RMAX)]
        if isinstance(v, list): return [(z3.BoolVal(True), x) for x in v]
        if isinstance(v, ZipV): return v.items
        if isinstance(v, ListL): return [(z3.BoolVal(True), x) for x in v.xs]
        s.no('迭代对象')
    def _multi(s, pn): return any(a[0] == pn and a[2] != 'one' for a in s.S0['ins'] + s.S0['outs'])
    # ── 语句：返回 (接受条件)；路径条件 pc
    def run(s, blk, env, value=False):
        acc = []; pc = [getattr(s, "pc_now", z3.BoolVal(True)) if s.depth > 0 else z3.BoolVal(True)]; ret = []   # 内联：继承调用点路径条件（属性已定出的秩等）
        def stmt(st, pc):
            k = st[0]; s.pc_now = z3.And(*pc)
            if k == 'block':
                for i_, x in enumerate(st[1]):
                    if x[0] == 'while':              # 条件为符号的 while：展开为 if，块内其后语句并入两支（不在分支后合并循环变量）；须在 64 次内由图给定条件终止
                        dep = (st[2] if len(st) > 2 else 0) + 1
                        if dep > 64: s.no('while 未在展开界内终止')
                        rest = list(st[1][i_ + 1:])
                        return stmt(('if', None, x[1], ('block', [x[2], ('block', [x] + rest, dep)]), ('block', rest)), pc)
                    if stmt(x, pc) == 'end': return 'end'
                return
            if k == 'decl' and st[1][0] == 'bind':          # 结构化绑定
                v = s.ex(st[2], env)
                if isinstance(v, tuple) and v[0] == 'so': pc.append(v[3]); v = v[1:3]
                if not (isinstance(v, (tuple, list)) and len(v) == len(st[1][1])): s.no('结构化绑定')
                env.update(zip(st[1][1], v)); return
            if k == 'decl':
                if st[2] is None and re.fullmatch(r'\w*VerificationResult', (st[1][2] or '').strip()): env[st[1][1]] = StructV(); return
                if st[2] is None and re.match(r'std::map<\s*int64_t', (st[1][2] or '').strip()): env[st[1][1]] = MapV(); return
                if st[2] is None and re.match(r'(llvm::)?(Small)?(Dense)?Set<\s*(unsigned|int64_t|int|size_t)\b', (st[1][2] or '').strip()): env[st[1][1]] = SetV(); return
                if st[2] is None and (st[1][2] or '').strip() == 'SaturatedInteger': env[st[1][1]] = SatV(z3.IntVal(F.KDYN)); return   # 缺省构造为饱和
                if st[2] is None and re.match(r'SmallVector<\s*(RankedTensorType|Type|MemRefType|VectorType|ShapedType)\s*>', st[1][2] or ''): env[st[1][1]] = []; return   # 类型列表
                if st[2] is None and re.match(r'SmallVector<\s*bool', st[1][2] or ''):     # 空的可伸缩标志列
                    env[st[1][1]] = ScalL(0, [z3.BoolVal(False)] * SF.RMAX); return
                if st[2] is None and re.match(r'(SmallVector<\s*(AffineMap|OpFoldResult|Value)\b|std::vector<\s*std::pair<)', st[1][2] or ''):   # 空的 AffineMap 列表
                    env[st[1][1]] = []; return
                if st[2] is None and re.match(r'SmallVector<\s*int64_t', st[1][2] or ''):   # 空的 int64 向量（形状构造用）
                    env[st[1][1]] = ShapeL(0, [z3.IntVal(0)] * SF.RMAX, [z3.IntVal(0)] * SF.RMAX); return
                if st[2] is None and re.match(r'\s*MemRefLayoutAttrInterface\s*$', st[1][2] or ''): env[st[1][1]] = ('idlayout',); return   # 空布局 = 恒等
                v_ = s.ex(st[2], env) if st[2] is not None else None
                if (st[1][2] or '').strip() in ('unsigned', 'unsigned int', 'uint32_t') and isinstance(v_, z3.ArithRef) and not _has_rk(v_): v_ = v_ % (2 ** 32)   # 32 位无符号回绕；getRank() 结果不回绕（实现上秩 < 2^32；被排除分支的 rk=-1 也不应带成大正数，见 memref.subview）
                env[st[1][1]] = v_; return
            if k == 'unreachable':
                if _os.environ.get('CC_TRACE'): ERRS.append((z3.And(*pc), 'unreachable', s.depth))
                if s.depth > 0: s.crash.append(z3.And(*pc))      # 内联函数里崩溃：调用者看不到返回值，单独记，整体拒绝
                return 'end'                  # llvm_unreachable：到达即崩溃，按拒绝
            if k == 'assert':
                c_ = s.b(s.ex(st[1], env))
                if _os.environ.get('CC_TRACE'): ERRS.append((z3.And(*pc, z3.Not(c_)), 'assert ' + str(st[1])[:140], s.depth))
                if s.depth > 0: s.crash.append(z3.And(*pc, z3.Not(c_)))
                pc.append(c_); return    # 本 MLIR 构建开启断言：违反即崩溃，按拒绝（与 cppverify 第 82 轮一致）
            if k == 'expr':
                x = st[1]
                if x[0] == 'call' and x[1] == ('id', 'std::swap') and all(a[0] == 'id' for a in x[2]):
                    a, b = x[2][0][1], x[2][1][1]; env[a], env[b] = env[b], env[a]; return
                if x[0] == 'assign' and x[1] == '=' and x[2][0] == 'id' and x[2][1] in env:
                    env[x[2][1]] = s.ex(x[3], env); return
                if x[0] == 'assign' and x[2][:2] == ('un', '*') and x[2][2][0] == 'id' and isinstance(env.get(x[2][2][1]), tuple) and env[x[2][2][1]][0] == 'ref':
                    return                                       # *outParam = …：诊断用输出参数，不影响接受条件
                if x[0] == 'assign' and x[2][0] == 'idx' and x[2][1][0] == 'id' and isinstance(env.get(x[2][1][1]), list):   # 列表元素赋值 L[i] op= v（i 须为常数）
                    L_ = env[x[2][1][1]]; i_ = s.concrete(s.ex(x[2][2], env))
                    if s.sym_branch: s.no('符号分支内列表元素赋值')
                    if not 0 <= i_ < len(L_): s.crash.append(s.pc_now); return
                    L_[i_] = s.ex(x[3], env) if x[1] == '=' else s.ex(('bin', x[1][0], x[2], x[3]), env); return
                if x[0] == 'assign' and x[1] in ('+=', '-=', '*=', '|=', '&=', '^=') and x[2][0] == 'id' and x[2][1] in env:
                    env[x[2][1]] = s.ex(('bin', x[1][0], x[2], x[3]), env); return
                if x[0] == 'assign' and x[1] == '=' and x[2][0] == 'call' and x[2][1][0] == 'id' and x[2][1][1].split('::')[-1] == 'tie':   # std::tie(a, b) = pair
                    v_ = s.ex(x[3], env)
                    if isinstance(v_, ListL): v_ = tuple(v_.xs)
                    elif isinstance(v_, list): v_ = tuple(v_)
                    if not (isinstance(v_, tuple) and len(v_) == len(x[2][2])): s.no(f'std::tie {type(v_).__name__}')
                    for t_, y in zip(x[2][2], v_):
                        if t_[0] == 'id' and t_[1].split('::')[-1] != 'ignore': env[t_[1]] = y
                    return
                if x[0] == 'assign' and x[1] == '=' and x[2][0] == 'idx' and x[2][1][0] == 'id' and isinstance(env.get(x[2][1][1]), SetV):   # 位集 v[i] = b
                    old = env[x[2][1][1]]; i_ = s.concrete(s.ex(x[2][2], env)); b_ = s.b(s.ex(x[3], env))
                    nm = SetV(old.m); nm.n = old.n; nm.m[i_] = z3.If(s.pc_now, b_, old.has(i_)); env[x[2][1][1]] = nm; return
                if x[0] == 'assign' and x[1] == '=' and x[2][0] == 'idx' and x[2][1][0] == 'id' and isinstance(env.get(x[2][1][1]), ShapeL):   # v[i] = x
                    L_ = env[x[2][1][1]]; i_ = s.ex(x[2][2], env); i_ = s.concrete(i_, must=False) if not isinstance(i_, int) else i_
                    v_ = s.num(s.ex(x[3], env)); sh_ = z3.If(v_ == F.KDYN, -1, v_)
                    if isinstance(i_, int):
                        if i_ >= SF.RMAX: s.no('下标越 W')
                        nc = list(L_.cols); nc[i_] = sh_; nr = list(L_.raw) if L_.raw is not None else None
                        if nr is not None: nr[i_] = v_
                    else:
                        SF.SHIFT_OPS.add(SF._CUR_OP[0])
                        nc = [z3.If(i_ == j, sh_, L_.cols[j]) for j in range(SF.RMAX)]
                        nr = [z3.If(i_ == j, v_, L_.raw[j]) for j in range(SF.RMAX)] if L_.raw is not None else None
                    env[x[2][1][1]] = ShapeL(L_.r, nc, nr); return
                if x[0] == 'assign' and x[1] == '=' and x[2][0] == 'mem' and x[2][1][0] == 'id' and isinstance(env.get(x[2][1][1]), StructV):
                    nv = StructV(env[x[2][1][1]].f); nv.f[x[2][2]] = None if 'Message' in x[2][2] or 'message' in x[2][2] else s.ex(x[3], env)
                    env[x[2][1][1]] = nv; return
                if x[0] == 'assign' and x[2][0] == 'mem':          # 经输出指针形参写回（如 mismatchingDims->first.dim）：调用者只在诊断里读，不建模
                    r_ = x[2]
                    while r_[0] == 'mem': r_ = r_[1]
                    if r_[0] == 'id' and isinstance(env.get(r_[1]), tuple) and env[r_[1]][:1] == ('ref',): return
                if x[0] == 'assign' and _os.environ.get('CC_TRACE'): print('ASSIGN', x)
                s.ex(x, env); return
            if k == 'seq':
                for x in st[1]:
                    if stmt(x, pc) == 'end': return 'end'
                return
            if k == 'return':
                v = s.ex(st[1], env) if st[1] is not None else None
                if value and _is_err(v) and _os.environ.get('CC_TRACE'): ERRS.append((z3.And(*pc), str(st[1])[:600], s.depth))
                if value: ret.append((z3.And(*pc[1:]) if s.depth > 0 else z3.And(*pc), v)); return 'end'   # 内联：条件不含继承的调用点路径条件（调用方自会合取）
                if _is_err(v):
                    if _os.environ.get('CC_TRACE'): ERRS.append((z3.And(*pc), str(st[1])[:160], s.depth))
                    return 'end'
                if _is_ok(v):
                    if _os.environ.get('CC_TRACE') and s.depth == 0: OKS.append(list(pc))
                    acc.append(z3.And(*pc)); return 'end'
                if isinstance(v, LR): acc.append(z3.And(*pc, v.c)); return 'end'
                s.no('return 值')
            if k == 'if':
                if st[2][0] == 'declcond': stmt(st[2][1], pc); c = s.b(env[st[2][1][1][1]])
                else: c = s.b(s.ex(st[2], env))
                cs_ = z3.simplify(c)
                if z3.is_false(cs_): return stmt(st[4], pc) if st[4] is not None else None     # 条件由图给定为假：只走 else
                if z3.is_true(cs_): return stmt(st[3], pc)
                if _mutates_list(st[3]) or st[4] is not None and _mutates_list(st[4]):   # 分支内有列表/集合写：先在路径条件下判定条件（属性已定出的秩等）
                    d_ = s.cbool(c, pc)
                    if d_ is False: return stmt(st[4], pc) if st[4] is not None else None
                    if d_ is True: return stmt(st[3], pc)
                e0 = dict(env)
                t, tadd = branch(st[3], pc + [c]); e1 = dict(env); env.clear(); env.update(e0)
                if st[4] is not None:
                    e, eadd = branch(st[4], pc + [z3.Not(c)])
                else: e, eadd = None, []
                _merge(env, e1, c, t == 'end', e == 'end', s)
                if tadd and t != 'end': pc.append(z3.Implies(c, z3.And(*tadd)))      # 分支内的守卫返回在分支外仍有效
                if eadd and e != 'end': pc.append(z3.Implies(z3.Not(c), z3.And(*eadd)))
                if st[4] is not None:
                    if t == 'end' and e == 'end': return 'end'
                    if t == 'end': pc.append(z3.Not(c))
                    elif e == 'end': pc.append(c)
                    return
                if t == 'end': pc.append(z3.Not(c))
                return
            if k == 'switch':                     # 选择值须为图给定常量（属性）：直接取匹配分支
                v = s.ex(st[1], env)
                if not isinstance(v, (int, str)):       # 非常量：各 case 体以 return/break 结束（无贯穿）时改写为 if 链
                    dflt = None; arms = []
                    for labs, body in st[2]:
                        if not body or body[-1][0] not in ('return', 'break', 'unreachable'): s.no('switch 贯穿')
                        bd = ('block', body[:-1] if body[-1][0] == 'break' else body)
                        if _has_jump(bd): s.no('switch 体跳转')
                        if None in labs: dflt = bd; continue
                        arms.append((z3.Or(*[s.eq(v, s.ex(l_, env)) for l_ in labs]), bd))
                    chain = dflt
                    for c_, bd in reversed(arms): chain = ('if', None, ('__v', c_), bd, chain)
                    return stmt(chain, pc) if chain is not None else None
                start = None                              # 常量：取匹配 case，按 C++ 贯穿执行到 break/return
                if isinstance(v, str):                    # 枚举属性（文本）：与 case 标签的末段名比较
                    for i_, (labs, body) in enumerate(st[2]):
                        if any(l_ is not None and l_[0] == 'id' and l_[1].split('::')[-1] == v for l_ in labs): start = i_; break
                    if start is None: start = next((i_ for i_, (labs, _) in enumerate(st[2]) if None in labs), None)
                    if start is None: return None
                for i_, (labs, body) in enumerate(st[2] if start is None else []):
                    if any(l_ is not None and z3.is_true(z3.simplify(s.b(s.eq(v, s.ex(l_, env))) if not isinstance(s.ex(l_, env), (int, str)) else z3.BoolVal(s.ex(l_, env) == v))) for l_ in labs): start = i_; break
                if start is None: start = next((i_ for i_, (labs, _) in enumerate(st[2]) if None in labs), None)
                if start is None: return None
                seq = []
                for labs, body in st[2][start:]:
                    seq += body
                    if body and body[-1][0] in ('return', 'break'): break
                if seq and seq[-1][0] == 'break': seq = seq[:-1]
                if _has_jump(('block', seq)): s.no('switch 体跳转')
                return stmt(('block', seq), pc)
            if k == 'for' and _shape_push(st, env):        # for (iv; iv < E; ++iv) shape.push_back(f(iv))，shape 为构造中的形状
                init, cond, step, body = st[1], st[2], st[3], st[4]
                env0 = dict(env)
                for d in ([init] if init and init[0] == 'decl' else init[1] if init and init[0] == 'seq' else []): env0[d[1][1]] = s.ex(d[2], env0)
                iv = cond[2][1]; lo = env0[iv]; E = s.ex(cond[3], env0)
                call = body if body[0] == 'expr' else body[1][0]; tgt = env[call[1][1][1][1]]; arg = call[1][2][0]
                Es = z3.simplify(s.num(E)) if not isinstance(E, int) else z3.IntVal(E)
                if isinstance(lo, int) and z3.is_int_value(Es):
                    for j in range(lo, Es.as_long()):
                        env0[iv] = j; stmt(body, pc) if False else s.ex(('call', call[1][1], [arg]), env0)
                elif isinstance(lo, int) and isinstance(tgt.r, int) and arg[0] == 'idx' and arg[2] == ('id', iv):
                    X = s.ex(arg[1], env0); r2, c2 = s.shape_cols(X); nr, sh = _shift(r2, c2, lo); W = SF.RMAX; k0 = tgt.r
                    if k0 >= W: s.no('形状构造越 W')
                    sv = z3.Solver(); sv.add(s.num(E) != r2)
                    if sv.check() != z3.unsat: s.no('形状构造循环上界')        # 只认上界恒为该形状的秩
                    tgt.cols = tgt.cols[:k0] + [z3.If(j - k0 < nr, sh[j - k0], 0) for j in range(k0, W)]; tgt.r = k0 + nr
                else: s.no('形状构造循环')
                if iv in env: env[iv] = E
                return
            if k == 'for' and _push_only(st):            # for (i < N) out.push_back(x)，x 与 i 无关 ⇒ 一段 N 个 x
                init, cond, step, body = st[1], st[2], st[3], st[4]
                d = init if init[0] == 'decl' else s.no('for 形式'); iv = d[1][1]
                lo = s.ex(d[2], env); E = s.num(s.ex(cond[3], env))
                call = body if body[0] == 'expr' else body[1][0]
                tgt = env[call[1][1][1][1]]; x = _ty(s.ex(call[1][2][0], env))
                tgt.segs.append((z3.If(z3.And(*pc), E - s.num(lo), 0), x)); return
            if k in ('for', 'rfor'):
                if k == 'for' and _assigns_outer(st) and not _for_concrete(s, st, env, pc) and _has_jump(_no_continue(st[4])): s.no('循环带外部状态')
                if k == 'rfor' and st[1][0] == 'var' and st[2][0] == 'id' and isinstance(env.get(st[2][1]), (ShapeL, list)) and st[3][0] == 'expr' and st[3][1][0] == 'assign' and st[3][1][2] == ('id', st[1][1]) and st[3][1][1] in ('+=', '-=', '*=', '='):   # for (T &x : v) x op= c：按引用逐元素改写
                    L_ = env[st[2][1]]; v_ = st[1][1]; op_ = st[3][1][1]
                    def upd(x_):
                        e2 = dict(env); e2[v_] = x_
                        return s.ex(st[3][1][3], e2) if op_ == '=' else s.ex(('bin', op_[0], ('id', v_), st[3][1][3]), e2)
                    if isinstance(L_, list): env[st[2][1]] = [upd(x_) for x_ in L_]; return
                    if L_.raw is not None: s.no('rfor 引用改写步长')
                    xs_ = [SF._dsat(c_) for c_ in L_.cols]; nv = [s.num(upd(x_)) for x_ in xs_]
                    L_.cols = [z3.If(j < L_.r, z3.If(n_ == F.KDYN, -1, n_), c_) for j, (n_, c_) in enumerate(zip(nv, L_.cols))]; return
                if k == 'rfor':
                    it = st[2]; names = st[1][1] if st[1][0] == 'bind' else [st[1][1]] if st[1][0] == 'var' else s.no('rfor 绑定')
                    if it[0] == 'call' and it[1][0] == 'id' and it[1][1].split('::')[-1] in ('zip', 'zip_equal'):
                        cols = [s.elems(s.ex(a, env)) for a in it[2]]; n = min(len(c) for c in cols)
                        items = [(z3.And(*[c[j][0] for c in cols]), [c[j][1] for c in cols] if len(names) > 1 else [tuple(c[j][1] for c in cols)]) for j in range(n)]
                    elif it[0] == 'call' and it[1][0] == 'id' and it[1][1].split('::')[-1] == 'enumerate' and len(it[2]) > 1:   # enumerate(a, b, …)：(下标, a_i, b_i, …)
                        cols = [s.elems(s.ex(a, env)) for a in it[2]]; n_ = min(len(c) for c in cols)
                        items = [(z3.And(*[c[j][0] for c in cols]), [j] + [c[j][1] for c in cols]) for j in range(n_)]
                    elif it[0] == 'call' and it[1][0] == 'id' and it[1][1].split('::')[-1] == 'enumerate':
                        items = [(g, [j, x] if len(names) == 2 else [EnumV(j, x)]) for j, (g, x) in enumerate(s.elems(s.ex(it[2][0], env)))]
                        if any(isinstance(s.ex(it[2][0], env), ShapeV) for _ in [0]) and _uses_iv_arith(st[3], names[0]): SF.SHIFT_OPS.add(SF._CUR_OP[0])
                    else: items = [(g, [x]) for g, x in s.elems(s.ex(it, env))]
                    dec = [s.cbool(g, pc) for g, _ in items]
                    if all(d is not None for d in dec) and not _has_jump(_no_continue(st[3])):     # 迭代次数由图给定（属性/秩已定）：按直线代码展开，允许循环外状态
                        bd = _no_continue(st[3]); k0 = set(env)
                        for d, (g, xs) in zip(dec, items):
                            if not d: continue
                            env.update(zip(names, xs))
                            if stmt(bd, pc) == 'end': return 'end'
                        for k_ in set(env) - k0: env.pop(k_)          # 循环变量与体内局部变量出作用域
                        return
                    if _assigns_outer(st) and not _has_jump(_no_continue(st[3])):     # 次数含符号（秩）：逐项带守卫展开，允许循环外状态（秩 > W 时不精确，记入 rank_window）
                        SF.SHIFT_OPS.add(SF._CUR_OP[0]); bd = _no_continue(st[3])
                        for g, xs in items:
                            env.update(zip(names, xs))
                            if stmt(('if', None, ('__v', g), bd, None), pc) == 'end': return 'end'
                        return
                    if _assigns_outer(st): s.no('循环带外部状态')
                    for g, xs in items:
                        env2 = dict(env); env2.update(zip(names, xs))
                        pc_outer[0] = pc; stmt_in(st[3], env2, pc + [g])
                    return
                init, cond, step, body = st[1], st[2], st[3], st[4]
                decls = init[1] if init and init[0] == 'seq' else [init] if init else []
                env0 = dict(env)
                for d in decls: env0[d[1][1]] = s.ex(d[2], env0)
                iv = decls[0][1][1] if decls else s.no('for 无归纳变量')
                if not (isinstance(env0[iv], int) and cond[0] == 'bin' and cond[1] in ('<', '!=') and cond[2] == ('id', iv) and step and (step[0][:2] == ('un', '++') and step[0][2] == ('id', iv) or step[0] == ('post', ('id', iv), 1))): s.no('for 形式')
                E = s.num(s.ex(cond[3], env0)); lo = env0[iv]
                if not z3.is_int_value(z3.simplify(E)):
                    s.pc_now = z3.And(*pc); Ec = s.concrete(E, must=False)
                    if isinstance(Ec, int): E = z3.IntVal(Ec)
                n = z3.simplify(E).as_long() - lo if z3.is_int_value(z3.simplify(E)) else SF.RMAX
                if n > 4 * SF.RMAX: s.no('for 次数')
                if not z3.is_int_value(z3.simplify(E)): SF.SHIFT_OPS.add(SF._CUR_OP[0]) if _uses_iv_arith(body, iv) else None
                if z3.is_int_value(z3.simplify(E)) and not _has_jump(_no_continue(body)):           # 次数已定：直线展开（循环外状态按顺序更新）
                    for d in decls: env[d[1][1]] = env0[d[1][1]]
                    bd = _no_continue(body)
                    for j in range(lo, lo + n):
                        env[iv] = j
                        if stmt(bd, pc) == 'end': return 'end'
                    return
                if not z3.is_int_value(z3.simplify(E)) and (_assigns_outer(st) or _has_jump(body)) and not _has_jump(_no_continue(body)) and lo == 0:
                    # 次数为符号秩：逐列带守卫展开（第 j 次执行于 j < E 时），允许循环外状态；秩 > W 时不精确（记入 rank_window）
                    SF.SHIFT_OPS.add(SF._CUR_OP[0])
                    for d in decls: env[d[1][1]] = env0[d[1][1]]
                    bd = _no_continue(body)
                    for j in range(lo, lo + n):
                        env[iv] = j; d_ = s.cbool(z3.IntVal(j) < E, pc)
                        if d_ is False: break
                        if stmt(bd if d_ else ('if', None, ('__v', z3.IntVal(j) < E), bd, None), pc) == 'end': return 'end'
                    return
                for j in range(lo, lo + n):
                    env2 = dict(env0); env2[iv] = j
                    pc_outer[0] = pc; stmt_in(body, env2, pc + [z3.IntVal(j) < E])
                return
            s.no(f'语句 {k}')
        def branch(st, pc2):
            s.sym_branch += 1
            try: L = list(pc2); r = stmt(st, L); return r, L[len(pc2):]
            finally: s.sym_branch -= 1
        pc_outer = [None]
        def stmt_in(st, env2, pc2):         # 循环体：只允许“守卫 → 错误返回”（return 成功等于提前结束，不支持）
            nonlocal env
            save = env; env = env2
            try:
                n0 = len(acc); L = list(pc2); r = stmt(st, L)
                if len(acc) != n0: s.no('循环内成功返回')
                g = z3.And(*pc2[len(pc_outer[0]):])
                if r == 'end': pc_outer[0].append(z3.Not(g))
                elif L[len(pc2):]: pc_outer[0].append(z3.Implies(g, z3.And(*L[len(pc2):])))
                return r
            finally: env = save
        stmt(blk, pc)
        if value:
            if len(ret) == 1 and not _is_err(ret[0][1]) and not _is_ok(ret[0][1]): return ret[0][1]
            if all(_is_err(v) or _is_ok(v) or isinstance(v, LR) for _, v in ret):          # LogicalResult helper：接受条件
                return LR(z3.Or(*[z3.And(c, v.c) if isinstance(v, LR) else c for c, v in ret if not _is_err(v)]))
            if ret and all(isinstance(v, bool) or z3.is_expr(v) and z3.is_bool(v) for _, v in ret):   # bool 函数：各路径（互斥）上的返回值
                return z3.Or(*[z3.And(c, s.b(v)) for c, v in ret])
            if ret and all(isinstance(v, (TyV, OptV)) for _, v in ret) and any(isinstance(v, OptV) for _, v in ret):   # 可空类型：值与非空条件各自按路径合并
                r, cnd = _ty(ret[-1][1]), (ret[-1][1].c if isinstance(ret[-1][1], OptV) else z3.BoolVal(True))
                for c, v in reversed(ret[:-1]):
                    r = z3.If(c, _ty(v), r); cnd = z3.If(c, v.c if isinstance(v, OptV) else z3.BoolVal(True), cnd)
                return OptV(TyV(r), cnd)
            if ret and all(isinstance(v, StructV) for _, v in ret):          # 结构体：逐字段按路径合并
                out = StructV()
                for f_ in set().union(*[set(v.f) for _, v in ret]):
                    vs = [(c, v.f.get(f_)) for c, v in ret]
                    if any(x_ is None for _, x_ in vs): out.f[f_] = None; continue
                    r_ = s_b(vs[-1][1])
                    for c, x_ in reversed(vs[:-1]): r_ = z3.If(c, s_b(x_), r_)
                    out.f[f_] = r_
                return out
            if ret and all(isinstance(v, SetV) or v is None or _is_err(v) or isinstance(v, tuple) and v == ('nullopt',) for _, v in ret) and any(isinstance(v, SetV) for _, v in ret):      # std::optional<集合>：各路径互斥
                keys = set().union(*[set(v.m) for _, v in ret if isinstance(v, SetV)])
                sv_ = SetV({i: z3.Or(*[z3.And(c, v.has(i)) for c, v in ret if isinstance(v, SetV)]) for i in keys}); sv_.n = next((v.n for _, v in ret if isinstance(v, SetV) and v.n is not None), None)
                return OptV(sv_, z3.Or(*[c for c, v in ret if isinstance(v, SetV)]))
            if ret and all(isinstance(v, TyV) or isinstance(v, ListL) and not v.xs for _, v in ret) and any(isinstance(v, ListL) for _, v in ret):   # Type 函数里 return {}：空类型
                ret = [(c, OptV(TyV(Ty.NoneT), z3.BoolVal(False)) if isinstance(v, ListL) else v) for c, v in ret]
                r, cnd = Ty.NoneT, z3.BoolVal(False)
                for c, v in reversed(ret): r, cnd = z3.If(c, _ty(v), r), z3.If(c, v.c if isinstance(v, OptV) else z3.BoolVal(True), cnd)
                return OptV(TyV(r), cnd)
            if ret and all(isinstance(v, TyV) for _, v in ret):
                r = ret[-1][1].t
                for c, v in reversed(ret[:-1]): r = z3.If(c, v.t, r)
                return TyV(r)
            if ret and all(isinstance(v, int) or z3.is_expr(v) and z3.is_arith(v) for _, v in ret):
                r = s.num(ret[-1][1])
                for c, v in reversed(ret[:-1]): r = z3.If(c, s.num(v), r)
                return r
            if ret and all(isinstance(v, (ShapeV, ShapeL, ListL)) for _, v in ret):   # 各路径返回形状：按路径条件合并秩与列
                r_, c_ = s.shape_cols(ret[-1][1]); c_ = list(c_)
                for c, v in reversed(ret[:-1]):
                    r2, c2 = s.shape_cols(v); r_ = z3.If(c, r2, r_); c_ = [z3.If(c, a, b) for a, b in zip(c2, c_)]
                return ShapeL(r_, c_)
            if ret and all(_is_err(v) or isinstance(v, TyV) for _, v in ret) and any(isinstance(v, TyV) for _, v in ret):   # FailureOr<Type>
                ok_ = [(c, v) for c, v in ret if isinstance(v, TyV)]; r_ = ok_[-1][1].t
                for c, v in reversed(ok_[:-1]): r_ = z3.If(c, v.t, r_)
                return OptV(TyV(r_), z3.Or(*[c for c, _ in ok_]))
            if ret and all(_is_err(v) or isinstance(v, tuple) and v[:1] == ('strided',) for _, v in ret) and any(not _is_err(v) for _, v in ret):   # FailureOr<StridedLayoutAttr>
                ok_ = [(c, v) for c, v in ret if not _is_err(v)]; o_, r_, c_ = ok_[-1][1][1], ok_[-1][1][2], list(ok_[-1][1][3])
                for c, v in reversed(ok_[:-1]): o_, r_, c_ = z3.If(c, v[1], o_), z3.If(c, v[2], r_), [z3.If(c, a, b) for a, b in zip(v[3], c_)]
                return OptV(('strided', o_, r_, c_), z3.Or(*[c for c, _ in ok_]))
            s.no('内联方法多返回 ' + ','.join(sorted({type(v).__name__ for _, v in ret})))
        return z3.Or(*acc) if acc else z3.BoolVal(False)

def _match_segs(segs, R):
    """结果类型列表 R（个数由图给定）与段序列相等：总数相等，且 R[i] 落在第 k 段内时等于该段类型。"""
    tot = z3.Sum([z3.IntVal(0)] + [n for n, _ in segs]); cs = [tot == len(R)]
    for i, t in enumerate(R):
        pre = z3.IntVal(0)
        for n, x in segs:
            cs.append(z3.Implies(z3.And(pre <= i, i < pre + n), t == x)); pre = pre + n
    return z3.And(*cs)
class LR:              # LogicalResult 值：成功条件
    def __init__(s, c): s.c = c
def _VAL(t): return TyV(t)
def s_b(x): return z3.BoolVal(x) if isinstance(x, bool) else x
def _isbool(x): return isinstance(x, bool) or z3.is_expr(x) and z3.is_bool(x)
def _is_err(v): return isinstance(v, tuple) and v == ('err',)
def _is_ok(v): return isinstance(v, tuple) and v == ('ok',)
def _walk(x):
    if isinstance(x, tuple):
        yield x
        for y in x: yield from _walk(y)
    elif isinstance(x, list):
        for y in x: yield from _walk(y)
def _assigns_outer(st):
    """循环体是否给循环外的变量赋值（带状态的循环不自动译）。"""
    body = st[3] if st[0] == 'rfor' else st[4]
    local = {n[1][1] for n in _walk(body) if n and n[0] == 'decl'}
    return any(n[0] == 'assign' and n[2][0] == 'id' and n[2][1] not in local for n in _walk(body) if n) or \
           any(n[0] == 'un' and n[1] in ('++', '--') and n[2][0] == 'id' and n[2][1] not in local for n in _walk(body) if n) or \
           any(n[0] == 'post' and n[1][0] == 'id' and n[1][1] not in local for n in _walk(body) if n) or \
           any(n[0] == 'call' and n[1][0] == 'mem' and n[1][2] in ('push_back', 'append', 'insert', 'emplace_back') for n in _walk(body) if n)
def _has_jump(b):
    """本层循环的 break/continue（不计内层循环体内的）。"""
    if isinstance(b, tuple) and b and b[0] in ('break', 'continue'): return True
    if isinstance(b, tuple) and b and b[0] in ('for', 'rfor', 'while', 'switch'): return False
    if isinstance(b, (tuple, list)): return any(_has_jump(x) for x in b if isinstance(x, (tuple, list)))
    return False
def _no_continue(b):
    """循环体顶层的 `if (c) continue; 余下` 改写为 `if (!c) { 余下 }`（语义相同）。"""
    if b[0] != 'block': b = ('block', [b])
    xs = b[1]
    for i, x in enumerate(xs):
        if x[0] == 'if' and x[4] is None and (x[3] == ('continue',) or x[3][0] == 'block' and x[3][1] == [('continue',)]):
            return ('block', xs[:i] + [('if', x[1], ('un', '!', x[2]), _no_continue(('block', xs[i + 1:])), None)])
        if x[0] == 'if' and x[4] is None and x[3][0] == 'block' and x[3][1] and x[3][1][-1] == ('continue',) and not _has_jump(('block', x[3][1][:-1])):
            # `if (c) { S; continue; } 余下` → `if (c) { S } else { 余下 }`
            return ('block', xs[:i] + [('if', x[1], x[2], ('block', x[3][1][:-1]), _no_continue(('block', xs[i + 1:])))])
    return b
def _for_concrete(comp, st, env, pc):
    try:
        init, cond = st[1], st[2]
        decls = init[1] if init and init[0] == 'seq' else [init] if init else []
        env0 = dict(env)
        for d in decls: env0[d[1][1]] = comp.ex(d[2], env0)
        comp.pc_now = z3.And(*pc)
        return isinstance(comp.concrete(comp.ex(cond[3], env0), must=False), int)
    except Untranslated: return False
def _shape_push(st, env):
    body = st[4]
    if body[0] == 'block' and len(body[1]) == 1: body = body[1][0]
    c = st[2]
    return body[0] == 'expr' and body[1][0] == 'call' and body[1][1][0] == 'mem' and body[1][1][2] == 'push_back' and body[1][1][1][0] == 'id' \
        and isinstance(env.get(body[1][1][1][1]), ShapeL) and c[0] == 'bin' and c[1] in ('<', '!=') and c[2][0] == 'id'
def _push_only(st):
    body = st[4]
    if body[0] == 'block' and len(body[1]) == 1: body = body[1][0]
    if not (body[0] == 'expr' and body[1][0] == 'call' and body[1][1][0] == 'mem' and body[1][1][2] == 'push_back' and body[1][1][1][0] == 'id'): return False
    iv = st[1][1][1] if st[1] and st[1][0] == 'decl' else None
    return iv is not None and st[2][0] == 'bin' and st[2][1] in ('<', '!=') and st[2][2] == ('id', iv) and all(n != ('id', iv) for n in _walk(body[1][2]))
def _uses_iv_arith(body, iv):
    """归纳变量是否在列下标之外被使用（如参与比较、加减）：此时秩 > W 的尾部不精确。"""
    ok = set()
    for n in _walk(body):
        if n and n[0] == 'idx' and n[2] == ('id', iv): ok.add(id(n[2]))
        if n and n[0] == 'call' and n[1][0] == 'mem' and n[1][2] in ('getDimSize', 'isDynamicDim', 'getScalableDims') and n[2] and n[2][0] == ('id', iv): ok.add(id(n[2][0]))
    return any(n == ('id', iv) and id(n) not in ok for n in _walk(body))
def _body_end(r): return r == 'end'
def _merge(env, e1, c, t_end, e_end, comp):
    """if 两支后的变量合并：then 支的值 e1、else 支的值 env；结束的分支不贡献。"""
    for k in set(e1) | set(env):
        a, b = e1.get(k), env.get(k)
        if a is b: continue
        if t_end: continue                      # then 支已返回：保留 else 值
        if e_end: env[k] = a; continue
        if k not in env or k not in e1: env.pop(k, None); continue      # 只在一支内声明的局部变量
        if isinstance(a, TyV) and isinstance(b, TyV): env[k] = TyV(z3.If(c, a.t, b.t))
        elif isinstance(a, ScalL) and isinstance(b, ScalL):
            r_ = a.r if isinstance(a.r, int) and isinstance(b.r, int) and a.r == b.r else z3.If(c, a.r, b.r)
            env[k] = ScalL(r_, [z3.If(c, x, y) for x, y in zip(a.cols, b.cols)])
        elif isinstance(a, StructV) and isinstance(b, StructV):
            nv = StructV()
            for f_ in set(a.f) | set(b.f):
                x_, y_ = a.f.get(f_), b.f.get(f_)
                nv.f[f_] = None if x_ is None or y_ is None else z3.If(c, s_b(x_), s_b(y_)) if _isbool(x_) else z3.If(c, x_, y_)
            env[k] = nv
        elif isinstance(a, MapV) and isinstance(b, MapV):
            p_ = 0
            while p_ < min(len(a.es), len(b.es)) and a.es[p_] is b.es[p_]: p_ += 1
            env[k] = MapV(a.es[:p_] + [(k_, z3.If(c, d_, 0)) for k_, d_ in a.es[p_:]] + [(k_, z3.If(c, 0, d_)) for k_, d_ in b.es[p_:]])
        elif isinstance(a, SetV) and isinstance(b, SetV): env[k] = SetV({i: z3.If(c, a.has(i), b.has(i)) for i in set(a.m) | set(b.m)}); env[k].n = a.n if a.n is not None else b.n
        elif isinstance(a, ShapeL) and isinstance(b, ShapeL):
            r_ = a.r if isinstance(a.r, int) and isinstance(b.r, int) and a.r == b.r else z3.If(c, a.r, b.r)
            env[k] = ShapeL(r_, [z3.If(c, x, y) for x, y in zip(a.cols, b.cols)], [z3.If(c, x, y) for x, y in zip(a.raw, b.raw)] if a.raw is not None and b.raw is not None else None)
        elif z3.is_expr(a) or z3.is_expr(b) or isinstance(a, (int, bool)) and isinstance(b, (int, bool)):
            try: env[k] = z3.If(c, a, b)
            except Exception: comp.no('分支合并')
        elif k in e1 and k not in env: pass         # 分支内局部变量
        elif isinstance(a, SatV) and isinstance(b, SatV): env[k] = SatV(z3.If(c, a.v, b.v))
        elif isinstance(a, OptV) and isinstance(b, OptV) and type(a.v) is type(b.v) and isinstance(a.v, (SatV, TyV)):
            env[k] = OptV(SatV(z3.If(c, a.v.v, b.v.v)) if isinstance(a.v, SatV) else TyV(z3.If(c, a.v.t, b.v.t)), z3.If(c, a.c, b.c))
        elif type(a) in (list, PoisonV) and type(b) in (list, PoisonV): env[k] = PoisonV()   # 两支不同的列表视图：分支后不得再用（while 展开时其后语句已并入分支）   # 两支长度不同的列表视图：分支后不得再用（while 展开时其后语句已并入分支）
        else: comp.no('分支合并 ' + type(a).__name__ + '/' + type(b).__name__ + (' ' + k if _os.environ.get('DBG_NO') else ''))
def _split_params(ps):
    out, d, cur = [], 0, ''
    for ch in ps:
        if ch == '<': d += 1
        if ch == '>': d -= 1
        if ch == ',' and d == 0: out.append(cur); cur = ''
        else: cur += ch
    return [x for x in out + [cur] if x.strip()]

def _infer_fn(dia, cls, opname):
    """InferTypeOpInterface::verifyInferredResultTypes：结果类型须等于 inferReturnTypes 的输出（默认 isCompatibleReturnTypes 为相等）。"""
    inf = C.find_method(dia, cls, 'inferReturnTypes')
    if not inf: return None
    icr = C.find_method(dia, cls, 'isCompatibleReturnTypes')
    ps = _split_params(inf[0]); ast = C.parse_body(inf[1])
    def h(*groups):
        c = Comp(dia, opname, groups); env = {}; out = SegList()
        for p in ps:
            nm = p.split()[-1].lstrip('*&'); ty = p.rsplit(None, 1)[0] if len(p.split()) > 1 else ''
            if 'Adaptor' in ty: env[nm] = OpV()
            elif 'SmallVectorImpl<Type>' in ty.replace(' ', ''): env[nm] = out
            elif nm == 'operands': env[nm] = RangeV(TyV(t) for t in c.opd)
            else: env[nm] = None
        ok = c.run(ast, env)
        if c.crash: ok = z3.And(ok, z3.Not(z3.Or(*c.crash)))
        if not icr: return z3.And(ok, _match_segs(out.segs, c.res))
        tot = z3.simplify(z3.Sum([z3.IntVal(0)] + [n for n, _ in out.segs]))
        if not z3.is_int_value(tot):                   # 各路径个数相同时为常数：取一模型值再证恒等
            sv = z3.Solver(); sv.set(timeout=5000)
            if sv.check() != z3.sat: c.no('isCompatibleReturnTypes 符号个数')
            k_ = sv.model().eval(tot, model_completion=True); sv.add(tot != k_)
            if sv.check() != z3.unsat: c.no('isCompatibleReturnTypes 符号个数')
            tot = k_
        inferred = []
        for i in range(tot.as_long()):                 # 第 i 个推断类型：按段前缀和选段（段个数可带路径条件）
            v, pre = Ty.NoneT, z3.IntVal(0)
            for n, x in out.segs: v = z3.If(z3.And(pre <= i, i < pre + n), x, v); pre = pre + n
            inferred.append(TyV(v))
        names = [p.split()[-1] for p in _split_params(icr[0])]
        cmp_ = c.b(c.run(C.parse_body(icr[1]), {names[0]: RangeV(inferred), names[1]: RangeV(TyV(t) for t in c.res)}, value=True))
        return z3.And(ok, cmp_)
    return h
ERRS = []; OKS = []
@functools.lru_cache(None)
def _enum_table(dia):
    """ODS 枚举（EnumAttrInfo）：类名 → {符号: 值}（本方言与 arith、vector 的枚举）。"""
    import odsjson as J
    out = {}
    for d in dict.fromkeys((dia, 'arith', 'vector')):
        try: R = J.records(d)
        except Exception: continue
        for r in R.values():
            if not isinstance(r, dict) or 'EnumAttrInfo' not in r.get('!superclasses', []) and 'EnumInfo' not in r.get('!superclasses', []): continue
            cn = r.get('className'); ens = r.get('enumerants') or []
            if not cn: continue
            tab = {}
            for x in ens:
                e_ = R.get(x.get('def')) if isinstance(x, dict) else None
                if isinstance(e_, dict) and 'symbol' in e_ and isinstance(e_.get('value'), int): tab[e_['symbol']] = e_['value']
            if tab: out.setdefault(cn, tab)
    return out
CENUMS = {'SliceVerificationResult': ['Success', 'RankTooLarge', 'SizeMismatch', 'ElemTypeMismatch', 'MemSpaceMismatch', 'LayoutMismatch'],   # mlir/IR/BuiltinTypes.h
          'BroadcastableToResult': ['Success', 'SourceRankHigher', 'DimensionMismatch', 'SourceTypeNotAVector']}                           # mlir/Dialect/Vector/IR/VectorOps.h
def _has_rk(e):
    """表达式是否只是秩的条件选择（If(…, rk(t), 常数)）：秩不回绕。"""
    if z3.is_app(e) and e.decl().name() == 'rk': return True
    if z3.is_app(e) and e.decl().kind() == z3.Z3_OP_ITE: return all(_has_rk(x) or z3.is_int_value(x) and x.as_long() >= 0 for x in e.children()[1:]) and any(_has_rk(x) for x in e.children()[1:])
    return False
def _mutates_list(st):
    """语句内是否有列表元素赋值或容器追加/插入（符号分支内不支持，需先判定条件）。"""
    return any(n[0] == 'assign' and isinstance(n[2], tuple) and n[2][:1] == ('idx',) or n[0] == 'call' and n[1][0] == 'mem' and n[1][2] in ('push_back', 'emplace_back', 'insert', 'append') for n in _walk(st) if n and isinstance(n, tuple))
def _enum_value(dia, name):
    ps = name.split('::')
    if len(ps) < 2: return None
    t = _enum_table(dia).get(ps[-2])
    return t.get(ps[-1]) if t else None
IFACE_VERIFY = {'OffsetSizeAndStrideOpInterface': ('verifyOffsetSizeAndStrideOp', 'Interfaces_ViewLikeInterface.cpp'),   # 接口 verify（先于 op 的 verify 运行）
                'ShapedDimOpInterface': ('verifyShapedDimOpInterface', 'Interfaces_ShapedOpInterfaces.cpp')}
def _iface_verify_prefix(dia, cls, opname):
    """op 实现的接口若带 verify：其函数体（去掉末尾 return success()）接在 op 的 verify 之前，op 记作 this。"""
    names = {t.split('::')[0] for t, _ in C.op_ifaces(dia, opname)}
    out = []
    for tr, (fn, fl) in IFACE_VERIFY.items():
        if tr not in names: continue
        got = C.find_functions('', fn, extra=(fl,)) or []
        got = [g for g in got if re.search(r'(Interface|Operation\s*\*)\s*op\b', g[1])]
        if not got: raise Untranslated(('cppcomp-iface', tr))
        b = C.parse_body(got[0][2]); xs = b[1] if b[0] == 'block' else [b]
        if xs and xs[-1][0] == 'return': xs = xs[:-1]
        out += xs
    return out
def compile_verify(dia, opname):
    """返回 f(*groups) → z3 公式（与 sigform.OPRULE 同签名）。"""
    cls, src = C.verify_source(dia, opname)
    inf_f = _infer_fn(dia, cls, opname)
    acc = C.find_method(dia, cls, 'areCastCompatible')     # CastOpInterface 的接口 verify：verifyCastInterfaceOp → areCastCompatible(操作数类型, 结果类型)，与 op 的 verify 合取
    cast_f = None
    if acc:
        ps, body = acc[0], acc[1]; names = [p.split()[-1] for p in _split_params(ps)]; cast_ast = C.parse_body(body)
        def cast_f(*groups):
            c = Comp(dia, opname, groups)
            r_ = c.b(c.run(cast_ast, {names[0]: RangeV(TyV(t) for t in c.opd), names[1]: RangeV(TyV(t) for t in c.res)}, value=True))
            return z3.And(r_, z3.Not(z3.Or(*c.crash))) if c.crash else r_
    if not src and _iface_verify_prefix(dia, cls, opname): src = 'return success();'   # 只有接口 verify
    if not src:
        if cast_f: return cast_f
        if inf_f: return inf_f
        raise Untranslated(('cppcomp', '无 verify 源'))
    ast = C.parse_body(src)
    pre = _iface_verify_prefix(dia, cls, opname)
    if pre: ast = ('block', pre + (ast[1] if ast[0] == 'block' else [ast]))
    def f(*groups):
        c_ = Comp(dia, opname, groups); r = c_.run(ast, {'op': OpV()})
        r = z3.And(r, z3.Not(z3.Or(*c_.crash))) if c_.crash else r      # 内联函数中的 assert/unreachable：到达即崩溃，按拒绝
        if cast_f: r = z3.And(r, cast_f(*groups))
        return z3.And(r, inf_f(*groups)) if inf_f else r            # InferTypeOpInterface：verify 之外还要求结果类型 = 推断类型
    return f
