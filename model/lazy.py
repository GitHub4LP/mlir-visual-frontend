# 第 97 轮试验 3：惰性类型洞（lazy initialization）+ 维度符号，对其余端口在声明的类型全集 U 上全称/存在求解。
# 其余端口初始为 Hole；Φ 的求值读取 Hole 时抛 Split，按观察细化：等值比较 ⇒ {= 该类型, ≠ 该类型(排除集)}；其他读取 ⇒ 按类别展开。
# U（声明）：整数 iW（W 符号，1..65535，无/有/无符号）、index、内建浮点、complex<标量>、none；tensor/memref（无秩，或秩 0..R、每维静态符号/动态）、
#           vector（秩 0..R、静态符号维，元素为标量）；方言类型取上下文出现者 + 一个新鲜不透明类型。不含 encoding/layout/内存空间/可伸缩维。
import itertools, time, z3
import concolic as CC
import cppverify as CV

class Split(BaseException):
    def __init__(self, h, eq=None): self.h, self.eq = h, eq
import collections as _co, traceback as _tb, os as _os
STATS = _co.Counter()
_NID = [0]
class Hole:
    __slots__ = ('id', 'scalar', 'excl', 'vec_ok', 'root', 'kind')
    def __init__(self, scalar=False, excl=(), vec_ok=True, root=None, kind='type'):
        _NID[0] += 1; self.id = _NID[0]; self.scalar = scalar; self.excl = tuple(excl); self.vec_ok = vec_ok; self.kind = kind
        self.root = root if root is not None else self.id
    def _x(self, *a, **k): raise Split(self)
    __getitem__ = __lt__ = __le__ = __gt__ = __ge__ = __len__ = __iter__ = __bool__ = __hash__ = __contains__ = _x
    __str__ = __repr__ = __format__ = __add__ = __radd__ = __mul__ = __rmul__ = __call__ = _x
    def __getattr__(self, k): raise Split(self)
    @property
    def __class__(self): raise Split(self)
    def __eq__(self, o):
        # 第 102 轮：符号标量按其洞比较（排除集里存的是洞；原实现每次运行的新 SymScalar 对象与排除项不匹配 ⇒ ≠ 分支无限重复细化）
        if type(o) is SS.SymScalar and not o.inner: o = o.h
        if o is self or (type(o) is Hole and o.id == self.id): return True
        if any(x is o or _syn_eq(x, o) for x in self.excl): return False   # 第 98 轮：符号项按表达式同一比较（inst 每次新建对象）
        if type(o) is not Hole and not _has_hole(o) and not CC._has_sym(o) and any(type(x) is not Hole and not _has_hole(x) and not CC._has_sym(x) and x == o for x in self.excl): return False
        raise Split(self, eq=o)
    def __ne__(self, o): return not self.__eq__(o)

def _occurs(hid, x, A, seen):
    """出现检查：h 不能等于含 h 自身的结构（有限类型）。"""
    if type(x) is Hole:
        if x.id == hid: return True
        if x.id in seen or x.id not in A: return False
        seen.add(x.id); return _occurs(hid, A[x.id], A, seen)
    if isinstance(x, (list, tuple)): return any(_occurs(hid, y, A, seen) for y in x)
    return False

def _syn_eq(a, b):
    """语法同一：洞按 id、SymInt 按 z3 表达式同一、其余逐项（不触发洞的 Split）。"""
    if type(a) is Hole or type(b) is Hole: return type(a) is Hole and type(b) is Hole and a.id == b.id
    if isinstance(a, CC.SymInt) or isinstance(b, CC.SymInt):
        return isinstance(a, CC.SymInt) and isinstance(b, CC.SymInt) and z3.eq(a.e, b.e)
    if isinstance(a, (tuple, list)) and isinstance(b, (tuple, list)):
        return len(a) == len(b) and all(_syn_eq(x, y) for x, y in zip(a, b))
    if isinstance(a, (tuple, list)) or isinstance(b, (tuple, list)): return False
    return type(a) is type(b) and a == b

def _has_hole(x):
    if type(x) is Hole or type(x) is SS.SymScalar: return True
    if isinstance(x, (list, tuple)): return any(_has_hole(y) for y in x)
    return False

# CV._eq 在 isinstance 之前先看 Hole（type() 不经 __class__）
_prev_eq = CV._eq
def _eq(a, b):
    if type(a) is Hole: return a.__eq__(b)
    if type(b) is Hole: return b.__eq__(a)
    return _prev_eq(a, b)
CV._eq = _eq

import os as _os
DIMHI = int(_os.environ.get('DIMHI', '64'))   # 维度上界（有界全集假设）；可调大以检验结论对上界的依赖
from vocab import FLOATS
_FID = [0]
# 第 99 轮（试验 4 第 1 步）：浮点元素类型的位宽符号化。未细化的浮点名洞带一个位宽变量 w（定义域 = 内建浮点位宽集合），
# getTypeSizeInBits / 位宽读取返回符号 w，不再按 18 个浮点名分叉；只有按名字比较时才细化到名字（此后 w 不再出现，可靠性不变）。
# 开关 LZ_SYMFW=0 回退到逐名枚举。
SYMFW = _os.environ.get('LZ_SYMFW', '1') == '1'
from vocab import FWIDTH
WSET = sorted(set(FWIDTH.values()))
FW, CURW, DOMSET = {}, {}, {}
# 第 99 轮：符号标量类型（symscalar.py）。LZ_SYMSC=0 回退逐种类细化。
import symscalar as SS
SS.FLOATS, SS.FWIDTH = FLOATS, FWIDTH
SYMSC = _os.environ.get('LZ_SYMSC', '1') == '1'
DOMX, SSV = {}, {}          # 变量的附加定义域约束；sscalar 洞 id → 其变量名表
def new_sscalar(scalar, r_, LO):
    h = Hole(kind='sscalar', scalar=scalar, root=r_)
    SSV[h.id] = SS.register(h, LO, DOMX)
    return h
def new_fname(r_, LO):
    h = Hole(kind='fname', root=r_)
    if SYMFW:
        n = f'w{h.id}'; LO[n] = (min(WSET), max(WSET)); FW[h.id] = n; DOMSET[n] = WSET
    return h
def dom_of(n, LO):
    c = [z3.Int(n) >= LO[n][0], z3.Int(n) <= LO[n][1]]
    if n in DOMSET: c.append(z3.Or(*[z3.Int(n) == k for k in DOMSET[n]]))
    c += DOMX.get(n, [])
    return z3.And(*c)
def fname_names(h, w):
    """位宽为 w、且不在排除集中的浮点名。"""
    return [n for n in FLOATS if FWIDTH[n] == w and not any(isinstance(x, str) and x == n for x in h.excl)]
def sym_fwidth(h):
    if type(h) is Hole and h.kind == 'fname' and h.id in FW and CURW.get(h.id) is not None:
        return CC.SymInt(CURW[h.id], z3.Int(FW[h.id]))
    return None
def _fresh(lo, hi, LO):
    _FID[0] += 1; n = f'h{_FID[0]}'; LO[n] = (lo, hi)
    return CC.SymInt(lo, z3.Int(n))

def refine(h, R, ctx_dialect, LO):
    """分层展开：类型洞只展开到“种类”层，维度元组与浮点名各留一个子洞，被读到时再展开。
    （ranked 维度洞不是 None，`dims is None` 的身份判断对它给出正确的 False；无秩单独一支。）"""
    r_ = h.root
    if h.kind == 'fname': return list(FLOATS)
    if h.kind == 'sscalar':
        out = [('i', _fresh(1, 65535, LO), s) for s in ('', 's', 'u')] + [('index',), ('f', new_fname(r_, LO))]
        if not h.scalar: out.append(('complex', Hole(scalar=True, vec_ok=False, root=r_)))
        return out
    if h.kind == 'dims':
        out = []
        for r in range(R + 1):
            if h.vec_ok == 'vec':
                out.append(tuple(_fresh(1, DIMHI, LO) for _ in range(r)))
            else:
                for dyn in itertools.product((False, True), repeat=r):
                    out.append(tuple(None if d else _fresh(0, DIMHI, LO) for d in dyn))
        return out
    out = [new_sscalar(h.scalar, r_, LO)] if SYMSC else [('i', _fresh(1, 65535, LO), s) for s in ('', 's', 'u')] + [('index',), ('f', new_fname(r_, LO))]
    # 元素类型限制（MLIR BuiltinTypes）：tensor 元素不能是 none/tensor/memref/function；memref 元素须实现 MemRefElementTypeInterface（内建：整数/浮点/index/complex/vector/memref）
    eo = h.vec_ok if h.vec_ok in ('tensor-elem', 'memref-elem') else None
    if not h.scalar:
        if _os.environ.get('LZ_NOCOMPLEX') != '1' and not SYMSC: out.append(('complex', Hole(scalar=True, vec_ok=False, root=r_)))   # 测量用开关，默认保留
        if eo is None: out.append(('none',))
        for k in ('tensor', 'memref'):
            if eo == 'tensor-elem' or (eo == 'memref-elem' and k == 'tensor'): continue
            out.append((k, None, Hole(root=r_, vec_ok=k + '-elem')))
            out.append((k, Hole(kind='dims', root=r_), Hole(root=r_, vec_ok=k + '-elem')))
        out.append(('vector', Hole(kind='dims', vec_ok='vec', root=r_), Hole(scalar=True, vec_ok=False, root=r_)))
        out += [d for d in ctx_dialect if not (eo and d[0] in ('tensor', 'memref', 'none', 'function') and not (eo == 'memref-elem' and d[0] == 'memref'))] + ([] if eo == 'memref-elem' else [('opaque', '!hark.fresh')])   # 第 102 轮：FRESH 非 MemRefElementTypeInterface
    return out

def _eq_ok(h, e):
    if h.kind == 'fname': return isinstance(e, str) and e in FLOATS
    if h.kind == 'sscalar':
        if type(e) is Hole: return e.kind == 'sscalar' and (not h.scalar or e.scalar)
        return isinstance(e, tuple) and bool(e) and isinstance(e[0], str) and e[0] in SS.KIND and not (h.scalar and e[0] == 'complex')
    if h.kind == 'dims':
        if type(e) is Hole: return e.kind == 'dims'
        if not isinstance(e, (tuple, list)): return False
        return h.vec_ok != 'vec' or all(x is not None for x in e)
    if type(e) is Hole: return e.kind in ('type', 'sscalar') and (not h.scalar or e.scalar) and (h.vec_ok not in ('tensor-elem', 'memref-elem') or e.vec_ok == h.vec_ok or e.scalar)
    if not isinstance(e, tuple) or not e or type(e[0]) is Hole or not isinstance(e[0], str): return False
    if h.vec_ok == 'tensor-elem' and e[0] in ('none', 'tensor', 'memref', 'function'): return False
    if h.vec_ok == 'memref-elem' and e[0] in ('none', 'tensor', 'function'): return False
    return not (h.scalar and _bad_for_scalar(e))

class Cyclic(Exception):
    """联合赋值里出现 h = 含 h 的结构（无限类型）：该组合不可行。"""

def _chase(x, A):
    """沿“洞 → 洞”链走到底；纯洞环（h1 = h2 = h1）表示这些洞相等，取环上 id 最小者为代表。"""
    seen = []
    while type(x) is Hole and x.id in A:
        if x.id in seen:
            return _rep(seen[seen.index(x.id):], A)
        seen.append(x.id); x = A[x.id]
    return x
def _rep(cyc, A):
    # 环上各洞互相等价：任取一个（id 最小）不再展开
    for hid in sorted(cyc):
        for k, v in A.items():
            if type(v) is Hole and v.id == hid: return v
    return A[cyc[0]]

def inst(x, A, m, _path=frozenset()):
    """模板实例化：洞按赋值 A 递归替换；SymInt 按模型 m 取具体值并保留表达式。"""
    if type(x) is Hole:
        if x.id in _path: raise Cyclic()
        y = _chase(x, A)
        if type(y) is Hole:
            if y.kind == 'fname' and y.id in FW: CURW[y.id] = m.get(FW[y.id]) if m else None
            if y.kind == 'sscalar' and y.id in SSV and m and all(n in m for n in SSV[y.id]):
                return SS.SymScalar(y, {n: m[n] for n in SSV[y.id]})
            return y
        return inst(y, A, m, _path | {x.id})
    if isinstance(x, CC.SymInt):
        v = z3.simplify(z3.substitute(x.e, *[(z3.Int(n), z3.IntVal(val)) for n, val in m.items()])) if m else None
        return CC.SymInt(v.as_long() if v is not None and z3.is_int_value(v) else CC._iv(x), x.e, x.nl)
    if isinstance(x, list): return [inst(y, A, m, _path) for y in x]
    if isinstance(x, tuple): return tuple(inst(y, A, m, _path) for y in x)
    return x

def _vars(x, acc):
    if type(x) is Hole:
        if x.kind == 'fname' and x.id in FW: acc.add(FW[x.id])
        if x.kind == 'sscalar' and x.id in SSV: acc.update(SSV[x.id])
        return
    if isinstance(x, CC.SymInt):
        for v in z3.z3util.get_vars(x.e): acc.add(str(v))
    elif isinstance(x, (list, tuple)):
        for y in x: _vars(y, acc)
def _close(x, A, _path=frozenset()):
    """把模板里引用到的已赋值洞展开（用于收集变量）。"""
    if type(x) is Hole:
        if x.id in _path: raise Cyclic()
        y = _chase(x, A)
        return y if type(y) is Hole else _close(y, A, _path | {x.id})
    if isinstance(x, (list, tuple)): return type(x)(_close(y, A, _path) for y in x)
    return x

def concretize(x):
    """见证：剩余洞取 i32 / f32 / 秩 1，SymInt 取当前值。"""
    if type(x) is SS.SymScalar: return SS.concrete(x.h, x.vals)[1] if x.inner else SS.concrete(x.h, x.vals)
    if type(x) is Hole:
        if x.kind == 'fname' and x.id in FW and CURW.get(x.id) is not None:
            ns = fname_names(x, CURW[x.id]); return ns[0] if ns else None
        return 'f32' if x.kind == 'fname' else (4,) if x.kind == 'dims' else ('i', 32, '')
    if isinstance(x, CC.SymInt): return CC._iv(x)
    if isinstance(x, list): return [concretize(y) for y in x]
    if isinstance(x, tuple): return tuple(concretize(y) for y in x)
    return x

def _bad_for_scalar(e):
    if type(e) is Hole: return not e.scalar
    return isinstance(e, tuple) and bool(e) and e[0] in ('tensor', 'memref', 'vector', 'none', 'complex', 'opaque', 'tuple', 'fn') or (isinstance(e, tuple) and bool(e) and isinstance(e[0], str) and e[0].startswith('shape.'))
def solve(fn, T, fixed_pos, R, ctx_dialect, UNK, budget=3000, tlim=60.0, init=None, collect=False, LO=None, deadline=None):
    """T：端口类型列表（固定端口为具体类型，holes_at 中位置为 Hole）。fn(T)→True/False/UNK。
    返回 ('in', 见证T) / ('out', None)（在 U 上对一切补全为假，路径穷举完备） / ('unknown', 原因)。"""
    LO = {} if LO is None else LO
    names = {}
    ph = [('index',) if type(t) is Hole else t for t in T]
    base = CC.symize([ph], names)[0]
    base = [T[i] if type(T[i]) is Hole else base[i] for i in range(len(T))]
    for n in names:
        i = int(n.split('_')[1])
        LO[n] = (names[n], names[n]) if i in fixed_pos else (1 if T[i][0] == 'vector' else 0, DIMHI)
    m0 = dict(names)
    t0 = time.time(); runs = [0]; leaves = []; reasons = set()
    if deadline is None: deadline = t0 + tlim
    stack = list(init) if init is not None else [{}]
    while stack:
        A = stack.pop()
        # 该赋值下的维度路径穷举
        def run(m):
            g = inst(base, A, m)
            CC.ST.update(path=[], nl=False, pins=0)
            try:
                try: r = fn(g)
                except CV.CppUnknown as e_: STATS['cppunk:' + str(e_)[:80]] += 1; r = UNK
            except Split as s:
                CC.ST['path'] = None; return ('split', s), None, 0, g
            except Exception as e_:
                STATS['exc:' + type(e_).__name__ + ':' + str(e_)[:60] + ''.join(_tb.format_tb(e_.__traceback__)[-1:])[-200:]] += 1; r = UNK
            p, pins = CC.ST['path'], CC.ST['pins']; CC.ST['path'] = None
            return r, p, pins, g
        try: acc = set(); _vars(_close(base, A), acc)
        except Cyclic: STATS['cyclic'] += 1; continue                  # 无限类型：组合不可行
        vs = {n: z3.Int(n) for n in acc}
        dom = [z3.And(vs[n] >= LO[n][0], vs[n] <= LO[n][1]) for n in acc]
        # 起点：满足域的一个模型
        s0 = z3.Solver(); s0.add(*dom)
        if s0.check() != z3.sat: continue
        mm = s0.model(); m = {n: mm.eval(vs[n], model_completion=True).as_long() for n in acc}
        for n in acc:
            if n in m0 and LO[n][0] <= m0[n] <= LO[n][1]: m[n] = m0[n]
        work = []; seen = set(); split = None
        r, p, pins, g = run(m); runs[0] += 1
        if isinstance(r, tuple): split = r[1]
        elif r is True:
            if collect: leaves.append(A); continue
            return ('in', concretize(g))
        elif r is UNK or pins:
            STATS['unk' if r is UNK else 'pin'] += 1
            reasons.add(_why(g, r is UNK)); continue
        else: work.append((p, 0))
        while work and split is None:
            p, b = work.pop()
            for i in range(len(p) - 1, b - 1, -1):
                k = str(z3.And(p[:i] + [z3.Not(p[i])]))
                if k in seen: continue
                seen.add(k)
                if runs[0] >= budget or time.time() > deadline: return ('unknown', '预算')
                s = z3.Solver(); s.set('timeout', 2000); s.set('rlimit', int(__import__('os').environ.get('RF_RLIM', '10000000'))); s.add(*dom, *p[:i], z3.Not(p[i])); c = s.check()
                if c == z3.unknown: return ('unknown', 'z3')
                if c != z3.sat: continue
                mm = s.model(); m2 = {n: mm.eval(vs[n], model_completion=True).as_long() for n in acc}
                r, q, pq, g = run(m2); runs[0] += 1
                if isinstance(r, tuple): split = r[1]; break
                if r is True:
                    if collect: leaves.append(A); split = 'leaf'; break
                    return ('in', concretize(g))
                if r is UNK or pq: reasons.add(_why(g, r is UNK)); split = 'leaf'; break
                work.append((q, i + 1))
        if split is None or split == 'leaf': continue           # 该赋值下一切维度取值都拒绝 / 收集模式已记叶
        h = split.h
        if runs[0] >= budget or time.time() > deadline: return ('unknown', '预算')
        STATS['split/eq' if split.eq is not None else 'split/cat'] += 1
        if _os.environ.get('LZDEBUG') and STATS['split/cat'] <= 3 and split.eq is None: STATS['where:' + ''.join(_tb.format_tb(split.__traceback__)[-3:])[-600:]] += 1
        if split.eq is not None:
            e = split.eq
            stack.append({**A, h.id: Hole(scalar=h.scalar, excl=h.excl + (e,), vec_ok=h.vec_ok, root=h.root, kind=h.kind)})
            if _eq_ok(h, e) and not _occurs(h.id, e, A, set()): stack.append({**A, h.id: tuple(e) if h.kind == 'dims' else e})
        else:
            for c in reversed(refine(h, R, ctx_dialect, LO)): stack.append({**A, h.id: c})
    if collect: return ('leaves', leaves)
    if not reasons: return ('out', None)
    if reasons == {'fresh'}: return ('out*', None)
    return ('unknown', '/'.join(sorted(reasons)))

def _why(g, unk):
    def has_fresh(x):
        if type(x) is Hole: return False
        if isinstance(x, tuple) and x == ('opaque', '!hark.fresh'): return True
        if isinstance(x, (list, tuple)): return any(has_fresh(y) for y in x)
        return False
    return 'fresh' if has_fresh(g) else ('unk' if unk else 'pin')

def _lab(a):
    try: return str(a[1][0]) if a[0] == 'rel' else str(a[0])
    except Exception: return '?'
def solve_split(evaluate_atoms, atoms, T, holes, fixed_pos, R, ctx_dialect, UNK, budget=3000, tlim=60.0, maxcombo=2000):
    """先对每个洞单独过滤：只看“不触及其他顶层洞”的原子（触及其他洞的原子视为真 ⇒ 必要条件），收集各洞的可行细化叶；
    再对叶的笛卡尔积做联合求解。任何洞无叶 ⇒ out。"""
    t0 = time.time(); deadline = t0 + tlim; LO = {}
    per = []
    for h in holes:
        def fn_h(TT, h=h):
            for a in atoms:
                try: r = evaluate_atoms(a, TT)
                except Split as s:
                    if s.h.root != h.root: continue       # 触及其他洞：此原子不作过滤
                    raise
                if r is False: return False
                if r is UNK: STATS['atomUNK:' + _lab(a)] += 1; continue     # 过滤阶段：未定原子不作过滤
            return True
        res = solve(fn_h, T, fixed_pos, R, ctx_dialect, UNK, budget=budget, init=None, collect=True, LO=LO, deadline=deadline)
        if res[0] != 'leaves': return ('unknown', 'filter/' + str(res[1]))
        if not res[1]: return ('out', None)
        per.append(res[1])
    n = 1
    for L in per: n *= len(L)
    if n > maxcombo: return ('unknown', f'组合 {n}')
    init = []
    for combo in itertools.product(*per):
        A = {}
        for x in combo: A.update(x)
        init.append(A)
    def fn_all(TT):
        unk = False
        for a in atoms:
            r = evaluate_atoms(a, TT)
            if r is False: return False
            if r is UNK: unk = True
        return UNK if unk else True
    return solve(fn_all, T, fixed_pos, R, ctx_dialect, UNK, budget=budget, init=init[::-1], LO=LO, deadline=deadline)

# 位宽读取钩子（cppverify / nfrules 两处 _fwidth）
_cv_fw = CV._fwidth
def _cv_fwidth(t):
    w = sym_fwidth(t[1]) if isinstance(t, tuple) and len(t) > 1 else None
    return w if w is not None else _cv_fw(t)
CV._fwidth = _cv_fwidth
import nfrules as _NF
_nf_fw = _NF._fwidth
def _nf_fwidth(name):
    w = sym_fwidth(name)
    return w if w is not None else _nf_fw(name)
_NF._fwidth = _nf_fwidth

# nfrules.bits：符号标量直接给 ITE 位宽项
_nf_bits = _NF.bits
# 第 102 轮：新鲜类型 FRESH 定义为“无任何接口的方言类型”（实测代表：!transform.any_op）。
# MLIR 对它：DataLayout 位宽 ⇒ report_fatal_error（oracle 实测崩溃，按拒绝计）；非 VectorElementTypeInterface；非 MemRefElementTypeInterface。
# 上下文中的已知方言类型仍按 NFUnknown 不判（其接口未建模）。
FRESH_T = ('opaque', '!hark.fresh')
def _is_fresh(t): return type(t) is tuple and len(t) == 2 and t[0] == 'opaque' and t[1] == '!hark.fresh'
def _bits(t):
    if type(t) is SS.SymScalar: return t.bits()
    if _is_fresh(t): return None
    return _nf_bits(t)
_NF.bits = _bits
_nf_vve = _NF.valid_vector_elt
def _vve(t):
    if _is_fresh(t): return False
    return _nf_vve(t)
_NF.valid_vector_elt = _vve
def unsym(x):
    """把运行期的 SymScalar 换回其洞（用于等值细化的赋值 / 排除项）。"""
    if type(x) is SS.SymScalar:
        if x.inner: raise Split(x.h)        # complex 的内层不是独立的洞：先把外层细化成具体选项
        return x.h
    if type(x) is Hole: return x
    if isinstance(x, list): return [unsym(y) for y in x]
    if isinstance(x, tuple): return tuple(unsym(y) for y in x)
    return x


# 第 103 轮：attrsig.rel_check 用 len(set(ts)) 判 AllTypesMatch，hash 会把惰性洞整体具体化（memref 元素可嵌套 memref ⇒ 无界展开）。
# 改为逐对 ==（语义相同：全部相等 ⇔ 与第一个相等），使比较走 Hole.__eq__ 的逐层细化。
def _patch_rel_check():
    import attrsig as _A
    src = _A.rel_check
    if getattr(src, '_lz', False): return
    import inspect
    code = inspect.getsource(src).replace("if None not in ts and len(set(ts)) > 1:", "if None not in ts and any(not (x == ts[0]) for x in ts[1:]):")
    ns = dict(_A.__dict__); exec(code, ns); f = ns['rel_check']; f._lz = True; _A.rel_check = f
try: _patch_rel_check()
except Exception: pass


# 第 103 轮：浮点名为符号记号（_SymTok，str 子类）时，CV._fwidth / NF._fwidth 里的 re.search 在 C 层读缓冲区、不经 pin，
# 位宽由当前具体名决定却不记路径条件（泄漏；pc-check 兜成未定）。改为直接返回位宽 ITE 项。
def _tok_fw(n):
    if type(n) is SS._SymTok and n.table is SS._ftab():
        return CC.SymInt(FWIDTH[str.__str__(n)], SS._fw_expr(n.e))
    return None
_cv_fw2 = CV._fwidth
def _cv_fwidth2(t):
    w = _tok_fw(t[1]) if isinstance(t, tuple) and len(t) > 1 else None
    return w if w is not None else _cv_fw2(t)
CV._fwidth = _cv_fwidth2
_nf_fw2 = _NF._fwidth
def _nf_fwidth2(name):
    w = _tok_fw(name)
    return w if w is not None else _nf_fw2(name)
_NF._fwidth = _nf_fwidth2
