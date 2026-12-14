# 第 99 轮：符号标量类型（声明式表示的第一块）。
# 未细化的标量类型洞不再按种类 × 位宽 × 符号性 × 浮点名逐个分叉，而是一个符号项：
#   kind k ∈ {0:i, 1:index, 2:f, 3:complex}，w（整数位宽 1..65535），s（符号性 0:'' 1:'s' 2:'u'），c（浮点名编号），
#   complex 的内层 ik ∈ {0:i, 2:f}、iw、is、ic。
# 种类测试（t[0] == 'i'、in (...)）给出 z3 原子；位宽（getIntOrFloatBitWidth / getTypeSizeInBits）给出 ITE 项，不分叉。
# 其余读取（len、迭代、取字段、哈希、字符串方法……）先把种类钉住（路径条件 k == 当前值），再按具体种类返回各字段（字段仍是符号）。
# 解释器若以未支持方式使用该值（Python C 层直接读 tuple 存储），读到的是毒值对象，任何操作都抛 Split 回退到逐种类细化：可靠性不依赖覆盖面。
import z3
import concolic as CC
from concolic import SymInt, SymB

KIND = {'i': 0, 'index': 1, 'f': 2, 'complex': 3}
KNAME = {v: k for k, v in KIND.items()}
from vocab import SIGN, SNAME
FLOATS = None      # 由 lazy 注入（与其 FLOATS 同一列表）
FWIDTH = None

def names(h):
    i = h.id
    return dict(k=f'k{i}', w=f'w{i}', s=f's{i}', c=f'c{i}', ik=f'ik{i}', iw=f'iw{i}', is_=f'is{i}', ic=f'ic{i}')

def register(h, LO, DOMX):
    """为洞 h 登记变量与定义域。h.scalar=True ⇒ 不含 complex（向量元素等）。"""
    n = names(h)
    kinds = [0, 1, 2] if h.scalar else [0, 1, 2, 3]
    LO[n['k']] = (0, 3); DOMX[n['k']] = [z3.Or(*[z3.Int(n['k']) == k for k in kinds])]
    LO[n['w']] = (1, 65535); LO[n['s']] = (0, 2); LO[n['c']] = (0, len(FLOATS) - 1)
    LO[n['ik']] = (0, 2); DOMX[n['ik']] = [z3.Or(z3.Int(n['ik']) == 0, z3.Int(n['ik']) == 2)]
    LO[n['iw']] = (1, 65535); LO[n['is_']] = (0, 2); LO[n['ic']] = (0, len(FLOATS) - 1)
    # 无关字段规范化为最小值，避免同一类型多个模型（区域划分不因无关变量重复）
    K, W, S, C = (z3.Int(n[x]) for x in ('k', 'w', 's', 'c'))
    IK, IW, IS, IC = (z3.Int(n[x]) for x in ('ik', 'iw', 'is_', 'ic'))
    DOMX.setdefault(n['w'], []).append(z3.Implies(K != 0, W == 1))
    DOMX.setdefault(n['s'], []).append(z3.Implies(K != 0, S == 0))
    DOMX.setdefault(n['c'], []).append(z3.Implies(K != 2, C == 0))
    DOMX.setdefault(n['ik'], []).append(z3.Implies(K != 3, IK == 0))
    DOMX.setdefault(n['iw'], []).append(z3.Implies(z3.Or(K != 3, IK != 0), IW == 1))
    DOMX.setdefault(n['is_'], []).append(z3.Implies(z3.Or(K != 3, IK != 0), IS == 0))
    DOMX.setdefault(n['ic'], []).append(z3.Implies(z3.Or(K != 3, IK != 2), IC == 0))
    return list(n.values())

def _fw_expr(c):
    e = z3.IntVal(FWIDTH[FLOATS[-1]])
    for j in range(len(FLOATS) - 2, -1, -1): e = z3.If(c == j, FWIDTH[FLOATS[j]], e)
    return e
def _cplx_expr(b):
    """complex<内层 b 位> 的 DataLayout 大小：ia + b，ia = 8·pow2ceil(ceil(b/8))（与 nfrules.bits 相同）。"""
    e = z3.IntVal(65536 * 8)
    p = 65536
    while p >= 1:
        e = z3.If(b <= 8 * p, 8 * p, e); p //= 2
    return e + b
def _fw(nm): return FWIDTH[nm]
def _cplx_val(w):
    b = -(-w // 8); al = 1
    while al < b: al *= 2
    ia = al * 8
    return -(-w // ia) * ia + w

class _Poison:
    __slots__ = ('h',)
    def __init__(self, h): self.h = h
    def _x(self, *a, **k):
        import lazy as LZ; raise LZ.Split(self.h)
    __getitem__ = __lt__ = __le__ = __gt__ = __ge__ = __len__ = __iter__ = __bool__ = __hash__ = __contains__ = __eq__ = __ne__ = _x
    __str__ = __repr__ = __format__ = __add__ = __radd__ = __mul__ = __rmul__ = __call__ = _x
    def __getattr__(self, k): self._x()

def _split(h):
    import lazy as LZ; raise LZ.Split(h)

_OWN = frozenset(('h', 'e', 'v', 'table', 'pin', '__class__', '__eq__', '__ne__', '__dict__'))
class _SymTok(str):
    """种类 / 符号性 / 浮点名 的符号值：str 子类（解释器以 isinstance(x[0], str) 识别类型），值为当前具体名。
    与字符串比较给出原子；其余任何用法（哈希、切片、方法、格式化……）先钉住（路径条件 e == v）再按具体字符串进行。"""
    def __new__(cls, h, e, v, table):
        inv = {j: nm for nm, j in table.items()}
        o = str.__new__(cls, inv[v]); o.h, o.e, o.v, o.table = h, e, v, table
        return o
    def __getattribute__(self, k):
        if k in _OWN: return object.__getattribute__(self, k)
        return getattr(self.pin(), k)
    def pin(self):
        if CC.ST['path'] is not None: CC.ST['path'].append(self.e == self.v); CC.ST['pins'] += 1
        return str.__str__(self)
    def __eq__(self, o):
        if type(o) is _SymTok and o.table is self.table: return SymB(self.v == o.v, self.e == o.e, False)
        if isinstance(o, str):
            o = str.__str__(o)
            if o not in self.table: return False
            j = self.table[o]; return SymB(self.v == j, self.e == j, False)
        return False
    def __ne__(self, o):
        r = self.__eq__(o)
        return (not r) if isinstance(r, bool) else SymB(not r.v, z3.Not(r.e), False)
    def __hash__(self): return hash(self.pin())
    def __getitem__(self, i):
        if i == slice(None, 1, None): return _Pre(self)
        return self.pin()[i]
    def __len__(self): return len(self.pin())
    def __iter__(self): return iter(self.pin())
    def __contains__(self, x): return x in self.pin()
    def __add__(self, o): return self.pin() + o
    def __radd__(self, o): return o + self.pin()
    def __mod__(self, o): return self.pin() % o
    def __mul__(self, o): return self.pin() * o
    def __lt__(self, o): return self.pin() < o
    def __le__(self, o): return self.pin() <= o
    def __gt__(self, o): return self.pin() > o
    def __ge__(self, o): return self.pin() >= o
    def __str__(self): return self.pin()
    def __repr__(self): return repr(self.pin())
    def __format__(self, f): return format(self.pin(), f)
    def __bool__(self): return bool(self.pin())
    def __reduce__(self): return (str, (self.pin(),))

_FT = [None]
def _ftab():
    if _FT[0] is None: _FT[0] = {nm: j for j, nm in enumerate(FLOATS)}
    return _FT[0]
class _Pre(str):
    """x[0][:1]：与表中所有名字的首字符都不同的字符（如 '\x00'）比较时，结论与取值无关，不钉住。"""
    def __new__(cls, tok):
        o = str.__new__(cls, str.__str__(tok)[:1]); o.tok = tok; return o
    def __eq__(self, o):
        if isinstance(o, str) and len(o) == 1 and not any(nm[:1] == o for nm in self.tok.table): return False
        return self.tok.pin()[:1] == o
    def __ne__(self, o): return not self.__eq__(o)
    def __hash__(self): return hash(self.tok.pin()[:1])

class SymScalar(tuple):
    """符号标量类型。底层 tuple 存储是毒值：绕过重载的 C 层读取一律回退细化。"""
    def __new__(cls, h, vals, inner=False):
        o = tuple.__new__(cls, (_Poison(h),)); o.h = h; o.vals = vals; o.inner = inner
        return o
    # 字段（z3 变量与当前值）
    def _f(self, x):
        n = names(self.h)
        key = {'k': 'ik', 'w': 'iw', 's': 'is_', 'c': 'ic'}[x] if self.inner else ('is_' if x == 's' and False else x)
        nm = n[key]; return z3.Int(nm), self.vals[nm]
    def _pin_kind(self):
        K, kv = self._f('k')
        if CC.ST['path'] is not None: CC.ST['path'].append(K == kv); CC.ST['pins'] += 1
        return kv
    def _items(self):
        kv = self._pin_kind()
        if kv == 0:
            W, wv = self._f('w'); S, sv = self._f('s')
            return ('i', SymInt(wv, W), _SymTok(self.h, S, sv, SIGN))
        if kv == 1: return ('index',)
        if kv == 2:
            C, cv = self._f('c'); return ('f', _SymTok(self.h, C, cv, _ftab()))
        return ('complex', SymScalar(self.h, self.vals, inner=True))
    def __getitem__(self, i):
        if i == 0:
            K, kv = self._f('k'); return _SymTok(self.h, K, kv, KIND)
        it = self._items()
        if isinstance(i, slice): return it[i]
        return it[i]
    def __len__(self): return len(self._items())
    def __iter__(self): return iter(self._items())
    def __bool__(self): return True
    def __hash__(self): _split(self.h)
    def __eq__(self, o):
        if isinstance(o, tuple) and not type(o) is SymScalar and o and isinstance(o[0], str):
            if o[0] not in KIND: return False
            return _conj_eq(self._items(), o)
        if type(o) is SymScalar: return _sym_eq(self, o)
        if isinstance(o, tuple): return False if not o else _split(self.h)
        return False
    def __ne__(self, o):
        r = self.__eq__(o)
        if isinstance(r, bool): return not r
        return SymB(not r.v, z3.Not(r.e), r.nl)
    def __repr__(self): return f'?S{self.h.id}'
    __str__ = __repr__
    def bits(self):
        """DataLayout 默认位宽（i: w；index: 64；f: 表；complex: ia + b）：ITE 项，不分叉。"""
        K, kv = self._f('k')
        n = names(self.h)
        if self.inner:
            W, wv = z3.Int(n['iw']), self.vals[n['iw']]; C, cv = z3.Int(n['ic']), self.vals[n['ic']]
            e = z3.If(K == 0, W, _fw_expr(C)); v = wv if kv == 0 else _fw(FLOATS[cv])
            return SymInt(v, e)
        W, wv = z3.Int(n['w']), self.vals[n['w']]; C, cv = z3.Int(n['c']), self.vals[n['c']]
        IK, ikv = z3.Int(n['ik']), self.vals[n['ik']]; IW, iwv = z3.Int(n['iw']), self.vals[n['iw']]; IC, icv = z3.Int(n['ic']), self.vals[n['ic']]
        ib = z3.If(IK == 0, IW, _fw_expr(IC)); ibv = iwv if ikv == 0 else _fw(FLOATS[icv])
        e = z3.If(K == 0, W, z3.If(K == 1, 64, z3.If(K == 2, _fw_expr(C), _cplx_expr(ib))))
        v = wv if kv == 0 else 64 if kv == 1 else _fw(FLOATS[cv]) if kv == 2 else _cplx_val(ibv)
        return SymInt(v, e)
    def intfloat_width(self):
        """getIntOrFloatBitWidth / getWidth：i 或 f 时为位宽项；其余种类在 MLIR 中崩溃（由调用方判）。"""
        K, kv = self._f('k')
        n = names(self.h)
        wn, cn = (n['iw'], n['ic']) if self.inner else (n['w'], n['c'])
        W, wv = z3.Int(wn), self.vals[wn]; C, cv = z3.Int(cn), self.vals[cn]
        return SymInt(wv if kv == 0 else _fw(FLOATS[cv]), z3.If(K == 0, W, _fw_expr(C)))

def _conj_eq(a, b):
    if len(a) != len(b): return False
    es, v = [], True
    for x, y in zip(a, b):
        if isinstance(x, (_SymTok, SymInt, SymScalar)) or isinstance(y, (_SymTok, SymInt, SymScalar)):
            r = x == y if isinstance(x, (_SymTok, SymInt, SymScalar)) else y == x
            if r is NotImplemented: r = False
            if isinstance(r, SymB): es.append(r.e); v &= r.v
            elif not r: return False
        elif x != y: return False
    return SymB(v, z3.And(*es), False) if es else True

def eq_form(h, c):
    """未细化标量洞 h 与具体类型 c 相等的 z3 公式（True/False/公式）；c 不是标量 ⇒ False。"""
    n = names(h)
    K, W, S, C = (z3.Int(n[x]) for x in ('k', 'w', 's', 'c'))
    IK, IW, IS, IC = (z3.Int(n[x]) for x in ('ik', 'iw', 'is_', 'ic'))
    if not isinstance(c, tuple) or not c or not isinstance(c[0], str) or c[0] not in KIND: return False
    if h.scalar and c[0] == 'complex': return False
    def inner(c2):
        if c2[0] == 'i' and isinstance(c2[1], int): return z3.And(IK == 0, IW == c2[1], IS == SIGN[c2[2]])
        if c2[0] == 'f' and c2[1] in FLOATS: return z3.And(IK == 2, IC == FLOATS.index(c2[1]))
        return None
    if c[0] == 'i':
        if not isinstance(c[1], int) or not isinstance(c[2], str): return None
        return z3.And(K == 0, W == c[1], S == SIGN[c[2]])
    if c[0] == 'index': return K == 1
    if c[0] == 'f':
        if not isinstance(c[1], str) or c[1] not in FLOATS: return None
        return z3.And(K == 2, C == FLOATS.index(c[1]))
    if not isinstance(c[1], tuple): return None
    r = inner(c[1])
    return None if r is None else z3.And(K == 3, r)

def concrete(h, vals):
    n = names(h); k = vals[n['k']]
    def inner():
        ik = vals[n['ik']]
        return ('i', vals[n['iw']], SNAME[vals[n['is_']]]) if ik == 0 else ('f', FLOATS[vals[n['ic']]])
    if k == 0: return ('i', vals[n['w']], SNAME[vals[n['s']]])
    if k == 1: return ('index',)
    if k == 2: return ('f', FLOATS[vals[n['c']]])
    return ('complex', inner())


def _fields(x):
    n = names(x.h)
    ks = ('ik', 'iw', 'is_', 'ic') if x.inner else ('k', 'w', 's', 'c', 'ik', 'iw', 'is_', 'ic')
    return [(z3.Int(n[k]), x.vals[n[k]]) for k in ks]
def _sym_eq(a, b):
    """第 105 轮：两个符号标量相等 = 字段逐一相等（register 已把无关字段规范化为最小值，故精确），一个原子、不按种类分叉。
    外层与内层（complex 元素）比较：内层四字段对外层 k/w/s/c（外层 k=3 时内层种类只取 0/2，不等式自然为假）。"""
    if a.h.id == b.h.id and a.inner == b.inner: return True
    fa, fb = _fields(a), _fields(b)
    if len(fa) != len(fb):
        if len(fa) > len(fb): fa, fb = fb, fa
        fb = fb[:4]
        # fb 外层 k=3（complex）时不可能等于内层标量：k 取值 3 而内层种类 ∈ {0,2}，比较 k == ik 自然为假
    v = all(x[1] == y[1] for x, y in zip(fa, fb))
    return SymB(v, z3.And([x[0] == y[0] for x, y in zip(fa, fb)]), False)
