# 第 97 轮可行性试验（不入 model/）：对 cppverify 解释器做 concolic 执行，维度为符号（秩、元素类型、属性保持具体）。
# 记录每次 decide 的路径条件 PC（z3），并以 z3 重采样（满足 PC 的其他维度）复跑具体解释器校验 PC 的正确性。
# 用法：CONCOLIC_OUT=xxx.jsonl CV_FILTER=... PYTHONPATH=model python3 work/dev97/concolic.py <cppverify_test 参数>
import os, sys, json, runpy, itertools
import z3
sys.path.insert(0, 'model')
import cppverify as CV

import collections as _co
PINS = _co.Counter()
ST = {'path': None, 'nl': False, 'pins': 0, 'on': False}

def _z(x): return x.e if isinstance(x, SymInt) else z3.IntVal(int(x))
class SymB:
    __slots__ = ('v', 'e', 'nl')
    def __init__(self, v, e, nl): self.v, self.e, self.nl = bool(v), e, nl
    def __bool__(self):
        if ST['path'] is not None:
            ST['path'].append(self.e if self.v else z3.Not(self.e)); ST['nl'] |= self.nl
        return self.v
    def __eq__(self, o):
        if isinstance(o, SymB): return SymB(self.v == o.v, self.e == o.e, self.nl or o.nl)
        if isinstance(o, bool): return SymB(self.v == o, self.e == z3.BoolVal(o), self.nl)
        return NotImplemented
    def __ne__(self, o):
        r = self.__eq__(o)
        return r if r is NotImplemented else SymB(not r.v, z3.Not(r.e), r.nl)
    def __hash__(self): return hash(self.v)
    def __repr__(self): return repr(self.v)

def _nl(*xs): return any(isinstance(x, SymInt) and x.nl for x in xs)
_iv = int.__int__
class SymInt(int):
    def __new__(cls, v, e, nl=False):
        o = int.__new__(cls, int(v)); o.e = e; o.nl = nl; return o
    def _ar(self, o, f, ce, nlx=False):
        if isinstance(o, bool) or not isinstance(o, int): return NotImplemented
        return SymInt(f(_iv(self), _iv(o)), ce(self.e, _z(o)), self.nl or _nl(o) or nlx)
    def __add__(s, o): return s._ar(o, lambda a, b: a + b, lambda a, b: a + b)
    def __radd__(s, o): return s._ar(o, lambda a, b: b + a, lambda a, b: b + a)
    def __sub__(s, o): return s._ar(o, lambda a, b: a - b, lambda a, b: a - b)
    def __rsub__(s, o): return s._ar(o, lambda a, b: b - a, lambda a, b: b - a)
    def __mul__(s, o): return s._ar(o, lambda a, b: a * b, lambda a, b: a * b, isinstance(o, SymInt))
    def __rmul__(s, o): return s._ar(o, lambda a, b: b * a, lambda a, b: b * a, isinstance(o, SymInt))
    def __neg__(s): return SymInt(-_iv(s), -s.e, s.nl)
    def __pos__(s): return s
    def _cmp(self, o, f, ce):
        if o is None or isinstance(o, bool) or not isinstance(o, int): return NotImplemented
        if not isinstance(o, SymInt) and _iv(o) == CV.DYN: return f(_iv(self), _iv(o))   # 静态维 ≠ kDynamic（恒成立，不入 PC）
        return SymB(f(_iv(self), _iv(o)), ce(self.e, _z(o)), self.nl or _nl(o))
    def __eq__(s, o): return s._cmp(o, lambda a, b: a == b, lambda a, b: a == b)
    def __ne__(s, o): return s._cmp(o, lambda a, b: a != b, lambda a, b: a != b)
    def __lt__(s, o): return s._cmp(o, lambda a, b: a < b, lambda a, b: a < b)
    def __le__(s, o): return s._cmp(o, lambda a, b: a <= b, lambda a, b: a <= b)
    def __gt__(s, o): return s._cmp(o, lambda a, b: a > b, lambda a, b: a > b)
    def __ge__(s, o): return s._cmp(o, lambda a, b: a >= b, lambda a, b: a >= b)
    def __hash__(s): return int.__hash__(s)
    def __bool__(s): return bool(SymB(_iv(s) != 0, s.e != 0, s.nl))
    def _pin(s):
        if ST['path'] is not None:
            ST['path'].append(s.e == _iv(s)); ST['pins'] += 1; ST['nl'] |= s.nl
            if os.environ.get('PINTRACE'):
                import traceback; open(os.environ['PINTRACE'], 'a').write(''.join(traceback.format_stack(limit=int(os.environ.get('PINDEPTH','7')))[:-2]) + '=====\n')
        return int.__int__(s)
    def __index__(s): return s._pin()
    def __int__(s): return s._pin()
    def __float__(s): return float(s._pin())
    def __abs__(s): return SymInt(abs(int.__int__(s)), z3.If(s.e >= 0, s.e, -s.e), s.nl)
    def __truediv__(s, o): s._pin(); return int.__int__(s) / (int.__int__(o) if isinstance(o, SymInt) else o)
    def __rtruediv__(s, o): s._pin(); return o / int.__int__(s)
    def __repr__(s): return int.__repr__(s)
    __str__ = __repr__
    def __format__(s, f): return format(int.__int__(s), f)
    # &, |, ^, <<, >>, //, %, ** 走 int 的实现（返回普通 int）：结果脱离符号 ⇒ 在此钉住
    def _lose(name):
        def f(s, *a):
            s._pin(); return getattr(int, name)(int.__int__(s), *[int.__int__(x) if isinstance(x, SymInt) else x for x in a])
        return f
    def _dm(s, o, op, rev=False):
        # Python 的 // 与 %：除数 > 0 时与 z3 Int 的 / 与 % 一致（floor / 非负余数）；除数符号用分支记录
        if isinstance(o, bool) or not isinstance(o, int): return NotImplemented
        a, b = (o, s) if rev else (s, o)
        if not bool(b > 0) if isinstance(b, SymInt) else not b > 0:
            _iv(a) if not isinstance(a, SymInt) else a._pin(); (b._pin() if isinstance(b, SymInt) else None)
            ia, ib = int.__int__(a), int.__int__(b)
            return ia // ib if op == '//' else ia % ib
        ia, ib = int.__int__(a), int.__int__(b)
        e = (_z(a) / _z(b)) if op == '//' else (_z(a) % _z(b))
        return SymInt(ia // ib if op == '//' else ia % ib, e, _nl(a, b) or isinstance(b, SymInt))
    def __floordiv__(s, o): return s._dm(o, '//')
    def __rfloordiv__(s, o): return s._dm(o, '//', True)
    def __mod__(s, o): return s._dm(o, '%')
    def __rmod__(s, o): return s._dm(o, '%', True)
    for _n in ('__and__', '__or__', '__xor__', '__lshift__', '__rshift__', '__pow__',
               '__rand__', '__ror__', '__rxor__', '__rlshift__', '__rrshift__', '__rpow__', '__invert__'):
        locals()[_n] = _lose(_n)

# C++ 截断除法 / 取模：被除数 ≥ 0 时等于 z3 Int 的 / 与 %（维度运算的常见情形）；否则钉住
_orig_binop = CV.Interp.binop if hasattr(CV, 'Interp') else None
def _find_interp():
    for v in vars(CV).values():
        if isinstance(v, type) and hasattr(v, 'binop') and hasattr(v, 'truth'): return v
INTERP = _find_interp(); _orig_binop = INTERP.binop
def binop(self, op, a_, b_, env):
    if op in ('&&', '||'): return _orig_binop(self, op, a_, b_, env)
    a, b = self.ev(a_, env), self.ev(b_, env)
    if op in ('/', '%') and (isinstance(a, SymInt) or isinstance(b, SymInt)) and not isinstance(a, bool) and not isinstance(b, bool) \
            and isinstance(a, int) and isinstance(b, int):
        if bool(b == 0): CV._div0()
        ia, ib = int.__int__(a), int.__int__(b)
        if bool(a >= 0) and bool(b > 0):
            v = ia // ib if op == '/' else ia % ib
            return SymInt(v, (_z(a) / _z(b)) if op == '/' else (_z(a) % _z(b)), _nl(a, b) or isinstance(b, SymInt))
        int(a); int(b)                                       # 负数情形：钉住
        return _orig_binop(self, op, ('\x00val', ia), ('\x00val', ib), env)
    return _orig_binop(self, op, ('\x00val', a), ('\x00val', b), env)
INTERP.binop = binop
_orig_eq = CV._eq
def _eq(a, b):
    # 结构相等：列表/类型元组逐项比较（项可能是 SymInt），结果以 SymB 合取，不在 Python 层隐式取真值
    if isinstance(a, CV.V): a = a.t
    if isinstance(b, CV.V): b = b.t
    if isinstance(a, (SymInt, SymB)) or isinstance(b, (SymInt, SymB)):
        r = a == b
        return r if isinstance(r, SymB) else bool(r)
    if (isinstance(a, (list, tuple)) and isinstance(b, (list, tuple)) and _has_sym(a) or _has_sym(b)) \
            and isinstance(a, (list, tuple, CV.Rng)) and isinstance(b, (list, tuple, CV.Rng)):
        if isinstance(a, tuple) and isinstance(b, tuple) and a and isinstance(a[0], str):
            if not (b and isinstance(b[0], str)): return _orig_eq(a, b)
            ka, kb = _skel(a), _skel(b)
            if ka != kb: return False
            return _conj([_eq(x, y) for x, y in zip(_dims(a), _dims(b))])
        if len(a) != len(b): return False
        return _conj([_eq(x, y) for x, y in zip(a, b)])
    return _orig_eq(a, b)
def _conj(rs):
    es, nl, v = [], False, True
    for r in rs:
        if isinstance(r, SymB): es.append(r.e); nl |= r.nl; v &= r.v
        elif not r: return False
    return SymB(v, z3.And(es), nl) if es else True
def _has_sym(x):
    if type(x).__name__ == 'Hole': return False
    if type(x).__name__ == 'SymScalar': return True
    if isinstance(x, SymInt): return True
    if isinstance(x, (list, tuple)): return any(_has_sym(y) for y in x)
    return False
def _dims(t):
    out = []
    def go(x):
        if type(x).__name__ == 'Hole': return
        if isinstance(x, SymInt) or (isinstance(x, int) and not isinstance(x, bool)): out.append(x)
        elif isinstance(x, (list, tuple)):
            for y in x: go(y)
    go(t); return out
def _skel(t):
    def go(x):
        if type(x).__name__ == 'Hole': return x                      # 第 104 轮：洞原样留在骨架里，比较时走 Hole.__eq__ 二分，不触发全细化
        if isinstance(x, int) and not isinstance(x, bool): return '#'
        if isinstance(x, (list, tuple)): return tuple(go(y) for y in x)
        return x
    return go(CV._tnorm(_desym(t)) if t and t[0] == 'memref' else t)
def _desym(x):
    if type(x).__name__ == 'Hole': return x
    if isinstance(x, SymInt): return int.__int__(x)
    if isinstance(x, list): return [_desym(y) for y in x]
    if isinstance(x, tuple): return tuple(_desym(y) for y in x)
    return x
CV._eq = _eq
_orig_conv = CV._conv
def _conv(ty, v):
    # 整数类型的拷贝/形参转换：维度值保持符号（维度 ≥ 0 且远小于 2^31，有无符号与位宽不改变取值）
    if isinstance(v, SymInt) and CV._base(ty or 'auto') in ('int', 'int64_t', 'unsigned', 'size_t', 'int32_t', 'uint64_t', 'uint32_t', 'long', 'unsigned int', 'unsigned long'): return v
    return _orig_conv(ty, v)
CV._conv = _conv

# ── 符号化输入类型、跑 decide、校验 PC ──
SHAPED = ('vector', 'tensor', 'memref')
def symize(groups, names):
    def ty(t, nm):
        if isinstance(t, tuple) and t and t[0] in SHAPED and len(t) > 1 and isinstance(t[1], (list, tuple)):
            ds = [x if x is None else SymInt(x, z3.Int(f'{nm}_d{k}')) for k, x in enumerate(t[1])]
            for k, x in enumerate(t[1]):
                if x is not None: names[f'{nm}_d{k}'] = x
            return (t[0], type(t[1])(ds)) + t[2:]
        return t
    return [[ty(t, f'g{i}_{j}') for j, t in enumerate(g)] if isinstance(g, list) else ty(g, f'g{i}') for i, g in enumerate(groups)]
def subst(groups, m):
    def ty(t, nm):
        if isinstance(t, tuple) and t and t[0] in SHAPED and len(t) > 1 and isinstance(t[1], (list, tuple)):
            return (t[0], type(t[1])(x if x is None else m.get(f'{nm}_d{k}', x) for k, x in enumerate(t[1]))) + t[2:]
        return t
    return [[ty(t, f'g{i}_{j}') for j, t in enumerate(g)] if isinstance(g, list) else ty(g, f'g{i}') for i, g in enumerate(groups)]

OUT = open(os.environ.get('CONCOLIC_OUT', 'work/dev97/concolic.jsonl'), 'a')
_orig_decide = CV.decide
def _run(f, *a):
    try: return ('ok', f(*a)[0])
    except CV.CppUnknown as e: return ('unk', str(e)[:80])
def decide(dia, opname, S, groups, attrs):
    if ST['on']: return _orig_decide(dia, opname, S, groups, attrs)
    ST['on'] = True
    try:
        base = _run(_orig_decide, dia, opname, S, groups, attrs)
        if base[0] != 'ok': return _orig_decide(dia, opname, S, groups, attrs)
        names = {}
        sg = symize(groups, names)
        ST.update(path=[], nl=False, pins=0)
        try: sym = _run(_orig_decide, dia, opname, S, sg, attrs)
        except Exception as e: sym = ('exc', f'{type(e).__name__}: {e}'[:120])
        path, nl, pins = ST['path'], ST['nl'], ST['pins']
        ST['path'] = None
        rec = {'op': opname, 'ok': base[1], 'sym': sym if sym[0] != 'ok' else sym[1], 'nvars': len(names), 'nconds': len(path), 'nl': nl, 'pins': pins}
        if sym[0] == 'ok' and names:
            if sym[1] != base[1]: rec['mismatch'] = True
            s = z3.Solver(); s.set('timeout', 2000); s.set('rlimit', int(__import__('os').environ.get('RF_RLIM', '10000000')))
            vs = {n: z3.Int(n) for n in names}
            for v in vs.values(): s.add(v >= 0, v <= 64)
            s.add(*path)
            s.add(z3.Or([vs[n] != names[n] for n in names]))
            agree = dis = 0; models = 0
            for _ in range(3):
                if s.check() != z3.sat: break
                mm = s.model(); m = {n: mm.eval(vs[n], model_completion=True).as_long() for n in names}
                models += 1
                r = _run(_orig_decide, dia, opname, S, subst(groups, m), attrs)
                if r[0] == 'ok':
                    if r[1] == base[1]: agree += 1
                    else: dis += 1; rec.setdefault('bad', str(m)[:120])
                s.add(z3.Or([vs[n] != m[n] for n in names]))
            rec.update(models=models, agree=agree, dis=dis)
            # 泛化度：PC 是否把某个维度钉成唯一值
            free = 0
            for n in names:
                s2 = z3.Solver(); s2.set('timeout', 1000); s2.set('rlimit', int(__import__('os').environ.get('RF_RLIM', '10000000')))
                for v in vs.values(): s2.add(v >= 0, v <= 64)
                s2.add(*path); s2.add(vs[n] != names[n])
                free += s2.check() == z3.sat
            rec['free'] = free
        OUT.write(json.dumps(rec, ensure_ascii=False, default=str) + '\n'); OUT.flush()
        return _orig_decide(dia, opname, S, groups, attrs)
    finally:
        ST['on'] = False; ST['path'] = None
CV.decide = decide

# ── 路径穷举（EXPLORE=1）：固定秩/元素类型/属性，维度符号；generational search 求接受条件 F(dims)=∨ 接受路径的 PC ──
import random as _rnd
def symrun(dia, opname, S, groups, attrs, m):
    names = {}; g = subst(groups, m) if m else groups
    sg = symize(g, names)
    ST.update(path=[], nl=False, pins=0)
    try: r = _run(_orig_decide, dia, opname, S, sg, attrs)
    except Exception as e: r = ('exc', str(e)[:80])
    path, nl = ST['path'], ST['nl'] or ST['pins'] > 0; ST['path'] = None
    ST['lastpins'] = ST['pins']
    return r, path, nl, names
def explore(dia, opname, S, groups, attrs, maxpaths=48):
    r0, p0, nl0, names = symrun(dia, opname, S, groups, attrs, None)
    if r0[0] != 'ok' or not names: return None
    vs = {n: z3.Int(n) for n in names}; dom = [z3.And(v >= 0, v <= 64) for v in vs.values()]
    pins = ST['lastpins']
    paths = [(r0[1], p0)]; nl = nl0; work = [(p0, 0)]; seen = set(); complete = True; unk = 0
    while work:
        p, bound = work.pop()
        for i in range(len(p) - 1, bound - 1, -1):
            key = str(z3.And(p[:i] + [z3.Not(p[i])]))
            if key in seen: continue
            seen.add(key)
            if len(paths) >= maxpaths: complete = False; break
            s = z3.Solver(); s.set('timeout', 2000); s.set('rlimit', int(__import__('os').environ.get('RF_RLIM', '10000000'))); s.add(*dom, *p[:i], z3.Not(p[i]))
            c = s.check()
            if c == z3.unknown: complete = False; continue
            if c != z3.sat: continue
            mm = s.model(); m = {n: mm.eval(vs[n], model_completion=True).as_long() for n in names}
            r, q, nlq, _ = symrun(dia, opname, S, groups, attrs, m)
            if r[0] != 'ok': unk += 1; complete = False; continue
            nl |= nlq; pins += ST['lastpins']; paths.append((r[1], q)); work.append((q, i + 1))
    acc = z3.Or([z3.And(q) if q else z3.BoolVal(True) for v, q in paths if v is True])
    return acc, vs, names, paths, complete and pins == 0, nl, unk
def check_formula(dia, opname, S, groups, attrs, acc, vs, names, k=20):
    agree = dis = 0; rng = _rnd.Random(0); bad = None
    s = z3.Solver()
    for t in range(k):
        if t % 2 == 0:     # 一半样本取在 acc 内，一半取在 acc 外（各自可满足时）
            s.push(); s.add(*[z3.And(v >= 0, v <= 64) for v in vs.values()]); s.add(acc if t % 4 == 0 else z3.Not(acc))
            s.add(z3.Or([vs[n] != rng.randint(0, 64) for n in names]) if names else z3.BoolVal(True))
            m = None
            if s.check() == z3.sat:
                mm = s.model(); m = {n: mm.eval(vs[n], model_completion=True).as_long() for n in names}
            s.pop()
            if m is None: continue
        else:
            m = {n: rng.choice([rng.randint(0, 64), names[n], names[n] * 2, 1]) for n in names}
        r = _run(_orig_decide, dia, opname, S, subst(groups, m), attrs)
        if r[0] != 'ok': continue
        f = z3.is_true(z3.simplify(z3.substitute(acc, *[(vs[n], z3.IntVal(m[n])) for n in names])))
        if f == (r[1] is True): agree += 1
        else: dis += 1; bad = (m, r[1])
    return agree, dis, bad
def decide_explore(dia, opname, S, groups, attrs):
    if ST['on']: return _orig_decide(dia, opname, S, groups, attrs)
    ST['on'] = True
    try:
        key = (opname, repr(groups)[:400], repr(sorted((attrs or {}).items()) if isinstance(attrs, dict) else attrs)[:200])
        if key not in DONE:
            DONE.add(key)
            try: res = explore(dia, opname, S, groups, attrs)
            except Exception as e: res = ('exc', f'{type(e).__name__}: {e}'[:100])
            rec = {'op': opname}
            if res is None: rec['skip'] = True
            elif len(res) == 2: rec['exc'] = res[1]
            else:
                acc, vs, names, paths, complete, nl, unk = res
                ag, di, bad = check_formula(dia, opname, S, groups, attrs, acc, vs, names)
                rec.update(nvars=len(names), npaths=len(paths), nacc=sum(1 for v, _ in paths if v is True), complete=complete, nl=nl, unk=unk, agree=ag, dis=di)
                if bad: rec['bad'] = str(bad)[:150]; rec['acc'] = str(z3.simplify(acc))[:300]
                elif len(SAMPLES.get(opname, [])) < 2: SAMPLES.setdefault(opname, []).append(1); rec['acc'] = str(z3.simplify(acc))[:400]
            OUT.write(json.dumps(rec, ensure_ascii=False, default=str) + '\n'); OUT.flush()
        return _orig_decide(dia, opname, S, groups, attrs)
    finally:
        ST['on'] = False; ST['path'] = None
DONE = set(); SAMPLES = {}
if os.environ.get('EXPLORE'): CV.decide = decide_explore

if __name__ == '__main__':
    sys.argv = ['model/cppverify_test.py'] + sys.argv[1:]
    runpy.run_path('model/cppverify_test.py', run_name='__main__')
