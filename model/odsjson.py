"""ODS 导入（第 9 轮）：用与被测 MLIR 同一提交的 llvm-tblgen -dump-json 读取 ODS 记录，替代第 1–8 轮的正则解析。
原因：(1) 正则解析器只能处理见过的写法；(2) 之前的 .td 来自 llvm main，而被测 verifier 来自 wheel 的提交 9bae84b0，
两者有版本偏差（例：main 中 arith.addi 用 Arith_SignlessIntegerOrIndexLike，wheel 中是 SignlessIntegerOrIndexLike）。
wheel 自带它编译时用的 .td（mlir/_mlir_libs/include），tblgen 取自同一提交的 mlir_native_tools。

本模块只做两件事：
  load(dialect)            → 该方言全部 op 的 ODS 记录（tblgen 求值后的结构，不是文本）
  pred(record) / Unknown   → 把 Pred 树（CPred / And / Or / Neg / Concat / SubstLeaves）解释为 Python 谓词；
                             遇到原子表 ATOM / 变换表 XFORM 里没有的 C++ 片段 ⇒ 抛 Unknown(片段)，由调用者计入“须人工登记”。
"""
import json, os, re, shutil, subprocess, functools, glob

def _find_mlir_include():
    try:
        import mlir
        cand = os.path.join(os.path.dirname(mlir.__file__), '_mlir_libs', 'include')
        if os.path.isdir(cand):
            return cand
    except Exception:
        pass
    return os.path.expanduser('~/.local/lib/python3.12/site-packages/mlir/_mlir_libs/include')

def _find_tblgen_dirs(root):
    dirs = glob.glob(f'{root}/tools/mlir_native_tools-*.data/data/bin') + glob.glob('/tmp/nt/mlir_native_tools-*.data/data/bin')
    venv_bin = os.path.join(root, '.venv', 'bin')
    if os.path.isfile(os.path.join(venv_bin, 'llvm-tblgen')):
        dirs.append(venv_bin)
    found = shutil.which('llvm-tblgen')
    if found:
        dirs.append(os.path.dirname(found))
    return dirs

SITE = _find_mlir_include()
_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
TOOLS = _find_tblgen_dirs(_ROOT)   # scripts/fetch_tools.sh or .venv/bin or PATH
CACHE = '/tmp/odsjson'
GEN = f'{_ROOT}/tools/gen'      # 构建期生成的 .td（scripts/fetch_tools.sh：linalg 命名 op 的 yamlgen.td）
DIALECTS = {'arith': 'Arith/IR/ArithOps', 'math': 'Math/IR/MathOps', 'index': 'Index/IR/IndexOps', 'complex': 'Complex/IR/ComplexOps',
            'tensor': 'Tensor/IR/TensorOps', 'memref': 'MemRef/IR/MemRefOps', 'scf': 'SCF/IR/SCFOps', 'func': 'Func/IR/FuncOps',
            'cf': 'ControlFlow/IR/ControlFlowOps', 'vector': 'Vector/IR/VectorOps', 'shape': 'Shape/IR/ShapeOps', 'ub': 'UB/IR/UBOps',
            # 第 18 轮：按“符号层自身漏判”的归因导入（modular.md §7）。一个方言可由多个 .td 组成（transform 的扩展 op 分散在各方言的 TransformOps 里）。
            'affine': 'Affine/IR/AffineOps', 'gpu': 'GPU/IR/GPUOps', 'bufferization': 'Bufferization/IR/BufferizationOps',
            'linalg': ['Linalg/IR/LinalgOps', 'Linalg/IR/LinalgRelayoutOps'] + (['Linalg/IR/LinalgStructuredOps'] if os.path.isdir(f'{_ROOT}/tools/gen') else []),   # 第 19 轮：StructuredOps 含构建期生成的 yamlgen.td（tools/gen）
            'transform': ['Transform/IR/TransformOps', 'Linalg/TransformOps/LinalgTransformOps', 'SCF/TransformOps/SCFTransformOps', 'Func/TransformOps/FuncTransformOps'],
            'nvgpu': 'NVGPU/IR/NVGPUOps', 'shard': 'Shard/IR/ShardOps'}

@functools.lru_cache(None)
def records(dialect):
    os.makedirs(CACHE, exist_ok=True)
    tds = DIALECTS[dialect]; tds = [tds] if isinstance(tds, str) else tds
    merged = None; seen = []
    for td in tds:
        out = f'{CACHE}/{td.replace("/", "_")}.json'
        if not os.path.exists(out):
            tmp = f'{out}.{os.getpid()}.tmp'                # 第 68 轮：并发进程同时生成缓存时曾读到半写文件 ⇒ 先写临时文件再原子改名
            subprocess.run([TOOLS[0] + '/llvm-tblgen', '-dump-json', '-I', SITE] + (['-I', GEN] if os.path.isdir(GEN) else []) + [f'{SITE}/mlir/Dialect/{td}.td', '-o', tmp], check=True)
            os.replace(tmp, out)
        txt = open(out).read()
        if merged is not None: txt = re.sub(r'anonymous_(\d+)', lambda m: f'anonymous_f{len(seen)}_{m.group(1)}', txt)   # 匿名记录编号是每次 tblgen 运行各自的 ⇒ 跨文件会撞名
        seen.append(td); d = json.loads(txt)
        if merged is None: merged = d; continue
        inst = merged['!instanceof']
        for k, v in d.items():
            if k == '!instanceof':
                for c, names in v.items(): inst[c] = sorted(set(inst.get(c, [])) | set(names))
            elif k not in merged: merged[k] = v
    return merged

def ref(v): return v['def'] if isinstance(v, dict) and v.get('kind') == 'def' else None

def ops(dialect):
    d = records(dialect); res = {}
    for n in d['!instanceof']['Op']:
        r = d[n]; dia = d[ref(r['opDialect'])]['name']
        if dia != dialect: continue
        res[f'{dia}.{r["opName"]}'] = n
    return res

def dag_args(v):
    """(ins …)/(outs …)/(region …) dag → [(约束记录名, 名字)]"""
    return [(ref(c) if ref(c) else c, nm) for c, nm in (v or {}).get('args', [])]

# ── Pred 树解释 ──────────────────────────────────────────────────────────────
class Unknown(Exception): pass
WS = re.compile(r'\s+')
def norm(s): return WS.sub('', s)

def interp(d, name, atom, xform):
    """返回 f(env) → bool；env 把 C++ 标识符（'$_self'、lambda 形参）映射到类型值。"""
    r = d[name]; sc = r['!superclasses']
    if 'CPred' in sc:
        k = norm(r['predExpr'])
        if k not in atom:
            a = ATOM_FALLBACK(r['predExpr']) if ATOM_FALLBACK and atom is ATOM else None    # 第 79 轮：表外原子由 cppverify 解释器求值
            if a is None: raise Unknown(('atom', r['predExpr'].strip()))
            return lambda env: a(env['$_self'])
        a = atom[k]; return lambda env: a(env['$_self'])
    kids = lambda: [interp(d, ref(c), atom, xform) for c in r['children']]
    if 'And' in sc:
        cs = kids(); return lambda env: all(c(env) for c in cs)
    if 'Or' in sc:
        cs = kids(); return lambda env: any(c(env) for c in cs)
    if 'Neg' in sc:
        c = interp(d, ref((r.get('children') or [r.get('child')])[0]), atom, xform); return lambda env: not c(env)
    if 'SubstLeaves' in sc:
        c = interp(d, ref((r.get('children') or [r.get('child')])[0]), atom, xform); pat, rep = r['pattern'], r['replacement'].strip()
        if pat != '$_self': raise Unknown(('subst', pat))
        if re.fullmatch(r'[A-Za-z_]\w*', rep): return lambda env: c({**env, '$_self': env[rep]})
        k = norm(rep)
        if k not in xform: raise Unknown(('xform', rep))
        x = xform[k]; return lambda env: (lambda v: v is not None and c({**env, '$_self': v}))(x(env['$_self']))
    if 'Concat' in sc:
        m = re.fullmatch(r'\[\]\(::mlir::Type(\w+)\)\{return', norm(r['prefix']))
        n = re.fullmatch(r';\}\((.*)\)', norm(r['suffix']))
        if not (m and n): raise Unknown(('concat', r['prefix'].strip() + ' … ' + r['suffix'].strip()))
        if n.group(1) not in xform: raise Unknown(('xform', n.group(1)))
        c = interp(d, ref((r.get('children') or [r.get('child')])[0]), atom, xform); var, x = m.group(1), xform[n.group(1)]
        return lambda env: (lambda v: v is not None and c({**env, var: v}))(x(env['$_self']))
    if 'TruePred' in sc or name == 'TruePred': return lambda env: True
    raise Unknown(('pred', name))

def type_pred(dialect, cname, atom, xform):
    """类型约束记录 → t → bool。"""
    d = records(dialect); r = d[cname]
    p = ref(r.get('predicate'))
    if p is None: raise Unknown(('noconstraint', cname))
    f = interp(d, p, atom, xform); return lambda t: f({'$_self': t})

def leaves(d, name, out):
    """收集 Pred 树中全部 CPred 文本与 Concat 形状（只做统计，不解释）。"""
    r = d[name]; sc = r['!superclasses']
    if 'CPred' in sc: out.add(('atom', r['predExpr'].strip())); return
    if 'Concat' in sc: out.add(('concat-xform', re.sub(r'\s+', ' ', r['suffix']).strip()))
    if 'SubstLeaves' in sc and not re.fullmatch(r'[A-Za-z_]\w*', r['replacement'].strip()): out.add(('subst-xform', r['replacement'].strip()))
    for k in ('child',):
        if ref(r.get(k)): leaves(d, ref(r[k]), out)
    for c in r.get('children') or []: leaves(d, ref(c), out)

# ── 内建类型模型的原子（与方言无关）：C++ 片段 → 类型项上的谓词 ────────────────────
# 11 个方言、305 个 op 的全部端口类型约束只用到下面这些原子和 2 个变换（odsjson_test L0 统计）。
# 它们是内建类型系统的查询，不是任何方言的语义；登记一次，所有方言共用。
try:
    from typesig import shaped, ranked, elt as _elt
except ImportError:
    shaped = lambda t: t[0] in ('tensor', 'memref', 'vector')
    ranked = lambda t: shaped(t) and t[1] is not None
    _elt = lambda t: t[2] if shaped(t) else t
_I = lambda t: t[0] == 'i'
ATOM_RE = [   # (正则, 由匹配组生成谓词)；作用于规范化（去空白）后的文本
    (r'\(true\)', lambda: lambda t: True),
    (r'\(\$_self\.hasTrait<::mlir::ValueSemantics>\(\)\)', lambda: lambda t: t[0] in ('tensor', 'vector')),
    (r'\(::llvm::isa<::mlir::FloatType>\(\$_self\)\)', lambda: lambda t: t[0] == 'f'),
    (r'\(::llvm::isa<::mlir::IndexType>\(\$_self\)\)', lambda: lambda t: t[0] == 'index'),
    (r'\(\$_self\.isSignlessIntOrIndex\(\)\)', lambda: lambda t: (_I(t) and t[2] == '') or t[0] == 'index'),
    (r'\(::llvm::isa<::mlir::VectorType>\(\$_self\)\)', lambda: lambda t: t[0] == 'vector'),
    (r'\(::llvm::isa<::mlir::FixedVectorType>\(\$_self\)\)', lambda: lambda t: t[0] == 'vector' and not _scal(t)),
    (r'\(::llvm::isa<::mlir::ScalableVectorType>\(\$_self\)\)', lambda: lambda t: t[0] == 'vector' and _scal(t)),   # 第 12 轮：真实 IR 有可伸缩向量
    (r'\(::llvm::isa<::mlir::RankedTensorType>\(\$_self\)\)', lambda: lambda t: t[0] == 'tensor' and t[1] is not None),
    (r'\(::llvm::isa<::mlir::UnrankedTensorType>\(\$_self\)\)', lambda: lambda t: t[0] == 'tensor' and t[1] is None),
    (r'\(::llvm::isa<::mlir::TensorType>\(\$_self\)\)', lambda: lambda t: t[0] == 'tensor'),
    (r'\(::llvm::isa<::mlir::MemRefType>\(\$_self\)\)', lambda: lambda t: t[0] == 'memref' and t[1] is not None),
    (r'\(::llvm::isa<::mlir::UnrankedMemRefType>\(\$_self\)\)', lambda: lambda t: t[0] == 'memref' and t[1] is None),
    (r'\(::llvm::isa<::mlir::BaseMemRefType>\(\$_self\)\)', lambda: lambda t: t[0] == 'memref'),
    (r'\(::llvm::isa<::mlir::ShapedType>\(\$_self\)\)', lambda: shaped),
    (r'\(::llvm::isa<::mlir::ComplexType>\(\$_self\)\)', lambda: lambda t: t[0] == 'complex'),
    (r'\(::llvm::isa<::mlir::IntegerType>\(\$_self\)\)', lambda: _I),
    (r'\(::llvm::isa<::mlir::FunctionType>\(\$_self\)\)', lambda: lambda t: t[0] == 'fn'),
    (r'\(::llvm::isa<::mlir::shape::(\w+)Type>\(\$_self\)\)', lambda k: lambda t: t[0] == 'shape.' + {'Shape': 'shape', 'Size': 'size', 'Witness': 'witness', 'ValueShape': 'value_shape'}.get(k, k)),
    (r'\(\$_self\.isSignlessInteger\(\)\)', lambda: lambda t: _I(t) and t[2] == ''),
    (r'\(\$_self\.isSignlessInteger\((\d+)\)\)', lambda n: lambda t: t == ('i', int(n), '')),
    (r'\(\$_self\.isUnsignedInteger\(\)\)', lambda: lambda t: _I(t) and t[2] == 'u'),
    (r'\(\$_self\.isSignedInteger\(\)\)', lambda: lambda t: _I(t) and t[2] == 's'),
    (r'\(::llvm::cast<::mlir::ShapedType>\(\$_self\)\.hasRank\(\)\)', lambda: ranked),
    (r'\(::llvm::cast<::mlir::ShapedType>\(\$_self\)\.hasStaticShape\(\)\)', lambda: lambda t: ranked(t) and None not in t[1]),
    (r'\(::llvm::cast<::mlir::(?:Shaped|Vector)Type>\(\$_self\)\.getRank\(\)(==|>=|>)(\d+)\)',
     lambda op, n: lambda t: ranked(t) and {'==': len(t[1]) == int(n), '>=': len(t[1]) >= int(n), '>': len(t[1]) > int(n)}[op]),
    (r'\(::llvm::cast<::mlir::MemRefType>\(\$_self\)\.isStrided\(\)\)', lambda: lambda t: True),       # 类型池的 memref 都是恒等布局
]
@functools.lru_cache(None)
def typedefs():
    """第 19 轮：(C++ 命名空间, 类名) → 方言类型名（'transform.op'），取自全部已导入方言的 TypeDef 记录。
    只覆盖 ODS 定义的类型；C++ 手写的类型（gpu.async.token、gpu.mma_matrix…）在 ODS 里没有拼写 ⇒ 留作 unknown。"""
    out = {}
    for dia in DIALECTS:
        R = records(dia)
        for r in R.values():
            if isinstance(r, dict) and 'TypeDef' in r.get('!superclasses', []) and r.get('cppClassName') and r.get('typeName') and ref(r.get('dialect')):
                ns = R[ref(r['dialect'])].get('cppNamespace')
                if ns: out[(norm(ns).lstrip(':'), r['cppClassName'])] = r['typeName']
    return out

def _typedef_isa(ns, cls):
    """isa<::mlir::ns::Cls>：类型类是封闭的（一个类型恰属一个 C++ 类）⇒ 精确。项是 ('opaque', 文本)，文本取自 MLIR 的打印。"""
    nm = typedefs().get(('mlir::' + ns, cls))
    if nm is None: return None
    dia, _, mn = nm.partition('.')
    def f(t):
        if t[0] != 'opaque': return False
        x = t[1].strip()
        return x == '!' + nm or x.startswith('!' + nm + '<') or x == f'!{dia}<{mn}>' or x.startswith(f'!{dia}<{mn}<')
    return f

ATOM_RE.append((r'\((?:::)?llvm::isa<::mlir::(\w+)::(\w+)>\(\$_self\)\)', _typedef_isa))

XFORM = {norm('::llvm::cast<::mlir::ShapedType>($_self).getElementType()'): lambda t: t[2] if shaped(t) else None,
         norm('::llvm::cast<::mlir::ComplexType>($_self).getElementType()'): lambda t: t[1] if t[0] == 'complex' else None}
def _scal(t): return len(t) > 3 and any(dict(t[3][1]).get('scalable', ()))
class _AtomTable(dict):
    def __contains__(self, k): return self.get(k) is not None
    def get(self, k, default=None):
        for rx, mk in ATOM_RE:
            m = re.fullmatch(rx, k)
            if m: return mk(*m.groups())
        return default
    def __getitem__(self, k):
        v = self.get(k)
        if v is None: raise KeyError(k)
        return v
ATOM = _AtomTable()
ATOM_FALLBACK = None   # 第 79 轮：odssig 设为 cppverify.compile_type_atom
