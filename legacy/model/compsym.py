"""复合 op 的符号签名（秩无界词汇）：odscomp 节点图 → phisym.derive。

输入与 odscomp.derive 相同：sl 为 irimport 形式的节点表（{'op','ins','outs','props','regions'}），ports 为端口值名（按序）。
输出 phisym.Sig：端口上的原子合取（内部值经等式代换消去，余下者为 ∃），与 model/signatures/*.txt 的原生签名同一词汇、同一格式，
可作节点再参与组合：register(名, Sig, 输入端口数) 后，图中以该名出现的节点取其 Sig 的公式（端口代换为实参，内部 ∃ 变量换新名）。
与 odscomp 的分工：odscomp 是逐点判定（给定端口类型求值），compsym 给出符号形式（最大范围、端口关系、可连判定由 z3 求得）。
区域 op：区域结构由图给定，块参数、区域内结果、终结子操作数都是图中的值，按普通内部值消去。"""
import phisym as P, sigform as SF

def _split(names, ports, seg):
    """按 ODS 端口（a[2] ∈ one/opt/var）把操作数切成组；有 SegmentSizes 时按之，否则至多一个可变组吃掉剩余。"""
    if seg: 
        out, k = [], 0
        for c in seg: out.append(list(names[k:k + c])); k += c
        return out
    nvar = sum(1 for a in ports if a[2] != 'one')
    if nvar > 1: raise SF.Untranslated(('分组不定', len(names)))
    rest = len(names) - sum(1 for a in ports if a[2] == 'one'); out, k = [], 0
    for a in ports:
        c = 1 if a[2] == 'one' else rest
        out.append(list(names[k:k + c])); k += c
    return out

def _segs(n, key):
    a = (n.get('props', {}).get('_attrs') or {}).get(key) or (n.get('props', {}).get('_props') or {}).get(key)
    if not a: return None
    import irimport as I; return I._segs(a) or None

def _first(n):
    """块首 op 的端口与属性（vector.mask 等按被包裹 op 推期望类型时用）。"""
    pr = n.get('props', {})
    return {'op': n['op'], 'ins': list(n['ins']), 'outs': [o for o, _ in n['outs']],
            'attrs': {**(pr.get('_attrs') or {}), **(pr.get('_props') or {})}}

def nodes_of(sl):
    """irimport 节点表 → phisym 节点（递归展开区域）。"""
    out = []
    for n in sl:
        if n['op'] in P.COMPOSITE:             # 已登记的复合 op：每个端口一组
            out.append((n['op'], [[v] for v in n['ins']], [[o] for o, _ in n['outs']], None, None)); continue
        L = SF.O.lookup(n['op'])
        if L is None: raise SF.Untranslated(('无 ODS 签名', n['op']))
        S = L[1]
        gi = _split(n['ins'], S['ins'], _segs(n, 'operandSegmentSizes'))
        go = _split([o for o, _ in n['outs']], S['outs'], _segs(n, 'resultSegmentSizes'))
        pr = n.get('props', {})
        at = {k: v for k, v in {**(pr.get('_attrs') or {}), **(pr.get('_props') or {})}.items() if not k.endswith('SegmentSizes')} or None
        rg = None
        if n.get('regions'):
            rg = [[{'args': [a for a, _ in b['args']], 'last': b['ops'][-1]['op'] if b['ops'] else None,
                    'term': list(b['ops'][-1]['ins']) if b['ops'] else [], 'nops': len(b['ops']),
                    **({'first': _first(b['ops'][0])} if len(b['ops']) >= 2 else {})} for b in r] for r in n['regions']]
        out.append((n['op'], gi, go, at, rg))
        for r in n.get('regions') or []:
            for b in r: out += nodes_of(b['ops'])
    return out

def derive(sl, ports, **kw):
    return P.derive(nodes_of(sl), list(ports), **kw)

def register(name, S, n_in):
    """把复合签名 S 登记为 op name：前 n_in 个端口为操作数，其余为结果（与 S.ports 同序）。"""
    P.COMPOSITE[name] = (S, n_in)

def from_mlir(src, name=None):
    """MLIR 文本中第一个 func.func 的函数体（去掉 return）作为复合 op 的图：端口 = 入口块参数 + 体内各结果（内部值即被 return 以外者亦作端口，便于检查；
    要消去的内部值由 ports 参数决定，见 derive）。返回 (节点表, 块参数名, 被 return 的值名)。"""
    import irimport as I, mlir.ir as ir
    ctx = ir.Context(); ctx.allow_unregistered_dialects = True
    r = I.import_module(ir.Module.parse(src, ctx))
    b = r['regions'][0][0]['ops'][0]['regions'][0][0]
    ret = b['ops'][-1]; assert ret['op'] == 'func.return'
    def strip(ops):          # linalg 命名 op 的区域由 regionBuilder 按 op 定义重建（打印出的体只是其展开），不是图的一部分；只有 generic/map/reduce 的区域由用户给出
        for o in ops:
            if o['op'].startswith('linalg.') and o['op'] not in _LINALG_USER_REGION: o['regions'] = []
            for reg in o['regions']:
                for blk in reg: strip(blk['ops'])
    strip(b['ops'])
    return b['ops'][:-1], [a for a, _ in b['args']], list(ret['ins'])
_LINALG_USER_REGION = ('linalg.generic', 'linalg.map', 'linalg.reduce')
