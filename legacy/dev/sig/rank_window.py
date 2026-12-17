# 列出“秩 ≤ W 时精确”的 op（规则用到符号下标列，见 sigform.SHIFT_OPS、spec §12.5）→ model/signatures/rank_window.txt。
# 复用 gen_opsig 的节点构造，只建 Φ（P.derive），不算摘要、不写签名文件。用法：python3 dev/sig/rank_window.py 方言,…
import sys, os, re
dias = sys.argv[1].split(','); res = {}
src = open('model/gen_opsig.py').read()
src = src.split('ONLY = os.environ.get')[0] + 'ONLY = None\n' + 'for op in J.ops(dia):' + src.split('for op in J.ops(dia):', 1)[1]
src = src.replace('        S = P.derive(nodes, ports)\n', '        S = P.derive(nodes, ports); SF.SHIFT_OPS.discard(None); continue\n')
for d in dias:
    sys.argv = ['x', d, '1']; g = {'__file__': os.path.abspath('model/gen_opsig.py')}
    exec(src.split('\nif ONLY:')[0], g)
    import sigform as SF
    res[d] = sorted(o for o in SF.SHIFT_OPS if o and o.split('.')[0] == d); print(d, res[d], file=sys.stderr, flush=True)
out = 'model/signatures/rank_window.txt'; old = {}
if os.path.exists(out):
    for l in open(out):
        m = re.match(r'- (\w+)：(.*)', l.strip())
        if m: old[m.group(1)] = m.group(2)
old.update({d: '、'.join(v) or '无' for d, v in res.items()})
open(out, 'w').write('# 规则用到符号下标列（尾对齐、符号偏移拼接、末维）的 op：秩 ≤ W 时精确，秩 > W 时偏窄（误拒侧）。W = TYCOL_W，默认 8。\n'
                     '# 由 dev/sig/rank_window.py 生成（sigform.SHIFT_OPS），勿手改；说明见 spec §12.5。\n' + ''.join(f'- {d}：{v}\n' for d, v in sorted(old.items())))
