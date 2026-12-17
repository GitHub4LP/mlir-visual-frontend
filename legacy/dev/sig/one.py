# 单函数体切片的 compsym 签名与原类型接纳（调试用）：python3 dev/sig/one.py <.mlir 或文本> [x 显示签名]
import sys; sys.path[:0] = ['model', 'dev/sig']
import irimport as I, mlir.ir as ir, compsym as CS
src = open(sys.argv[1]).read() if sys.argv[1].endswith('.mlir') else sys.argv[1]
r = I.import_module(ir.Module.parse(src, ir.Context()))
fn = r['regions'][0][0]['ops'][0]; b = fn['regions'][0][0]
sl = b['ops'][:-1]; ins = [a for a, _ in b['args']]; outs = [o for n in sl for o, _ in n['outs']]
tys = {a: t for a, t in b['args']} | {o: t for n in sl for o, t in n['outs']}
S = CS.derive(sl, ins + outs, prune=False)
print(S.admits(**{v: tys[v] for v in ins + outs}))
if len(sys.argv) > 2:
    print(S.show()[:3000])
    for p in ins + outs: print('  ·', S.facts(p, tmo=5000))
if len(sys.argv) > 3:
    import z3
    print('sat?', S.sat(tmo=20000))
