# 复合 op 再组合的抽查：castadd 登记后在 castadd2 中用两次；端口类型取若干组合，Sig.admits 与“内联展开后交 MLIR”比较（样本检验）。
import sys, itertools; sys.argv = ['x', 'arith', '1']
import compsym as CS, oracle as OR
sl, a, r = CS.from_mlir(open('model/signatures/composite/02_castadd.mlir').read()); CS.register('hark.castadd', CS.derive(sl, a + r), 2)
sl, a, r = CS.from_mlir(open('model/signatures/composite/03_castadd2.mlir').read()); S = CS.derive(sl, a + r)
TY = ['tensor<*xf32>', 'tensor<?xf32>', 'tensor<8xf32>', 'tensor<4xf32>', 'tensor<?x?xf32>', 'tensor<8xi32>']
bad = n = 0
for ta, tb, tr in itertools.product(TY, TY[1:4] + TY[5:], TY[1:4]):
    # 内联：%0 = castadd(a, b)；%1 = castadd(%0, %0)。castadd(x, y) = addf(cast(x → y 的类型?), y)：cast 目标取结果类型（与图同：cast 结果 = addf 结果）
    ok = False
    for t0 in TY:      # 内部值 %0 的类型：存在一个使 MLIR 接受即接受
        src = f'''func.func @f(%a: {ta}, %b: {tb}) {{
  %c0 = "tensor.cast"(%a) : ({ta}) -> {t0}
  %0 = "arith.addf"(%c0, %b) : ({t0}, {tb}) -> {t0}
  %c1 = "tensor.cast"(%0) : ({t0}) -> {tr}
  %1 = "arith.addf"(%c1, %0) : ({tr}, {t0}) -> {tr}
  return }}'''
        if OR.get().verify(src)[0] == 'ok': ok = True; break
    phi = str(S.admits(**dict(zip(S.ports, (ta, tb, tr))))) == 'sat'; n += 1
    if ok != phi: bad += 1; print('不一致', ta, tb, tr, 'MLIR', ok, 'Φ', phi)
print('组合', n, '不一致', bad)
