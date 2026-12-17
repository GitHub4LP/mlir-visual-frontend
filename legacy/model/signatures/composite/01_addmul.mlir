// (a + b) * c：内部值 %0 消去
func.func @addmul(%a: tensor<?xf32>, %b: tensor<?xf32>, %c: tensor<?xf32>) -> tensor<?xf32> {
  %0 = arith.addf %a, %b : tensor<?xf32>
  %1 = arith.mulf %0, %c : tensor<?xf32>
  return %1 : tensor<?xf32>
}
