// 复合 op 再组合：两次 castadd，中间值为 ∃
func.func @castadd2(%a: tensor<*xf32>, %b: tensor<8xf32>) -> tensor<8xf32> {
  %0 = "hark.castadd"(%a, %b) : (tensor<*xf32>, tensor<8xf32>) -> tensor<8xf32>
  %1 = "hark.castadd"(%0, %0) : (tensor<8xf32>, tensor<8xf32>) -> tensor<8xf32>
  return %1 : tensor<8xf32>
}
