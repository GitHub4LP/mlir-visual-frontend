// 取 2x4 子块、加偏置、写回
func.func @slice_update(%t: tensor<8x16xf32>, %bias: tensor<2x4xf32>) -> tensor<8x16xf32> {
  %s = tensor.extract_slice %t[0, 0] [2, 4] [1, 1] : tensor<8x16xf32> to tensor<2x4xf32>
  %a = arith.addf %s, %bias : tensor<2x4xf32>
  %r = tensor.insert_slice %a into %t[0, 0] [2, 4] [1, 1] : tensor<2x4xf32> into tensor<8x16xf32>
  return %r : tensor<8x16xf32>
}
