// 两个动态切片相加后插入第三个张量（尺寸由 index 端口给定）
func.func @slice_pair(%a: tensor<?x?xf32>, %b: tensor<?x?xf32>, %d: tensor<?x?xf32>, %i: index, %n: index) -> tensor<?x?xf32> {
  %sa = tensor.extract_slice %a[%i, 0] [%n, 4] [1, 1] : tensor<?x?xf32> to tensor<?x4xf32>
  %sb = tensor.extract_slice %b[0, %i] [%n, 4] [1, 1] : tensor<?x?xf32> to tensor<?x4xf32>
  %s = arith.addf %sa, %sb : tensor<?x4xf32>
  %r = tensor.insert_slice %s into %d[0, 0] [%n, 4] [1, 1] : tensor<?x4xf32> into tensor<?x?xf32>
  return %r : tensor<?x?xf32>
}
