// scf.for 分块：iter_args 为张量，块内 extract_slice → addf → insert_slice
func.func @tile_loop(%t: tensor<8x16xf32>, %lb: index, %ub: index, %st: index) -> tensor<8x16xf32> {
  %r = scf.for %i = %lb to %ub step %st iter_args(%acc = %t) -> (tensor<8x16xf32>) {
    %s = tensor.extract_slice %acc[%i, 0] [2, 16] [1, 1] : tensor<8x16xf32> to tensor<2x16xf32>
    %d = arith.addf %s, %s : tensor<2x16xf32>
    %u = tensor.insert_slice %d into %acc[%i, 0] [2, 16] [1, 1] : tensor<2x16xf32> into tensor<8x16xf32>
    scf.yield %u : tensor<8x16xf32>
  }
  return %r : tensor<8x16xf32>
}
