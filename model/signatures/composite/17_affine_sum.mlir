// affine.for 归约：affine.load 取 memref 元素累加，结果经 iter_args 传出
func.func @affine_sum(%m: memref<16xf32>, %init: f32) -> f32 {
  %r = affine.for %i = 0 to 16 iter_args(%acc = %init) -> (f32) {
    %v = affine.load %m[%i] : memref<16xf32>
    %n = arith.addf %acc, %v : f32
    affine.yield %n : f32
  }
  return %r : f32
}
