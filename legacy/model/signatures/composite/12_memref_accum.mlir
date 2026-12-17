// scf.for 内 memref.load/store：区域内副作用 op，结果经 iter_args 传出
func.func @memref_accum(%m: memref<?xf32>, %out: memref<?xf32>, %lb: index, %ub: index, %st: index, %init: f32) -> f32 {
  %r = scf.for %i = %lb to %ub step %st iter_args(%acc = %init) -> (f32) {
    %v = memref.load %m[%i] : memref<?xf32>
    %n = arith.addf %acc, %v : f32
    memref.store %n, %out[%i] : memref<?xf32>
    scf.yield %n : f32
  }
  return %r : f32
}
