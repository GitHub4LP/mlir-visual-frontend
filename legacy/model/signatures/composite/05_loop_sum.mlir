// scf.for 累加：区域块参数、终结子操作数为内部值
func.func @loop_sum(%lb: index, %ub: index, %st: index, %init: f32, %x: f32) -> f32 {
  %r = scf.for %i = %lb to %ub step %st iter_args(%acc = %init) -> (f32) {
    %n = arith.addf %acc, %x : f32
    scf.yield %n : f32
  }
  return %r : f32
}
