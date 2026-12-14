// 条件为真取 a+b，否则取 a*b（scf.if 内为复合）
func.func @if_select(%c: i1, %a: f32, %b: f32) -> f32 {
  %r = scf.if %c -> (f32) {
    %s = arith.addf %a, %b : f32
    scf.yield %s : f32
  } else {
    %p = arith.mulf %a, %b : f32
    scf.yield %p : f32
  }
  return %r : f32
}
