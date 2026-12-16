// 嵌套区域：scf.for 内含 scf.if，一支直接透传 iter_arg
func.func @nested_for_if(%lb: index, %ub: index, %st: index, %c: i1, %a: vector<4xf32>, %b: vector<4xf32>) -> vector<4xf32> {
  %r = scf.for %i = %lb to %ub step %st iter_args(%acc = %a) -> (vector<4xf32>) {
    %y = scf.if %c -> (vector<4xf32>) {
      %s = arith.addf %acc, %b : vector<4xf32>
      scf.yield %s : vector<4xf32>
    } else {
      scf.yield %acc : vector<4xf32>
    }
    scf.yield %y : vector<4xf32>
  }
  return %r : vector<4xf32>
}
