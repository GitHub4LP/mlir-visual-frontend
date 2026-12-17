// scf.while 计数：前后两个区域，条件块与循环体块参数均为内部值
func.func @while_count(%n: index, %one: index, %z: index) -> index {
  %r = scf.while (%i = %z) : (index) -> index {
    %c = arith.cmpi slt, %i, %n : index
    scf.condition(%c) %i : index
  } do {
  ^bb0(%j: index):
    %k = arith.addi %j, %one : index
    scf.yield %k : index
  }
  return %r : index
}
