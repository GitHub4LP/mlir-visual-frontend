// 函数值调用：call_indirect 的被调类型决定实参与结果
func.func @apply(%g: (f32, f32) -> f32, %x: f32) -> f32 {
  %0 = func.call_indirect %g(%x, %x) : (f32, f32) -> f32
  return %0 : f32
}
