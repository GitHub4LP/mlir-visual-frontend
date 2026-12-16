// 取 memref 子视图并读一个元素
func.func @subview_load(%m: memref<?x?xf32>, %o: index, %i: index) -> f32 {
  %s = memref.subview %m[%o, %o] [4, 4] [1, 1] : memref<?x?xf32> to memref<4x4xf32, strided<[?, 1], offset: ?>>
  %x = memref.load %s[%i, %i] : memref<4x4xf32, strided<[?, 1], offset: ?>>
  return %x : f32
}
