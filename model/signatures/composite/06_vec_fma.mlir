// vector 读、fma、写
func.func @vec_fma(%m: memref<?x?xf32>, %i: index, %j: index, %b: vector<4xf32>, %c: vector<4xf32>) {
  %pad = arith.constant 0.0 : f32
  %v = vector.transfer_read %m[%i, %j], %pad : memref<?x?xf32>, vector<4xf32>
  %f = vector.fma %v, %b, %c : vector<4xf32>
  vector.transfer_write %f, %m[%i, %j] : vector<4xf32>, memref<?x?xf32>
  return
}
