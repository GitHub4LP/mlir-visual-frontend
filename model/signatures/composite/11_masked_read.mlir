// 由 create_mask 生成掩码，掩码读取 vector
func.func @masked_read(%m: memref<?xf32>, %i: index, %n: index, %pad: f32) -> vector<8xf32> {
  %mk = vector.create_mask %n : vector<8xi1>
  %v = vector.mask %mk { vector.transfer_read %m[%i], %pad : memref<?xf32>, vector<8xf32> } : vector<8xi1> -> vector<8xf32>
  return %v : vector<8xf32>
}
