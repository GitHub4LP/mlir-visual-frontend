module

public import Essence.IR.Partition
public import Essence.Json.Slots

/-! Bulk translation from flat MLIR positions to declared groups. -/

public section

namespace Essence.JsonCodec
open Lean (Json toJson fromJson?)

private def partition (j : Json) : Except String Json := do
  let p : PortLayout := ⟨← j.getObjValAs? _ "kinds", ← j.getObjValAs? _ "equal"⟩
  let n ← j.getObjValAs? Nat "total"
  let lengths ← j.getObjValAs? (Option (List Int)) "sizes"
  let explicit ← j.getObjValAs? Bool "explicit"
  let unresolved := Json.mkObj [("verdict", "unknown")]
  let invalid := Json.mkObj [("verdict", "reject")]
  if explicit && lengths.isNone then return unresolved
  if lengths.any (·.any (· < 0)) then return invalid
  let precise := lengths.map (·.map Int.toNat)
  if !p.sufficient precise then return unresolved
  let some sizes := p.partition? n precise | return invalid
  return Json.mkObj [("verdict", "accept"), ("sizes", toJson sizes)]

def partitions (j : Json) : Except String Json := do
  return toJson (← (← fromJson? (α := List Json) j).mapM partition)

end Essence.JsonCodec
