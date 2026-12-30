import Essence.Observation.Laws
import Essence.Observation.Summary

/-! Compare symbolic contracts across abstraction with anonymous declarations. -/

namespace Essence.Observation.Trial

private def language : FirstOrder.Language where
  Functions _ := String
  Relations _ := Empty

private instance (n : Nat) : DecidableEq (language.Functions n) :=
  inferInstanceAs (DecidableEq String)

private def slot (x : String) : PortSlot :=
  { name := x, rangeVar := x ++ "_r", elemVar? := some x }

private def binary (name : String) : Summary language :=
  let s : OpSchema :=
    { dialect := "trial", name, operands := [slot "a", slot "b"], results := [slot "c"]
      formula := ⟨[.termEq "a" "b", .termEq "a" "c"], []⟩
      mechanisms := { effect := { effects := .known [], speculatability := .always } } }
  Summary.primitive s [1,1] [1] fun _ => name

private def use (id : String) (s : Summary language) (xs ys : List String) : IRNode :=
  { id, schema := s.schema, operandVals := xs.map ([·]), resultVals := ys.map ([·]) }

private def graph (ys : List String) (ns : List IRNode) : CompositeDef :=
  { dialect := "trial", name := "graph"
    boundary := { operands := ["x", "y"].map fun v => (slot v, [v])
                  results := ys.map fun v => (slot v, [v])
                  regionKind := .graphRegion }
    body := { id := "region", kind := .graphRegion, blocks := [{id := "block", nodes := ns}] } }

private def swapLaw : Laws language :=
  Laws.empty.add (n := 2) "s" (.func (l := 2) "s" (fun i => .var i.rev))

private def trial (reverse : Bool) : Option (List (Nat × Nat) × Bool × Bool × Bool) := do
  let f := binary "f"
  let s := binary "s"
  let pair := [use "left" f ["x","y"] ["u"],
    use "right" f (if reverse then ["y","x"] else ["x","y"]) ["v"]]
  let p ← Summary.derive f.instantiate (graph ["u","v"] pair)
  let last := use "last" s ["u","v"] ["z"]
  let flat ← Summary.derive (fun n => f.instantiate n <|> s.instantiate n)
    (graph ["z"] (pair ++ [last]))
  let nested ← Summary.derive (fun n => p.instantiate n <|> s.instantiate n)
    (graph ["z"] [use "pair" p ["x","y"] ["u","v"], last])
  let positions := List.finRange p.outputs.sum
  let moves := positions.flatMap fun i => positions.filterMap fun j =>
    if p.observations.corresponds .empty 0 Fin.rev i j then some (i.val, j.val) else none
  let invariant := fun (g : Summary language) (laws : Laws language) =>
    if h : 0 < g.outputs.sum then
      g.observations.corresponds laws 2 Fin.rev ⟨0, h⟩ ⟨0, h⟩
    else false
  return (moves, invariant flat swapLaw, invariant nested swapLaw, invariant nested .empty)

-- Output correspondence, flat proof, nested proof, nested with no equations.
#guard trial true == some ([(0,1), (1,0)], true, true, false)
#guard trial false == some ([], false, false, false)

-- Explicit binding is required even when the use is structurally valid.
#guard (Summary.derive (L := language) (fun _ => none)
  (graph ["z"] [use "n" (binary "f") ["x","y"] ["z"]])).isNone

end Essence.Observation.Trial
