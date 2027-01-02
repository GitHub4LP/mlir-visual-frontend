module

meta import Essence.Observation.Export
meta import Essence.Observation.Summary

/-! Compare symbolic contracts across abstraction with anonymous declarations. -/

meta section

namespace Essence.Observation.Trial

private abbrev language : FirstOrder.Language where
  Functions _ := String
  Relations _ := String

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

private def data {n m} (f : Outputs language (Input n) (Fin m)) :
    Option (Contract language (Fin n) (Fin m)) :=
  let g : Outputs language (Fin n) (Fin m) :=
    ⟨f.substitute (Sum.elim (fun i => .known (.var i)) (fun _ => .pending []))⟩
  g.complete?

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
  let pairOutputs ← data p.observations
  let positions := List.finRange p.outputs.sum
  let moves := positions.flatMap fun i => positions.filterMap fun j =>
    if pairOutputs.corresponds .empty 0 Fin.rev i j then some (i.val, j.val) else none
  let invariant := fun (g : Summary language) (laws : Laws language) =>
    if h : 0 < g.outputs.sum then
      (data g.observations).any fun f => f.corresponds laws 2 Fin.rev ⟨0, h⟩ ⟨0, h⟩
    else false
  return (moves, invariant flat swapLaw, invariant nested swapLaw, invariant nested .empty)

-- Output correspondence, flat proof, nested proof, nested with no equations.
#guard trial true == some ([(0,1), (1,0)], true, true, false)
#guard trial false == some ([], false, false, false)

-- Explicit binding is required even when the use is structurally valid.
#guard (Summary.derive (L := language) (fun _ => none)
  (graph ["z"] [use "n" (binary "f") ["x","y"] ["z"]])).isNone

-- A guarded equation on a private result must refer to the correct public inputs.
private def conditional : Laws language :=
  let guard : Premise language (Fin 2) :=
    ⟨"left", FirstOrder.Language.Relations.formula (n := 1) "P" (fun _ => .var 0)⟩
  Laws.empty.add (n := 2) "s" (.func (l := 2) "s" (fun i => .var i.rev)) [guard]

-- A condition may be used only on the actual f(xᵢ,xᵢ) term. Metadata
-- provides an additional check on origin and public dependencies.
private def given {n} (i : Nat) (p : Premise language (Fin n)) : Bool :=
  if h : i < n then
    match p.claim with
    | .rel (l := 1) pred args =>
      let expected : language.Term (Fin n ⊕ Fin 0) :=
        .func (l := 2) "f" fun _ => .var (.inl ⟨i,h⟩)
      BEq.beq (α := String) pred "P" && decide (args 0 = expected) &&
        p.source == "left" && p.dependencies.image Fin.val == {i}
    | _ => false
  else false

private def checkReuse {m} (f : Contract language (Fin 2) (Fin m)) (i : Fin m) : Bool :=
  let laws := f.publish (fun _ => "hidden") conditional 1 Fin.rev i i
  -- The client sees one symbol, with the middle argument unused.
  let client : Contract language (Fin 3) Unit :=
    ⟨fun _ => .func (l := 2) "hidden" (fun k => .var (if k.val == 0 then 0 else 2))⟩
  let e := client.explain laws 1 Fin.rev () ()
  !e.closed && (e.discharge (given 0)).closed && !(e.discharge (given 1)).closed &&
    (e.discharge (given 2)).closed && (client.explain conditional 1 Fin.rev () () matches .missing)

private def guardedTrial (nested : Bool) : Option Bool := do
  let f := binary "f"
  let s := binary "s"
  let pair := [use "left" f ["x","x"] ["u"], use "right" f ["y","y"] ["v"]]
  let p ← Summary.derive f.instantiate (graph ["u","v"] pair)
  let before := if nested then [use "pair" p ["x","y"] ["u","v"]] else pair
  let result ← Summary.derive (fun n => (if nested then p else f).instantiate n <|> s.instantiate n)
    (graph ["z"] (before ++ [use "last" s ["u","v"] ["z"]]))
  if h : 0 < result.outputs.sum then
    let observed ← data result.observations
    let e := observed.explain conditional 1 Fin.rev ⟨0, h⟩ ⟨0, h⟩
    guard (!e.closed && (e.discharge (given 0)).closed && (e.discharge (given 1)).closed)
    if len : result.inputs.sum = 2 then
      return checkReuse (cast (by rw [len]) observed) ⟨0, h⟩
    else none
  else none

-- Either side can justify the swap. Neither is available unconditionally.
#guard guardedTrial false == some true
#guard guardedTrial true == some true

end Essence.Observation.Trial
