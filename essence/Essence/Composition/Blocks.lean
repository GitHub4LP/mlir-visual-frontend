module

public import Essence.Composition.Incidence
public import Essence.Composition.Enclose

/-! A control edge reads one group of actual operand occurrences.
    It supplies the destination arguments after the produced prefix. -/

@[expose] public section

namespace Essence.Wiring

structure Jump where
  target : BlockId
  slot : Nat
  produced : Nat
  mode : SuccessorMode

def Jump.forward (j : Jump) (groups : List (List ValueId)) : Option (BlockId × SuccessorArgs) := do
  let vs ← groups[j.slot]?
  guard (j.mode != .unresolved)
  return (j.target, { values := vs, produced := j.produced, mode := j.mode,
                      operandStart? := some (groups.take j.slot).flatten.length })

theorem Jump.forward_sound {j : Jump} {groups id args}
    (ok : j.forward groups = some (id, args)) :
    id = j.target ∧ args.produced = j.produced ∧ args.mode = j.mode ∧
    groups[j.slot]? = some args.values ∧
    ∃ start, args.operandStart? = some start ∧
      (groups.flatten.drop start).take args.values.length = args.values := by
  cases h : groups[j.slot]? with
  | none => simp [forward, h] at ok
  | some vs =>
    by_cases md : j.mode = .unresolved
    · simp [forward, h, md, guard] at ok
    simp only [forward, h, bne_iff_ne, guard, ite_eq_left md, pure] at ok
    cases ok
    refine ⟨rfl, rfl, rfl, rfl, _, rfl, ?_⟩
    obtain ⟨lt, equal⟩ := List.getElem?_eq_some_iff.mp h
    have flat := congrArg List.flatten (List.take_append_drop j.slot groups)
    rw [List.flatten_append, List.drop_eq_getElem_cons lt, equal] at flat
    rw [← flat, List.drop_left]
    simp

def Jump.bind (js : List Jump) (t : IRNode) : BuildResult IRNode := do
  let slots := t.schema.successors
  unless t.schema.mechanisms.placement.isTerminator &&
      !t.schema.mechanisms.placement.returnLike && slots.length == js.length &&
      slots.all (·.variadicity == .single) do
    throw (.reject, s!"successor slots do not match {t.id}")
  let some edges := js.mapM (fun j => j.forward t.operandVals)
    | throw (.reject, s!"invalid forwarding group on {t.id}")
  return { t with successors := edges }

structure Body where
  nodes : List NodeId
  arguments : List (List Endpoint)
  argumentTypes : List (Nat × Term) := []
  returns : Option (List Provider)
  exit : Option OpSchema
  sizes : Option (List Nat)
  label : BlockId
  jumps : List Jump

/-- Schedule a nested block under its own arguments and actual lexical
    reads. Placement, isolation and dominance are checked in the final tree. -/
def Body.fill (b : Body) (ns : List IRNode) (inputs : List ValueId)
    (kind : RegionKind) (implicitExit : Option OpName)
    (tag : String) (args : List ValueId) (children : List IRNode) : BuildResult IRBlock := do
  let block := IRBlock.mk b.label args children
  if b.returns.isSome && !b.jumps.isEmpty then throw (.reject, "a return cannot have successors")
  let (nodes, endNode) ← match b.returns with
    | some row =>
      let some s := b.exit | throw (.unknown, s!"missing exit declaration on {b.label}")
      let some values := row.mapM (Provider.read ns inputs args) | throw (.reject, "unbound region result")
      let t ← Enclose.transfer s b.sizes tag values
      pure (children, [t])
    | none =>
      match blockTerminator? block with
      | some t =>
        if !b.jumps.isEmpty then
          pure (children.dropLast, [← Jump.bind b.jumps t])
        else if t.schema.mechanisms.placement.isTerminator then
          unless t.schema.successors.isEmpty do throw (.reject, s!"missing successors on {t.id}")
          pure (children.dropLast, [t])
        else pure (children, [])
      | none =>
        unless b.jumps.isEmpty do throw (.reject, s!"missing branch on {b.label}")
        pure ([], [])
  if let some op := implicitExit then
    unless endNode.head?.any (·.schema.fullName == op) do
      throw (.reject, s!"block {b.label} requires terminator {op}")
  if kind == .graphRegion then return { block with nodes := nodes ++ endNode }
  let caps := collectFreeCapturesNodes (args ++ nodes.flatMap nodeAllResults) nodes
  let ordered ← Inline.sequence (args ++ caps) nodes
  return { block with nodes := ordered ++ endNode }

#print axioms Jump.forward_sound

def fillBlocks (bs : List Body) (all : List IRNode) (inputs : List ValueId) (kind : RegionKind)
    (implicitExit : Option OpName) (tag : String) (args : List ValueId)
    (attach : IRNode → BuildResult IRNode) (outer : List ValueId := []) :
    BuildResult (List IRBlock) := do
  unless (bs.map Body.label).Nodup && (kind == .ssaCFG || bs.length ≤ 1) do
    throw (.reject, "each block needs a unique label and a graph allows at most one block")
  let groups := (bs.map fun b => b.arguments.length).splitLengths args
  (bs.zip groups).zipIdx.mapM fun ((b, vs), i) => do
    let children ← b.nodes.mapM fun key => do
      let some n := all.find? (·.id == key) | throw (.reject, s!"unknown child {key}")
      attach n
    b.fill all inputs kind implicitExit (tag ++ "_" ++ toString i)
      (if i == 0 then outer ++ vs else vs) children

def jumpWidths (bs : List Body) : BuildResult (List (NodeId × List (Nat × Nat))) := do
  let facts ← bs.mapM fun b => do
    if b.jumps.isEmpty then return []
    let some id := b.nodes.getLast? | throw (.reject, s!"no branch on {b.label}")
    let widths ← b.jumps.mapM fun j => do
      let some dst := bs.find? (·.label == j.target) | throw (.reject, s!"unknown block {j.target}")
      unless j.produced ≤ dst.arguments.length do throw (.reject, s!"invalid produced prefix on {id}")
      return (j.slot, dst.arguments.length - j.produced)
    return [(id, widths)]
  return facts.flatten

end Essence.Wiring
