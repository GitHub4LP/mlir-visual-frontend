import Essence.Composition.Shape

/-! A graph is determined by the origin of every operand occurrence and
    an ordered selection of exposed results. Input fibers group all uses
    of one external value. They do not identify the types of those uses. -/

namespace Essence.Wiring

def grid (id : NodeId) (sizes : List Nat) : List (List Endpoint) :=
  sizes.zipIdx.map fun (n, j) => (List.range n).map fun i => ⟨id, j, i⟩

theorem grid_shape (id : NodeId) (sizes : List Nat) :
    (grid id sizes).map List.length = sizes := by
  simp [grid, Function.comp_def]

def Sized.operands (n : Sized) := grid n.node.id n.shape.1
def Sized.results (n : Sized) := grid n.node.id n.shape.2

def Endpoint.read (e : Endpoint) (ns : List IRNode) (side : IRNode → List (List ValueId)) :
    Option ValueId := do
  let n ← ns.find? (·.id == e.node)
  let vs ← (side n)[e.slot]?
  vs[e.member]?

structure Incidence where
  inputs : List (List Endpoint)
  links : List Link
  outputs : List Endpoint

namespace Incidence

def free (ns : List Sized) (ls : List Link) :=
  (ns.flatMap (·.operands.flatten)).filter fun e => !ls.any (·.2 == e)

def make (ns : List Sized) (ls : List Link) (inputs : Option (List (List Endpoint)))
    (outputs : List Endpoint) : Incidence :=
  ⟨inputs.getD ((free ns ls).map (fun e => [e])), ls.eraseDups, outputs⟩

def valid (p : Incidence) (ns : List Sized) : Bool :=
  let uses := ns.flatMap (·.operands.flatten)
  let results := ns.flatMap (·.results.flatten)
  p.inputs.all (!·.isEmpty) && (p.inputs.flatten ++ p.links.map Prod.snd).isPerm uses &&
    (p.outputs ++ p.links.map Prod.fst).all results.contains

theorem valid_iff (p : Incidence) (ns : List Sized) :
    p.valid ns ↔ (∀ xs ∈ p.inputs, xs ≠ []) ∧
      (p.inputs.flatten ++ p.links.map Prod.snd).Perm (ns.flatMap (·.operands.flatten)) ∧
      ∀ e ∈ p.outputs ++ p.links.map Prod.fst, e ∈ ns.flatMap (·.results.flatten) := by
  simp only [valid, Bool.and_eq_true, List.all_eq_true, List.isPerm_iff, List.contains_iff_mem,
    Bool.not_eq_true', and_assoc]
  simp

/-- Check positions in the actual emitted graph. Repeated output reads
    remain repeated even when they refer to one internal definition. -/
def check (p : Incidence) (g : CompositeDef) : Bool :=
  let ns := g.body.blocks.flatMap IRBlock.nodes
  let args := g.boundary.operands.flatMap Prod.snd
  let results := g.boundary.results.flatMap Prod.snd
  p.inputs.length == args.length &&
    (p.inputs.zip args).all (fun (es, v) => es.all (·.read ns IRNode.operandVals == some v)) &&
    p.links.all (fun (s, d) => (s.read ns IRNode.resultVals).any fun v =>
      d.read ns IRNode.operandVals == some v) &&
    p.outputs.mapM (·.read ns IRNode.resultVals) == some results

theorem check_iff (p : Incidence) (g : CompositeDef) :
    let ns := g.body.blocks.flatMap IRBlock.nodes
    let args := g.boundary.operands.flatMap Prod.snd
    p.check g ↔
      p.inputs.length = args.length ∧
      (∀ x ∈ p.inputs.zip args, ∀ e ∈ x.1, e.read ns IRNode.operandVals = some x.2) ∧
      (∀ l ∈ p.links, ∃ v, l.1.read ns IRNode.resultVals = some v ∧
        l.2.read ns IRNode.operandVals = some v) ∧
      List.Forall₂ (fun e v => e.read ns IRNode.resultVals = some v)
        p.outputs (g.boundary.results.flatMap Prod.snd) := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, and_assoc,
    List.mapM_eq_some_iff_forall₂, Option.any_eq_true]

#print axioms valid_iff
#print axioms check_iff

end Incidence
#print axioms grid_shape

end Essence.Wiring
