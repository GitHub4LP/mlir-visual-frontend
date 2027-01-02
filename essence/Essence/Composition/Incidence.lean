module

public import Essence.Composition.Shape
public import Essence.Term.Partition
public import Essence.IR.BoundaryTypes

/-! A graph is determined by the origin of every operand occurrence and
    an ordered selection of exposed results. Input fibers group all uses
    of one external value. They do not identify the types of those uses. -/

@[expose] public section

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

/-- An output is a read, not another definition. The public inputs and
    the current block arguments may coincide at the outer entry. -/
inductive Provider where
  | result (port : Endpoint)
  | input (index : Nat)
  | argument (index : Nat)

def Provider.port? : Provider → Option Endpoint
  | .result e => some e
  | _ => none

def Provider.read (ns : List IRNode) (inputs args : List ValueId) : Provider → Option ValueId
  | .result e => e.read ns IRNode.resultVals
  | .input i => inputs[i]?
  | .argument i => args[i]?

theorem Provider.identity (ns args) (vs : List ValueId) :
    (List.range vs.length).mapM (fun i => Provider.read ns vs args (.input i)) = some vs := by
  exact Rows.select_all vs

structure Incidence where
  inputs : List (List Endpoint)
  links : List Link
  outputs : List Provider

namespace Incidence

def free (ns : List Sized) (ls : List Link) :=
  (ns.flatMap (·.operands.flatten)).filter fun e => !ls.any (·.2 == e)

def make (ns : List Sized) (ls : List Link) (inputs : Option (List (List Endpoint)))
    (outputs : List Provider) : Incidence :=
  ⟨inputs.getD ((free ns ls).map (fun e => [e])), ls.eraseDups, outputs⟩

def valid (p : Incidence) (ns : List Sized) : Bool :=
  let uses := ns.flatMap (·.operands.flatten)
  let results := ns.flatMap (·.results.flatten)
  (p.inputs.flatten ++ p.links.map Prod.snd).isPerm uses &&
    (p.outputs.filterMap Provider.port? ++ p.links.map Prod.fst).all results.contains

theorem valid_iff (p : Incidence) (ns : List Sized) :
    p.valid ns ↔
      (p.inputs.flatten ++ p.links.map Prod.snd).Perm (ns.flatMap (·.operands.flatten)) ∧
      ∀ e ∈ p.outputs.filterMap Provider.port? ++ p.links.map Prod.fst, e ∈ ns.flatMap (·.results.flatten) := by
  simp only [valid, Bool.and_eq_true, List.all_eq_true, List.isPerm_iff, List.contains_iff_mem]

/-- Check positions in the actual emitted graph. Repeated output reads
    remain repeated even when they refer to one internal definition. -/
def checkAt (p : Incidence) (ns : List IRNode) (inputs args results : List ValueId) : Bool :=
  p.inputs.length == args.length &&
    (p.inputs.zip args).all (fun (es, v) => es.all (·.read ns IRNode.operandVals == some v)) &&
    p.links.all (fun (s, d) => (s.read ns IRNode.resultVals).any fun v =>
      d.read ns IRNode.operandVals == some v) &&
    p.outputs.mapM (Provider.read ns inputs inputs) == some results

def check (p : Incidence) (g : CompositeDef) :=
  p.checkAt (g.body.blocks.flatMap IRBlock.nodes) g.boundary.entryValues
    g.boundary.entryValues g.boundary.resultValues

theorem check_iff (p : Incidence) (ns inputs args results) :
    p.checkAt ns inputs args results ↔
      p.inputs.length = args.length ∧
      (∀ x ∈ p.inputs.zip args, ∀ e ∈ x.1, e.read ns IRNode.operandVals = some x.2) ∧
      (∀ l ∈ p.links, ∃ v, l.1.read ns IRNode.resultVals = some v ∧
        l.2.read ns IRNode.operandVals = some v) ∧
      List.Forall₂ (fun e v => Provider.read ns inputs inputs e = some v)
        p.outputs results := by
  simp only [checkAt, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, and_assoc,
    List.mapM_eq_some_iff_forall₂, Option.any_eq_true]

#print axioms valid_iff
#print axioms check_iff

end Incidence
#print axioms grid_shape
#print axioms Provider.identity

end Essence.Wiring
