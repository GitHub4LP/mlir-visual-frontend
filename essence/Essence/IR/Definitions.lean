module

public import Essence.IR.Model

/-! Binders in the graph, in structural order. Each family has its own freshness condition. -/

@[expose] public section
namespace Essence

def nodeAllResults (n : IRNode) : List ValueId :=
  n.resultVals.flatten

structure Definitions where
  args : List ValueId → List String
  results : NodeId → List ValueId → List String

def Definitions.values : Definitions := ⟨id, fun _ vs => vs⟩
def Definitions.owners : Definitions := ⟨fun _ => [], fun n _ => [n]⟩

@[simp] theorem Definitions.value_args (xs) : values.args xs = xs := rfl
@[simp] theorem Definitions.value_results (n xs) : values.results n xs = xs := rfl

mutual
def regionAllDefined (r : IRRegion) (d : Definitions := .values) : List String :=
  blocksAllDefined r.blocks d
termination_by sizeOf r

def blocksAllDefined (bs : List IRBlock) (d : Definitions := .values) : List String :=
  match bs with
  | [] => []
  | ⟨_, args, nodes⟩ :: rest => d.args args ++ nodesAllDefined nodes d ++ blocksAllDefined rest d
termination_by sizeOf bs

def nodesAllDefined (ns : List IRNode) (d : Definitions := .values) : List String :=
  match ns with
  | [] => []
  | n :: rest =>
      have := n.sizeOf_regions_lt
      d.results n.id (nodeAllResults n) ++ regionsAllDefined n.regions d ++ nodesAllDefined rest d
termination_by sizeOf ns

def regionsAllDefined (rs : List IRRegion) (d : Definitions := .values) : List String :=
  match rs with
  | [] => []
  | r :: rest => regionAllDefined r d ++ regionsAllDefined rest d
termination_by sizeOf rs
end

theorem nodesAllDefined_append (a b : List IRNode) (d : Definitions := .values) :
    nodesAllDefined (a ++ b) d = nodesAllDefined a d ++ nodesAllDefined b d := by
  induction a <;> simp [nodesAllDefined, *, List.append_assoc]

theorem blocksAllDefined_append (a b : List IRBlock) (d : Definitions := .values) :
    blocksAllDefined (a ++ b) d = blocksAllDefined a d ++ blocksAllDefined b d := by
  induction a with
  | nil => simp [blocksAllDefined]
  | cons x => cases x; simp [blocksAllDefined, *, List.append_assoc]

end Essence
