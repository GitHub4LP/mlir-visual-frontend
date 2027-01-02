module

public import Essence.Constraints.Boundary
public import Essence.Constraints.GroupBinding
public import Essence.IR.Names
import Std.Data.String.ToNat
import Essence.Term.Append

/-! Fix any subfamily of a boundary in one assignment. A repeated public
    name still has one value. Every group includes its length. -/

@[expose] public section
namespace Essence

structure Assignment where
  terms : List (VarId × Term) := []
  ranges : List (VarId × List Term) := []
  deriving Repr

namespace Assignment

def Holds (a : Assignment) (ρ : Env) :=
  (∀ p ∈ a.terms, ρ.tVal p.1 = p.2) ∧ ∀ p ∈ a.ranges, ρ.rVal p.1 = p.2

/-- Separate the original variables from the new indexed cells. -/
def original := nsVar "contract"
def cell (r : VarId) (i : Nat) := nsVar "cell" (nsVar (Nat.repr i) r)

def row (r : VarId) (ts : List Term) :=
  PositionBinding.bindGroup (original r) (ts.zipIdx.map fun x => cell r x.2) ++
    ts.zipIdx.map fun (t, i) => Constraint.termSat (cell r i) (.eqConst t)

def constraints (a : Assignment) : List Constraint :=
  (a.terms.map fun (v, t) => Constraint.termSat (original v) (.eqConst t)) ++
    a.ranges.flatMap fun (r, ts) => row r ts

def restrict (a : Assignment) (f : Formula) :=
  (f.mapVars original).append ⟨a.constraints, []⟩

theorem row_iff (ρ : Env) (r : VarId) (ts : List Term) :
    satCore ρ (row r ts) ↔ ρ.rVal (original r) = ts ∧
      ∀ x ∈ ts.zipIdx, ρ.tVal (cell r x.2) = x.1 := by
  rw [row, satCore_append, PositionBinding.bindGroup_iff, List.map_map]
  simp only [satCore, List.forall_mem_map, Prod.forall, satConstraint, satTermC]
  apply and_congr_left
  intro bound
  have eq : ts.zipIdx.map (fun x => ρ.tVal (cell r x.2)) = ts :=
    (List.map_congr_left (g := Prod.fst) (fun x hx => bound x.1 x.2 hx)).trans (List.zipIdx_map_fst ..)
  simp only [Function.comp_def, eq]

theorem constraints_iff (a : Assignment) (ρ : Env) :
    satCore ρ a.constraints ↔ a.Holds (ρ.pull original) ∧
      ∀ p ∈ a.ranges, ∀ x ∈ p.2.zipIdx, ρ.tVal (cell p.1 x.2) = x.1 := by
  have groups : satCore ρ (a.ranges.flatMap fun p => row p.1 p.2) ↔
      ∀ p ∈ a.ranges, satCore ρ (row p.1 p.2) := by
    simp only [satCore, List.forall_mem_flatMap]
  rw [constraints, satCore_append, groups]
  simp only [row_iff, forall_and, Holds, and_assoc]
  simp only [Env.pull, Function.comp_def, satCore, List.forall_mem_map, Prod.forall, satConstraint, satTermC]

def strip : VarId → VarId
  | .occurrence _ x => x
  | x => x

/-- The cells are determined by the existing range assignment. -/
def extend (ρ : Env) : Env :=
  { ρ.pull strip with tVal := fun v => match v with
      | .occurrence "cell" (.occurrence key r) =>
        ((key.toNat?).bind fun i => (ρ.rVal r)[i]?).getD Term.unitAttr
      | .occurrence _ r => ρ.tVal r
      | x => ρ.tVal x }

theorem pull_extend (ρ : Env) : (extend ρ).pull original = ρ := by
  cases ρ
  rfl

theorem extend_holds {a : Assignment} {ρ} (ok : a.Holds ρ) :
    satCore (extend ρ) a.constraints := by
  rw [constraints_iff, pull_extend]
  refine ⟨ok, ?_⟩
  rintro ⟨r, ts⟩ mem ⟨t, i⟩ pos
  have eq : ρ.rVal r = ts := ok.2 _ mem
  have idx : ts[i]? = some t := List.mem_zipIdx_iff_getElem?.mp pos
  simp [extend, cell, nsVar, Nat.toNat?_repr, eq, idx]

theorem restrict_core (a : Assignment) (f : Formula) (ρ : Env) :
    satCore ρ (a.restrict f).core ↔ satCore (ρ.pull original) f.core ∧ satCore ρ a.constraints := by
  simp only [restrict, Formula.append, satCore_append, Formula.satCore_mapVars]

theorem restrict_accepts (a : Assignment) (f : Formula) (ρ : Env) (o : ExtOracle) :
    (a.restrict f).Accepts o ρ ↔ f.Accepts o (ρ.pull original) ∧ satCore ρ a.constraints := by
  simp only [restrict, Formula.append_accepts_iff, (Formula.mapVars_spec ..).1,
    show ∀ cs, Formula.Accepts o ρ ⟨cs, []⟩ ↔ satCore ρ cs by
      intro cs; simp [Formula.Accepts, evalOpaques]]

#print axioms constraints_iff
#print axioms pull_extend
#print axioms extend_holds
#print axioms restrict_accepts

end Assignment
end Essence
