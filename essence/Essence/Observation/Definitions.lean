module

public import Essence.Observation.Outputs
public import Essence.Constraints.TypeSource
public import Essence.IR.Model
public import Essence.Composition.Dependency
import Mathlib.Data.List.Nodup

/-! One binding per result position. The resolver sees the actual instance,
    including properties and group boundaries. -/

@[expose] public section
namespace Essence.Observation

open FirstOrder

abbrev Parameter := TypeSource
abbrev Input (n : Nat) := Fin n ⊕ Parameter
abbrev Bindings (A : Type) := IRNode → Parameter → A

abbrev Resolver (L : Language) := (n : IRNode) →
  Option (Outputs L (Input n.operandVals.flatten.length) (Fin n.resultVals.flatten.length))

namespace Wiring

structure Result where
  node : IRNode
  index : Fin node.resultVals.flatten.length

def Result.key (r : Result) := r.node.resultVals.flatten.get r.index

def Result.provider (r : Result) : Symbol :=
  let n := r.node
  ⟨n.schema.dialect, n.schema.name, n.operandVals.map List.length,
    n.resultVals.map List.length, r.index.val⟩

def results (ns : List IRNode) : List Result :=
  ns.flatMap fun n => List.ofFn fun i => ⟨n, i⟩

def locate (rs : List Result) (v : ValueId) := rs.find? (·.key == v)

theorem owner {ns : List IRNode} {v : ValueId} {r : Result}
    (h : locate (results ns) v = some r) : r.node ∈ ns ∧ r.key = v := by
  have mem := List.mem_of_find?_eq_some h
  simp only [results, List.mem_flatMap, List.mem_ofFn] at mem
  obtain ⟨n, hn, i, rfl⟩ := mem
  have eq := List.find?_some h
  exact ⟨hn, beq_iff_eq.mp eq⟩

theorem locate_perm {rs ss : List Result} (p : rs.Perm ss) (nd : (rs.map Result.key).Nodup) :
    locate rs = locate ss := by
  funext v
  apply Option.ext
  intro r
  have characterize (xs : List Result) (unique : (xs.map Result.key).Nodup) :
      locate xs v = some r ↔ r ∈ xs ∧ r.key = v := by
    constructor
    · intro h
      have eq := List.find?_some h
      exact ⟨List.mem_of_find?_eq_some h, beq_iff_eq.mp eq⟩
    · rintro ⟨hr, eq⟩
      unfold locate
      cases h : xs.find? _ with
      | none => exact (List.find?_eq_none.mp h r hr (beq_iff_eq.mpr eq)).elim
      | some x =>
        have same := List.find?_some h
        exact congrArg some (List.inj_on_of_nodup_map unique (List.mem_of_find?_eq_some h) hr
          ((beq_iff_eq.mp same).trans eq.symm))
  rw [characterize rs nd, characterize ss ((p.map _).nodup_iff.mp nd), p.mem_iff]

variable {L : Language}

/-- Check the entire inventory independently of which results are read.
    Dominance and control flow belong to the region's formation rules. -/
def Valid (r : Resolver L) (ns : List IRNode) (ins outs : List ValueId) : Prop :=
  let ids := ins ++ (results ns).map Result.key
  ids.Nodup ∧ outs ⊆ ids ∧ ∀ n ∈ ns, (r n).isSome ∧ n.operandVals.flatten ⊆ ids

instance (r : Resolver L) (ns ins outs) : Decidable (Valid r ns ins outs) := by
  unfold Valid
  dsimp only
  infer_instance

theorem valid_perm (r : Resolver L) {ns ms : List IRNode} (p : ns.Perm ms) (ins outs : List ValueId) :
    Valid r ns ins outs ↔ Valid r ms ins outs := by
  have eq : (results ns).Perm (results ms) := p.flatMap (fun _ _ => .refl _)
  have ids := (eq.map Result.key).append_left ins
  simp only [Valid, List.subset_def, ids.nodup_iff, ids.mem_iff, p.mem_iff]

#print axioms owner
#print axioms locate_perm
#print axioms valid_perm

end Wiring
end Essence.Observation
