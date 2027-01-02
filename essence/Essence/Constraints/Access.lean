module

public import Essence.Constraints.Selection
public import Essence.Constraints.Boundary
import all Essence.Term

/-! Requirements on the origin and uses of selected types. Permissions
    remove a participation restriction, never an ordinary type predicate. -/

@[expose] public section
namespace Essence

namespace ValueAccess

def excluded (a : ValueAccess) := TermConstraint.outside [a.head]

def restrictions (a : ValueAccess) (s : OpSchema) : List BindingRef :=
  let slots := fun ps : List PortSlot => ps.map fun p => (Selection.port p).ref
  let users := if a.consumes && !s.mechanisms.placement.returnLike then [] else slots s.operands
  let results := if a.produces && !s.mechanisms.algebraic.constantLike then [] else slots s.results
  let entries := if a.produces then [] else s.regions.map fun r => BindingRef.range r.entryArgRange
  let transfers := s.successors.map fun j => BindingRef.range j.argRange
  users ++ results ++ entries ++ transfers

def select : BindingRef → Selection
  | .term v => .term v .self
  | .range r => .range r .self

def requirements (a : ValueAccess) (s : OpSchema) :=
  (a.restrictions s).map fun q => (select q).check a.excluded

theorem requirements_iff (a : ValueAccess) (s : OpSchema) (ρ : Env) :
    satCore ρ (a.requirements s) ↔
      ∀ q ∈ a.restrictions s, ∀ t ∈ q.values ρ.tVal ρ.rVal, t.outside [a.head] := by
  simp only [requirements, satCore, List.forall_mem_map, Selection.check_iff]
  apply forall_congr' fun q => forall_congr' fun _ => ?_
  cases q <;> simp [select, Selection.values, BindingRef.values, Selection.view, TermProjection.self,
    excluded, TermConstraint.outside, satTermC, TermTest.eval]

end ValueAccess

def OpSchema.withAccess (s : OpSchema) :=
  let extra := s.valueAccess.flatMap (·.requirements s)
  { s with formula.core := s.formula.core ++ dedupAdd s.formula.core extra }

theorem OpSchema.withAccess_iff (s : OpSchema) (ρ : Env) :
    satCore ρ s.withAccess.formula.core ↔
      satCore ρ s.formula.core ∧ ∀ a ∈ s.valueAccess,
        ∀ q ∈ a.restrictions s, ∀ t ∈ q.values ρ.tVal ρ.rVal, t.outside [a.head] := by
  rw [withAccess, satCore_dedupAdd]
  simp only [← ValueAccess.requirements_iff, satCore, List.forall_mem_flatMap]

#print axioms OpSchema.withAccess_iff

end Essence
