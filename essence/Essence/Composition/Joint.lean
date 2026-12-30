module

public import Mathlib.Basic.Rel

/-! Static boundary tuples at a fixed interpretation of the declarations. -/

@[expose] public section

namespace Essence.Composition

/-- The gap between possible and accepted pairs records undecided assignments. -/
@[ext] structure Joint (X Y : Type*) where
  accepted : SetRel X Y
  possible : SetRel X Y
  sound : accepted ⊆ possible

namespace Joint

variable {W X Y Z : Type*}

def identity : Joint X X := ⟨.id, .id, Set.Subset.rfl⟩

/-- Both sides must witness the same complete intermediate tuple. -/
def comp (f : Joint X Y) (g : Joint Y Z) : Joint X Z :=
  ⟨f.accepted.comp g.accepted, f.possible.comp g.possible,
   SetRel.comp_subset_comp f.sound g.sound⟩

theorem comp_assoc (f : Joint W X) (g : Joint X Y) (h : Joint Y Z) :
    (f.comp g).comp h = f.comp (g.comp h) := by
  apply Joint.ext <;> exact SetRel.comp_assoc ..

@[simp] theorem identity_comp (f : Joint X Y) : identity.comp f = f := by
  apply Joint.ext <;> exact SetRel.id_comp _

@[simp] theorem comp_identity (f : Joint X Y) : f.comp identity = f := by
  apply Joint.ext <;> exact SetRel.comp_id _

/-- Callers may fix both boundaries. A replacement must retain every allowed pair. -/
def Preserves (old new : Joint X Y) : Prop :=
  old.accepted ⊆ new.accepted ∧ old.possible ⊆ new.possible

theorem Preserves.comp {f f' : Joint X Y} {g g' : Joint Y Z}
    (hf : f.Preserves f') (hg : g.Preserves g') :
    (f.comp g).Preserves (f'.comp g') :=
  ⟨SetRel.comp_subset_comp hf.1 hg.1, SetRel.comp_subset_comp hf.2 hg.2⟩

end Joint

end Essence.Composition
