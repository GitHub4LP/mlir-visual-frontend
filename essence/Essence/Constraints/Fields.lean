module

public import Essence.Constraints.Projection

/-! Dispatch by declared constructor. Missing fields on a known constructor
    do not fall through to the identity branch. -/

@[expose] public section

namespace Essence.TermProjection

structure Field where
  dialect : DialectName
  name : CtorName
  before : List TermConstraint
  after : List TermConstraint

def Field.project (f : Field) : TermProjection :=
  field f.dialect f.name f.before f.after

def Field.head (f : Field) := (f.dialect, f.name)

def fieldsOrSelf (fields : List Field) : TermProjection :=
  alternatives (self.restrict (.outside (fields.map Field.head)) :: fields.map Field.project)

theorem fieldsOrSelf_iff (fields : List Field) (ρ : Env) (t u : Term) :
    (fieldsOrSelf fields).reads ρ t u ↔
      (t.outside (fields.map Field.head) ∧ t = u) ∨ ∃ f ∈ fields, f.project.reads ρ t u := by
  simp [fieldsOrSelf, alternatives, restrict, self, satTermC, TermTest.eval, TermConstraint.outside]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨_, ⟨f, hf, rfl⟩, read⟩
    exact ⟨f, hf, read⟩
  · rintro ⟨f, hf, read⟩
    exact ⟨_, ⟨f, hf, rfl⟩, read⟩

theorem fieldsOrSelf_default {fields : List Field} {ρ : Env} {t u : Term}
    (h : t.outside (fields.map Field.head)) :
    (fieldsOrSelf fields).reads ρ t u ↔ t = u := by
  rw [fieldsOrSelf_iff]
  constructor
  · rintro (⟨_, eq⟩ | ⟨f, hf, xs, ys, rfl, _⟩)
    · exact eq
    · have mem : (f.dialect, f.name) ∈ fields.map Field.head :=
        List.mem_map_of_mem (f := Field.head) hf
      simp [TermHead.pack, Term.outside, mem] at h
  · exact fun eq => Or.inl ⟨h, eq⟩

#print axioms fieldsOrSelf_iff
#print axioms fieldsOrSelf_default

end Essence.TermProjection
