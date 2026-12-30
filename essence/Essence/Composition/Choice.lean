module

public import Essence.Composition.Joint
public import Mathlib.Order.Hom.Basic

/-! Guarantees when each stage commits before the next stage solves its constraints. -/

@[expose] public section

namespace Essence.Composition

/-- A certified input admits an accepted witness. Some feasible inputs can
lose certification because an earlier choice may block a later stage. -/
@[ext (flat := false)] structure Choice (X Y : Type*) extends Joint X Y where
  certified : Set X
  feasible : certified ⊆ accepted.dom

variable {W X Y Z : Type*}

/-- Commit once, after solving all the constraints in this fragment together. -/
def Joint.commit (f : Joint X Y) : Choice X Y :=
  ⟨f, f.accepted.dom, Set.Subset.rfl⟩

namespace Choice

/-- Inputs guaranteed to meet a postcondition for every non-rejected choice. -/
def requires (f : Choice X Y) (q : Set Y) : Set X :=
  f.certified ∩ f.possible.core q

def precondition (f : Choice X Y) : Set Y →o Set X :=
  ⟨f.requires, monotone_const.inf SetRel.core_mono⟩

theorem requires_mono (f : Choice X Y) : Monotone f.requires :=
  f.precondition.monotone

def comp (f : Choice X Y) (g : Choice Y Z) : Choice X Z where
  toJoint := f.toJoint.comp g.toJoint
  certified := f.requires g.certified
  feasible := by
    rintro x ⟨hx, ok⟩
    obtain ⟨y, hy⟩ := f.feasible hx
    obtain ⟨z, hz⟩ := g.feasible (ok (f.sound hy))
    exact ⟨z, y, hy, hz⟩

theorem requires_comp (f : Choice X Y) (g : Choice Y Z) (q : Set Z) :
    (f.comp g).requires q = f.requires (g.requires q) := by
  simp only [requires, comp, Joint.comp, SetRel.core_comp, SetRel.core_inter, Set.inter_assoc]

theorem precondition_comp (f : Choice X Y) (g : Choice Y Z) :
    (f.comp g).precondition = f.precondition.comp g.precondition :=
  DFunLike.ext _ _ (requires_comp f g)

theorem comp_assoc (f : Choice W X) (g : Choice X Y) (h : Choice Y Z) :
    (f.comp g).comp h = f.comp (g.comp h) := by
  exact Choice.ext (Joint.comp_assoc ..) (requires_comp f g h.certified)

def identity : Choice X X := Joint.identity.commit

private theorem identity_dom : (SetRel.id : SetRel X X).dom = Set.univ :=
  Set.eq_univ_of_forall fun x => ⟨x, rfl⟩

@[simp] theorem identity_comp (f : Choice X Y) : identity.comp f = f := by
  apply Choice.ext (Joint.identity_comp _)
  simp [comp, requires, identity, Joint.commit, Joint.identity, identity_dom]

@[simp] theorem comp_identity (f : Choice X Y) : f.comp identity = f := by
  apply Choice.ext (Joint.comp_identity _)
  simp [comp, requires, identity, Joint.commit, Joint.identity, identity_dom]

/-- Preservation of every output guarantee under independent commitment. -/
def Preserves (old new : Choice X Y) : Prop :=
  old.precondition ≤ new.precondition

theorem preserves_iff (f g : Choice X Y) :
    f.Preserves g ↔ f.certified ⊆ g.certified ∧
      ∀ x ∈ f.certified, ∀ y, (x, y) ∈ g.possible → (x, y) ∈ f.possible := by
  constructor
  · intro h
    have test (x) (hx : x ∈ f.certified) : x ∈ g.requires {y | (x, y) ∈ f.possible} :=
      h _ (show x ∈ f.requires {y | (x, y) ∈ f.possible} from ⟨hx, fun _ hy => hy⟩)
    exact ⟨fun x hx => (test x hx).1, fun x hx _ hy => (test x hx).2 hy⟩
  · rintro ⟨domain, outputs⟩ q x ⟨hx, ok⟩
    exact ⟨domain hx, fun y hy => ok (outputs x hx y hy)⟩

theorem Preserves.comp {f f' : Choice X Y} {g g' : Choice Y Z}
    (hf : f.Preserves f') (hg : g.Preserves g') :
    (f.comp g).Preserves (f'.comp g') := by
  rw [Preserves, precondition_comp, precondition_comp]
  exact OrderHom.comp_mono hf hg

end Choice

universe u

/-- Committing before *any* jointly solved consumer is lossless exactly when an
accepted output rules out every different possible output on the same input. -/
theorem Joint.commit_comp_iff (f : Joint X Y) :
    (∀ (Z : Type u) (g : Joint Y Z), f.commit.comp g.commit = (f.comp g).commit) ↔
    ∀ x y z, (x, y) ∈ f.accepted → (x, z) ∈ f.possible → y = z := by
  constructor
  · intro h x y z hy hz
    let test : SetRel Y PUnit.{u+1} := {(v, _) | y = v}
    let g : Joint Y PUnit.{u+1} := ⟨test, test, Set.Subset.rfl⟩
    have ok : x ∈ (f.commit.comp g.commit).certified := by
      rw [h _ g]
      exact ⟨PUnit.unit, y, hy, rfl⟩
    obtain ⟨_, eq⟩ := ok.2 hz
    exact eq
  · intro unique Z g
    refine Choice.ext rfl ?_
    refine Set.Subset.antisymm (f.commit.comp g.commit).feasible ?_
    rintro x ⟨w, y, hy, hw⟩
    refine ⟨⟨y, hy⟩, ?_⟩
    intro z hz
    rw [← unique x y z hy hz]
    exact ⟨w, hw⟩

end Essence.Composition
