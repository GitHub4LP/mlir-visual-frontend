module

public import Essence.Effects.Exposure
public import Essence.IR.Slots

/-! Effect declarations, alias information, speculation and their combination laws. -/

@[expose] public section

namespace Essence

abbrev Resource  := String

inductive EffectKind where
  | read | write | alloc | free
  deriving DecidableEq, Repr

inductive EffectTarget where
  | operandSlot (idx : Nat)
  | resultSlot  (idx : Nat)
  | val         (v : ValueId)
  | symRef      (path : List String)
  | global
  | supported (e : Exposure)
  | through (possible certain : List ValueId)
  deriving DecidableEq, Repr

def EffectTarget.isThrough : EffectTarget → Bool
  | .through .. => true
  | _ => false

structure EffectInstance where
  kind     : EffectKind
  resource : Resource := "DefaultResource"
  target   : EffectTarget := .global
  deriving DecidableEq, Repr

inductive EffectSet where
  | known   (effects : List EffectInstance)
  | unknown
  deriving DecidableEq, Repr

namespace EffectSet

def empty : EffectSet := .known []

def union : EffectSet → EffectSet → EffectSet
  | .unknown, _ => .unknown
  | _, .unknown => .unknown
  | .known a, .known b => .known (a ++ b.filter (fun x => !a.contains x))

def isEmpty : EffectSet → Bool
  | .known [] => true
  | _         => false

theorem union_unknown_left (e : EffectSet) : union .unknown e = .unknown := rfl

theorem union_unknown_right (e : EffectSet) : union e .unknown = .unknown := by
  cases e <;> rfl

theorem union_known_subset_left {a b : List EffectInstance} {x : EffectInstance}
    (hx : x ∈ a) :
    ∀ es, union (.known a) (.known b) = .known es → x ∈ es := by
  intro es h
  simp only [union, EffectSet.known.injEq] at h
  subst h
  exact List.mem_append_left _ hx

theorem union_known_subset_right {a b : List EffectInstance} {x : EffectInstance}
    (hx : x ∈ b) :
    ∀ es, union (.known a) (.known b) = .known es → x ∈ es := by
  intro es h
  simp only [union, EffectSet.known.injEq] at h
  subst h
  by_cases ha : x ∈ a
  · exact List.mem_append_left _ ha
  · apply List.mem_append_right
    simp only [List.mem_filter, Bool.not_eq_true']
    refine ⟨hx, ?_⟩
    cases hc : a.contains x
    · rfl
    · exfalso; exact ha (List.contains_iff_mem.mp hc)

end EffectSet

inductive Speculatability where
  | always
  | conditional
  | recursive
  | never
  deriving DecidableEq, Repr

namespace Speculatability

/-- Conservative meet over resolved speculatability (`always > conditional > never`). -/
def meet : Speculatability → Speculatability → Speculatability
  | .always, s          => s
  | s, .always          => s
  | .never, _           => .never
  | _, .never           => .never
  | .conditional, _     => .conditional
  | _, .conditional     => .conditional
  | .recursive, .recursive => .recursive

theorem meet_comm (a b : Speculatability) : meet a b = meet b a := by
  cases a <;> cases b <;> rfl

theorem meet_always_left (s : Speculatability) : meet .always s = s := by
  cases s <;> rfl

theorem meet_never_left (s : Speculatability) : meet .never s = .never := by
  cases s <;> rfl

theorem meet_eq_always_iff (a b : Speculatability) :
    meet a b = .always ↔ a = .always ∧ b = .always := by
  cases a <;> cases b <;> simp [meet]

end Speculatability

structure AliasingEdge where
  resultSlot  : Nat
  operandSlot : Nat
  deriving DecidableEq, Repr

/-- For a fixed partition, the ordinary slot relations can be specialized to
    individual values in operand and result order. -/
structure ElementBindings where
  operands : List Nat
  results : List Nat
  aliasing : List AliasingEdge
  forwarding : List AliasingEdge
  deriving DecidableEq, Repr

structure EffectMech where
  effects                : EffectSet := .unknown
  recursiveMemoryEffects : Bool := false
  aliasing               : List AliasingEdge := []
  /-- Single results bound directly to an input SSA value, a subset of aliasing. -/
  forwarding             : List AliasingEdge := []
  elements               : Option ElementBindings := none
  speculatability        : Speculatability := .never
  deriving DecidableEq, Repr

def EffectMech.isPure (e : EffectMech) : Bool :=
  e.effects.isEmpty && e.speculatability == .always

end Essence
