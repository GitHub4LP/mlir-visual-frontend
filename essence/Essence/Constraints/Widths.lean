module

public import Essence.Constraints.Boundary
public import Essence.Constraints.Lengths
public import Essence.IR.Layout
import all Essence.Term

/-! Present the same width relation before any SSA values are supplied. -/

@[expose] public section
namespace Essence.PortLayout

def sizes (ps : List PortSlot) (ρ : Env) := ps.map fun p => (ρ.rVal p.rangeVar).length

def dynamic (ps : List PortSlot) :=
  ps.filterMap fun p => if p.variadicity == .single then none else some p.rangeVar

def bounds (name : VarId → IntExpr) (p : PortSlot) : List Constraint :=
  match p.variadicity with
  | .single => [.rangeLenEq p.rangeVar (.const 1)]
  | .optional =>
    let n := name p.rangeVar
    [.rangeLenEq p.rangeVar n, .intRel .le n (.const 1)]
  | .variadic => []

def tied (name : VarId → IntExpr) (equal : Bool) (rs : List VarId) : List Constraint :=
  match equal, rs with
  | true, r :: x :: xs => (r :: x :: xs).map fun s => .rangeLenEq s (name r)
  | _, _ => []

def laws (name : VarId → IntExpr) (ps : List PortSlot) (equal : Bool) :=
  ps.flatMap (bounds name) ++ tied name equal (dynamic ps)

theorem variable_sizes (ps : List PortSlot) (ρ : Env) :
    variableSizes (ps.map (·.variadicity)) (sizes ps ρ) =
      (dynamic ps).map (fun r => (ρ.rVal r).length) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    cases hp : p.variadicity <;> simp [variableSizes, sizes, dynamic, hp] at ih ⊢ <;> exact ih

theorem fits_iff (ps : List PortSlot) (ρ : Env) :
    fits (ps.map (·.variadicity)) (sizes ps ρ) ↔
      ∀ p ∈ ps, p.variadicity.validCount (ρ.rVal p.rangeVar).length := by
  induction ps with
  | nil => simp [fits, sizes]
  | cons p ps ih => simp [fits, sizes] at ih ⊢; exact fun _ => ih

variable {ρ : Env} {name : VarId → IntExpr} {ps : List PortSlot} {equal : Bool}

theorem laws_sound (h : satCore ρ (laws name ps equal)) :
    (PortLayout.mk (ps.map (·.variadicity)) equal).accepts (sizes ps ρ) := by
  rw [laws, satCore_append] at h
  simp only [satCore, List.forall_mem_flatMap] at h
  rw [accepts, Bool.and_eq_true, fits_iff, variable_sizes]
  constructor
  · intro p hp
    have ok := h.1 p hp
    cases k : p.variadicity <;>
      simp [bounds, k, PortVariadicity.validCount, satConstraint, IntExpr.eval, IntCmp.eval] at ok ⊢ <;> omega
  · have links := h.2
    cases equal <;> simp [tied] at links ⊢
    generalize dynamic ps = rs at links ⊢
    cases rs with
    | nil => rfl
    | cons r rs =>
      cases rs with
      | nil => simp [uniform]
      | cons x xs =>
        simp [uniform, satConstraint] at links ⊢
        grind

theorem laws_of_sizes (size : ∀ r, (name r).eval ρ.iVal = (ρ.rVal r).length)
    (valid : (PortLayout.mk (ps.map (·.variadicity)) equal).accepts (sizes ps ρ)) :
    satCore ρ (laws name ps equal) := by
  rw [accepts, Bool.and_eq_true, fits_iff, variable_sizes] at valid
  rw [laws, satCore_append]
  constructor
  · simp only [satCore, List.forall_mem_flatMap]
    intro p hp
    have ok := valid.1 p hp
    cases k : p.variadicity <;>
      simp [bounds, k, PortVariadicity.validCount, satConstraint, IntExpr.eval, IntCmp.eval, size] at ok ⊢ <;> omega
  · have links := valid.2
    cases equal <;> simp [tied, satCore] at links ⊢
    generalize dynamic ps = rs at links ⊢
    cases rs with
    | nil => simp
    | cons r rs =>
      cases rs with
      | nil => simp
      | cons x xs =>
        simp [uniform, satConstraint, size] at links ⊢
        grind

#print axioms laws_sound
#print axioms laws_of_sizes

end Essence.PortLayout

namespace Essence.OpSchema
open PortLayout

def keptInts (s : OpSchema) :=
  s.formula.support.iVars ++ (SymbolUseSpec.support s.mechanisms.symbol.symbolUses).iVars

/-- Reuse a declared size expression. Supply a private integer only if
    a bound or an alignment reads a length that has no name yet. -/
def width (s : OpSchema) (r : VarId) :=
  (rangeLength? s.formula.core r).getD (.var (Selection.sizeName s.keptInts r))

def withWidths (s : OpSchema) : OpSchema :=
  let add := laws s.width s.operands s.inputLayout.equal ++ laws s.width s.results s.outputLayout.equal
  { s with formula.core := s.formula.core ++ dedupAdd s.formula.core add }

def sized (s : OpSchema) (ρ : Env) :=
  s.inputLayout.accepts (sizes s.operands ρ) ∧ s.outputLayout.accepts (sizes s.results ρ)

theorem withWidths_sound (s : OpSchema) (ρ : Env) (h : satCore ρ s.withWidths.formula.core) :
    satCore ρ s.formula.core ∧ s.sized ρ := by
  rw [withWidths, satCore_dedupAdd, satCore_append] at h
  exact ⟨h.1, laws_sound h.2.1, laws_sound h.2.2⟩

#print axioms withWidths_sound

end Essence.OpSchema
