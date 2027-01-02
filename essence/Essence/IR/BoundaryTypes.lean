module

public import Essence.IR.Names
public import Essence.Constraints.Fixed
public import Essence.IR.Model

/-! Evidence is a partial assignment to positions. The current providers
    of those positions can change when an SSA use is redirected. -/

@[expose] public section
namespace Essence

def PortRef.read? (p : PortRef) (ins outs : List α) : Option α :=
  (match p.side with | .input => ins | .output => outs)[p.index]?

def TypePin.binding (a : TypePin) (ins outs : List ValueId) :=
  a.2.fixed?.bind fun t => (a.1.read? ins outs).map (·, t)

def TypePin.constraint (a : TypePin) (ins outs : List ValueId) : Constraint :=
  match a.1.read? ins outs with
  | some v => .termSat (valTVar v) a.2
  | none => .intRel .eq (.const 0) (.const 1)

theorem TypePin.constraint_iff (a : TypePin) (ins outs : List ValueId) (ρ : Env) :
    satConstraint ρ (a.constraint ins outs) ↔
      ∃ v, a.1.read? ins outs = some v ∧ satTermC ρ (ρ.tVal (valTVar v)) a.2 := by
  cases h : a.1.read? ins outs <;> simp [constraint, h, satConstraint, IntExpr.eval, IntCmp.eval]

theorem TypePin.redirect (a : TypePin) (ins outs : List ValueId) (ρ : Env) (f : ValueId → ValueId)
    (keep : ∀ v, ρ.tVal (valTVar (f v)) = ρ.tVal (valTVar v)) :
    satConstraint ρ (a.constraint ins (outs.map f)) = satConstraint ρ (a.constraint ins outs) := by
  cases a with
  | mk p t =>
    cases p with
    | mk side i =>
      cases side with
      | input => rfl
      | output => cases h : outs[i]? <;> simp [constraint_iff, PortRef.read?, h, keep]

namespace CompositeBoundary

def entryValues (b : CompositeBoundary) := b.operands.flatMap Prod.snd
def resultValues (b : CompositeBoundary) := b.results.flatMap Prod.snd

/-- Compatibility with named input evidence. Repeated reads of the same
    input refer to the same SSA definition. -/
def nameInputs (vs : List ValueId) (ts : List (ValueId × Term)) : List TypePin :=
  ts.filterMap fun (v, t) =>
    if vs.contains v then some (⟨.input, vs.idxOf v⟩, .eqConst t) else none

def pinInputs (b : CompositeBoundary) (ts : List (ValueId × Term)) :=
  { b with typePins := b.typePins ++ nameInputs b.entryValues ts }

def literals (b : CompositeBoundary) : List (PortRef × Term) :=
  b.typePins.filterMap fun (p, d) => match d with
    | .eqConst t => some (p, t)
    | _ => none

def inputTypes (b : CompositeBoundary) :=
  b.literals.filterMap fun (p, t) => (p.read? b.entryValues []).map (·, t)

def resultTypes (b : CompositeBoundary) :=
  b.literals.filterMap fun (p, t) => if p.side == .output then some (p.index, t) else none

def portConstraints (b : CompositeBoundary) :=
  b.typePins.filter fun (_, d) => match d with | .eqConst _ => false | _ => true

def typeEvidence (b : CompositeBoundary) :=
  b.typePins.filterMap (·.binding b.entryValues b.resultValues)

def pinConstraints (b : CompositeBoundary) :=
  b.typePins.map (·.constraint b.entryValues b.resultValues)

def validPins (b : CompositeBoundary) :=
  b.typePins.all fun (p, _) => (p.read? b.entryValues b.resultValues).isSome

theorem pins_iff (b : CompositeBoundary) (ρ : Env) :
    satCore ρ b.pinConstraints ↔ ∀ a ∈ b.typePins,
      ∃ v, a.1.read? b.entryValues b.resultValues = some v ∧ satTermC ρ (ρ.tVal (valTVar v)) a.2 := by
  simp only [pinConstraints, satCore, List.forall_mem_map, TypePin.constraint_iff]

theorem typeEvidence_sound (b : CompositeBoundary) {ρ : Env}
    (h : satCore ρ b.pinConstraints) {v t} (hv : (v, t) ∈ b.typeEvidence) :
    ρ.tVal (valTVar v) = t := by
  obtain ⟨pin, mem, ok⟩ := List.mem_filterMap.mp hv
  obtain ⟨u, atPos, sat⟩ := (pins_iff ..).mp h pin mem
  obtain ⟨x, fixed, pair⟩ := Option.bind_eq_some_iff.mp ok
  rw [atPos, Option.map_some] at pair
  cases pair
  exact pin.2.fixed_sound ρ _ _ sat fixed

#print axioms typeEvidence_sound
#print axioms pins_iff
#print axioms TypePin.redirect

end CompositeBoundary
end Essence
