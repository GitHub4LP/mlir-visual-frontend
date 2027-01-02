module

public import Essence.Term.Semantics

/-! An attribute's payload and its declared MLIR type are distinct observations. -/

@[expose] public section

namespace Essence

structure PropertySlot where
  name       : String
  required   : Bool := true
  defaultVal : Option Term := none
  termVar    : VarId
  typeVar?   : Option VarId := none
  deriving DecidableEq, Repr

namespace PropertySlot

def matchesField (p : PropertySlot) (field : String) := p.name == field || p.termVar == field

def variables (p : PropertySlot) := p.termVar :: p.typeVar?.toList

def observe (p : PropertySlot) (value : VarId → Term) :=
  (value p.termVar, p.typeVar?.map value)

def links (outer inner : PropertySlot) (rename : VarId → VarId) : List Constraint :=
  .termEq outer.termVar (rename inner.termVar) ::
    match outer.typeVar?, inner.typeVar? with
    | some x, some y => [.termEq x (rename y)]
    | _, _ => []

theorem links_iff (p q : PropertySlot) (rename : VarId → VarId) (ρ : Env)
    (h : p.typeVar?.isSome = q.typeVar?.isSome) :
    satCore ρ (p.links q rename) ↔ p.observe ρ.tVal = q.observe (ρ.tVal ∘ rename) := by
  cases a : p.typeVar? <;> cases b : q.typeVar? <;>
    simp [a, b, satCore, satConstraint, links, observe] at h ⊢

def payload (p : PropertySlot) (terms : List (String × Option Term)) :=
  (terms.lookup p.name).join.orElse (fun _ => p.defaultVal)

/-- An absent value can be an open parameter of a definition. A supplied
    value with missing type evidence must still carry the unresolved read. -/
def pending (slots : List PropertySlot) (terms : List (String × Option Term))
    (types : List (String × Term)) : List OpaquePred :=
  slots.filterMap fun p => do
    let v ← p.typeVar?
    guard ((p.payload terms).isSome && (types.lookup p.name).isNone)
    return ⟨"property.type:" ++ p.name, [p.termVar, v], [], []⟩

def bindings (p : PropertySlot) (terms : List (String × Option Term))
    (types : List (String × Term)) : List (VarId × Term) :=
  ((p.payload terms).map (p.termVar, ·)).toList ++
    (p.typeVar?.bind fun v => (types.lookup p.name).map (v, ·)).toList

def pins (ps : List PropertySlot) (terms : List (String × Option Term))
    (types : List (String × Term)) (rename : VarId → VarId) : List Constraint :=
  (ps.flatMap fun p => p.bindings terms types).map fun (v, t) => .termSat (rename v) (.eqConst t)

theorem pins_iff (ps : List PropertySlot) (terms types) (rename : VarId → VarId) (ρ : Env) :
    satCore ρ (pins ps terms types rename) ↔
      ∀ p ∈ ps, ∀ x ∈ p.bindings terms types, ρ.tVal (rename x.1) = x.2 := by
  simp only [pins, satCore, List.forall_mem_map, List.forall_mem_flatMap, satConstraint, satTermC]

#print axioms links_iff
#print axioms pins_iff

end PropertySlot
end Essence
