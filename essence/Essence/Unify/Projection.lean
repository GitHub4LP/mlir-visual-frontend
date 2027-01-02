module

public import Essence.Constraints.Derive
public import Essence.Constraints.Equality
public import Essence.Unify.DiffLogic

/-! Project domains, equalities and integer bounds from a joint constraint system. -/

public section

namespace Essence

structure PortProjection where
  slotName : String
  varId    : VarId
  domain   : TermConstraint
  deriving Repr

structure InterPortEq where
  lhs : VarId
  rhs : VarId
  deriving DecidableEq, Repr

structure IntBoundProjection where
  varId  : VarId
  lower? : Option Int
  upper? : Option Int
  deriving DecidableEq, Repr

structure IntOrderProjection where
  lhs    : VarId
  rhs    : VarId
  strict : Bool
  deriving DecidableEq, Repr

def lookupPortDomain (cs : List Constraint) (v : VarId) : TermConstraint :=
  match cs.find? (fun c => match c with | .termSat u _ => u == v | _ => false) with
  | some (.termSat _ tc) => tc
  | _ => .any

theorem lookupPortDomain_sound (ρ : Env) (cs : List Constraint) (v : VarId)
    (hsat : satCore ρ cs) :
    satTermC ρ (ρ.tVal v) (lookupPortDomain cs v) := by
  simp only [lookupPortDomain]
  cases h : cs.find? (fun c => match c with | .termSat u _ => u == v | _ => false) with
  | none => simp [satTermC]
  | some c =>
      have hmem := List.mem_of_find?_eq_some h
      have hpred := List.find?_some h
      cases c with
      | termSat u tc =>
          simp only [_root_.beq_iff_eq] at hpred
          subst hpred
          exact hsat _ hmem
      | _ => simp at hpred

def extractInterPortEqs (ext : ExtVars) (cs : List Constraint) : List InterPortEq :=
  cs.filterMap fun c =>
    match c with
    | .termEq v₁ v₂ =>
        if ext.tVars.contains v₁ && ext.tVars.contains v₂ && v₁ != v₂ then
          some ⟨v₁, v₂⟩
        else none
    | _ => none

theorem extractInterPortEqs_sound (ρ : Env) (ext : ExtVars) (cs : List Constraint)
    (hsat : satCore ρ cs) :
    ∀ eq ∈ extractInterPortEqs ext cs, ρ.tVal eq.lhs = ρ.tVal eq.rhs := by
  intro eq heq
  simp only [extractInterPortEqs, List.mem_filterMap] at heq
  rcases heq with ⟨c, hc, hopt⟩
  cases c with
  | termEq v₁ v₂ =>
      by_cases hcond : ext.tVars.contains v₁ && ext.tVars.contains v₂ && v₁ != v₂
      · simp only [hcond, ↓reduceIte, Option.some.injEq] at hopt
        subst hopt; exact hsat _ hc
      · simp only [hcond] at hopt; cases hopt
  | _ => cases hopt

def extractIntOrders (edges : List DiffEdge) : List IntOrderProjection :=
  edges.filterMap fun (u, v, w) =>
    if u != zeroNode && v != zeroNode && u != v then
      if w ≤ -1 then some ⟨u, v, true⟩
      else if w == 0 then some ⟨u, v, false⟩
      else none
    else none

theorem extractIntOrders_sound (ρ : Env) (edges : List DiffEdge)
    (hes : ∀ e ∈ edges, diffEdgeHolds ρ e) :
    ∀ ord ∈ extractIntOrders edges,
      if ord.strict then ρ.iVal ord.lhs < ρ.iVal ord.rhs
      else ρ.iVal ord.lhs ≤ ρ.iVal ord.rhs := by
  intro ord hord
  simp only [extractIntOrders, List.mem_filterMap] at hord
  rcases hord with ⟨⟨u, v, w⟩, hmem, hopt⟩
  by_cases hcond : u != zeroNode && v != zeroNode && u != v
  · simp only [hcond, ↓reduceIte] at hopt
    simp only [Bool.and_eq_true, bne_iff_ne] at hcond
    have hu : (u == zeroNode) = false := Bool.eq_false_iff.mpr (fun h => hcond.1.1 (_root_.beq_iff_eq.mp h))
    have hv : (v == zeroNode) = false := Bool.eq_false_iff.mpr (fun h => hcond.1.2 (_root_.beq_iff_eq.mp h))
    have hh := hes (u, v, w) hmem
    simp only [diffEdgeHolds, evalDiffNode, hu, hv, Bool.false_eq_true, ↓reduceIte] at hh
    split at hopt
    · rename_i hlt; injection hopt with h; subst h; simp only [↓reduceIte]; omega
    · split at hopt
      · rename_i h0; injection hopt with h; subst h; simp only [Bool.false_eq_true, ↓reduceIte]
        have hw : w = 0 := _root_.beq_iff_eq.mp h0; omega
      · cases hopt
  · simp [hcond] at hopt

def extractIntBounds (edges : List DiffEdge) : List IntBoundProjection :=
  let vars := (edges.foldl (fun acc (u, v, _) =>
    let a1 := if u != zeroNode && !acc.contains u then u :: acc else acc
    if v != zeroNode && !a1.contains v then v :: a1 else a1) []).reverse
  vars.map fun v =>
    let lo? := edges.foldl (fun best (a, b, w) =>
      if a == zeroNode && b == v then
        match best with
        | none => some (-w)
        | some cur => some (max cur (-w))
      else best) none
    let hi? := edges.foldl (fun best (a, b, w) =>
      if a == v && b == zeroNode then
        match best with
        | none => some w
        | some cur => some (min cur w)
      else best) none
    ⟨v, lo?, hi?⟩

def allVarsTermEq (vars : List VarId) (cs : List Constraint) : Bool :=
  match vars with
  | [] => false
  | v :: rest => rest.all (coreImpliesTermEq cs v)

theorem allVarsTermEq_sound (ρ : Env) (vars : List VarId) (cs : List Constraint)
    (hsat : satCore ρ cs) (hall : allVarsTermEq vars cs = true) :
    ∀ v₁ ∈ vars, ∀ v₂ ∈ vars, ρ.tVal v₁ = ρ.tVal v₂ := by
  cases vars with
  | nil => simp
  | cons v vs =>
    have same : ∀ w ∈ v :: vs, ρ.tVal v = ρ.tVal w :=
      List.forall_mem_cons.mpr ⟨rfl, fun w hw => coreImpliesTermEq_sound ρ cs v w
        (List.all_eq_true.mp hall w hw) hsat⟩
    exact fun _ h₁ _ h₂ => (same _ h₁).symm.trans (same _ h₂)

def findTermRep (cs : List Constraint) (v : VarId) : VarId :=
  match cs.find? (fun c => match c with | .termEq x _ => x == v | _ => false) with
  | some (.termEq _ r) => r
  | _ => v

theorem findTermRep_sound (ρ : Env) (cs : List Constraint) (v : VarId)
    (hsat : satCore ρ cs) :
    ρ.tVal v = ρ.tVal (findTermRep cs v) := by
  unfold findTermRep
  cases h : cs.find? (fun c => match c with | .termEq x _ => x == v | _ => false) with
  | none => rfl
  | some c =>
      have hmem := List.mem_of_find?_eq_some h
      have hpred := List.find?_some h
      cases c with
      | termEq x r =>
          simp only [_root_.beq_iff_eq] at hpred
          subst hpred
          exact hsat _ hmem
      | _ => simp at hpred

abbrev coreTermVarsEq := coreImpliesTermEq

theorem coreTermVarsEq_sound (ρ : Env) (cs : List Constraint) (u v : VarId)
    (hsat : satCore ρ cs) (heq : coreTermVarsEq cs u v = true) : ρ.tVal u = ρ.tVal v :=
  coreImpliesTermEq_sound ρ cs u v heq hsat

def detectInferableResults (b : CompositeBoundary) (cs : List Constraint) : List Nat :=
  let tab := TypeSource.derive cs (b.operands.filterMap fun p => p.1.elemVar?)
  b.results.zipIdx.filterMap fun ((slot, _), idx) => slot.elemVar?.bind fun rv =>
    if (tab.lookup rv).isSome then some idx else none

end Essence
