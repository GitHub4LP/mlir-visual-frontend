module

public import Essence.IR.Invocation
import all Essence.Term

/-! A tuple can be supplied by concrete terms or by the types of SSA
    positions. Each row must agree with the entire tuple under one assignment. -/

@[expose] public section
namespace Essence

def bindRows (eq : α × ValueId → Constraint) (xs : List α) (rows : List (List ValueId)) :=
  rows.flatMap fun row =>
    if xs.length = row.length then (xs.zip row).map eq
    else [.intRel .eq (.const xs.length) (.const row.length)]

theorem bindRows_iff (ρ : Env) (eq : α × ValueId → Constraint) (read : α → Term)
    (law : ∀ x v, satConstraint ρ (eq (x, v)) ↔ ρ.tVal (valTVar v) = read x)
    (xs : List α) (rows : List (List ValueId)) :
    satCore ρ (bindRows eq xs rows) ↔
      ∀ vs ∈ rows, vs.map (ρ.tVal ∘ valTVar) = xs.map read := by
  have tuple (ys : List ValueId) :
      xs.length = ys.length ∧ satCore ρ ((xs.zip ys).map eq) ↔
      ys.map (ρ.tVal ∘ valTVar) = xs.map read := by
    induction xs generalizing ys with
    | nil => cases ys <;> simp [satCore]
    | cons x xs ih =>
      cases ys with
      | nil => simp
      | cons y ys =>
        simp only [List.zip_cons_cons, List.map_cons, List.cons.injEq, List.length_cons,
          Nat.succ.injEq, ← ih, satCore, List.forall_mem_cons, law, Function.comp_apply]
        exact and_left_comm
  simp only [bindRows, satCore, List.forall_mem_flatMap]
  apply forall_congr' fun vs => forall_congr' fun _ => ?_
  rw [← tuple]
  split <;> simp_all only [satCore, List.forall_mem_singleton, satConstraint, IntCmp.eval,
    IntExpr.eval, Int.ofNat_inj, true_and, false_and]

def forwardingEq (edge : ValueId × ValueId) : Constraint :=
  .termEq (valTVar edge.2) (valTVar edge.1)

def returnBindings := bindRows forwardingEq

def bindTypes := bindRows (fun (t, v) => Constraint.termSat (valTVar v) (.eqConst t))

theorem bindTypes_iff (ρ : Env) (ts : List Term) (rows : List (List ValueId)) :
    satCore ρ (bindTypes ts rows) ↔ ∀ vs ∈ rows, vs.map (ρ.tVal ∘ valTVar) = ts := by
  simpa [bindTypes] using bindRows_iff ρ (fun (t, v) => Constraint.termSat (valTVar v) (.eqConst t))
    id (by simp [satConstraint, satTermC]) ts rows

abbrev BodyRows := Option (List ValueId) × List (List ValueId)

def FunctionSig.attach (sig : FunctionSig) (rows : BodyRows) :=
  bindTypes sig.inputs rows.1.toList ++ bindTypes sig.outputs rows.2

theorem FunctionSig.attach_iff (ρ : Env) (sig : FunctionSig) (rows : BodyRows) :
    satCore ρ (sig.attach rows) ↔
      (∀ vs ∈ rows.1.toList, vs.map (ρ.tVal ∘ valTVar) = sig.inputs) ∧
      (∀ vs ∈ rows.2, vs.map (ρ.tVal ∘ valTVar) = sig.outputs) := by
  rw [attach, ← bindTypes_iff, ← bindTypes_iff]
  simp [satCore, or_imp, forall_and]

theorem FunctionSig.attach_redirect (ρ : Env) (sig : FunctionSig) (rows : BodyRows)
    (f : ValueId → ValueId) (typed : ∀ v, ρ.tVal (valTVar (f v)) = ρ.tVal (valTVar v)) :
    (sig.attach (rows.1, rows.2.map (List.map f))).map (satConstraint ρ) =
    (sig.attach rows).map (satConstraint ρ) := by
  simp only [attach, List.map_append, bindTypes, bindRows, List.flatMap_map, List.map_flatMap,
    List.length_map]
  congr 2
  funext row
  split
  · simp [List.zip_map_right, satConstraint, Function.comp_def, typed]
  · rfl

#print axioms bindRows_iff
#print axioms FunctionSig.attach_iff
#print axioms FunctionSig.attach_redirect

end Essence
