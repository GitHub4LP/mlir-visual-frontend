module

public import Essence.Observation.Program
public import Essence.Query.Comparison

/-! The static relation of a summary at its declared segment sizes. -/

public section

namespace Essence.Observation.Summary

open FirstOrder

variable {L : Language}

/-- Give every position its own public identity. Equalities between positions
    remain obligations of the formula, including repeated exports. -/
private def groups (base : String) : List Nat → Nat → List (List ValueId)
  | [], _ => []
  | size :: rest, start =>
    ((List.range' start size).map fun i => base ++ toString i) ::
      groups base rest (start + size)

private theorem flatten_groups (base : String) (sizes : List Nat) (start : Nat) :
    (groups base sizes start).flatten =
      (List.range' start sizes.sum).map (fun i => base ++ toString i) := by
  induction sizes generalizing start with
  | nil => simp [groups]
  | cons n ns ih => simp [groups, ih, ← List.map_append, List.range'_append_1]

def inputName (s : Summary L) (i : Fin s.inputs.sum) : VarId := valTVar ("in" ++ toString i.val)
def outputName (s : Summary L) (i : Fin s.outputs.sum) : VarId := valTVar ("out" ++ toString i.val)

/-- One ordinary instantiation of the derived schema, independent of the original SSA names. -/
def instanceNode (s : Summary L) : IRNode :=
  { id := "fragment", schema := s.schema
    operandVals := groups "in" s.inputs 0
    resultVals := groups "out" s.outputs 0 }

theorem instance_sizes (s : Summary L) :
    s.instanceNode.operandVals.map List.length = s.inputs ∧
    s.instanceNode.resultVals.map List.length = s.outputs := by
  have sizes (base : String) (ns : List Nat) (k : Nat) :
      (groups base ns k).map List.length = ns := by
    induction ns generalizing k <;> simp [groups, *]
  exact ⟨sizes _ _ _, sizes _ _ _⟩

theorem instance_positions (s : Summary L) :
    s.instanceNode.operandVals.flatten.map valTVar = List.ofFn s.inputName ∧
    s.instanceNode.resultVals.flatten.map valTVar = List.ofFn s.outputName := by
  simp only [instanceNode, flatten_groups, ← List.range_eq_range', List.map_map]
  constructor <;> apply List.ext_getElem <;> simp [inputName, outputName]

def signatureVars (s : Summary L) : List VarId :=
  (s.schema.contractOn s.schema.mechanisms.symbol.symbolUses []).terms.map (nsVar s.instanceNode.id)

def publicVars (s : Summary L) : ExtVars :=
  ⟨List.ofFn s.inputName ++ List.ofFn s.outputName ++ s.signatureVars, [], []⟩

def instanceConstraints (s : Summary L) : Formula :=
  nodesFormula [s.instanceNode]

def constraints (s : Summary L) : Formula :=
  (canonicalize s.publicVars s.instanceConstraints).formula

theorem constraints_exact (s : Summary L) :
    Formula.ExtEquiv s.publicVars s.instanceConstraints s.constraints :=
  canonicalize_extEquiv ..

end Essence.Observation.Summary

namespace Essence.Observation

open FirstOrder

variable {L : Language} {a b c : Summary L}

/-- Each target position selects its source. The very same functions index
    type observations and symbolic output equations. -/
structure Rewire (a b : Summary L) where
  inputs : Fin b.inputs.sum → Fin a.inputs.sum
  outputs : Fin b.outputs.sum → Fin a.outputs.sum

namespace Rewire

def comp (u : Rewire a b) (v : Rewire b c) : Rewire a c :=
  ⟨u.inputs ∘ v.inputs, u.outputs ∘ v.outputs⟩

def source (w : Rewire a b) : BoundaryContract :=
  ⟨List.ofFn (a.inputName ∘ w.inputs) ++ List.ofFn (a.outputName ∘ w.outputs) ++
    a.signatureVars, [], a.constraints⟩

def target (b : Summary L) : BoundaryContract :=
  ⟨b.publicVars.tVars, [], b.constraints⟩

def check (w : Rewire a b) : Verdict :=
  if a.signatureVars == b.signatureVars then w.source.check (target b) else .unknown

def Matches (w : Rewire a b) (ρ σ : Env) : Prop :=
  (∀ i, ρ.tVal (a.inputName (w.inputs i)) = σ.tVal (b.inputName i)) ∧
  (∀ j, ρ.tVal (a.outputName (w.outputs j)) = σ.tVal (b.outputName j)) ∧
  a.signatureVars.map ρ.tVal = b.signatureVars.map σ.tVal

private theorem observe_iff (w : Rewire a b) (ρ σ : Env) :
    w.source.observe ρ = (target b).observe σ ↔ w.Matches ρ σ := by
  simp only [BoundaryContract.observe, source, target, Summary.publicVars, Matches, Prod.mk.injEq,
    List.map_append, List.map_ofFn, List.map_nil, and_true]
  constructor
  · intro eq
    obtain ⟨ports, rest⟩ := List.append_inj eq (by simp)
    obtain ⟨ins, outs⟩ := List.append_inj ports (by simp)
    exact ⟨congrFun (List.ofFn_inj.mp ins), congrFun (List.ofFn_inj.mp outs), rest⟩
  · rintro ⟨ins, outs, rest⟩
    simp only [Function.comp_def, ins, outs, rest]

/-- One target assignment must witness the entire tuple, uniformly over
    interpretations of the remaining opaque predicates. -/
def Transfers (w : Rewire a b) : Prop :=
  a.signatureVars = b.signatureVars ∧ a.constraints.Transfers b.constraints w.Matches id

theorem check_accept {w : Rewire a b} (ok : w.check = .accept) : w.Transfers := by
  unfold check at ok
  split at ok
  · rename_i same
    refine ⟨beq_iff_eq.mp same, ?_⟩
    intro ρ
    obtain ⟨σ, eq, h⟩ := BoundaryContract.check_accept _ _ ok ρ
    exact ⟨σ, (w.observe_iff _ _).mp eq, h⟩
  · contradiction

theorem check_reject {w : Rewire a b} (bad : w.check = .reject) : ¬ w.Transfers := by
  intro h
  unfold check at bad
  rw [ite_eq_left (beq_iff_eq.mpr h.1)] at bad
  apply BoundaryContract.check_reject _ _ bad
  intro ρ
  obtain ⟨σ, same, transfer⟩ := h.2 ρ
  exact ⟨σ, (w.observe_iff _ _).mpr same, transfer⟩

theorem Transfers.comp {u : Rewire a b} {v : Rewire b c}
    (hu : u.Transfers) (hv : v.Transfers) : (u.comp v).Transfers := by
  refine ⟨hu.1.trans hv.1, hu.2.comp hv.2 ?_⟩
  rintro ρ σ τ ⟨i, o, rest⟩ ⟨i', o', rest'⟩
  exact ⟨fun k => (i _).trans (i' k), fun k => (o _).trans (o' k), rest.trans rest'⟩

variable {M : Type} [L.Structure M]

/-- Rewiring changes value positions. Parameters keep the public binding
    checked by the static transfer, including any fixed property read. -/
def arguments (w : Rewire a b) : Input b.inputs.sum → Input a.inputs.sum :=
  Sum.map w.inputs id

/-- Both selected observations must be determined. Even two identical
    missing-provider traces say nothing about equality of the results. -/
def PreservesAt (w : Rewire a b) (x : Input a.inputs.sum → M) : Prop :=
  w.Transfers ∧ ∀ i, ∃ v,
    b.observations.eval (x ∘ w.arguments) i = .known v ∧
    a.observations.eval x (w.outputs i) = .known v

theorem PreservesAt.comp {u : Rewire a b} {v : Rewire b c} {x : Input a.inputs.sum → M}
    (hu : u.PreservesAt x) (hv : v.PreservesAt (x ∘ u.arguments)) :
    (u.comp v).PreservesAt x := by
  refine ⟨hu.1.comp hv.1, fun i => ?_⟩
  obtain ⟨y, by', ay⟩ := hu.2 (v.outputs i)
  obtain ⟨z, cz, bz⟩ := hv.2 i
  have args : x ∘ (u.comp v).arguments = (x ∘ u.arguments) ∘ v.arguments := by
    funext j
    cases j <;> rfl
  rw [args]
  exact ⟨z, cz, ay.trans (by'.symm.trans bz)⟩

theorem PreservesAt.agree {w : Rewire a b} {x : Input a.inputs.sum → M}
    {u v} (h : w.PreservesAt x) (left : a.observations.admits x u)
    (right : b.observations.admits (x ∘ w.arguments) v) : v = u ∘ w.outputs := by
  funext i
  obtain ⟨z, r, l⟩ := h.2 i
  have hl := left (w.outputs i)
  have hr := right i
  rw [l] at hl
  rw [r] at hr
  exact Eq.trans (show z = v i from hr).symm hl

#print axioms PreservesAt.agree

variable [∀ n, DecidableEq (L.Functions n)]

def equation (w : Rewire a b) (laws : Laws L) (depth : Nat)
    (j : Fin b.outputs.sum) (k : Fin a.outputs.sum) : Evidence (Premise L (Input a.inputs.sum)) :=
  match b.observations.output j, a.observations.output k with
  | .known u, .known v => laws.explain depth (u.relabel w.arguments) v
  | _, _ => .missing

def explain (w : Rewire a b) (laws : Laws L) (depth : Nat) :
    Evidence (Premise L (Input a.inputs.sum)) :=
  Evidence.all (List.finRange b.outputs.sum) fun j => w.equation laws depth j (w.outputs j)

theorem sound {w : Rewire a b} {laws : Laws L} {depth : Nat} {x : Input a.inputs.sum → M}
    (valid : laws.Holds M) (types : w.check = .accept)
    (proof : (w.explain laws depth).Valid (fun p => p.claim.Realize x)) :
    w.PreservesAt x := by
  refine ⟨check_accept types, fun j => ?_⟩
  have ok := Evidence.valid_all .. |>.mp proof j (List.mem_finRange j)
  unfold equation at ok
  split at ok
  · rename_i u v left right
    have eq := Laws.explain_sound valid x ok
    rw [Language.Term.realize_relabel] at eq
    exact ⟨v.realize x, by simp [Outputs.eval, left, Reading.map, eq], by simp [Outputs.eval, right, Reading.map]⟩
  · contradiction

/-- The report covers the joint type formula and the requested equations only. -/
def verdict (types : Verdict) {α : Type*} (e : Evidence α) : Verdict :=
  match types with
  | .reject => .reject
  | .accept => if e.closed then .accept else .unknown
  | .unknown => .unknown

theorem verdict_accept {w : Rewire a b} {laws : Laws L} {depth : Nat}
    (valid : laws.Holds M)
    (ok : verdict w.check (w.explain laws depth) = .accept)
    (x : Input a.inputs.sum → M) : w.PreservesAt x := by
  cases h : w.check <;> simp [h, verdict] at ok
  exact sound valid h (Evidence.valid_of_closed ok _)

end Rewire
end Essence.Observation
