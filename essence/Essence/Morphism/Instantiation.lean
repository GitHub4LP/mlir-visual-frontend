import Essence.Morphism.Context

/-! Transport a reusable schema proof to actual, lexically scoped uses. -/

namespace Essence

def Env.under (ρ : Env) (p : String) : Env :=
  ⟨ρ.tVal ∘ nsVar p, ρ.iVal ∘ nsVar p, ρ.rVal ∘ nsVar p⟩

theorem Env.under_surjective (q : String) : Function.Surjective (fun ρ : Env => ρ.under q) := by
  intro σ
  let strip := fun v : String => String.ofList (v.toList.drop (q ++ ".").toList.length)
  have left (v) : strip (nsVar q v) = v := by simp [strip, nsVar]
  let τ : Env := ⟨σ.tVal ∘ strip, σ.iVal ∘ strip, σ.rVal ∘ strip⟩
  exact ⟨τ, by simp [τ, Env.under, Function.comp_def, left]⟩

private theorem int_prefix (p : String) (ρ : Env) (e : IntExpr) :
    (e.prefixVars p).eval ρ.iVal = e.eval (ρ.under p).iVal := by
  induction e <;> simp_all [IntExpr.prefixVars, IntExpr.eval, Env.under]

mutual
private theorem term_prefix (p : String) (ρ : Env) : ∀ (c : TermConstraint) (t : Term),
    satTermC ρ t (c.prefixVars p) ↔ satTermC (ρ.under p) t c
  | .any, _ | .eqConst _, _ | .base .., _ | .test _, _ => by simp only [TermConstraint.prefixVars, satTermC]
  | .param d n cs, t => by
    cases t <;> simp only [TermConstraint.prefixVars, satTermC, params_prefix p ρ cs]
  | .listOf c len, t => by
    cases t <;> cases len <;>
      simp only [TermConstraint.prefixVars, satTermC, Option.map, list_prefix p ρ c, int_prefix]
  | .intVal e, _ => by simp only [TermConstraint.prefixVars, satTermC, int_prefix]
  | .var v c, t => by
    simp only [TermConstraint.prefixVars, satTermC]
    exact and_congr Iff.rfl (term_prefix p ρ c t)
  | .allOf cs, t => by simp only [TermConstraint.prefixVars, satTermC, all_prefix p ρ cs]
  | .anyOf cs, t => by simp only [TermConstraint.prefixVars, satTermC, any_prefix p ρ cs]

private theorem params_prefix (p : String) (ρ : Env) : ∀ (cs : List TermConstraint) (ts : List Term),
    satTermCParams ρ ts (TermConstraint.prefixVarsList p cs) ↔ satTermCParams (ρ.under p) ts cs
  | [], [] | [], _ :: _ | _ :: _, [] => by simp only [TermConstraint.prefixVarsList, satTermCParams]
  | c :: cs, t :: ts => by
    simp only [TermConstraint.prefixVarsList, satTermCParams]
    exact and_congr (term_prefix p ρ c t) (params_prefix p ρ cs ts)

private theorem list_prefix (p : String) (ρ : Env) (c : TermConstraint) : ∀ ts,
    satTermCListOf ρ ts (c.prefixVars p) ↔ satTermCListOf (ρ.under p) ts c
  | [] => by simp only [satTermCListOf]
  | t :: ts => by
    simp only [satTermCListOf]
    exact and_congr (term_prefix p ρ c t) (list_prefix p ρ c ts)

private theorem all_prefix (p : String) (ρ : Env) : ∀ (cs : List TermConstraint) (t : Term),
    satTermCAll ρ t (TermConstraint.prefixVarsList p cs) ↔ satTermCAll (ρ.under p) t cs
  | [], _ => by simp only [TermConstraint.prefixVarsList, satTermCAll]
  | c :: cs, t => by
    simp only [TermConstraint.prefixVarsList, satTermCAll]
    exact and_congr (term_prefix p ρ c t) (all_prefix p ρ cs t)

private theorem any_prefix (p : String) (ρ : Env) : ∀ (cs : List TermConstraint) (t : Term),
    satTermCAny ρ t (TermConstraint.prefixVarsList p cs) ↔ satTermCAny (ρ.under p) t cs
  | [], _ => by simp only [TermConstraint.prefixVarsList, satTermCAny]
  | c :: cs, t => by
    simp only [TermConstraint.prefixVarsList, satTermCAny]
    exact or_congr (term_prefix p ρ c t) (any_prefix p ρ cs t)
end

mutual
private theorem range_prefix (p : String) (ρ : Env) : ∀ (c : RangeConstraint) (ts : List Term),
    satRangeC ρ ts (c.prefixVars p) ↔ satRangeC (ρ.under p) ts c
  | .anyRange, _ => Iff.rfl
  | .single c, _ => by simp only [RangeConstraint.prefixVars, satRangeC, term_prefix]
  | .rangeOf c, ts => list_prefix p ρ c ts
  | .rangeLen c e, ts => by
    simp only [RangeConstraint.prefixVars, satRangeC, int_prefix, range_prefix p ρ c]
  | .rangeVar r c, ts => by
    simp only [RangeConstraint.prefixVars, satRangeC]
    exact and_congr Iff.rfl (range_prefix p ρ c ts)
  | .concat cs, ts => concat_prefix p ρ cs ts

private theorem concat_prefix (p : String) (ρ : Env) : ∀ (cs : List RangeConstraint) (ts : List Term),
    satRangeConcat ρ ts (RangeConstraint.prefixVarsList p cs) ↔ satRangeConcat (ρ.under p) ts cs
  | [], _ => Iff.rfl
  | c :: cs, ts => by
    simp only [RangeConstraint.prefixVarsList, satRangeConcat, range_prefix p ρ c, concat_prefix p ρ cs]
end

theorem evalOpaques_prefix (p : String) (ρ : Env) (o : ExtOracle) (ps : List OpaquePred) : evalOpaques o ρ (ps.map (OpaquePred.prefixVars p)) =
    evalOpaques o (ρ.under p) ps := by
  induction ps with
  | nil => rfl
  | cons q qs ih =>
    have eq : (q.prefixVars p).eval o ρ = q.eval o (ρ.under p) := by
      simp only [OpaquePred.eval, OpaquePred.prefixVars, List.map_map, Function.comp_def, int_prefix]
      rfl
    simp only [List.map_cons, evalOpaques, eq, ih]

theorem Formula.satCore_prefix (p : String) (ρ : Env) (f : Formula) :
    satCore ρ (f.prefixVars p).core ↔ satCore (ρ.under p) f.core := by
  have core (c : Constraint) : satConstraint ρ (c.prefixVars p) ↔ satConstraint (ρ.under p) c := by
    cases c <;> simp only [Constraint.prefixVars, satConstraint, term_prefix, range_prefix,
      int_prefix, BindingRef.rename_values] <;> rfl
  simp only [Formula.prefixVars, satCore, List.forall_mem_map, core]

#print axioms Formula.satCore_prefix

theorem Formula.prefixVars_spec (p : String) (ρ : Env) (o : ExtOracle) (f : Formula) :
    ((f.prefixVars p).Accepts o ρ ↔ f.Accepts o (ρ.under p)) ∧
    ((f.prefixVars p).Rejects o ρ ↔ f.Rejects o (ρ.under p)) := by
  simp only [Formula.Accepts, Formula.Rejects, Formula.satCore_prefix]
  simp only [Formula.prefixVars, evalOpaques_prefix, iff_self, and_self]

namespace BoundaryContract

def prefixed (c : BoundaryContract) (p : String) : BoundaryContract :=
  ⟨c.terms.map (nsVar p), c.ranges.map (nsVar p), c.formula.prefixVars p⟩

/-- A single prefix is injective. Interference with other prefixes is checked
    separately when attaching bindings or the surrounding graph. -/
theorem Entails.prefixed {a b : BoundaryContract} (h : a.Entails b) (p q : String) :
    (a.prefixed p).Entails (b.prefixed q) := by
  intro ρ
  obtain ⟨σ, eq, step⟩ := h (ρ.under p)
  obtain ⟨τ, restore⟩ := Env.under_surjective q σ
  change τ.under q = σ at restore
  have obs (c : BoundaryContract) (r : String) (η : Env) :
      (c.prefixed r).observe η = c.observe (η.under r) := by simp [observe, BoundaryContract.prefixed, Env.under]
  refine ⟨τ, by rw [obs, obs, restore, eq], fun o => ?_⟩
  have fromA := Formula.prefixVars_spec p ρ o a.formula
  have toB := Formula.prefixVars_spec q τ o b.formula
  rw [restore] at toB
  exact ⟨toB.1.mpr ∘ (step o).1 ∘ fromA.1.mp, fromA.2.mpr ∘ (step o).2 ∘ toB.2.mp⟩

end BoundaryContract

namespace IRNode

/-- Actual SSA groups, properties, branch and symbol bindings, pending flow
    predicates and child regions. The reusable schema formula is excluded. -/
def attachment (n : IRNode) (scope : List String) : Formula :=
  let table := if n.schema.mechanisms.symbol.isSymbolTable then some n.id else none
  (n.bindingFormula scope).append (regionsFormula scope table n.regions)

theorem single_formula (n : IRNode) (scope : List String) :
    nodesFormula [n] scope = (n.schema.formula.prefixVars n.id).append (n.attachment scope) := by
  simp only [nodesFormula, attachment, Formula.append, Formula.empty, List.append_nil, List.append_assoc]

private def ports (n : IRNode) (uses : List SymbolUseSpec) := (n.schema.contractOn uses).prefixed n.id

private def bindings (n : IRNode) (scope : List String) (uses : List SymbolUseSpec) (ts rs : List VarId) :
    BoundaryContract :=
  let c := n.ports uses
  ⟨c.terms ++ ts, c.ranges ++ rs, n.attachment scope⟩

/-- Compare the actual bindings with the schema ports and the caller's shared
    names fixed. Rejection here refutes this independent binding obligation
    only. Hidden dependencies require a joint proof. -/
def checkBindings (a b : IRNode) (scope : List String) (ts rs : List VarId) : Verdict :=
  let uses := b.schema.mechanisms.symbol.symbolUses
  if (b.ports uses).Hygienic (b.attachment scope) ts rs then
    (a.bindings scope uses ts rs).check (b.bindings scope uses ts rs)
  else .unknown

/-- A schema proof can be reused at any scope. No comparison of the complete
    instantiated formulas, or assumption about an oracle's answers, is needed. -/
theorem instantiate {a b : IRNode} {scope : List String} {ts rs : List VarId}
    (schema : (checkSchemaRefinement a.schema b.schema).verdict = .accept)
    (site : a.checkBindings b scope ts rs = .accept) :
    BoundaryContract.Entails ⟨ts, rs, nodesFormula [a] scope⟩ ⟨ts, rs, nodesFormula [b] scope⟩ := by
  have base := (checkSchemaRefinement_verdict_accept_sound _ _ schema).2.prefixed a.id b.id
  unfold checkBindings at site
  dsimp only at site
  split at site
  · rename_i fresh
    rw [single_formula, single_formula]
    exact base.attach (BoundaryContract.check_accept _ _ site) fresh
  · contradiction

end IRNode

/-- Instantiation supplies the formula premise of block substitution. Actual
    symbol resolution and scoped registrations are separate observations. -/
theorem BlockContext.LocalRefines.of_schema {a b : IRNode} {ts rs : List VarId} {s : List String}
    (schema : (checkSchemaRefinement a.schema b.schema).verdict = .accept)
    (site : a.checkBindings b s ts rs = .accept)
    (defs : SameDefinitions [a] [b])
    (uses : collectUnresolvedSymUsesNodes s [b] ⊆ collectUnresolvedSymUsesNodes s [a])
    (deps : b.environmentUses ⊆ a.environmentUses) :
    LocalRefines [a] [b] ts rs s := by
  refine ⟨IRNode.instantiate schema site, defs, uses, ?_⟩
  simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil] using deps

end Essence
