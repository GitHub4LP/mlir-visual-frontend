module

public import Essence.Morphism.Context
public import Essence.Composition.Witness

/-! Transport a reusable schema proof to actual, lexically scoped uses. -/

public section

namespace Essence

@[expose] def Env.under (ρ : Env) (p : String) : Env :=
  ⟨ρ.tVal ∘ nsVar p, ρ.iVal ∘ nsVar p, ρ.rVal ∘ nsVar p⟩

theorem Env.under_surjective (q : String) : Function.Surjective (fun ρ : Env => ρ.under q) := by
  intro σ
  let strip : VarId → VarId := fun v => match v with
    | .occurrence _ x => x
    | x => x
  have left (v) : strip (nsVar q v) = v := by rfl
  let τ : Env := ⟨σ.tVal ∘ strip, σ.iVal ∘ strip, σ.rVal ∘ strip⟩
  exact ⟨τ, by simp [τ, Env.under, Function.comp_def, left]⟩

theorem Formula.satCore_prefix (p : String) (ρ : Env) (f : Formula) :
    satCore ρ (f.prefixVars p).core ↔ satCore (ρ.under p) f.core :=
  f.satCore_mapVars (nsVar p) ρ

theorem Formula.prefixVars_spec (p : String) (ρ : Env) (o : ExtOracle) (f : Formula) :
    ((f.prefixVars p).Accepts o ρ ↔ f.Accepts o (ρ.under p)) ∧
    ((f.prefixVars p).Rejects o ρ ↔ f.Rejects o (ρ.under p)) :=
  f.mapVars_spec (nsVar p) ρ o

/-- A local solution may be chosen independently of its frame once the
    assignments on the shared reads coincide. -/
theorem Formula.ApartFrom.attach {f frame : Formula} {e pub : ExtVars} {p : String}
    {strict : Bool} {o : ExtOracle} {ρ δ : Env}
    (apart : f.ApartFrom e p frame pub) (same : Env.agreeOnExt e (ρ.under p) δ)
    (localOk : Holds strict o δ f) (rest : Holds strict o ρ frame) :
    ∃ σ, Env.agreeOnExt pub ρ σ ∧ Holds strict o σ ((f.prefixVars p).append frame) := by
  obtain ⟨τ, eq⟩ := Env.under_surjective p δ
  change τ.under p = δ at eq
  subst δ
  obtain ⟨σ, ext, keep, take⟩ := Separated.join apart (δ := ρ) (σ := τ) (Env.agree_map.mpr same)
  have pref := (Holds.congr (f.prefixVars_spec p τ o)).mpr localOk
  exact ⟨σ, ext, Holds.append.mpr
    ⟨(Holds.congr ((f.prefixVars p).congr_support o take)).mp pref,
      (Holds.congr (frame.congr_support o keep)).mp rest⟩⟩

#print axioms Formula.ApartFrom.attach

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
@[expose] def attachment (n : IRNode) (scope : List String) : Formula :=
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
