module

public import Essence.IR.Symbols
public import Essence.Query.Subsumption

/-! Invoke a callable on its selected arguments. The type relation is
    an independent promise of the provider. -/

@[expose] public section

namespace Essence

/-- A signature is read through the same symbol path used for formation.
    Treat an SSA carrier's type as a signature only with a declared binding. -/
def IRNode.callSignature? (n : IRNode) (table : Option IRRegion) (dom : ValueId → TermConstraint) :
    Option (Forwarded × SignatureDomains) := do
  let m := n.schema.mechanisms.symbol
  match m.invocation? with
  | some (.direct ..) =>
    let (use, ports) ← m.direct?
    let entry ← n.resolveUse? table use
    return (ports, ← entry.domains?)
  | some (.indirect i ports) =>
    guard m.calleeTypeIsSignature
    let ty ← (dom (← n.operandVals.flatten[i]?)).fixed?
    let sig ← decodeFunctionSig? ty
    return (ports, sig.domains)
  | _ => none

namespace Forwarded

def agrees (dom : ValueId → TermConstraint) (vs : List ValueId) (types : List TermConstraint) :=
  Verdict.all ((vs.zip types).map fun (v, d) => domainAgreementVerdict (dom v) d)

def check (f : Forwarded) (n : IRNode) (ds : SignatureDomains) (dom : ValueId → TermConstraint) :=
  if f.arity != (ds.1.length, ds.2.length) then Verdict.reject
  else if !n.schema.mechanisms.symbol.sameCallTypes then .unknown
  else Verdict.and (agrees dom (f.args.select n.operandVals.flatten) ds.1)
    (agrees dom (f.results.select n.resultVals.flatten) ds.2)

def Models (dom : ValueId → TermConstraint) (vs : List ValueId) (types : List TermConstraint) :=
  ∀ p ∈ vs.zip types, ∀ ρ t, satTermC ρ t (dom p.1) → satTermC ρ t p.2

theorem agrees_sound {dom vs ds} (ok : agrees dom vs ds = .accept) : Models dom vs ds := by
  rw [agrees, Verdict.all_accept_iff, List.forall_mem_map] at ok
  exact fun ⟨v,d⟩ mem => (domainAgreementVerdict_sound (dom v) d).1 (ok (v,d) mem)

theorem check_sound {f : Forwarded} {n : IRNode} {ds : SignatureDomains} {dom}
    (ok : f.check n ds dom = .accept) :
    n.schema.mechanisms.symbol.sameCallTypes ∧ f.arity = (ds.1.length, ds.2.length) ∧
    Models dom (f.args.select n.operandVals.flatten) ds.1 ∧
    Models dom (f.results.select n.resultVals.flatten) ds.2 := by
  unfold check at ok
  split at ok <;> try contradiction
  rename_i arity
  split at ok <;> try contradiction
  rename_i declared
  obtain ⟨inputs, results⟩ := Verdict.and_accept_iff.mp ok
  exact ⟨by simpa using declared, by simpa using arity, agrees_sound inputs, agrees_sound results⟩

end Forwarded

def callSiteCoConvVerdictNode (table : Option IRRegion)
    (dom : ValueId → TermConstraint) (n : IRNode) : Verdict :=
  if !checkCallSiteInSymTable table n then .reject
  else if !n.schema.mechanisms.symbol.invocation?.isSome then
    if n.schema.mechanisms.symbol.symbolUses.any (·.expectedArity?.isSome) then .unknown else .accept
  else match n.callSignature? table dom with
    | none => .unknown
    | some (ports, ds) => ports.check n ds dom

theorem callSiteCoConvVerdictNode_accept_sound (table : Option IRRegion)
    (dom : ValueId → TermConstraint) (n : IRNode)
    (call : n.schema.mechanisms.symbol.invocation?.isSome)
    (ok : callSiteCoConvVerdictNode table dom n = .accept) :
    checkCallSiteInSymTable table n ∧ n.schema.mechanisms.symbol.sameCallTypes ∧
    ∃ f ds, n.callSignature? table dom = some (f, ds) ∧
      f.arity = (ds.1.length, ds.2.length) ∧
      Forwarded.Models dom (f.args.select n.operandVals.flatten) ds.1 ∧
      Forwarded.Models dom (f.results.select n.resultVals.flatten) ds.2 := by
  simp only [callSiteCoConvVerdictNode, call, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte] at ok
  split at ok <;> try contradiction
  rename_i wf
  split at ok <;> try contradiction
  rename_i f ds found
  obtain ⟨law, rest⟩ := Forwarded.check_sound ok
  exact ⟨by simpa using wf, law, f, ds, found, rest⟩

#print axioms Forwarded.check_sound
#print axioms callSiteCoConvVerdictNode_accept_sound

end Essence
