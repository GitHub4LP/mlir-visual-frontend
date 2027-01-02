module

public import Essence.Contract
public import Essence.Constraints.Sources

/-! Transfer properties of result tuples on the admitted source inputs.
    A witness gives one result. Determination makes it the only one. -/

@[expose] public section

namespace Essence.OpSchema

def operandTerms (s : OpSchema) := s.operands.filterMap (·.elemVar?)
def resultTerms (s : OpSchema) := s.results.filterMap (·.elemVar?)

def determinesReplacement (a b : OpSchema) : Bool :=
  a.operandTerms.length == b.operandTerms.length &&
  a.resultTerms.length == b.resultTerms.length &&
  b.resultTerms == b.inferredTerms b.operandTerms

theorem determinesReplacement_sound {a b : OpSchema} {uses : List SymbolUseSpec}
    (h : a.determinesReplacement b)
    (transfer : (a.contractOn uses).CoreEntails (b.contractOn uses))
    (ρ σ : Env) (src : satCore ρ a.formula.core) (dst : satCore σ b.formula.core)
    (inputs : a.operandTerms.map ρ.tVal = b.operandTerms.map σ.tVal) :
    a.resultTerms.map ρ.tVal = b.resultTerms.map σ.tVal := by
  obtain ⟨η, obs, sat⟩ := transfer ρ src
  simp only [determinesReplacement, Bool.and_eq_true, beq_iff_eq] at h
  have terms := congrArg Prod.fst obs
  simp only [BoundaryContract.observe, contractOn, List.filterMap_append,
    List.map_append, List.append_assoc, ← operandTerms.eq_def, ← resultTerms.eq_def] at terms
  obtain ⟨ins, tail⟩ := List.append_inj terms (by simpa using h.1.1)
  have out := List.append_inj_left tail (by simpa using h.1.2)
  rw [out]
  apply List.map_inj_left.mpr
  have agree := List.map_inj_left.mp (ins.symm.trans inputs)
  exact fun v hv => b.inferredTerms_determined _ η σ sat dst agree v (h.2 ▸ hv)

/-- User input types can already imply a uniform tuple. In that case a
    deterministic replacement preserves it on this domain, regardless of
    which additional inputs the replacement admits. -/
def uniformOnSource (a b : OpSchema) : Bool :=
  (a.operands ++ a.results).all (fun p => p.variadicity == .single && p.elemVar?.isSome) &&
  allVarsTermEq (a.operandTerms ++ a.resultTerms) a.formula.core && a.determinesReplacement b

theorem uniformOnSource_sound {a b : OpSchema} {uses : List SymbolUseSpec}
    (h : a.uniformOnSource b)
    (transfer : (a.contractOn uses).CoreEntails (b.contractOn uses))
    (ρ σ : Env) (src : satCore ρ a.formula.core) (dst : satCore σ b.formula.core)
    (inputs : a.operandTerms.map ρ.tVal = b.operandTerms.map σ.tVal) :
    ∀ x ∈ b.operandTerms ++ b.resultTerms, ∀ y ∈ b.operandTerms ++ b.resultTerms,
      σ.tVal x = σ.tVal y := by
  simp only [uniformOnSource, Bool.and_eq_true] at h
  have results := determinesReplacement_sound h.2 transfer ρ σ src dst inputs
  have ports : (b.operandTerms ++ b.resultTerms).map σ.tVal =
      (a.operandTerms ++ a.resultTerms).map ρ.tVal := by
    rw [List.map_append, List.map_append, inputs, results]
  intro x hx y hy
  obtain ⟨u, hu, ex⟩ := List.mem_map.mp (ports ▸ List.mem_map_of_mem hx :
    σ.tVal x ∈ (a.operandTerms ++ a.resultTerms).map ρ.tVal)
  obtain ⟨v, hv, ey⟩ := List.mem_map.mp (ports ▸ List.mem_map_of_mem hy :
    σ.tVal y ∈ (a.operandTerms ++ a.resultTerms).map ρ.tVal)
  exact ex.symm.trans ((allVarsTermEq_sound ρ _ _ src h.1.2 u hu v hv).trans ey)

#print axioms determinesReplacement_sound
#print axioms uniformOnSource_sound

end Essence.OpSchema
