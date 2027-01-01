import Essence.Unify.Publication
import Essence.Constraints.Names
import Essence.Formation

/-! A derived declaration binds the same public variables as its graph.
    Private variables become fresh atoms when published. -/

namespace Essence

def SymbolUseSpec.mapVars (f : VarId → VarId) (u : SymbolUseSpec) :=
  { u with sigVar? := u.sigVar?.map f, expectedSig := u.expectedSig.map (TermConstraint.mapVars f) }

def OpSchema.names (s : OpSchema) : List VarId :=
  s.formula.support.names ++ s.reservedTerms ++ s.contract.ranges ++
    (SymbolUseSpec.support s.mechanisms.symbol.symbolUses).iVars

/-- Port and field variables are supplied by the author. A signature
    dependency can be introduced by the body and must follow its formula. -/
def OpSchema.bindLocals (s : OpSchema) (vs : List VarId) : OpSchema :=
  let f := VarId.exportName vs
  { s with formula := s.formula.mapVars f
           mechanisms.symbol.symbolUses := s.mechanisms.symbol.symbolUses.map (SymbolUseSpec.mapVars f) }

theorem OpSchema.bindLocals_formation (s : OpSchema) (vs : List VarId) (site : UseEnvironment) :
    (s.bindLocals vs).formationAt site = s.formationAt site := by
  simp [formationAt, bindLocals, requirements, fullName, Formula.mapVars, List.any_map,
    Function.comp_def, SymbolUseSpec.mapVars]

/-- Use one assignment of spellings throughout the public report, even for
    a witness that survives only in a projected domain or integer bound. -/
def DerivedComposite.names (d : DerivedComposite) :=
  (d.publicSchema.names ++ d.portDomains.flatMap (fun p => p.domain.tVars ++ p.domain.iVars) ++
    d.intBounds.map (·.varId) ++ d.intOrders.flatMap (fun p => [p.lhs, p.rhs])).eraseDups

def DerivedComposite.declaration (d : DerivedComposite) := d.publicSchema.bindLocals d.names

def DerivedComposite.restore (d : DerivedComposite) := VarId.restore d.names

/-- Delayed checks read exactly the same arguments under the inverse
    assignment, even if a variable occurs nowhere else in the formula. -/
theorem DerivedComposite.signature_restore (d : DerivedComposite) (u : SymbolUseSpec)
    (hu : u ∈ d.publicSchema.mechanisms.symbol.symbolUses)
    (q : TermConstraint) (hq : u.expectedSig = some q) (ρ : Env) (t : Term) :
    let published := u.mapVars (VarId.exportName d.names)
    ∃ q', published.expectedSig = some q' ∧
      (satTermC (ρ.pull d.restore) t q' ↔ satTermC ρ t q) := by
  refine ⟨q.mapVars (VarId.exportName d.names), by simp [SymbolUseSpec.mapVars, hq], ?_⟩
  rw [term_mapVars]
  have use : q ∈ d.publicSchema.mechanisms.symbol.symbolUses.flatMap (·.expectedSig.toList) :=
    List.mem_flatMap.mpr ⟨u, hu, by simp [hq]⟩
  apply satTermC_congr
  · intro v hv
    have dep := (List.mem_flatMap (f := TermConstraint.tVars)).mpr ⟨q, use, hv⟩
    have mem : v ∈ d.names := by simp [names, OpSchema.names, OpSchema.reservedTerms, SymbolUseSpec.support, dep]
    exact congrArg ρ.tVal (VarId.restore_export mem)
  · intro v hv
    have dep := (List.mem_flatMap (f := TermConstraint.iVars)).mpr ⟨q, use, hv⟩
    have mem : v ∈ d.names := by simp [names, OpSchema.names, SymbolUseSpec.support, dep]
    exact congrArg ρ.iVal (VarId.restore_export mem)

theorem derive_declaration (c : CompositeDef) (k : Nat) (wf : (diagnoseCompositeWF c).wellFormed) :
    let d := deriveComposite c k
    Formula.ExtEquiv c.retainedVars (compositeInlinedFormula c) (d.declaration.formula.mapVars d.restore) := by
  apply (derive_retained_formula c k wf).trans
  apply Formula.export_restore
  intro v hv
  simp [DerivedComposite.names, OpSchema.names, hv]

#print axioms OpSchema.bindLocals_formation
#print axioms DerivedComposite.signature_restore
#print axioms derive_declaration

end Essence
