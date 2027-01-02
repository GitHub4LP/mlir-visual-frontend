module

public import Essence.Unify.Publication
public import Essence.Composition.Reindex
public import Essence.Formation

/-! A derived declaration binds the same public variables as its graph.
    Private variables become fresh atoms when published. -/

@[expose] public section

namespace Essence

def SymbolUseSpec.mapVars (f : VarId → VarId) (u : SymbolUseSpec) :=
  { u with sigVar? := u.sigVar?.map f, source := u.source.map f,
           expectedSig := u.expectedSig.map (TermConstraint.mapVars f) }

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

@[simp] theorem FieldSource.map_id (s : FieldSource) : s.map id = s := by cases s <;> rfl

theorem SymbolUseSpec.map_read (u : SymbolUseSpec) (p : VarId → VarId) (ρ : Env) :
    (u.mapVars p).source.variables.map ρ.tVal = u.source.variables.map (ρ.pull p).tVal := by
  cases h : u.source <;> simp [mapVars, h, FieldSource.map, FieldSource.variables, Env.pull]

#print axioms SymbolUseSpec.map_read

@[simp] theorem SymbolUseSpec.map_id (u : SymbolUseSpec) : u.mapVars id = u := by
  have idMap : TermConstraint.mapVars id = id := funext TermConstraint.mapVars_id
  simp [mapVars, idMap]

/-- Every caller assignment reads the original requirement through the
    same coordinate map as the formula. -/
theorem SymbolUseSpec.expected_map {u : SymbolUseSpec} {q : TermConstraint}
    (hq : u.expectedSig = some q) (p : VarId → VarId) (ρ : Env) (t : Term) :
    ∃ q', (u.mapVars p).expectedSig = some q' ∧
      (satTermC ρ t q' ↔ satTermC (ρ.pull p) t q) :=
  ⟨q.mapVars p, by simp [mapVars, hq], term_mapVars ..⟩

def DerivedComposite.exportName (d : DerivedComposite) := VarId.exportName d.names

theorem retained_names (c : CompositeDef) (k : Nat) :
    c.retainedVars.names ⊆ (deriveComposite c k).publicSchema.names := by
  let d := deriveComposite c k
  have terms : d.publicSchema.contract.terms = c.extVars.tVars :=
    congrArg BoundaryContract.terms (c.derived_contractOn k c.symbolRequirements)
  have ranges : d.publicSchema.contract.ranges = c.extVars.rVars :=
    congrArg BoundaryContract.ranges (c.derived_contractOn k c.symbolRequirements)
  have uses : d.publicSchema.mechanisms.symbol.symbolUses = c.symbolRequirements := rfl
  intro v hv
  change v ∈ d.publicSchema.names
  simp only [CompositeDef.retainedVars, ExtVars.names, ExtVars.append, List.mem_append,
    show c.extVars.iVars = [] from rfl, show (SymbolUseSpec.support c.symbolRequirements).rVars = [] from rfl,
    List.not_mem_nil] at hv
  simp only [OpSchema.names, OpSchema.reservedTerms, List.mem_append, terms, ranges, uses]
  grind

theorem derive_declaration (c : CompositeDef) (k : Nat) (wf : (diagnoseCompositeWF c).wellFormed) :
    let d := deriveComposite c k
    (compositeInlinedFormula c).Presents d.declaration.formula c.retainedVars d.exportName := by
  intro d
  have visible := retained_names c k
  apply (derive_retained_formula c k wf).reindex (VarId.restore d.names)
  intro v hv
  apply VarId.restore_export
  have cover : v ∈ d.publicSchema.names := by
    rcases List.mem_append.mp hv with h | h
    · change v ∈ d.publicSchema.formula.support.names at h
      simp [OpSchema.names, h]
    · exact visible h
  simp [DerivedComposite.names, cover]

#print axioms OpSchema.bindLocals_formation
#print axioms SymbolUseSpec.expected_map
#print axioms derive_declaration

end Essence
