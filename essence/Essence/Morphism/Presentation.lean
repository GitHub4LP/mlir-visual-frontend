module

public import Essence.Unify.Declaration

/-! Match a reusable declaration by its schema and boundary semantics.
    The actual call retains its own signature bindings and attachment checks. -/

@[expose] public section

namespace Essence

/-- These parts bind local variables. They are compared by their observations. -/
def OpSchema.fixedPart (s : OpSchema) :=
  { s with formula := .empty, mechanisms.symbol.symbolUses := [] }

structure OpSchema.Presents (s : OpSchema) (c : CompositeDef) (k : Nat)
    (p : VarId → VarId := id) : Prop where
  shape : s.fixedPart = (deriveComposite c k).schema.fixedPart
  ports : ∀ v ∈ c.boundary.extVars.names, p v = v
  lookups : s.mechanisms.symbol.symbolUses = c.symbolRequirements.map (SymbolUseSpec.mapVars p)
  formula : (compositeInlinedFormula c).Presents s.formula c.retainedVars p

namespace OpSchema.Presents

variable {s : OpSchema} {c : CompositeDef} {k : Nat} {p : VarId → VarId}

theorem operands (h : s.Presents c k p) : s.operands = c.boundary.operands.map Prod.fst :=
  congrArg OpSchema.operands h.shape

theorem results (h : s.Presents c k p) : s.results = c.boundary.results.map Prod.fst :=
  congrArg OpSchema.results h.shape

theorem effect (h : s.Presents c k p) :
    s.mechanisms.effect = (deriveComposite c k).schema.mechanisms.effect :=
  congrArg (fun u => u.mechanisms.effect) h.shape

theorem flow (h : s.Presents c k p) :
    s.mechanisms.flow = (deriveComposite c k).schema.mechanisms.flow :=
  congrArg (fun u => u.mechanisms.flow) h.shape

theorem canonical (c : CompositeDef) (k : Nat) :
    (deriveComposite c k).schema.Presents c k := by
  refine ⟨rfl, fun _ _ => rfl, ?_, Formula.presents_id.mpr ?_⟩
  · change c.symbolRequirements = _
    exact (List.map_congr_left (fun x _ => SymbolUseSpec.map_id x) |>.trans (List.map_id _)).symm
  · exact canonicalize_extEquiv c.retainedVars (compositeInlinedFormula c) k

theorem noLookups (h : s.Presents c k p) (free : s.mechanisms.symbol.symbolUses = []) :
    c.symbolRequirements = [] := by simpa using h.lookups.symm.trans free

theorem closed_vars (h : s.Presents c k p) (free : s.mechanisms.symbol.symbolUses = []) :
    c.retainedVars = c.extVars := by
  simp [CompositeDef.retainedVars, h.noLookups free, ExtVars.append, SymbolUseSpec.support]

/-- Without any exported signature bindings, even the public coordinates
    are unchanged. Private names can still differ arbitrarily. -/
theorem closed (h : s.Presents c k p) (free : s.mechanisms.symbol.symbolUses = []) :
    s.Presents c k := by
  have no := h.noLookups free
  refine ⟨h.shape, fun _ _ => rfl, by rw [free, no]; rfl, h.formula.fixed ?_⟩
  rw [h.closed_vars free]
  unfold CompositeDef.symbolRequirements at no
  simpa only [CompositeDef.extVars, no, List.filterMap_nil, List.append_nil] using h.ports

/-- Only author-supplied variables must be atoms. Signatures and hidden
    witnesses may be scoped. -/
theorem published (c : CompositeDef) (k : Nat) (wf : (diagnoseCompositeWF c).wellFormed)
    (atoms : ∀ v ∈ c.boundary.extVars.names, ∃ n, v = VarId.named n) :
    let d := deriveComposite c k
    d.declaration.Presents c k d.exportName := by
  intro d
  refine ⟨rfl, ?_, rfl, derive_declaration c k wf⟩
  intro v hv
  obtain ⟨n, rfl⟩ := atoms v hv
  exact VarId.export_named ..

#print axioms published
#print axioms canonical
#print axioms closed

end OpSchema.Presents

/-- A use without attached regions adds exactly the definition's free
    environment requirements in either choice of variable names. -/
theorem environment_abstraction (c : CompositeDef) (rounds : Nat) (n : IRNode) {p}
    (decl : n.schema.Presents c rounds p) (closed : n.regions = []) :
    n.environmentUses = c.environmentUses := by
  have req : n.schema.requirements = (deriveComposite c rounds).schema.requirements :=
    by simpa [OpSchema.requirements, OpSchema.fullName, OpSchema.fixedPart] using
      congrArg OpSchema.requirements decl.shape
  rw [IRNode.environmentUses, req, closed]
  simp [OpSchema.requirements, PlacementMech.tests, deriveComposite]

end Essence
