module

public import Essence.Unify.Providers
import all Essence.Unify.Canonical
import all Essence.IR.Delegation
import all Essence.IR.Verify

/-! The fast recursive check should see exactly the obligations of the
    inlined formula. Formation also depends on names and the common site. -/

public section

namespace Essence

namespace Formation

private theorem joined (a b : Formula) :
    (!(a.append b).opaques.isEmpty) = (!a.opaques.isEmpty || !b.opaques.isEmpty) := by
  simp [Formula.append, Bool.not_and]

mutual

theorem region (r : IRRegion) (path : List String) :
    (!(regionFormula r path).opaques.isEmpty) = regionHasOpaques r := by
  rw [regionFormula, joined, blocks, regionHasOpaques, Bool.or_comm]
termination_by sizeOf r

private theorem blocks (bs : List IRBlock) (path : List String) :
    (!(blocksFormula bs path).opaques.isEmpty) = bs.any (fun b => b.nodes.any (fun n => n.hasPendingChecks || n.regions.any regionHasOpaques)) := by
  cases bs with
  | nil => simp [blocksFormula, Formula.empty]
  | cons b bs =>
    cases b
    rw [blocksFormula, joined, nodes, blocks, List.any_cons]
termination_by sizeOf bs

private theorem nodes (ns : List IRNode) (path : List String) :
    (!(nodesFormula ns path).opaques.isEmpty) = ns.any (fun n => n.hasPendingChecks || n.regions.any regionHasOpaques) := by
  cases ns with
  | nil => simp [nodesFormula, Formula.empty]
  | cons n ns =>
    have := n.sizeOf_regions_lt
    rw [nodesFormula, joined, joined, joined, regions, nodes, List.any_cons]
    simp only [IRNode.hasPendingChecks, Formula.prefixVars, Formula.mapVars, List.isEmpty_map,
      IRNode.bindingFormula]
termination_by sizeOf ns

private theorem regions (rs : List IRRegion) (path : List String) (tab : Option NodeId) :
    (!(regionsFormula path tab rs).opaques.isEmpty) = rs.any regionHasOpaques := by
  cases rs with
  | nil => simp [regionsFormula, Formula.empty]
  | cons r rs =>
    rw [regionsFormula, joined, joined, region, regions, List.any_cons]
    rfl
termination_by sizeOf rs

end

end Formation

theorem CompositeDef.formula_pending (c : CompositeDef) (k : Nat) :
    (!(deriveComposite c k).schema.formula.opaques.isEmpty) =
      (regionHasOpaques c.body || !c.delegation.formula.opaques.isEmpty) := by
  have eq := canonicalize_providers c.retainedVars (compositeInlinedFormula c) k
  change (deriveComposite c k).schema.formula.providers = _ at eq
  rw [← Formula.providers_empty, eq, Formula.providers_empty, compositeInlinedFormula,
    Formation.joined, Formation.region]
  rfl

theorem CompositeDef.visibility_preserved (c : CompositeDef)
    (openOutput : (checkBoundaryOutputs c).unresolved = true) :
    c.delegation.formula.opaques.isEmpty = false := by
  simp [BoundaryOutputReport.unresolved] at openOutput
  simp [delegation, Formula.append, BoundaryOutputReport.calls, openOutput]

/-- The public formation question. A scoped unresolved lookup still belongs
    to its inner table. The surrounding site supplies the remaining queries. -/
@[expose] def OpSchema.formationAt (s : OpSchema) (site : UseEnvironment) : Verdict :=
  let closed := s.formula.opaques.isEmpty && !s.mechanisms.symbol.symbolUses.any (·.scope?.isSome)
  Verdict.and (site.check s.requirements) (if closed then .accept else .unknown)

/-- Recover the full formation verdict at any site. Structural failure is
    checked at publication. Every other premise is carried by the schema. -/
theorem derive_formation (c : CompositeDef) (k : Nat) (site : UseEnvironment) :
    (diagnoseDefinitionWF c true site).verdict =
      if (diagnoseDefinitionWF c).wellFormed then
        (deriveComposite c k).schema.formationAt site else .reject := by
  have uses : (deriveComposite c k).schema.requirements = c.environmentUses := by
    simp [OpSchema.requirements, PlacementMech.tests, deriveComposite]
  have syms : (deriveComposite c k).schema.mechanisms.symbol.symbolUses.any (·.scope?.isSome) =
      c.hasPendingSymbols := rfl
  have visible := c.visibility_preserved
  have calls := c.formula_pending k
  simp only [OpSchema.formationAt, uses, syms, diagnoseDefinitionWF, wfGuard,
    Bool.false_eq_true, ↓reduceIte]
  cases he : site.check c.environmentUses <;> simp [Verdict.and] <;> grind

#print axioms derive_formation

#print axioms Formation.region
#print axioms CompositeDef.formula_pending
#print axioms CompositeDef.visibility_preserved

end Essence
