module

public import Essence.Morphism.SSA
public import Essence.IR.Formula
import Essence.Term.Append

/-! SSA equations transfer the instantiated constraints on every use of a port. -/

public section

namespace Essence.SSA

variable (σ : SSAMap)

theorem listRegions (rs : List IRRegion) : substValsRegions σ rs = rs.map (substValsRegion σ) := by
  induction rs <;> simp [substValsRegions, *]

theorem yields (r : IRRegion) : (substValsRegion σ r).yields =
    r.yields.map (List.map (redirected σ)) := by
  simp only [IRRegion.yields, substValsRegion, blocks, List.filterMap_map, List.map_filterMap]
  congr 1
  funext b
  simp only [Function.comp_def, blockTerminator?, block, nodes, List.getLast?_map]
  cases b.nodes.getLast? with
  | none => rfl
  | some n => cases hk : n.schema.mechanisms.flow.isRegionBranchTerminator <;>
    simp [node, hk, List.map_flatten, guard] <;> rfl

theorem returnRows (r : IRRegion) : (substValsRegion σ r).returnRows =
    r.returnRows.map (List.map (redirected σ)) := by
  simp only [IRRegion.returnRows, substValsRegion, blocks]
  split
  · rw [List.filterMap_map, List.map_filterMap]
    congr 1
    funext b
    simp only [Function.comp_def, IRBlock.returned?, blockTerminator?, block, nodes, List.getLast?_map]
    cases b.nodes.getLast? with
    | none => rfl
    | some n =>
      cases a : n.schema.mechanisms.placement.returnLike <;> cases b : n.successors <;>
        simp [node, guard, a, b, List.map_flatten] <;> rfl
  · rfl

theorem forwarded (b : IRBlock) : (block σ b).forwarded =
    b.forwarded.map (fun (bid, vs) => (bid, vs.map (redirected σ))) := by
  simp only [IRBlock.forwarded, blockTerminator?, block, nodes, List.getLast?_map]
  cases b.nodes.getLast? with
  | none => rfl
  | some t =>
    simp only [Option.map_some, node, List.zipIdx_map, List.map_map, Function.comp_def]
    apply List.map_congr_left
    intro e _
    simp [SuccessorFlow.map, SuccessorArgs.map] <;> split <;> simp

theorem successors (r : IRRegion) (use : EdgeUse) : successorEdges (substValsRegion σ r) use =
    (successorEdges r use).map (Prod.map id (redirected σ)) := by
  have pairs (s : SuccessorFlow) (args : List ValueId) :
      (s.map (redirected σ)).pairs use args = (s.pairs use args).map (Prod.map id (redirected σ)) := by
    simpa using s.pairs_map use args id (redirected σ)
  simp only [successorEdges, successorFacts, substValsRegion, blocks, List.flatMap_map, forwarded, List.map_flatMap,
    List.find?_map, Function.comp_def, Option.map_map, pairs]
  rfl

variable {σ} {ρ : Env}

theorem redirected_mem (v : ValueId) : redirected σ v = v ∨ (v, redirected σ v) ∈ σ := by
  unfold redirected
  cases h : σ.lookup v with
  | none => exact .inl rfl
  | some y =>
    obtain ⟨l, r, e, _⟩ := List.lookup_eq_some_iff.mp h
    exact .inr (by simp [e])

theorem typed (h : satCore ρ (equalities σ)) (v : ValueId) :
    ρ.tVal (valTVar (redirected σ v)) = ρ.tVal (valTVar v) := by
  rcases redirected_mem (σ := σ) v with eq | mem
  · rw [eq]
  · exact Eq.symm (h (.termEq (valTVar v) (valTVar (redirected σ v))) (List.mem_map.mpr ⟨_, mem, rfl⟩))

private theorem values (h : satCore ρ (equalities σ)) (r : VarId) (vs : List ValueId) :
    (bindValues r (vs.map (redirected σ))).map (satConstraint ρ) = (bindValues r vs).map (satConstraint ρ) := by
  simp [bindValues, List.zipIdx_map, Function.comp_def, satConstraint, typed h]

private theorem port (h : satCore ρ (equalities σ)) (x) (p : PortSlot) (vs : List ValueId) :
    (bindPortSlot x p (vs.map (redirected σ))).map (satConstraint ρ) =
      (bindPortSlot x p vs).map (satConstraint ρ) := by
  simp only [bindPortSlot, PortSlot.bind, List.map_append, values h]
  match vs, p.elemVar? with
  | [], _ | _ :: _ :: _, _ | [_], none => simp_all only [List.map_cons, List.map_nil]
  | [_], some _ => simp_all only [List.map_cons, List.map_nil, satConstraint, typed h]

private theorem fold {α : Type} (ρ : Env) {f g : α → List Constraint}
    (same : ∀ a, (f a).map (satConstraint ρ) = (g a).map (satConstraint ρ))
    (xs : List α) (a b : List Constraint) (eq : a.map (satConstraint ρ) = b.map (satConstraint ρ)) :
    (xs.foldl (fun u x => u ++ f x) a).map (satConstraint ρ) =
      (xs.foldl (fun u x => u ++ g x) b).map (satConstraint ρ) := by
  induction xs generalizing a b with
  | nil => exact eq
  | cons x xs ih => exact ih _ _ (by simp only [List.map_append, same, eq])

private theorem opPorts (h : satCore ρ (equalities σ)) (n : IRNode) :
    (((node σ n).schema.operands.zip (node σ n).operandVals).foldl
      (fun acc (s, vs) => acc ++ bindPortSlot n.id s vs) []).map (satConstraint ρ) =
    ((n.schema.operands.zip n.operandVals).foldl
      (fun acc (s, vs) => acc ++ bindPortSlot n.id s vs) []).map (satConstraint ρ) := by
  simp only [node, List.zip_map_right, List.foldl_map, Prod.map, id]
  apply fold ρ _ _ _ _ rfl
  exact fun p => port h n.id p.1 p.2

private theorem bindingsMap (σ : SSAMap) (n : IRNode) : (node σ n).regions.map IRRegion.flowBindings = (n.regions.map IRRegion.flowBindings).map
      (fun (args, exits) => (args, exits.map (List.map (redirected σ)))) := by
    simp only [node, listRegions, List.map_map, Function.comp_def, IRRegion.flowBindings, yields]
    simp only [substValsRegion, blocks, List.head?_map, Option.map_map, Function.comp_def, block]

theorem transferTable (σ : SSAMap) (n : IRNode) :
    (node σ n).transferTable = n.transferTable.map (redirected σ) id := by
  rw [IRNode.transferTable, IRNode.transferTable, ← TransferTable.ofBindings_map]
  rw [bindingsMap]
  simp [node, ← List.map_flatten]

theorem regionOrigins (σ : SSAMap) (n : IRNode) :
    (node σ n).regionOrigins = n.regionOrigins.map (Prod.map id (redirected σ)) := by
  rw [IRNode.regionOrigins, IRNode.regionOrigins, transferTable, RegionRouting.origins_map]
  rfl

private theorem routed (h : satCore ρ (equalities σ)) (n : IRNode) :
    ((node σ n).regionEqualities).map (satConstraint ρ) = n.regionEqualities.map (satConstraint ρ) := by
  have size : (node σ n).regions.isEmpty = n.regions.isEmpty := by simp [node, listRegions]
  have routing : (node σ n).schema = n.schema := rfl
  simp only [IRNode.regionEqualities, size, routing, regionOrigins]
  split
  · rfl
  cases n.schema.mechanisms.flow.routing <;> simp [List.map_map, Function.comp_def]
  all_goals split <;> simp [Function.comp_def, satConstraint, typed h]

private theorem branches (h : satCore ρ (equalities σ)) (n : IRNode) :
    (bindNodeRegionBranches (node σ n)).map (satConstraint ρ) =
    (bindNodeRegionBranches n).map (satConstraint ρ) := by
  have flows := bindingsMap σ n
  have sizes : fixedRegions (node σ n) = fixedRegions n := by simp [fixedRegions, node, listRegions]
  simp only [bindNodeRegionBranches, sizes]
  split
  · rfl
  · have schema : (node σ n).schema = n.schema := rfl
    by_cases positional : (n.schema.mechanisms.flow.routing == .positional) = true <;>
      simp only [schema, positional, Bool.false_eq_true, ↓reduceIte, flows, List.zip_map_right, List.flatMap_map,
        List.map_append, List.map_flatMap, Prod.map, id, ← List.map_flatten, List.flatMap_cons,
        List.flatMap_nil, values h] <;> rfl

private theorem arguments (h : satCore ρ (equalities σ)) (n : IRNode) :
    (bindNodeSuccessors (node σ n)).map (satConstraint ρ) =
    (bindNodeSuccessors n).map (satConstraint ρ) := by
  have sizes : fixedSuccessors (node σ n) = fixedSuccessors n := by simp [fixedSuccessors, node]
  simp only [bindNodeSuccessors, sizes]
  split
  · rfl
  simp only [node, List.zip_map_right, List.flatMap_map, List.map_flatMap, Prod.map, id, SuccessorArgs.map]
  congr 1
  funext p
  split <;> simp only [values h]

private def Same (ρ : Env) (a b : Formula) : Prop :=
  a.core.map (satConstraint ρ) = b.core.map (satConstraint ρ) ∧
    ∀ o, a.opaques.map (OpaquePred.eval o ρ) = b.opaques.map (OpaquePred.eval o ρ)

private theorem Same.append {a b c d} (h : Same ρ a b) (k : Same ρ c d) : Same ρ (a.append c) (b.append d) := by
  simp [Same, Formula.append, h.1, k.1, h.2, k.2]

private theorem Same.evidence {a b} (h : Same ρ a b) (o : ExtOracle) :
    (a.Accepts o ρ ↔ b.Accepts o ρ) ∧ (a.Rejects o ρ ↔ b.Rejects o ρ) := by
  have core (xs) : satCore ρ xs ↔ ∀ p ∈ xs.map (satConstraint ρ), p := by
    constructor
    · intro hc p hp
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
      exact hc x hx
    · exact fun hp x hx => hp _ (List.mem_map_of_mem hx)
  have eq (xs ys : List OpaquePred) (same : xs.map (OpaquePred.eval o ρ) = ys.map (OpaquePred.eval o ρ)) :
      evalOpaques o ρ xs = evalOpaques o ρ ys := by
    induction xs generalizing ys with
    | nil => simp_all
    | cons x xs ih =>
      cases ys with
      | nil => contradiction
      | cons y ys =>
        obtain ⟨e, es⟩ := List.cons.inj same
        simp only [evalOpaques, e, ih _ es]
  simp only [Formula.Accepts, Formula.Rejects, core, h.1, eq _ _ (h.2 o), iff_self, and_self]

private theorem binding (h : satCore ρ (equalities σ)) (n : IRNode) (s : List String) :
    Same ρ ((node σ n).bindingFormula s) (n.bindingFormula s) := by
  constructor
  · have calls : (node σ n).callBindings.map (satConstraint ρ) = n.callBindings.map (satConstraint ρ) := by
      have eq := n.schema.mechanisms.symbol.bindArguments_map n.operandVals.flatten n.resultVals.flatten
        (redirected σ) id (ρ := ρ) (η := ρ) (p := n.id) (q := n.id)
        (fun _ => rfl) (typed h) (fun _ => rfl)
      rw [List.map_id, List.map_flatten] at eq
      exact eq
    have rows : (node σ n).regions.map IRRegion.bodyRows = (n.regions.map IRRegion.bodyRows).map
        (fun r => (r.1, r.2.map (List.map (redirected σ)))) := by
      simp only [node, listRegions, List.map_map, Function.comp_def, IRRegion.bodyRows, returnRows]
      simp only [substValsRegion, blocks, List.head?_map, Option.map_map, Function.comp_def, block]
    simp only [IRNode.bindingFormula, List.map_append, branches h, arguments h, routed h, calls, rows,
      attachBody_redirect ρ _ _ _ (typed h)]
    have idEq : (node σ n).id = n.id := rfl
    simp only [idEq, opPorts h]
    rfl
  · intro o
    have regs : fixedRegions (node σ n) = fixedRegions n := by simp [node, fixedRegions, listRegions]
    have succ : fixedSuccessors (node σ n) = fixedSuccessors n := by simp [node, fixedSuccessors]
    simp only [IRNode.bindingFormula, pendingBindings, regs, succ]
    rfl

theorem successorChecks (σ : SSAMap) (r : IRRegion) :
    successorFacts (substValsRegion σ r) SuccessorFlow.checks =
      (successorFacts r SuccessorFlow.checks).map (·.map id (redirected σ)) := by
  have checks (s : SuccessorFlow) (args : List ValueId) :
      (s.map (redirected σ)).checks args = (s.checks args).map (·.map id (redirected σ)) := by
    simpa using s.checks_map args id (redirected σ)
  simp only [successorFacts, substValsRegion, blocks, List.flatMap_map, forwarded, List.map_flatMap,
      List.find?_map, Function.comp_def, Option.map_map, checks]
  rfl

#print axioms successorChecks

private theorem forwarding (h : satCore ρ (equalities σ)) (r : IRRegion) :
    Same ρ (substValsRegion σ r).forwardingFormula r.forwardingFormula := by
  have args : (substValsRegion σ r).continuationArgs = r.continuationArgs := by
    simp only [IRRegion.continuationArgs, substValsRegion, blocks, ← List.map_tail, List.flatMap_map]
    rfl
  simp [Same, IRRegion.forwardingFormula, successors, successorChecks, SuccessorCheck.pred, SuccessorCheck.map,
    args, OpaquePred.eval, forwardingEq, Function.comp_def, satConstraint, typed h]

-- One traversal handles the structural signature bindings and the constraints
-- those signatures contribute to nested symbol tables.
mutual
private theorem regionBindings (h : satCore ρ (equalities σ)) (r : IRRegion) (s : List String) :
    Same ρ (regionFormula (substValsRegion σ r) s) (regionFormula r s) ∧
    ∀ p loc, collectQualifiedSymDefsRegion p loc (substValsRegion σ r) = collectQualifiedSymDefsRegion p loc r := by
  obtain ⟨f, defs⟩ := blockBindings h r.blocks s
  constructor
  · rw [regionFormula, regionFormula]
    apply Same.append _ (forwarding h r)
    rw [substValsRegion]; exact f
  · intro p loc
    simp only [collectQualifiedSymDefsRegion, entries]
    simp only [substValsRegion, defs]
termination_by sizeOf r

private theorem blockBindings (h : satCore ρ (equalities σ)) (bs : List IRBlock) (s : List String) :
    Same ρ (blocksFormula (substValsBlocks σ bs) s) (blocksFormula bs s) ∧
    ∀ p loc, collectQualifiedSymDefsBlocks p loc (substValsBlocks σ bs) = collectQualifiedSymDefsBlocks p loc bs := by
  cases bs with
  | nil => simp [substValsBlocks, Same]
  | cons b bs =>
    cases b with | mk id args ns =>
      obtain ⟨f, defs⟩ := nodeBindings h ns s
      obtain ⟨g, rest⟩ := blockBindings h bs s
      simp only [substValsBlocks, blocksFormula, collectQualifiedSymDefsBlocks, defs, rest]
      exact ⟨f.append g, by simp⟩
termination_by sizeOf bs

private theorem nodeBindings (h : satCore ρ (equalities σ)) (ns : List IRNode) (s : List String) :
    Same ρ (nodesFormula (substValsNodes σ ns) s) (nodesFormula ns s) ∧
    ∀ p loc, collectQualifiedSymDefsNodes p loc (substValsNodes σ ns) = collectQualifiedSymDefsNodes p loc ns := by
  cases ns with
  | nil => simp [substValsNodes, Same]
  | cons n ns =>
    have := n.sizeOf_regions_lt
    let table := if n.schema.mechanisms.symbol.isSymbolTable then some n.id else none
    obtain ⟨f, defs⟩ := childBindings h n.regions s table
    obtain ⟨g, rest⟩ := nodeBindings h ns s
    have eq : substValsNodes σ (n :: ns) = node σ n :: substValsNodes σ ns := by simp [nodes]
    rw [eq, nodesFormula, nodesFormula]
    refine ⟨((Same.append ⟨rfl, fun _ => rfl⟩ (binding h n s)).append f).append g, ?_⟩
    intro p loc
    simp only [collectQualifiedSymDefsNodes, node, defs, rest]
    rfl
termination_by sizeOf ns
decreasing_by all_goals subst_vars <;> simp_wf <;> omega

private theorem childBindings (h : satCore ρ (equalities σ)) (rs : List IRRegion) (s : List String)
    (table : Option NodeId) :
    Same ρ (regionsFormula s table (substValsRegions σ rs)) (regionsFormula s table rs) ∧
    ∀ p loc, collectQualifiedSymDefsRegions p loc (substValsRegions σ rs) = collectQualifiedSymDefsRegions p loc rs := by
  cases rs with
  | nil => simp [substValsRegions, Same]
  | cons r rs =>
    obtain ⟨f, defs⟩ := regionBindings h r (childScope s table r)
    obtain ⟨g, rest⟩ := childBindings h rs s table
    have scope : childScope s table (substValsRegion σ r) = childScope s table r := by
      cases table <;> simp [childScope, substValsRegion]
    simp only [substValsRegions, regionsFormula, scope, bindSymbolTableDefs, defs,
      collectQualifiedSymDefsRegions, rest]
    refine ⟨(Same.append ⟨rfl, fun _ => rfl⟩ f).append g, by simp⟩
termination_by sizeOf rs
end

variable (σ)

theorem boundary (c : CompositeDef) : (redirectResults c σ).boundary =
    { c.boundary with results := c.boundary.results.map (Prod.map id (List.map (redirected σ))) } := by
  cases σ with
  | nil =>
    have eq : Prod.map (id : PortSlot → PortSlot) (List.map (redirected [])) = id := by
      funext p; simp [Prod.map, show redirected [] = id from rfl]
    rw [eq, List.map_id]; rfl
  | cons => rfl

variable {σ}

private theorem outputs (h : satCore ρ (equalities σ)) (c : CompositeDef) :
    (boundaryBindings (redirectResults c σ).boundary).map (satConstraint ρ) =
      (boundaryBindings c.boundary).map (satConstraint ρ) := by
  have pins : (redirectResults c σ).boundary.pinConstraints.map (satConstraint ρ) =
      c.boundary.pinConstraints.map (satConstraint ρ) := by
    have results := (redirectResults_boundary c σ).2
    change (redirectResults c σ).boundary.resultValues =
      c.boundary.resultValues.map (redirected σ) at results
    have args : (redirectResults c σ).boundary.entryValues = c.boundary.entryValues := by
      rw [CompositeBoundary.entryValues, boundary]; rfl
    have keep : (redirectResults c σ).boundary.typePins = c.boundary.typePins := by rw [boundary]
    simp only [CompositeBoundary.pinConstraints, List.map_map, results, args, keep, Function.comp_def]
    exact List.map_congr_left fun a _ => a.redirect _ _ _ _ (typed h)
  simp only [boundaryBindings, List.map_append, pins]
  simp only [boundary, PortSlot.bind, List.foldl_map, Prod.map, id]
  congr 2
  apply fold ρ _ _ _ _ rfl
  rintro ⟨p, vs⟩
  simp only [List.map_append, values h]
  match vs, p.elemVar? with
  | [], _ | _ :: _ :: _, _ | [_], none => simp_all only [List.map_cons, List.map_nil]
  | [_], some _ => simp_all only [List.map_cons, List.map_nil, satConstraint, typed h]

private theorem returns (h : satCore ρ (equalities σ)) (results : List ValueId) (r : IRRegion) :
    (returnBindings (results.map (redirected σ)) (substValsRegion σ r).returnRows).map (satConstraint ρ) =
      (returnBindings results r.returnRows).map (satConstraint ρ) := by
  simp only [returnRows, returnBindings, bindRows, List.flatMap_map, List.map_flatMap, List.length_map]
  congr 1
  funext row
  split
  · simp [List.zip_map, forwardingEq, satConstraint, Function.comp_def, typed h]
  · rfl

/-- SSA type equations suffice for every operand group, forwarding edge, yield
    and export. Neither the assignment nor the opaque oracle changes. -/
theorem formula (h : satCore ρ (equalities σ)) (c : CompositeDef)
    (links : c.delegation.formula = (redirectResults c σ).delegation.formula) (o : ExtOracle) :
    let a := compositeInlinedFormula c
    let b := compositeInlinedFormula (redirectResults c σ)
    (b.Accepts o ρ ↔ a.Accepts o ρ) ∧ (b.Rejects o ρ ↔ a.Rejects o ρ) := by
  obtain ⟨f, defs⟩ := regionBindings h c.body []
  apply Same.evidence
  unfold compositeInlinedFormula
  rw [body]
  apply Same.append f
  have table : (redirectResults c σ).boundary.isSymbolTable = c.boundary.isSymbolTable := by rw [boundary]
  have vs : (redirectResults c σ).boundary.results.flatMap Prod.snd =
      (c.boundary.results.flatMap Prod.snd).map (redirected σ) := (redirectResults_boundary _ _).2
  simp only [Same, CompositeDef.bindingFormula, table, body, bindSymbolTableDefs, defs,
    List.map_append, outputs h, links, vs, returns h]
  simp

theorem linked_append (σ : SSAMap) (f g : Formula) (o : ExtOracle) (ρ : Env) :
    let a := (linked σ f).append g
    let b := f.append g
    (a.Accepts o ρ ↔ b.Accepts o ρ ∧ satCore ρ (equalities σ)) ∧
    (a.Rejects o ρ ↔ b.Rejects o ρ ∨ ¬ satCore ρ (equalities σ)) := by
  cases σ with
  | nil => simp [linked, equalities, satCore]
  | cons =>
    simp only [linked, Formula.append_accepts_iff, Formula.append_rejects_iff]
    have a : ∀ cs, (Formula.mk cs []).Accepts o ρ ↔ satCore ρ cs := by simp [Formula.Accepts, evalOpaques]
    have r : ∀ cs, (Formula.mk cs []).Rejects o ρ ↔ ¬ satCore ρ cs := by simp [Formula.Rejects, evalOpaques]
    simp only [a, r]; grind

end Essence.SSA
