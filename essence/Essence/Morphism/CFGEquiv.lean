module

public import Essence.Morphism.CFGSplice
public import Essence.Morphism.Specialization
import all Essence.Morphism.Binding
import all Essence.Morphism.Exit
import all Essence.Morphism.Continuation
import all Essence.Morphism.CFGSplice
import Essence.MetaTheory.Principal
import Essence.MetaTheory.Flow

/-! Relate a derived use to the actual continuation splice, including
    the private constraints of every removed and inserted transfer. -/

public section

namespace Essence.Inline

/-- Caller results become continuation arguments. Keep their types even
    when no other caller node observes them. -/
@[expose] def continuationVars (e : ExtVars) (n : IRNode) : ExtVars :=
  { e with tVars := e.tVars ++ (nodeAllResults n).map valTVar }

/-- Constraints available before providing any of the new branch witnesses. -/
def branchFrame (ctx : BlockContext) (n : IRNode) (d : CompositeDef) (m : SSAMap)
    (tag : String) (piece : IRRegion) (frame : Formula := ctx.frame [n]) : Formula :=
  let ns := remapNodesHygienic m (tag ++ "_body") (retainedNodes d.body.blocks)
  frame.append ((nodesFormula ns).append piece.forwardingFormula)

/-- An insertion changes property addresses without changing the caller's
    blocks, SSA bindings or branch targets. -/
def withTargets (ctx : BlockContext) (host : CompositeDef) : BlockContext :=
  { ctx with host.boundary.properties := host.boundary.properties }

namespace CFGExpansion

def routes (ctx : BlockContext) (n : IRNode) (d : CompositeDef) :=
  Relay.fromBindings (ctx.plug [n]) n.id d

def unchanged (ctx : BlockContext) (n : IRNode) (d : CompositeDef) :=
  (routes ctx n d).remainder ctx n

end CFGExpansion

open CFGExpansion

/-- Local conditions for one multi-block expansion. A successful structural
    split alone cannot discharge an arbitrary branch declaration. -/
structure CFGExpansion (ctx : BlockContext) (n : IRNode) (d : CompositeDef) (k : Nat)
    (m : SSAMap) (br : OpSchema) (tag : String) (piece : IRRegion) (host : CompositeDef) : Prop where
  decl : n.schema.Presents d k
  shape : checkNodeSegments_L3 n = true
  leaf : Leaf n
  free : propertyPins n = .empty
  generic : d.boundary.typePins = []
  table : d.boundary.isSymbolTable = false
  regions : d.boundary.regions = []
  successors : d.boundary.successors = []
  inputs : n.operandVals.map List.length = d.boundary.operands.map (·.2.length)
  outputs : n.resultVals.map List.length = d.boundary.results.map (·.2.length)
  bind : bindValGroups [] (d.boundary.operands.map Prod.snd) n.operandVals = some m
  kind : d.body.kind = .ssaCFG
  many : d.body.blocks.length > 1
  entry : entryBlockHasNoPreds d.body = true
  representative : d.boundary.results.flatMap Prod.snd ∈ d.body.returnRows
  flat : ∀ x ∈ retainedNodes d.body.blocks, FlatNode x
  ports : Ports (d.boundary.operands ++ d.boundary.results)
    ((nodesFormula (retainedNodes d.body.blocks)).append d.delegation.formula)
  wiring : (routes ctx n d).Across ctx n d (tag ++ "_body") (retainedNodes d.body.blocks)
    (unchanged ctx n d) (callerFrame ctx n host)
  schema : n.schema.formula.ApartFrom d.retainedVars n.id (ctx.useFrame n) (ctx.plug [n]).extVars
  call : Apart (nsVar n.id) (unchanged ctx n d) (ctx.plug [n]).extVars
  fresh : Fresh m (tag ++ "_body") (unchanged ctx n d) (continuationVars (ctx.plug [n]).extVars n)
  exits : dischargeCFGExits d = .ok ()
  split : splitCFG br tag (remapRegionHygienic m (tag ++ "_body") d.body) (nodeAllResults n) = .ok piece
  forward : Binding.transport (PropertyLinks.through d.boundary.properties n.id (tag ++ "_body"))
    ctx.host.boundary.properties = some host.boundary.properties
  insert : insertAt (withTargets ctx host) piece = .ok host
  suffix : ctx.postNodes ≠ []
  outer : SeparateTargets (ctx.plug [n]).body piece
  inner : SeparateTargets piece (ctx.plug [n]).body
  symbols : host.symbolRequirements = (ctx.plug [n]).symbolRequirements

variable {ctx : BlockContext} {n : IRNode} {d host : CompositeDef} {k : Nat}
  {m : SSAMap} {br : OpSchema} {tag : String} {piece : IRRegion}
  {ρ η : Env} {strict : Bool} {o : ExtOracle}

namespace CFGExpansion

variable (s : CFGExpansion ctx n d k m br tag piece host)
include s

theorem splice : CFGSplice (withTargets ctx host) n piece host :=
  ⟨⟨br, tag, m, d.body, s.split⟩, s.insert, s.suffix, s.outer, s.inner⟩

theorem ext : host.extVars = (ctx.plug [n]).extVars := by
  have fields := congrArg (List.flatMap PropertySlot.variables) (Binding.transport_keys _ s.forward)
  simp only [List.flatMap_map] at fields
  have syms := s.symbols
  unfold CompositeDef.symbolRequirements at syms
  simp only [CompositeDef.extVars, syms]
  have boundary := s.splice.boundary
  simp only [withTargets] at boundary
  rw [boundary]
  simp only [BlockContext.plug, CompositeBoundary.extVars, fields]

theorem parts (strict : Bool) (o : ExtOracle) (ρ : Env) :
    Holds strict o ρ (compositeInlinedFormula host) ↔
      Holds strict o ρ (branchFrame ctx n d m tag piece (callerFrame ctx n host)) ∧
      Holds strict o ρ (nodesFormula (insertedBranches br tag (remapRegionHygienic m (tag ++ "_body") d.body))) := by
  rw [s.splice.factor]
  simp only [regionFormula, branchFrame, Holds.append, splitCFG_nodes s.split]
  exact ⟨fun ⟨a, ⟨b, c⟩, e⟩ => ⟨⟨a, b, e⟩, c⟩, fun ⟨⟨a, b, e⟩, c⟩ => ⟨a, ⟨b, c⟩, e⟩⟩

/-- The new branch variables are still absent here. Only caller results
    and inputs cross the private SSA namespace boundary. -/
private theorem push (bound : n.BoundTo d ρ η) (frame : Holds strict o ρ (ctx.frame [n]))
    (full : Holds strict o η (compositeInlinedFormula d)) :
    ∃ γ, Env.agreeOnExt (ctx.plug [n]).extVars ρ γ ∧ Holds strict o γ (branchFrame ctx n d m tag piece (callerFrame ctx n host)) := by
  obtain ⟨γ, maps, hf, he⟩ := s.fresh.push (inputTypes bound s.bind) (retainedNodes d.body.blocks)
  have ext : Env.agreeOnExt (ctx.plug [n]).extVars ρ γ :=
    ⟨fun v hv => he.1 v (List.mem_append_left _ hv), he.2⟩
  have types : (nodeAllResults n).map (γ.tVal ∘ valTVar) =
      (d.boundary.results.flatMap Prod.snd).map (η.tVal ∘ valTVar) := by
    have saved : (nodeAllResults n).map (γ.tVal ∘ valTVar) = (nodeAllResults n).map (ρ.tVal ∘ valTVar) :=
      List.map_congr_left fun x hx => (he.1 _ (List.mem_append_right _ (List.mem_map.mpr ⟨x, hx, rfl⟩))).symm
    rw [saved, nodeAllResults, List.flatMap_def, List.map_flatten, List.map_flatten, List.map_map]
    exact congrArg List.flatten bound.2.2
  obtain ⟨body, bindings⟩ := Holds.append.mp full
  rw [regionFormula] at body
  obtain ⟨blocks, edges⟩ := Holds.append.mp body
  have kept := ((Holds.partition d.body.blocks).mp blocks).1
  have rows := (satCore_append ..).mp ((satCore_append ..).mp bindings.core).2 |>.1
  have forward := (splitCFG_types s.kind s.many s.entry s.split maps.values).mpr
    ⟨edges.core, by rw [types]; exact canJoin_sound (dischargeCFGExits_join s.exits) η full.core,
      by rw [types]; exact (returnBindings_iff ..).mp rows⟩
  have fields := s.wiring.1.boundary bindings.core
  have transferred := (s.wiring.holds bound fields ext hf (s.wiring.1.renamed maps)).mp frame
  simp only [branchFrame, Holds.append]
  exact ⟨γ, ext, transferred,
    (Holds.congr (maps.flat_formula s.flat o)).mpr kept, (holdsForwarding ..).mpr ⟨forward,
      (splitCFG_checks s.kind s.many s.entry s.split maps.values strict o).mpr ((holdsForwarding ..).mp edges).2⟩⟩

/-- The representative row recovers the old result types without assuming
    the call is bound. Every other exit must agree with this same row. -/
private theorem pull (frame : Holds strict o ρ (branchFrame ctx n d m tag piece (callerFrame ctx n host))) :
    ∃ δ η, Env.agreeOnExt (ctx.plug [n]).extVars ρ δ ∧ n.BoundTo d δ η ∧
      Holds strict o δ (ctx.useFrame n) ∧ Holds strict o η (compositeInlinedFormula d) := by
  simp only [branchFrame, Holds.append] at frame
  obtain ⟨caller, kept, edges⟩ := frame
  obtain ⟨ψ, maps⟩ := Inline.pull m (tag ++ "_body") ρ (retainedNodes d.body.blocks)
  have nodes := (Holds.congr (maps.flat_formula s.flat o)).mp kept
  obtain ⟨η, fixed, ssa, fits, fields, targets⟩ := s.wiring.1.bind s.ports maps
  have vals (x) := (maps.values x).trans (ssa x).symm
  obtain ⟨old, transfer, rows⟩ := (splitCFG_types s.kind s.many s.entry s.split vals).mp edges.core
  have rep := rows _ s.representative
  have ret := (returnBindings_iff η (d.boundary.results.flatMap Prod.snd) d.body.returnRows).mpr
    (fun row hr => (rows row hr).trans rep.symm)
  obtain ⟨δ, hf, hd, same, t, i, r⟩ := s.call.insert (nsVar_injective _) (nsVar_ne_val _) ρ η
  have names : δ.under n.id = η := by simp only [Env.under, Function.comp_def, t, i, r]
  have bound : n.BoundTo d δ η := by
    refine ⟨by rw [names]; exact Env.agreeOnExt_refl _ _, ?_, ?_⟩
    · have order := inputOrder s.bind (by simpa [Function.comp_def] using s.inputs.symm) (tag ++ "_body")
      rw [← order]
      simp [Function.comp_def, same, vals]
    · rw [List.flatMap_def] at rep
      have groups := regroup (xs := n.resultVals) (ys := d.boundary.results.map Prod.snd)
        (by simpa [Function.comp_def] using s.outputs) rep.symm
      simpa [Function.comp_def, same] using groups
  have site := s.leaf.attach s.free s.decl names bound fits o
  have transferred := (s.wiring.holds bound fields (Env.agreeOn_symm hd)
    (Env.agreeOn_symm hf) targets).mpr caller
  have retained : Holds strict o η (cfgFrame d (partitionExits d.body.blocks).1) :=
    Holds.append.mpr ⟨Holds.append.mpr ⟨Holds.append.mpr ⟨(Holds.congr (Formula.congr_support _ o fixed)).mp nodes,
      (holdsForwarding ..).mpr ⟨old, (splitCFG_checks s.kind s.many s.entry s.split vals strict o).mp
        ((holdsForwarding ..).mp edges).2⟩⟩, Holds.of_accepts (Ports.bindings s.generic s.table fits ret o
        (by rw [s.wiring.1.links]; exact ⟨fields, rfl⟩))⟩,
        (joinRequirements_iff ..).mpr (by rw [CompositeBoundary.resultValues, rep]; exact transfer)⟩
  obtain ⟨ζ, obs, full⟩ := retained.transport (cfgExits_equiv d s.exits).symm
  have publicVars : Env.agreeOnExt d.extVars η ζ := ⟨fun v hv => obs.1 v (List.mem_append_left _ hv), obs.2⟩
  have live : Env.agreeOnExt d.retainedVars η ζ := by rw [s.decl.closed_vars s.leaf.uses]; exact publicVars
  have result := n.bound_groups s.decl s.shape (agree bound.1 live)
    ((satCore_append ..).mp site.1).1 ((satCore_append ..).mp full.core).2
  exact ⟨δ, ζ, hd, result, Holds.append.mpr ⟨Holds.of_accepts site,
    transferred⟩, full⟩

/-- Even if the new branches have unresolved checks, the entire remaining
    frame is equivalent to the original use at the caller boundary. -/
theorem frame_equiv (rounds : Nat) :
    Formula.ExtEquiv (ctx.plug [n]).extVars (deriveComposite (ctx.plug [n]) rounds).schema.formula
      (branchFrame ctx n d m tag piece (callerFrame ctx n host)) := by
  apply equiv_of_witnesses s.decl s.shape s.schema _ rounds
  intro strict o ρ
  constructor
  · rintro ⟨δ, η, ext, bound, use, full⟩
    obtain ⟨γ, he, frame⟩ := s.push bound (Holds.append.mp use).2 full
    exact ⟨γ, agree ext he, frame⟩
  · rintro ⟨γ, ext, out⟩
    obtain ⟨δ, η, he, rest⟩ := s.pull out
    exact ⟨δ, η, agree ext he, rest⟩

/-- For every external assignment and every opaque oracle, preserve both
    formula decisions. The inserted transfers must jointly follow from the
    retained frame, independently of the removed returns. -/
theorem equiv (rounds : Nat)
    (branches : checkExits (insertedBranches br tag (remapRegionHygienic m (tag ++ "_body") d.body))
      (branchFrame ctx n d m tag piece (callerFrame ctx n host)) (ctx.plug [n]).extVars = .accept) :
    Formula.ExtEquiv (ctx.plug [n]).extVars (deriveComposite (ctx.plug [n]) rounds).schema.formula
      (deriveComposite host rounds).schema.formula := by
  have canon := composite_inline_extEquiv host rounds
  rw [s.ext] at canon
  have jumps := checkExits_equiv branches rfl s.parts
  exact (s.frame_equiv rounds).trans (jumps.symm.trans canon)

end CFGExpansion

/-- The property specialization law is independent of how the exits
    reconnect. Only the inserted branch obligations are specific to a CFG. -/
theorem Specialization.cfg {call : IRNode} {original : CompositeDef}
    (localStep : Specialization ctx call n original d k)
    (plan : CFGExpansion ctx n d k m br tag piece host)
    (branches : checkExits (insertedBranches br tag (remapRegionHygienic m (tag ++ "_body") d.body))
      (branchFrame ctx n d m tag piece (callerFrame ctx n host)) (ctx.plug [n]).extVars = .accept)
    (rounds : Nat) :
    Formula.ExtEquiv (ctx.plug [call]).extVars (deriveComposite (ctx.plug [call]) rounds).schema.formula
      (deriveComposite host rounds).schema.formula := by
  rw [localStep.visible]
  exact (localStep.equiv rounds).trans (plan.equiv rounds branches)

#print axioms CFGExpansion.ext
#print axioms Specialization.cfg

end Essence.Inline
