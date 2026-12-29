import Essence.Morphism.CFGSplice
import Essence.Morphism.Splice

/-! Relate a derived use to the actual continuation splice, including
    the private constraints of every removed and inserted transfer. -/

namespace Essence.Inline

/-- Caller results become continuation arguments. Keep their types even
    when no other caller node observes them. -/
def continuationVars (e : ExtVars) (n : IRNode) : ExtVars :=
  { e with tVars := e.tVars ++ (nodeAllResults n).map valTVar }

/-- Constraints available before providing any of the new branch witnesses. -/
def branchFrame (ctx : BlockContext) (n : IRNode) (d : CompositeDef) (m : SSAMap)
    (tag : String) (piece : IRRegion) : Formula :=
  let ns := remapNodesHygienic m (tag ++ "_body") (retainedNodes d.body.blocks)
  (ctx.frame [n]).append ((nodesFormula ns).append piece.forwardingFormula)

/-- Local conditions for one multi-block expansion. A successful structural
    split alone cannot discharge an arbitrary branch declaration. -/
structure CFGExpansion (ctx : BlockContext) (n : IRNode) (d : CompositeDef) (k : Nat)
    (m : SSAMap) (br : OpSchema) (tag : String) (piece : IRRegion) (host : CompositeDef) : Prop where
  decl : n.schema = (deriveComposite d k).schema
  shape : checkNodeSegments_L3 n = true
  regions : n.regions = []
  successors : n.successors = []
  boundary : ValueBoundary d
  inputs : n.operandVals.map List.length = d.boundary.operands.map (·.2.length)
  outputs : n.resultVals.map List.length = d.boundary.results.map (·.2.length)
  bind : bindValGroups [] (d.boundary.operands.map Prod.snd) n.operandVals = some m
  kind : d.body.kind = .ssaCFG
  many : d.body.blocks.length > 1
  entry : entryBlockHasNoPreds d.body = true
  representative : d.boundary.results.flatMap Prod.snd ∈ d.body.returnRows
  flat : ∀ x ∈ retainedNodes d.body.blocks, FlatNode x
  separate : ∀ x ∈ retainedNodes d.body.blocks, ∀ a b, nsVar x.id a ≠ valTVar b
  ports : Ports (d.boundary.operands ++ d.boundary.results) (nodesFormula (retainedNodes d.body.blocks))
  schema : (n.schema.contract.prefixed n.id).Hygienic (ctx.useFrame n)
    (ctx.plug [n]).extVars.tVars (ctx.plug [n]).extVars.rVars
  call : Apart (nsVar n.id) (ctx.frame [n]) (ctx.plug [n]).extVars
  fresh : Fresh m (tag ++ "_body") (ctx.frame [n]) (continuationVars (ctx.plug [n]).extVars n)
  exits : dischargeCFGExits d = .ok ()
  split : splitCFG br tag (remapRegionHygienic m (tag ++ "_body") d.body) (nodeAllResults n) = .ok piece
  insert : insertAt ctx piece = .ok host
  suffix : ctx.postNodes ≠ []
  outer : SeparateTargets (ctx.plug [n]).body piece
  inner : SeparateTargets piece (ctx.plug [n]).body
  defs : bindSymbolTableDefs ctx.host.boundary.isSymbolTable host.body =
    bindSymbolTableDefs ctx.host.boundary.isSymbolTable (ctx.plug [n]).body
  links : host.delegation.formula = (ctx.plug [n]).delegation.formula
  ext : host.extVars = (ctx.plug [n]).extVars

variable {ctx : BlockContext} {n : IRNode} {d host : CompositeDef} {k : Nat}
  {m : SSAMap} {br : OpSchema} {tag : String} {piece : IRRegion}
  {ρ η : Env} {strict : Bool} {o : ExtOracle}

namespace CFGExpansion

variable (s : CFGExpansion ctx n d k m br tag piece host)
include s

theorem splice : CFGSplice ctx n piece host :=
  ⟨⟨br, tag, m, d.body, s.split⟩, s.insert, s.suffix, s.outer, s.inner⟩

theorem parts (strict : Bool) (o : ExtOracle) (ρ : Env) :
    Holds strict o ρ (compositeInlinedFormula host) ↔
      Holds strict o ρ (branchFrame ctx n d m tag piece) ∧
      Holds strict o ρ (nodesFormula (insertedBranches br tag (remapRegionHygienic m (tag ++ "_body") d.body))) := by
  rw [s.splice.formula s.defs s.links]
  simp only [regionFormula, branchFrame, Holds.append, splitCFG_nodes s.split]
  exact ⟨fun ⟨a, ⟨b, c⟩, e⟩ => ⟨⟨a, b, e⟩, c⟩, fun ⟨⟨a, b, e⟩, c⟩ => ⟨a, ⟨b, c⟩, e⟩⟩

/-- The new branch variables are still absent here. Only caller results
    and inputs cross the private SSA namespace boundary. -/
private theorem push (bound : n.BoundTo d ρ η) (frame : Holds strict o ρ (ctx.frame [n]))
    (full : Holds strict o η (compositeInlinedFormula d)) :
    ∃ γ, Env.agreeOnExt (ctx.plug [n]).extVars ρ γ ∧ Holds strict o γ (branchFrame ctx n d m tag piece) := by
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
    ⟨edges.core, by rw [types]; exact (returnBindings_iff ..).mp rows⟩
  simp only [branchFrame, Holds.append]
  exact ⟨γ, ext, (Holds.congr (Formula.congr_support _ o hf)).mp frame,
    (Holds.congr (maps.flat_formula s.flat o)).mpr kept, (holdsForwarding ..).mpr ⟨forward,
      (splitCFG_checks s.kind s.many s.entry s.split maps.values strict o).mpr ((holdsForwarding ..).mp edges).2⟩⟩

/-- The representative row recovers the old result types without assuming
    the call is bound. Every other exit must agree with this same row. -/
private theorem pull (frame : Holds strict o ρ (branchFrame ctx n d m tag piece)) :
    ∃ δ η, Env.agreeOnExt (ctx.plug [n]).extVars ρ δ ∧ n.BoundTo d δ η ∧
      Holds strict o δ (ctx.useFrame n) ∧ Holds strict o η (compositeInlinedFormula d) := by
  simp only [branchFrame, Holds.append] at frame
  obtain ⟨caller, kept, edges⟩ := frame
  obtain ⟨ψ, maps⟩ := Inline.pull m (tag ++ "_body") ρ s.separate
  have nodes := (Holds.congr (maps.flat_formula s.flat o)).mp kept
  obtain ⟨η, fixed, ssa, fits⟩ := s.ports.fill ψ
  have vals (x) := (maps.values x).trans (ssa x).symm
  obtain ⟨old, rows⟩ := (splitCFG_types s.kind s.many s.entry s.split vals).mp edges.core
  have rep := rows _ s.representative
  have ret := (returnBindings_iff η (d.boundary.results.flatMap Prod.snd) d.body.returnRows).mpr
    (fun row hr => (rows row hr).trans rep.symm)
  obtain ⟨δ, hf, hd, same, t, i, r⟩ := s.call.insert (fun _ _ e => (String.append_right_inj _).mp e) ρ η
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
  have site := s.boundary.attach s.decl s.regions s.successors names bound fits o
  have retained : Holds strict o η (cfgFrame d (partitionExits d.body.blocks).1) :=
    Holds.append.mpr ⟨Holds.append.mpr ⟨(Holds.congr (Formula.congr_support _ o fixed)).mp nodes,
      (holdsForwarding ..).mpr ⟨old, (splitCFG_checks s.kind s.many s.entry s.split vals strict o).mp
        ((holdsForwarding ..).mp edges).2⟩⟩, Holds.of_accepts (s.boundary.bindings fits ret o)⟩
  obtain ⟨ζ, obs, full⟩ := retained.transport (cfgExits_equiv d s.exits).symm
  have publicVars : Env.agreeOnExt d.extVars η ζ := ⟨fun v hv => obs.1 v (List.mem_append_left _ hv), obs.2⟩
  have result := n.bound_groups s.decl s.shape (agree bound.1 publicVars)
    ((satCore_append ..).mp site.1).1 ((satCore_append ..).mp full.core).2
  exact ⟨δ, ζ, hd, result, Holds.append.mpr ⟨Holds.of_accepts site,
    (Holds.congr (Formula.congr_support _ o hf)).mp caller⟩, full⟩

/-- Even if the new branches have unresolved checks, the entire remaining
    frame is equivalent to the original use at the caller boundary. -/
theorem frame_equiv (rounds : Nat) :
    Formula.ExtEquiv (ctx.plug [n]).extVars (deriveComposite (ctx.plug [n]) rounds).schema.formula
      (branchFrame ctx n d m tag piece) := by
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
      (branchFrame ctx n d m tag piece) (ctx.plug [n]).extVars = .accept) :
    Formula.ExtEquiv (ctx.plug [n]).extVars (deriveComposite (ctx.plug [n]) rounds).schema.formula
      (deriveComposite host rounds).schema.formula := by
  have canon := composite_inline_extEquiv host rounds
  rw [s.ext] at canon
  have jumps := checkExits_equiv branches rfl s.parts
  exact (s.frame_equiv rounds).trans (jumps.symm.trans canon)

end CFGExpansion
end Essence.Inline
