import Essence.Morphism.Frame

/-! Reconstruct the call and definition witnesses from a physical splice. -/

namespace Essence.Inline

variable {n : IRNode} {d : CompositeDef} {ns : List IRNode} {m τ : SSAMap} {p : String} {ρ η : Env}

/-- Only retained nodes need new private namespaces. An omitted exit must
    recover its own bindings separately. -/
structure FlatBlock (d : CompositeDef) (ns : List IRNode) (kept : List IRNode := ns) : Prop where
  block : ∃ id args, d.body.blocks = [⟨id, args, ns⟩]
  flat : ∀ n ∈ ns, Leaf n
  separate : ∀ n ∈ kept, ∀ x y, nsVar n.id x ≠ valTVar y
  ports : Ports (d.boundary.operands ++ d.boundary.results) ((nodesFormula kept).append d.delegation.formula)
  generic : d.boundary.inputTypes = []
  regions : d.boundary.regions = []
  successors : d.boundary.successors = []
  table : d.boundary.isSymbolTable = false

variable {keptNodes : List IRNode}

private theorem FlatBlock.bindings (h : FlatBlock d ns keptNodes) (ok : trim d ns = .ok keptNodes)
    (fits : ∀ s ∈ d.boundary.operands ++ d.boundary.results, Fits η s) (o : ExtOracle)
    (delegated : d.delegation.formula.Accepts o η) :
    d.bindingFormula.Accepts o η := by
  have direct (row) (hr : row ∈ d.body.returnRows) : row = d.boundary.results.flatMap Prod.snd := by
    obtain ⟨id, args, block⟩ := h.block
    unfold IRRegion.returnRows at hr
    split at hr <;> try contradiction
    obtain ⟨b, hb, ret⟩ := List.mem_filterMap.mp hr
    rw [block, List.mem_singleton] at hb
    subst b
    unfold trim at ok
    split at ok
    · rename_i last; simp [IRBlock.returned?, blockTerminator?, last] at ret
    rename_i t last
    have nil := (h.flat t (List.mem_of_getLast? last)).successors
    split at ok
    · rename_i no
      simp [IRBlock.returned?, blockTerminator?, last, guard, show t.schema.mechanisms.placement.returnLike = false by simpa using no] at ret
      contradiction
    rename_i yes
    split at ok <;> try contradiction
    rename_i matchRet
    simp [IRBlock.returned?, blockTerminator?, last, guard, nil, show t.schema.mechanisms.placement.returnLike = true by simpa using yes] at ret
    simp [nodeAllOperands, nil] at matchRet
    exact ret.symm.trans matchRet.1
  have returns := (returnBindings_iff η _ d.body.returnRows).mpr
    (fun row hr => congrArg (List.map (η.tVal ∘ valTVar)) (direct row hr))
  simp only [CompositeDef.bindingFormula, h.table, bindSymbolTableDefs]
  exact ⟨(satCore_append ..).mpr ⟨(satCore_append ..).mpr ⟨Ports.boundary h.generic fits, by simp [satCore]⟩,
    (satCore_append ..).mpr ⟨returns, delegated.1⟩⟩, delegated.2⟩

private theorem FlatBlock.body (h : FlatBlock d ns keptNodes) :
    compositeInlinedFormula d = (nodesFormula ns).append d.bindingFormula := by
  obtain ⟨id, args, block⟩ := h.block
  have edges : (IRBlock.mk id args ns).forwarded = [] := by
    simp only [IRBlock.forwarded, blockTerminator?]
    cases last : ns.getLast? with
    | none => rfl
    | some t => simp [(h.flat t (List.mem_of_getLast? last)).successors]
  simp [compositeInlinedFormula, regionFormula, IRRegion.forwardingFormula,
    successorEdges, successorFacts, block, edges, blocksFormula, Formula.append, Formula.empty]

/-- Successful input and output binding with the group lengths checked by the
    inliner. The first splice has no prior redirects. -/
structure Plan (n : IRNode) (d : CompositeDef) (m τ : SSAMap) : Prop where
  inputs : n.operandVals.map List.length = d.boundary.operands.map (·.2.length)
  outputs : n.resultVals.map List.length = d.boundary.results.map (·.2.length)
  unique : (nodeAllResults n).Nodup
  bind : ∃ args, bindValGroups [] (d.boundary.operands.map Prod.snd) n.operandVals = some args ∧
    bindResults args [] ((d.boundary.results.flatMap Prod.snd).zip (nodeAllResults n)) = .ok (m, τ)

theorem Plan.realize (h : Plan n d m τ) (b : n.BoundTo d ρ η) : Realizes n d ρ η [] m τ := by
  obtain ⟨_, ins, outs⟩ := h.bind
  exact realizes b ins outs (by simp [satCore, SSA.equalities]) h.unique (by simp)

/-- The ordering of the providers is independent of the type assignment. -/
private theorem Plan.order (h : Plan n d m τ) : Realizes n d Env.default Env.default [] m τ := by
  have lens (xs : List (List ValueId)) (gs : List Group)
      (len : xs.map List.length = gs.map (·.2.length)) :
      xs.map (List.map (Env.default.tVal ∘ valTVar)) =
        gs.map (fun s => s.2.map (Env.default.tVal ∘ valTVar)) := by
    simpa [Function.comp_def] using defaultGroups
      (xs := xs) (ys := gs.map Prod.snd) (by simpa [Function.comp_def] using len)
  exact h.realize ⟨⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩,
    lens _ _ h.inputs, lens _ _ h.outputs⟩

private theorem Plan.bound (h : Plan n d m τ) (eq : satCore ρ (SSA.equalities τ))
    {δ : Env} (names : δ.under n.id = η) (same : ∀ x, δ.tVal (valTVar x) = ρ.tVal (valTVar x))
    (vals : ∀ x, ρ.tVal (valTVar (mapHygienicVal m p x)) = η.tVal (valTVar x)) : n.BoundTo d δ η := by
  refine ⟨by rw [names]; exact Env.agreeOnExt_refl _ _, ?_, ?_⟩
  · rw [← h.order.operands p]
    simp [Function.comp_def, same, vals]
  · have res := congrArg (List.map (List.map (ρ.tVal ∘ valTVar))) (h.order.results p)
    simpa [Function.comp_def, SSA.typed eq, vals, same] using res.symm

/-- After substitution a redirected result may be unobserved. Reconstruct its
    old type from the final provider without changing any live obligation. -/
def Hidden (τ : SSAMap) (f : Formula) (e : ExtVars) : Prop :=
  ∀ a, redirected τ a ≠ a → valTVar a ∉ f.support.tVars ++ e.tVars

private theorem Hidden.restore {f e} (h : Hidden τ f e) (plan : Plan n d m τ) (ρ : Env) :
    ∃ γ, satCore γ (SSA.equalities τ) ∧ Env.agreeOnExt f.support ρ γ ∧ Env.agreeOnExt e ρ γ := by
  obtain ⟨t, ht, keep⟩ := extendValues valTVar (fun v => ρ.tVal (valTVar (redirected τ v))) ρ.tVal
    (fun x y eq => by simp only [valTVar, String.append_right_inj] at eq; rw [eq])
  have same (v) (hv : v ∈ f.support.tVars ++ e.tVars) : ρ.tVal v = t v := by
    by_cases ex : ∃ x, valTVar x = v
    · obtain ⟨x, rfl⟩ := ex
      have eq : redirected τ x = x := Classical.byContradiction fun ne => h x ne hv
      rw [ht, eq]
    · exact (keep _ (not_exists.mp ex)).symm
  refine ⟨{ ρ with tVal := t }, ?_,
    ⟨fun v hv => same v (List.mem_append_left _ hv), fun _ _ => rfl, fun _ _ => rfl⟩,
    ⟨fun v hv => same v (List.mem_append_right _ hv), fun _ _ => rfl, fun _ _ => rfl⟩⟩
  rw [satCore, SSA.equalities, List.forall_mem_map]
  rintro ⟨a, b⟩ hab
  obtain ⟨_, _, outs⟩ := plan.bind
  have norm := bindResults_normalized outs (by simp [Normalized]) plan.unique (by simp)
  obtain ⟨ha, hb⟩ := norm _ _ hab
  simp [satConstraint, ht, ha, hb]

variable {ctx : BlockContext} {k : Nat}

def expanded (ctx : BlockContext) (m τ : SSAMap) (p : String) (ns : List IRNode) :=
  redirectResults (ctx.plug (remapNodesHygienic m p ns)) τ

def kept (base : Formula) (τ : SSAMap) :=
  base.append ⟨SSA.equalities τ, []⟩

/-- Local premises at one use. Only the untouched frame, the delegated links
    and the names of observations are compared across the splice. -/
structure Splice (ctx : BlockContext) (n : IRNode) (d : CompositeDef) (k : Nat)
    (m τ : SSAMap) (p : String) (ns : List IRNode) (source : List IRNode := ns)
    (dst : BlockContext := ctx) (r : Relay := Relay.fromBindings (ctx.plug [n]) n.id d)
    (base : Formula := r.remainder ctx n) : Prop where
  decl : n.schema = (deriveComposite d k).schema
  shape : checkNodeSegments_L3 n = true
  leaf : Leaf n
  free : propertyPins n = .empty
  block : FlatBlock d source ns
  forward : ∃ targets, Binding.transport (PropertyLinks.through d.boundary.properties n.id p)
      ctx.host.boundary.properties = some targets ∧
    dst = { ctx with host.boundary.properties := targets }
  plan : Plan n d m τ
  schema : (n.schema.contract.prefixed n.id).Hygienic (ctx.useFrame n)
    (ctx.plug [n]).extVars.tVars (ctx.plug [n]).extVars.rVars
  wiring : r.Matches ctx dst n d m p ns base
  call : Apart (nsVar n.id) base (ctx.plug [n]).extVars
  fresh : Fresh m p (kept base τ) (ctx.plug [n]).extVars
  hidden : Hidden τ (compositeInlinedFormula (expanded dst m τ p ns)) (ctx.plug [n]).extVars
  links : (dst.plug (remapNodesHygienic m p ns)).delegation.formula = (expanded dst m τ p ns).delegation.formula
  symbols : (expanded dst m τ p ns).symbolRequirements = (ctx.plug [n]).symbolRequirements

variable {dst : BlockContext} {r : Relay} {base : Formula}
variable {strict : Bool} {o : ExtOracle}

theorem Holds.core {f} (h : Holds strict o ρ f) : satCore ρ f.core := by
  cases strict <;> simp [Holds, Formula.Accepts, Formula.Rejects] at h <;> exact h.1

theorem Holds.of_accepts {f : Formula} (h : f.Accepts o ρ) : Holds strict o ρ f := by
  cases strict
  · exact Formula.accepts_not_rejects h
  · exact h

variable {xs : List IRNode}

private theorem Splice.split (s : Splice ctx n d k m τ p ns xs dst r base)
    (eq : satCore ρ (SSA.equalities τ)) :
    Holds strict o ρ (compositeInlinedFormula (expanded dst m τ p ns)) ↔
    Holds strict o ρ (nodesFormula (remapNodesHygienic m p ns)) ∧
      Holds strict o ρ base ∧ satCore ρ (r.after p) := by
  have redir := SSA.formula eq (dst.plug (remapNodesHygienic m p ns)) s.links o
  have parts := dst.split_formula (remapNodesHygienic m p ns) o ρ
  exact (Holds.congr redir).trans ((Holds.congr parts).trans
    (Holds.append.trans (and_congr Iff.rfl s.wiring.2.2.split)))

/-- Forget the exit in the forward direction. In reverse, reconstitute its
    private witness with the same oracle, boundary and retained constraints. -/
private theorem FlatBlock.project (h : FlatBlock d xs ns) (cut : trim d xs = .ok ns)
    (strict : Bool) (o : ExtOracle) :
    (∀ a ∈ ns, Leaf a) ∧
    (∀ η, Holds strict o η (compositeInlinedFormula d) → Holds strict o η (nodesFormula ns)) ∧
    (∀ η, Holds strict o η (exitFrame d ns) →
      ∃ ζ, Env.agreeOnExt d.extVars η ζ ∧ Holds strict o ζ (compositeInlinedFormula d)) := by
  rw [h.body]
  rcases trim_sound cut with rfl | ⟨t, rfl, _, _, check⟩
  · exact ⟨h.flat, fun _ w => (Holds.append.mp w).1, fun η w => ⟨η, Env.agreeOnExt_refl _ _, w⟩⟩
  rw [BlockContext.nodes_append]
  refine ⟨fun a ha => h.flat a (List.mem_append_left _ ha),
    fun _ w => (Holds.append.mp (Holds.append.mp w).1).1, ?_⟩
  intro η w
  obtain ⟨ζ, ext, keep, exit⟩ := checkExits_restore check rfl w
  obtain ⟨body, bindings⟩ := Holds.append.mp
    ((Holds.congr ((exitFrame d ns).congr_support o keep)).mp w)
  exact ⟨ζ, ext, Holds.append.mpr ⟨Holds.append.mpr ⟨body, exit⟩, bindings⟩⟩

private theorem Splice.witnesses (s : Splice ctx n d k m τ p ns xs dst r base) (cut : trim d xs = .ok ns)
    (strict : Bool) (o : ExtOracle) (ρ : Env) :
    (∃ δ η, Env.agreeOnExt (ctx.plug [n]).extVars ρ δ ∧ n.BoundTo d δ η ∧
      Holds strict o δ (ctx.useFrame n) ∧ Holds strict o η (compositeInlinedFormula d)) ↔
    ∃ γ, Env.agreeOnExt (ctx.plug [n]).extVars ρ γ ∧
      Holds strict o γ (compositeInlinedFormula (expanded dst m τ p ns)) := by
  obtain ⟨relay, before, _⟩ := s.wiring
  obtain ⟨flat, forget, restore⟩ := s.block.project cut strict o
  simp only [BlockContext.useFrame, Holds.append]
  constructor
  · rintro ⟨δ, η, ext, b, ⟨_, frame⟩, full⟩
    have body := forget η full
    obtain ⟨rest, publicEq⟩ := before.split.mp frame
    have fieldEq : satCore η r.equations := by
      have links := (Holds.append.mp full).2.core
      rw [CompositeDef.bindingFormula, relay.links] at links
      exact ((satCore_append ..).mp ((satCore_append ..).mp links).2).2
    have real := s.plan.realize b
    obtain ⟨γ, maps, hf, he⟩ := real.push s.fresh ns
    have kδ : Holds strict o δ (kept base τ) :=
      Holds.append.mpr ⟨rest, Holds.of_accepts ⟨real.equations, rfl⟩⟩
    have kγ := (Holds.congr ((kept base τ).congr_support o hf)).mp kδ
    obtain ⟨keep, eq⟩ := Holds.append.mp kγ
    have routed := (relay.route b fieldEq he (relay.renamed maps)).mp publicEq
    exact ⟨γ, agree ext he, (s.split eq.core).mpr
      ⟨(Holds.congr (maps.formula flat o)).mpr body, keep, routed⟩⟩
  · rintro ⟨γ, ext, out⟩
    obtain ⟨σ, eq, same, he⟩ := s.hidden.restore s.plan γ
    obtain ⟨ψ, maps⟩ := pull m p σ s.block.separate
    obtain ⟨nodes, rest, routed⟩ := (s.split eq).mp
      ((Holds.congr (Formula.congr_support _ o same)).mp out)
    have body := (Holds.congr (maps.formula flat o)).mp nodes
    obtain ⟨η, fixed, ssa, fits, fieldEq, targets⟩ := relay.bind s.block.ports maps
    obtain ⟨δ, hf, hd, vals, t, i, r⟩ := s.call.insert
      (fun _ _ e => (String.append_right_inj _).mp e) σ η
    have names : δ.under n.id = η := by
      simp only [Env.under, Function.comp_def, t, i, r]
    have b := s.plan.bound (p := p) eq names vals (fun x => (maps.values x).trans (ssa x).symm)
    have site := s.leaf.attach s.free s.decl names b fits o
    have sameExt : Env.agreeOnExt (ctx.plug [n]).extVars δ σ := Env.agreeOn_symm hd
    have publicEq := (relay.route b fieldEq sameExt targets).mpr routed
    have frame := before.split.mpr ⟨(Holds.congr (base.congr_support o hf)).mp rest, publicEq⟩
    have retained : Holds strict o η (exitFrame d ns) := by
      rw [exitFrame, Holds.append]
      exact ⟨(Holds.congr (Formula.congr_support _ o fixed)).mp body,
        Holds.of_accepts (s.block.bindings cut fits o (by rw [relay.links]; exact ⟨fieldEq, rfl⟩))⟩
    obtain ⟨ζ, keep, full⟩ := restore η retained
    have bound := n.bound_groups s.decl s.shape (agree b.1 keep)
      ((satCore_append ..).mp site.1).1 ((satCore_append ..).mp full.core).2
    exact ⟨δ, ζ, agree (agree ext he) hd, bound,
      ⟨Holds.of_accepts site, frame⟩, full⟩

/-- The same two witness transports establish the contextual result for
    both forms of physical expansion. -/
theorem equiv_of_witnesses {out : Formula}
    (decl : n.schema = (deriveComposite d k).schema) (shape : checkNodeSegments_L3 n = true)
    (schema : (n.schema.contract.prefixed n.id).Hygienic (ctx.useFrame n)
      (ctx.plug [n]).extVars.tVars (ctx.plug [n]).extVars.rVars)
    (witnesses : ∀ strict o ρ,
      (∃ δ η, Env.agreeOnExt (ctx.plug [n]).extVars ρ δ ∧ n.BoundTo d δ η ∧
        Holds strict o δ (ctx.useFrame n) ∧ Holds strict o η (compositeInlinedFormula d)) ↔
      ∃ γ, Env.agreeOnExt (ctx.plug [n]).extVars ρ γ ∧ Holds strict o γ out)
    (rounds : Nat) :
    Formula.ExtEquiv (ctx.plug [n]).extVars (deriveComposite (ctx.plug [n]) rounds).schema.formula
      out := by
  constructor
  · intro o ρ
    rw [(ctx.abstraction decl shape schema rounds o ρ).1]
    exact witnesses true o ρ
  · intro o ρ
    rw [(ctx.abstraction decl shape schema rounds o ρ).2]
    classical
    apply Decidable.not_iff_not.mp
    simpa [Holds, Formula.AllReject, Classical.not_forall, not_imp, exists_and_left] using witnesses false o ρ

/-- Rebinding changes property targets and redirects SSA results. Neither
    operation changes the list of public variables. -/
theorem Splice.ext (s : Splice ctx n d k m τ p ns xs dst r base) :
    (expanded dst m τ p ns).extVars = (ctx.plug [n]).extVars := by
  have symbols := s.symbols
  unfold CompositeDef.symbolRequirements at symbols
  simp only [CompositeDef.extVars, symbols]
  obtain ⟨targets, ok, rfl⟩ := s.forward
  have fields := congrArg (List.flatMap PropertySlot.variables) (Binding.transport_keys _ ok)
  simp only [List.flatMap_map] at fields
  cases τ <;> simp [expanded, redirectResults, BlockContext.plug, CompositeBoundary.extVars,
    List.filterMap_map, Function.comp_def, fields]

#print axioms Splice.ext

/-- Under structural hygiene and actual binding, physical expansion of a flat
    single block preserves both decisions for every oracle and external assignment.
    No whole-graph refinement verdict is assumed in either direction. -/
theorem Splice.equiv (s : Splice ctx n d k m τ p ns xs dst r base) (rounds : Nat)
    (cut : trim d xs = .ok ns) :
    Formula.ExtEquiv (ctx.plug [n]).extVars (deriveComposite (ctx.plug [n]) rounds).schema.formula
      (deriveComposite (expanded dst m τ p ns) rounds).schema.formula := by
  have canon := composite_inline_extEquiv (expanded dst m τ p ns) rounds
  rw [s.ext] at canon
  exact (equiv_of_witnesses s.decl s.shape s.schema (s.witnesses cut) rounds).trans canon

end Essence.Inline
