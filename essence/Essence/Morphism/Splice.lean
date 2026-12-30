import Essence.Morphism.Exit

/-! Reconstruct the call and definition witnesses from a physical splice. -/

namespace Essence.Inline

variable {n : IRNode} {d : CompositeDef} {ns : List IRNode} {m τ : SSAMap} {p : String} {ρ η : Env}

abbrev Group := PortSlot × List ValueId
def Ports.ranges (gs : List Group) := gs.map fun s => (s.1.rangeVar, s.2)
def Ports.elements (gs : List Group) := gs.filterMap fun s =>
  match s.1.elemVar?, s.2 with
  | some v, [x] => some (v, x)
  | _, _ => none

/-- A public variable has a single source. Repeated exports are permitted.
    A collision with the body could constrain a private variable after hiding. -/
structure Ports (gs : List (PortSlot × List ValueId)) (f : Formula) : Prop where
  groups (s) : s ∈ gs → (Ports.ranges gs).lookup s.1.rangeVar = some s.2
  single (s) : s ∈ gs → ∀ v x, s.1.elemVar? = some v → s.2 = [x] → (Ports.elements gs).lookup v = some x
  localR (v) : v ∈ f.support.rVars → (Ports.ranges gs).lookup v = none
  localT (v) : v ∈ f.support.tVars → (Ports.elements gs).lookup v = none
  ssa (x) : (Ports.elements gs).lookup (valTVar x) = none

def Fits (η : Env) (s : Group) : Prop :=
  η.rVal s.1.rangeVar = s.2.map (η.tVal ∘ valTVar) ∧
  ∀ v x, s.1.elemVar? = some v → s.2 = [x] → η.tVal v = η.tVal (valTVar x)

theorem Ports.fill {gs f} (ok : Ports gs f) (η : Env) :
    ∃ γ : Env, Env.agreeOnExt f.support η γ ∧ (∀ x, γ.tVal (valTVar x) = η.tVal (valTVar x)) ∧
      ∀ s ∈ gs, Fits γ s := by
  let γ : Env := { η with
    tVal := fun v => (((Ports.elements gs).lookup v).map (η.tVal ∘ valTVar)).getD (η.tVal v)
    rVal := fun v => (((Ports.ranges gs).lookup v).map (List.map (η.tVal ∘ valTVar))).getD (η.rVal v) }
  have same (x) : γ.tVal (valTVar x) = η.tVal (valTVar x) := by simp [γ, ok.ssa]
  refine ⟨γ, ⟨fun v hv => ?_, fun _ _ => rfl, fun v hv => ?_⟩, same, fun s hs => ⟨?_, ?_⟩⟩
  · simp [γ, ok.localT v hv]
  · simp [γ, ok.localR v hv]
  · rw [show γ.tVal ∘ valTVar = η.tVal ∘ valTVar from funext same]
    simp [γ, ok.groups s hs]
  · intro v x ev xs
    rw [same]
    simp [γ, ok.single s hs v x ev xs]

private theorem values {r : VarId} {vs : List ValueId} (h : ρ.rVal r = vs.map (ρ.tVal ∘ valTVar)) :
    satCore ρ (bindValues r vs) := by
  simp only [satCore, bindValues, List.forall_mem_cons, List.forall_mem_map]
  refine ⟨by simp [satConstraint, IntExpr.eval, h], ?_⟩
  rintro ⟨x, i⟩ hi
  obtain ⟨_, lt, eq⟩ := List.mem_zipIdx hi
  have bound : i < vs.length := by simpa using lt
  have atIdx : x = vs[i] := by simpa using eq
  simp [satConstraint, IntExpr.eval, h, List.getElem?_eq_getElem bound, atIdx]

private theorem boundary {b : CompositeBoundary} (generic : b.inputTypes = [])
    (fits : ∀ s ∈ b.operands ++ b.results, Fits η s) : satCore η (boundaryBindings b) := by
  rw [List.forall_mem_append] at fits
  simp only [boundaryBindings, generic, List.filterMap_nil, List.append_nil, satCore_append, satCore_foldBindings]
  refine ⟨⟨by simp [satCore], fun s hs => ⟨values (fits.1 s hs).1, ?_⟩⟩,
    by simp [satCore], fun s hs => ⟨values (fits.2 s hs).1, ?_⟩⟩
  all_goals
    split
    · rename_i v x ev xs
      simp only [satCore, List.forall_mem_singleton, satConstraint]
      first | exact (fits.1 s hs).2 _ _ ev xs | exact (fits.2 s hs).2 _ _ ev xs
    · simp [satCore]

private theorem site {gs : List Group} {vs : List (List ValueId)} (names : ρ.under n.id = η)
    (types : vs.map (List.map (ρ.tVal ∘ valTVar)) = gs.map fun s => s.2.map (η.tVal ∘ valTVar))
    (fits : ∀ s ∈ gs, Fits η s) :
    ∀ s ∈ (gs.map Prod.fst).zip vs, satCore ρ (bindPortSlot n.id s.1 s.2) := by
  induction gs generalizing vs with
  | nil => simp
  | cons s gs ih =>
    cases vs with
    | nil => simp
    | cons xs vs =>
      simp only [List.map_cons, List.cons.injEq, List.forall_mem_cons] at types fits
      simp only [List.map_cons, List.zip_cons_cons, List.forall_mem_cons, bindPortSlot, satCore_append] at *
      refine ⟨⟨values ?_, ?_⟩, ih types.2 fits.2⟩
      · exact (congrArg (fun e => e.rVal s.1.rangeVar) names).trans (fits.1.1.trans types.1.symm)
      · split
        · rename_i v x ev
          have len := congrArg List.length types.1
          match h : s.2 with
          | [] | _ :: _ :: _ => simp [h] at len
          | [a] =>
            have eq : ρ.tVal (valTVar x) = η.tVal (valTVar a) := by simpa [h] using types.1
            simp only [satCore, List.forall_mem_singleton, satConstraint]
            exact (congrArg (fun e => e.tVal v) names).trans ((fits.1.2 v a ev h).trans eq.symm)
        · simp [satCore]

/-- A value-only interface. The private body may still contain arbitrary
    properties, opaque verifiers and control flow. -/
structure ValueBoundary (d : CompositeDef) : Prop where
  generic : d.boundary.inputTypes = []
  properties : d.boundary.properties = []
  regions : d.boundary.regions = []
  successors : d.boundary.successors = []
  table : d.boundary.isSymbolTable = false
  noUses : collectUnresolvedSymUsesRegion d.boundary.isSymbolTable d.body = []

theorem ValueBoundary.bindings (h : ValueBoundary d)
    (fits : ∀ s ∈ d.boundary.operands ++ d.boundary.results, Fits η s)
    (returns : satCore η (returnBindings (d.boundary.results.flatMap Prod.snd) d.body.returnRows))
    (o : ExtOracle) : d.bindingFormula.Accepts o η := by
  simp only [CompositeDef.bindingFormula, h.table, bindSymbolTableDefs,
    d.delegation_empty h.properties h.regions h.successors, Formula.empty]
  exact ⟨(satCore_append ..).mpr ⟨(satCore_append ..).mpr ⟨boundary h.generic fits, by simp [satCore]⟩,
    (satCore_append ..).mpr ⟨returns, by simp [satCore]⟩⟩, rfl⟩

/-- Only retained nodes need new private namespaces. An omitted exit must
    recover its own bindings separately. -/
structure FlatBlock (d : CompositeDef) (ns : List IRNode) (kept : List IRNode := ns) : Prop where
  block : ∃ id args, d.body.blocks = [⟨id, args, ns⟩]
  flat : ∀ n ∈ ns, Leaf n
  separate : ∀ n ∈ kept, ∀ x y, nsVar n.id x ≠ valTVar y
  ports : Ports (d.boundary.operands ++ d.boundary.results) (nodesFormula kept)
  generic : d.boundary.inputTypes = []
  properties : d.boundary.properties = []
  regions : d.boundary.regions = []
  successors : d.boundary.successors = []
  table : d.boundary.isSymbolTable = false

variable {keptNodes : List IRNode}

private theorem FlatBlock.noUses (h : FlatBlock d ns keptNodes) :
    collectUnresolvedSymUsesRegion d.boundary.isSymbolTable d.body = [] := by
  obtain ⟨id, args, block⟩ := h.block
  suffices collectUnresolvedSymUsesNodes [] ns = [] by
    simp [collectUnresolvedSymUsesRegion, h.table, block, collectUnresolvedSymUsesBlocks, this]
  have flat := h.flat
  clear h block
  induction ns with
  | nil => simp [collectUnresolvedSymUsesNodes]
  | cons n ns ih =>
    rw [List.forall_mem_cons] at flat
    simp [collectUnresolvedSymUsesNodes, flat.1.uses, flat.1.regions,
      collectUnresolvedSymUsesRegions, ih flat.2]

private theorem FlatBlock.values (h : FlatBlock d ns keptNodes) : ValueBoundary d :=
  ⟨h.generic, h.properties, h.regions, h.successors, h.table, h.noUses⟩

private theorem FlatBlock.bindings (h : FlatBlock d ns keptNodes) (ok : trim d ns = .ok keptNodes)
    (fits : ∀ s ∈ d.boundary.operands ++ d.boundary.results, Fits η s) (o : ExtOracle) :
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
  exact h.values.bindings fits returns o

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

private theorem ValueBoundary.call {k} (h : ValueBoundary d)
    (decl : n.schema = (deriveComposite d k).schema) (reg : n.regions = []) (succ : n.successors = []) :
    Leaf n ∧ n.schema.properties = [] := by
  refine ⟨⟨reg, succ, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> rw [decl]
  · change d.boundary.regions.map _ = []; rw [h.regions]; rfl
  · exact h.successors
  · change d.delegation.branches = []
    rw [d.delegation_empty h.properties h.regions h.successors]
  · exact h.noUses
  · change d.boundary.properties.map _ = []; rw [h.properties]; rfl

theorem ValueBoundary.attach {k} (h : ValueBoundary d)
    (decl : n.schema = (deriveComposite d k).schema) (reg : n.regions = []) (succ : n.successors = [])
    (names : ρ.under n.id = η) (bound : n.BoundTo d ρ η)
    (fits : ∀ s ∈ d.boundary.operands ++ d.boundary.results, Fits η s) (o : ExtOracle) :
    (n.attachment []).Accepts o ρ := by
  have ops : n.schema.operands = d.boundary.operands.map Prod.fst := by rw [decl]; rfl
  have res : n.schema.results = d.boundary.results.map Prod.fst := by rw [decl]; rfl
  obtain ⟨leaf, props⟩ := h.call decl reg succ
  rw [List.forall_mem_append] at fits
  rw [leaf.binding]
  refine ⟨?_, by simp [props, PropertySlot.pending, evalOpaques]⟩
  simp only [ops, res, bindNodeProps, PropertySlot.pins, props, List.flatMap_nil, List.map_nil, List.append_nil,
    satCore_append, satCore_foldBindings]
  exact ⟨⟨by simp [satCore], site names bound.2.1 fits.1⟩, by simp [satCore], site names bound.2.2 fits.2⟩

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

def kept (ctx : BlockContext) (n : IRNode) (τ : SSAMap) :=
  (ctx.frame [n]).append ⟨SSA.equalities τ, []⟩

/-- Local premises at one use. Only the untouched frame, the delegated links
    and the names of observations are compared across the splice. -/
structure Splice (ctx : BlockContext) (n : IRNode) (d : CompositeDef) (k : Nat)
    (m τ : SSAMap) (p : String) (ns : List IRNode) (source : List IRNode := ns) : Prop where
  decl : n.schema = (deriveComposite d k).schema
  shape : checkNodeSegments_L3 n = true
  regions : n.regions = []
  successors : n.successors = []
  block : FlatBlock d source ns
  plan : Plan n d m τ
  schema : (n.schema.contract.prefixed n.id).Hygienic (ctx.useFrame n)
    (ctx.plug [n]).extVars.tVars (ctx.plug [n]).extVars.rVars
  call : Apart (nsVar n.id) (ctx.frame [n]) (ctx.plug [n]).extVars
  fresh : Fresh m p (kept ctx n τ) (ctx.plug [n]).extVars
  hidden : Hidden τ (compositeInlinedFormula (expanded ctx m τ p ns)) (ctx.plug [n]).extVars
  frame : ctx.frame [n] = ctx.frame (remapNodesHygienic m p ns)
  links : (ctx.plug (remapNodesHygienic m p ns)).delegation.formula = (expanded ctx m τ p ns).delegation.formula
  ext : (expanded ctx m τ p ns).extVars = (ctx.plug [n]).extVars

variable {strict : Bool} {o : ExtOracle}

theorem Holds.core {f} (h : Holds strict o ρ f) : satCore ρ f.core := by
  cases strict <;> simp [Holds, Formula.Accepts, Formula.Rejects] at h <;> exact h.1

theorem Holds.of_accepts {f : Formula} (h : f.Accepts o ρ) : Holds strict o ρ f := by
  cases strict
  · exact Formula.accepts_not_rejects h
  · exact h

variable {xs : List IRNode}

private theorem Splice.split (s : Splice ctx n d k m τ p ns xs) (eq : satCore ρ (SSA.equalities τ))
    (vals : ∀ x, ρ.tVal (valTVar (mapHygienicVal m p x)) = η.tVal (valTVar x)) :
    Holds strict o ρ (compositeInlinedFormula (expanded ctx m τ p ns)) ↔
    Holds strict o ρ (nodesFormula (remapNodesHygienic m p ns)) ∧ Holds strict o ρ (ctx.frame [n]) := by
  have order := s.plan.order
  have real : Realizes n d ρ η [] m τ :=
    ⟨order.operands, order.results, fun x y xy => by simpa [mapHygienicVal, xy] using (vals x).symm,
      eq, order.fixed, order.preserves⟩
  have h := real.splice_formula ctx p ns o s.frame s.links
  cases strict <;> simp [Holds, expanded, h.1, h.2]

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

private theorem Splice.witnesses (s : Splice ctx n d k m τ p ns xs) (cut : trim d xs = .ok ns)
    (strict : Bool) (o : ExtOracle) (ρ : Env) :
    (∃ δ η, Env.agreeOnExt (ctx.plug [n]).extVars ρ δ ∧ n.BoundTo d δ η ∧
      Holds strict o δ (ctx.useFrame n) ∧ Holds strict o η (compositeInlinedFormula d)) ↔
    ∃ γ, Env.agreeOnExt (ctx.plug [n]).extVars ρ γ ∧
      Holds strict o γ (compositeInlinedFormula (expanded ctx m τ p ns)) := by
  obtain ⟨flat, forget, restore⟩ := s.block.project cut strict o
  simp only [BlockContext.useFrame, Holds.append]
  constructor
  · rintro ⟨δ, η, ext, b, ⟨_, frame⟩, full⟩
    have body := forget η full
    have real := s.plan.realize b
    obtain ⟨γ, maps, hf, he⟩ := real.push s.fresh ns
    have kδ : Holds strict o δ (kept ctx n τ) :=
      Holds.append.mpr ⟨frame, Holds.of_accepts ⟨real.equations, rfl⟩⟩
    have kγ := (Holds.congr ((kept ctx n τ).congr_support o hf)).mp kδ
    obtain ⟨keep, eq⟩ := Holds.append.mp kγ
    exact ⟨γ, agree ext he, (s.split eq.core maps.values).mpr
      ⟨(Holds.congr (maps.formula flat o)).mpr body, keep⟩⟩
  · rintro ⟨γ, ext, out⟩
    obtain ⟨σ, eq, same, he⟩ := s.hidden.restore s.plan γ
    obtain ⟨ψ, maps⟩ := pull m p σ s.block.separate
    obtain ⟨nodes, frame⟩ := (s.split eq maps.values).mp
      ((Holds.congr (Formula.congr_support _ o same)).mp out)
    have body := (Holds.congr (maps.formula flat o)).mp nodes
    obtain ⟨η, fixed, ssa, fits⟩ := s.block.ports.fill ψ
    obtain ⟨δ, hf, hd, vals, t, i, r⟩ := s.call.insert
      (fun _ _ e => (String.append_right_inj _).mp e) σ η
    have names : δ.under n.id = η := by
      simp only [Env.under, Function.comp_def, t, i, r]
    have b := s.plan.bound (p := p) eq names vals (fun x => (maps.values x).trans (ssa x).symm)
    have site := s.block.values.attach s.decl s.regions s.successors names b fits o
    have retained : Holds strict o η (exitFrame d ns) := by
      rw [exitFrame, Holds.append]
      exact ⟨(Holds.congr (Formula.congr_support _ o fixed)).mp body,
        Holds.of_accepts (s.block.bindings cut fits o)⟩
    obtain ⟨ζ, keep, full⟩ := restore η retained
    have bound := n.bound_groups s.decl s.shape (agree b.1 keep)
      ((satCore_append ..).mp site.1).1 ((satCore_append ..).mp full.core).2
    exact ⟨δ, ζ, agree (agree ext he) hd, bound,
      ⟨Holds.of_accepts site, (Holds.congr (Formula.congr_support _ o hf)).mp frame⟩, full⟩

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

/-- Under structural hygiene and actual binding, physical expansion of a flat
    single block preserves both decisions for every oracle and external assignment.
    No whole-graph refinement verdict is assumed in either direction. -/
theorem Splice.equiv (s : Splice ctx n d k m τ p ns xs) (rounds : Nat)
    (cut : trim d xs = .ok ns) :
    Formula.ExtEquiv (ctx.plug [n]).extVars (deriveComposite (ctx.plug [n]) rounds).schema.formula
      (deriveComposite (expanded ctx m τ p ns) rounds).schema.formula := by
  have canon := composite_inline_extEquiv (expanded ctx m τ p ns) rounds
  rw [s.ext] at canon
  exact (equiv_of_witnesses s.decl s.shape s.schema (s.witnesses cut) rounds).trans canon

end Essence.Inline
