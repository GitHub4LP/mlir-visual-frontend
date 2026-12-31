import Essence.Morphism.Properties

/-! Recover the type assignment for SSA ports and field-free call sites. -/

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

theorem Ports.boundary {b : CompositeBoundary} (generic : b.inputTypes = [])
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
  exact ⟨(satCore_append ..).mpr ⟨(satCore_append ..).mpr ⟨Ports.boundary h.generic fits, by simp [satCore]⟩,
    (satCore_append ..).mpr ⟨returns, by simp [satCore]⟩⟩, rfl⟩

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

theorem Leaf.attach {k} (leaf : Leaf n) (free : propertyPins n = .empty)
    (decl : n.schema = (deriveComposite d k).schema)
    (names : ρ.under n.id = η) (bound : n.BoundTo d ρ η)
    (fits : ∀ s ∈ d.boundary.operands ++ d.boundary.results, Fits η s) (o : ExtOracle) :
    (n.attachment []).Accepts o ρ := by
  have ops : n.schema.operands = d.boundary.operands.map Prod.fst := by rw [decl]; rfl
  have res : n.schema.results = d.boundary.results.map Prod.fst := by rw [decl]; rfl
  rw [List.forall_mem_append] at fits
  have pins : bindNodeProps n = ((propertyPins n).prefixVars n.id).core := by
    simp [bindNodeProps, propertyPins, PropertySlot.pins, Formula.prefixVars, List.map_map,
      Function.comp_def, Constraint.prefixVars, TermConstraint.prefixVars]
  rw [leaf.binding, pins, free]
  refine ⟨?_, ?_⟩
  · simp only [ops, res, Formula.empty, Formula.prefixVars, List.map_nil, List.append_nil,
      satCore_append, satCore_foldBindings]
    exact ⟨⟨by simp [satCore], site names bound.2.1 fits.1⟩, by simp [satCore], site names bound.2.2 fits.2⟩
  · have empty := congrArg Formula.opaques free
    simp [propertyPins, Formula.empty] at empty
    simp [empty, evalOpaques]

theorem ValueBoundary.attach {k} (h : ValueBoundary d)
    (decl : n.schema = (deriveComposite d k).schema) (reg : n.regions = []) (succ : n.successors = [])
    (names : ρ.under n.id = η) (bound : n.BoundTo d ρ η)
    (fits : ∀ s ∈ d.boundary.operands ++ d.boundary.results, Fits η s) (o : ExtOracle) :
    (n.attachment []).Accepts o ρ := by
  obtain ⟨leaf, props⟩ := h.call decl reg succ
  exact leaf.attach (by simp [propertyPins, props, Formula.empty, PropertySlot.pins,
    PropertySlot.pending]) decl names bound fits o

end Essence.Inline
