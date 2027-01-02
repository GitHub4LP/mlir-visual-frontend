module

public import Essence.Morphism.Binding
import all Essence.Morphism.Rewrite
import Essence.Term.Append

/-! Transport independent type witnesses through physical graph expansion. -/

@[expose] public section

namespace Essence.Inline

/-- A local operation can still have properties, arbitrary schema constraints and
    opaque verifiers. None of its attachments refer to other regions or symbols. -/
structure Leaf (n : IRNode) : Prop where
  regions : n.regions = []
  successors : n.successors = []
  regionSlots : n.schema.regions = []
  successorSlots : n.schema.successors = []
  flow : n.schema.mechanisms.flow.regionBranches = []
  uses : n.schema.mechanisms.symbol.symbolUses = []
  localCall : n.schema.mechanisms.symbol.invocation? = none

variable {n : IRNode} {ns : List IRNode} {m : SSAMap} {p : String} {ρ η : Env}

theorem Leaf.binding (h : Leaf n) :
    n.attachment [] = ⟨((n.schema.operands.zip n.operandVals).foldl
      (fun acc (s, vs) => acc ++ bindPortSlot n.id s vs) []) ++
      ((n.schema.results.zip n.resultVals).foldl
      (fun acc (s, vs) => acc ++ bindPortSlot n.id s vs) []) ++ bindNodeProps n,
       n.propertyBindings.opaques.map (OpaquePred.mapVars (nsVar n.id))⟩ := by
  have empty : n.callBindings = [] := by
    simp [IRNode.callBindings, SymbolMech.bindArguments, h.localCall]
  simp [IRNode.attachment, IRNode.bindingFormula, bindNodeSymUses, pendingBindings, empty, OpSchema.callChecks,
    bindNodeRegionBranches, bindNodeSuccessors, fixedRegions, fixedSuccessors, IRNode.regionEqualities,
    h.regions, h.successors, h.regionSlots, h.successorSlots, h.flow, h.uses, h.localCall,
    regionsFormula, Formula.empty, Formula.append]

/-- With no child graph or symbol reference, even ambiguous successor groups
    can be transported. Their unresolved predicates stay in the formula. -/
structure FlatNode (n : IRNode) : Prop where
  regions : n.regions = []
  uses : n.schema.mechanisms.symbol.symbolUses = []

def rename (m : SSAMap) (p : String) (n : IRNode) : IRNode :=
  { n with id := p ++ "_" ++ n.id
           operandVals := n.operandVals.map (List.map (mapHygienicVal m p))
           resultVals := n.resultVals.map (List.map (mapHygienicVal m p))
           regions := remapRegionsHygienic m p n.regions
           successors := n.successors.map (Prod.map (p ++ "_" ++ ·) (·.map (mapHygienicVal m p))) }

theorem renamedNodes (m : SSAMap) (p : String) (ns : List IRNode) :
    remapNodesHygienic m p ns = ns.map (rename m p) := by
  induction ns with
  | nil => simp [remapNodesHygienic]
  | cons n ns ih => rw [remapNodesHygienic, ih]; rfl

private theorem FlatNode.children (h : FlatNode n) : (rename m p n).regions = n.regions := by
  simp [rename, h.regions, remapRegionsHygienic]

private theorem range {q r : String} {f : ValueId → ValueId}
    (priv : ρ.under q = η.under r) (vals : ∀ x, ρ.tVal (valTVar (f x)) = η.tVal (valTVar x))
    (v : VarId) (vs : List ValueId) :
    satCore ρ (bindValues (nsVar q v) (vs.map f)) ↔ satCore η (bindValues (nsVar r v) vs) := by
  have g (v) : ρ.rVal (nsVar q v) = η.rVal (nsVar r v) := congrArg (fun e => e.rVal v) priv
  simp only [satCore, bindValues, List.length_map, List.forall_mem_cons, List.zipIdx_map,
    List.forall_mem_map, Prod.map, id, satConstraint, IntExpr.eval, g, vals]

private theorem port {q r : String} {f : ValueId → ValueId}
    (priv : ρ.under q = η.under r) (vals : ∀ x, ρ.tVal (valTVar (f x)) = η.tVal (valTVar x))
    (s : PortSlot) (vs : List ValueId) :
    satCore ρ (bindPortSlot q s (vs.map f)) ↔ satCore η (bindPortSlot r s vs) := by
  have t (v) : ρ.tVal (nsVar q v) = η.tVal (nsVar r v) := congrArg (fun e => e.tVal v) priv
  simp only [bindPortSlot, PortSlot.bind, satCore_append]
  apply and_congr (range priv vals _ _)
  match vs, s.elemVar? with
  | [], _ | _ :: _ :: _, _ | [_], none => simp [satCore]
  | [_], some _ => simp [satCore, satConstraint, t, vals]

private theorem props (priv : ρ.under (p ++ "_" ++ n.id) = η.under n.id) :
    satCore ρ (bindNodeProps (rename m p n)) ↔ satCore η (bindNodeProps n) := by
  simp only [bindNodeProps, Formula.satCore_prefix, show (rename m p n).id = p ++ "_" ++ n.id from rfl, priv]
  rfl

/-- The two namespaces in the generated formula correspond to different maps.
    SSA may be many-to-one. The private node prefix is always injective. -/
structure Renaming (m : SSAMap) (p : String) (ns : List IRNode) (ρ η : Env) : Prop where
  values (x : ValueId) : ρ.tVal (valTVar (mapHygienicVal m p x)) = η.tVal (valTVar x)
  locals (n : IRNode) : n ∈ ns → ρ.under (p ++ "_" ++ n.id) = η.under n.id

private theorem successors (priv : ρ.under (p ++ "_" ++ n.id) = η.under n.id)
    (vals : ∀ x, ρ.tVal (valTVar (mapHygienicVal m p x)) = η.tVal (valTVar x)) :
    satCore ρ (bindNodeSuccessors (rename m p n)) ↔ satCore η (bindNodeSuccessors n) := by
  have eq : fixedSuccessors (rename m p n) = fixedSuccessors n := by simp [fixedSuccessors, rename]
  cases h : fixedSuccessors n <;> simp only [bindNodeSuccessors, eq, h, Bool.not_false, Bool.not_true,
    ite_true, Bool.false_eq_true, ite_false]
  · simp [satCore]
  simp only [rename, List.zip_map_right, List.flatMap_map, satCore, List.forall_mem_flatMap,
    Prod.map, id]
  apply forall_congr' fun x => forall_congr' fun _ => ?_
  by_cases h : x.2.2.mode == .unresolved <;> simp only [SuccessorArgs.map, h, ite_true]
  · simp
  · exact range priv vals x.1.argRange x.2.2.values

private theorem flow (flat : FlatNode n) (priv : ρ.under (p ++ "_" ++ n.id) = η.under n.id)
    (o : ExtOracle) :
    (satCore ρ (bindNodeRegionBranches (rename m p n)) ↔ satCore η (bindNodeRegionBranches n)) ∧
    evalOpaques o ρ (pendingBindings (rename m p n)) = evalOpaques o η (pendingBindings n) := by
  have g (v) : ρ.rVal (nsVar (p ++ "_" ++ n.id) v) = η.rVal (nsVar n.id v) :=
    congrArg (fun e => e.rVal v) priv
  constructor
  · simp only [bindNodeRegionBranches, rename, flat.regions, remapRegionsHygienic, fixedRegions, List.map_nil,
      List.zip_nil_right, List.flatMap_nil, List.nil_append, ite_self, satCore, List.forall_mem_filterMap]
    apply forall_congr' fun e => ?_
    split <;> simp [satConstraint, g]
  · have eq : fixedSuccessors (rename m p n) = fixedSuccessors n := by simp [fixedSuccessors, rename]
    have reg : fixedRegions (rename m p n) = fixedRegions n := by
      simp [fixedRegions, rename, flat.regions, remapRegionsHygienic]
    simp only [pendingBindings, eq, reg, show (rename m p n).schema = n.schema from rfl,
      show (rename m p n).id = p ++ "_" ++ n.id from rfl]
    change ρ.pull (nsVar (p ++ "_" ++ n.id)) = η.pull (nsVar n.id) at priv
    rw [evalOpaques_mapVars, evalOpaques_mapVars, priv]
    rfl

theorem Renaming.flat_formula (h : Renaming m p ns ρ η) (flat : ∀ n ∈ ns, FlatNode n) (o : ExtOracle) :
    let src := nodesFormula ns
    let dst := nodesFormula (remapNodesHygienic m p ns)
    (dst.Accepts o ρ ↔ src.Accepts o η) ∧ (dst.Rejects o ρ ↔ src.Rejects o η) := by
  induction ns with
  | nil => simp [remapNodesHygienic, nodesFormula, Formula.Accepts, Formula.Rejects, Formula.empty, satCore, evalOpaques]
  | cons n ns ih =>
    rw [List.forall_mem_cons] at flat
    have priv := h.locals n (by simp)
    have tail := ih ⟨h.values, fun x hx => h.locals x (List.mem_cons_of_mem _ hx)⟩ flat.2
    obtain ⟨edges, hooks⟩ := flow (m := m) flat.1 priv o
    have calls : satCore ρ (rename m p n).callBindings ↔ satCore η n.callBindings := by
      have asList (w : Env) (cs : List Constraint) :
          satCore w cs ↔ ∀ a ∈ cs.map (satConstraint w), a := by
        simp only [satCore, List.forall_mem_map]
      rw [asList, asList]
      have eq (v) : ρ.tVal (nsVar (p ++ "_" ++ n.id) v) = η.tVal (nsVar n.id v) :=
        congrArg (fun e => e.tVal v) priv
      simp only [IRNode.callBindings, rename, ← List.map_flatten,
        SymbolMech.bindArguments_map _ _ _ _ _ eq h.values h.values]
    have bound : satCore ρ ((rename m p n).bindingFormula []).core ↔ satCore η (n.bindingFormula []).core := by
      have none : n.regionEqualities = [] := by simp [IRNode.regionEqualities, flat.1.regions]
      have none' : (rename m p n).regionEqualities = [] := by
        simp [IRNode.regionEqualities, rename, flat.1.regions, remapRegionsHygienic]
      have regions : (rename m p n).regions = [] := by simp [rename, flat.1.regions, remapRegionsHygienic]
      simp only [IRNode.bindingFormula, none, none', regions, flat.1.regions, List.map_nil, attachBody_empty,
        List.append_nil, satCore_append, props priv, successors priv h.values, edges, calls]
      simp only [rename, List.zip_map_right, List.foldl_map, bindNodeSymUses, flat.1.uses,
        List.flatMap_nil, satCore_foldBindings, Prod.map, id, port priv h.values,
        show satCore ρ [] ↔ satCore η [] by simp [satCore]]
    have eq : remapNodesHygienic m p (n :: ns) = rename m p n :: remapNodesHygienic m p ns := by
      rw [remapNodesHygienic]; rfl
    have a := Formula.prefixVars_spec (p ++ "_" ++ n.id) ρ o n.schema.formula
    have b := Formula.prefixVars_spec n.id η o n.schema.formula
    rw [priv] at a
    dsimp only at tail ⊢
    rw [eq, nodesFormula, nodesFormula]
    simp only [Formula.append_accepts_iff, Formula.append_rejects_iff, tail.1, tail.2,
      show (rename m p n).id = p ++ "_" ++ n.id from rfl,
      show (rename m p n).schema = n.schema from rfl, a.1, a.2, b.1, b.2,
      flat.1.children, flat.1.regions, regionsFormula]
    simp only [Formula.Accepts, Formula.Rejects, bound,
      show ∀ x : IRNode, (x.bindingFormula []).opaques = pendingBindings x from fun _ => rfl,
      hooks, Formula.empty, evalOpaques, show satCore ρ [] ↔ satCore η [] by simp [satCore],
      iff_self, and_self]

theorem Renaming.formula (h : Renaming m p ns ρ η) (flat : ∀ n ∈ ns, Leaf n) (o : ExtOracle) :
    let src := nodesFormula ns
    let dst := nodesFormula (remapNodesHygienic m p ns)
    (dst.Accepts o ρ ↔ src.Accepts o η) ∧ (dst.Rejects o ρ ↔ src.Rejects o η) :=
  h.flat_formula (fun a ha => ⟨(flat a ha).regions, (flat a ha).uses⟩) o

/-- Extend a possibly many-to-one assignment. Equal keys must carry equal
    values. Nothing outside the image changes. -/
theorem extendValues {α β : Type} (key : α → VarId) (value : α → β) (base : VarId → β)
    (same : ∀ x y, key x = key y → value x = value y) :
    ∃ f : VarId → β, (∀ x, f (key x) = value x) ∧ (∀ v, (∀ x, key x ≠ v) → f v = base v) := by
  classical
  refine ⟨fun v => if h : ∃ x, key x = v then value h.choose else base v, ?_, ?_⟩
  · intro x
    dsimp only
    split
    · rename_i e; exact same _ _ e.choose_spec
    · exact False.elim (by grind)
  · intro v h
    simp [not_exists.mpr h]

/-- The host keeps all three sorts outside a freshly introduced namespace. -/
structure Apart (key : VarId → VarId) (f : Formula) (e : ExtVars) : Prop where
  terms (x) : key x ∉ f.support.tVars ++ e.tVars
  ints (x) : key x ∉ f.support.iVars ++ e.iVars
  ranges (x) : key x ∉ f.support.rVars ++ e.rVars

theorem Apart.insert {key : VarId → VarId} {f : Formula} {e : ExtVars} (h : Apart key f e)
    (inj : Function.Injective key) (disjoint : ∀ x y, key x ≠ valTVar y) (ρ η : Env) :
    ∃ δ : Env, Env.agreeOnExt f.support ρ δ ∧ Env.agreeOnExt e ρ δ ∧
      (∀ x, δ.tVal (valTVar x) = ρ.tVal (valTVar x)) ∧
      (∀ x, δ.tVal (key x) = η.tVal x) ∧ (∀ x, δ.iVal (key x) = η.iVal x) ∧
      (∀ x, δ.rVal (key x) = η.rVal x) := by
  obtain ⟨t, ht, kt⟩ := extendValues key η.tVal ρ.tVal (fun _ _ eq => congrArg _ (inj eq))
  obtain ⟨i, hi, ki⟩ := extendValues key η.iVal ρ.iVal (fun _ _ eq => congrArg _ (inj eq))
  obtain ⟨r, hr, kr⟩ := extendValues key η.rVal ρ.rVal (fun _ _ eq => congrArg _ (inj eq))
  refine ⟨⟨t, i, r⟩, ?_, ?_, fun x => kt _ (fun y => disjoint y x), ht, hi, hr⟩
  · exact ⟨fun v hv => (kt v (fun x eq => h.terms x (eq ▸ List.mem_append_left _ hv))).symm,
      fun v hv => (ki v (fun x eq => h.ints x (eq ▸ List.mem_append_left _ hv))).symm,
      fun v hv => (kr v (fun x eq => h.ranges x (eq ▸ List.mem_append_left _ hv))).symm⟩
  · exact ⟨fun v hv => (kt v (fun x eq => h.terms x (eq ▸ List.mem_append_right _ hv))).symm,
      fun v hv => (ki v (fun x eq => h.ints x (eq ▸ List.mem_append_right _ hv))).symm,
      fun v hv => (kr v (fun x eq => h.ranges x (eq ▸ List.mem_append_right _ hv))).symm⟩

/-- Physical expansion renames the owner of each occurrence. Reserve the
    bare prefix for the other bindings in the local witness. -/
def privateName (p : String) : VarId → VarId
  | .occurrence a v => .occurrence (p ++ "_" ++ a) v
  | v => .occurrence p v

theorem privateName_injective (p : String) : Function.Injective (privateName p) := by
  have ne (a : String) : p ++ "_" ++ a ≠ p := by
    intro eq
    have := congrArg String.length eq
    simp only [String.length_append, show "_".length = 1 by decide] at this
    omega
  intro x y
  cases x <;> cases y <;> simp [privateName, ne, Ne.symm (ne _)]

#print axioms privateName_injective

/-- Private values cannot capture a bound value or a variable of the caller. -/
structure Fresh (m : SSAMap) (p : String) (f : Formula) (e : ExtVars) : Prop where
  nodes : Apart (privateName p) f e
  privateSSA (x) : m.lookup x = none → valTVar (mapHygienicVal m p x) ∉ f.support.tVars ++ e.tVars
  bound (x y) : m.lookup x = none → m.lookup y ≠ some (mapHygienicVal m p x)

theorem Fresh.push {f e} (fresh : Fresh m p f e)
    (types : ∀ x y, m.lookup x = some y → η.tVal (valTVar x) = ρ.tVal (valTVar y))
    (ns : List IRNode) : ∃ δ, Renaming m p ns δ η ∧ Env.agreeOnExt f.support ρ δ ∧ Env.agreeOnExt e ρ δ := by
  have same (x y : ValueId) (eq : valTVar (mapHygienicVal m p x) = valTVar (mapHygienicVal m p y)) :
      η.tVal (valTVar x) = η.tVal (valTVar y) := by
    simp only [valTVar, VarId.value.injEq] at eq
    cases hx : m.lookup x <;> cases hy : m.lookup y
    · rw [(mapHygienicVal_private p hx hy).mp eq]
    · exact False.elim (fresh.bound x y hx (by rw [eq]; simp [mapHygienicVal, hy]))
    · exact False.elim (fresh.bound y x hy (by rw [← eq]; simp [mapHygienicVal, hx]))
    · simp [mapHygienicVal, hx, hy] at eq
      rw [types _ _ hx, types _ _ hy, eq]
  obtain ⟨t, ht, keep⟩ := extendValues (fun x => valTVar (mapHygienicVal m p x))
    (fun x => η.tVal (valTVar x)) ρ.tVal same
  have stable (v) (hv : v ∈ f.support.tVars ++ e.tVars) : ρ.tVal v = t v := by
    by_cases ex : ∃ x, valTVar (mapHygienicVal m p x) = v
    · obtain ⟨x, rfl⟩ := ex
      rw [ht]
      cases hx : m.lookup x with
      | none => exact False.elim (fresh.privateSSA _ hx hv)
      | some w => simp [mapHygienicVal, hx, types _ _ hx]
    · exact (keep _ (not_exists.mp ex)).symm
  obtain ⟨δ, hf, he, vals, terms, ints, ranges⟩ := fresh.nodes.insert
    (privateName_injective p) (by intro x y; cases x <;> simp [privateName, valTVar]) { ρ with tVal := t } η
  refine ⟨δ, ⟨fun x => (vals _).trans (ht x), fun a _ => ?_⟩,
    agree (b := { ρ with tVal := t })
      ⟨fun v hv => stable v (List.mem_append_left _ hv), fun _ _ => rfl, fun _ _ => rfl⟩ hf,
    agree (b := { ρ with tVal := t })
      ⟨fun v hv => stable v (List.mem_append_right _ hv), fun _ _ => rfl, fun _ _ => rfl⟩ he⟩
  have name (v) : nsVar (p ++ "_" ++ a.id) v = privateName p (nsVar a.id v) := rfl
  simp only [Env.under, Function.comp_def, name, terms, ints, ranges]

theorem Realizes.push {n d σ τ f e} (h : Realizes n d ρ η σ m τ) (fresh : Fresh m p f e)
    (ns : List IRNode) : ∃ δ, Renaming m p ns δ η ∧ Env.agreeOnExt f.support ρ δ ∧ Env.agreeOnExt e ρ δ :=
  fresh.push h.types ns

/-- Reconstruct the private assignment even when several inputs use the same
    caller value. Only the inverse on the private node namespace is needed. -/
theorem pull (m : SSAMap) (p : String) (ρ : Env)
    (ns : List IRNode) : ∃ η, Renaming m p ns ρ η := by
  obtain ⟨t, ht, keep⟩ := extendValues valTVar (fun x => ρ.tVal (valTVar (mapHygienicVal m p x)))
    (ρ.tVal ∘ privateName p) (fun x y eq => by simp only [valTVar, VarId.value.injEq] at eq; rw [eq])
  refine ⟨⟨t, ρ.iVal ∘ privateName p, ρ.rVal ∘ privateName p⟩, fun x => (ht x).symm, fun a _ => ?_⟩
  have name (v) : nsVar (p ++ "_" ++ a.id) v = privateName p (nsVar a.id v) := rfl
  have eq (x) := keep (nsVar a.id x) (fun y => (nsVar_ne_val a.id x y).symm)
  simp only [Function.comp_def] at eq
  simp only [Env.under, Function.comp_def, name, eq]

end Essence.Inline
