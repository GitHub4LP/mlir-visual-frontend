import Essence.Morphism.Binding

/-! Transport independent type witnesses through a physical single-block splice. -/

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

variable {n : IRNode} {ns : List IRNode} {m : SSAMap} {p : String} {ρ η : Env}

theorem Leaf.binding (h : Leaf n) :
    n.attachment [] = ⟨((n.schema.operands.zip n.operandVals).foldl
      (fun acc (s, vs) => acc ++ bindPortSlot n.id s vs) []) ++
      ((n.schema.results.zip n.resultVals).foldl
      (fun acc (s, vs) => acc ++ bindPortSlot n.id s vs) []) ++ bindNodeProps n, []⟩ := by
  simp [IRNode.attachment, IRNode.bindingFormula, bindNodeSymUses, pendingFlow,
    bindNodeRegionBranches, bindNodeSuccessors, fixedRegions, fixedSuccessors,
    h.regions, h.successors, h.regionSlots, h.successorSlots, h.flow, h.uses,
    regionsFormula, Formula.empty, Formula.append]

private def rename (m : SSAMap) (p : String) (n : IRNode) : IRNode :=
  { n with id := p ++ "_" ++ n.id
           operandVals := n.operandVals.map (List.map (mapHygienicVal m p))
           resultVals := n.resultVals.map (List.map (mapHygienicVal m p)) }

private theorem Leaf.rename (h : Leaf n) : Leaf (Inline.rename m p n) :=
  ⟨h.regions, h.successors, h.regionSlots, h.successorSlots, h.flow, h.uses⟩

private theorem port {q r : String} {f : ValueId → ValueId}
    (priv : ρ.under q = η.under r) (vals : ∀ x, ρ.tVal (valTVar (f x)) = η.tVal (valTVar x))
    (s : PortSlot) (vs : List ValueId) :
    satCore ρ (bindPortSlot q s (vs.map f)) ↔ satCore η (bindPortSlot r s vs) := by
  have t (v) : ρ.tVal (nsVar q v) = η.tVal (nsVar r v) := congrArg (fun e => e.tVal v) priv
  have g (v) : ρ.rVal (nsVar q v) = η.rVal (nsVar r v) := congrArg (fun e => e.rVal v) priv
  simp only [bindPortSlot, satCore_append]
  apply and_congr
  · simp only [satCore, bindValues, List.length_map, List.forall_mem_cons, List.zipIdx_map,
      List.forall_mem_map, Prod.map, id, satConstraint, IntExpr.eval, g, vals]
  · match vs, s.elemVar? with
    | [], _ | _ :: _ :: _, _ | [_], none => simp [satCore]
    | [_], some _ => simp [satCore, satConstraint, t, vals]

private theorem props (priv : ρ.under (p ++ "_" ++ n.id) = η.under n.id) :
    satCore ρ (bindNodeProps (rename m p n)) ↔ satCore η (bindNodeProps n) := by
  have t (v) : ρ.tVal (nsVar (p ++ "_" ++ n.id) v) = η.tVal (nsVar n.id v) :=
    congrArg (fun e => e.tVal v) priv
  simp only [bindNodeProps, rename, satCore, List.forall_mem_filterMap]
  apply forall_congr' fun s => forall_congr' fun _ => ?_
  split <;> try split
  all_goals simp [satConstraint, satTermC, t]

/-- The two namespaces in the generated formula correspond to different maps.
    SSA may be many-to-one. The private node prefix is always injective. -/
structure Renaming (m : SSAMap) (p : String) (ns : List IRNode) (ρ η : Env) : Prop where
  values (x : ValueId) : ρ.tVal (valTVar (mapHygienicVal m p x)) = η.tVal (valTVar x)
  locals (n : IRNode) : n ∈ ns → ρ.under (p ++ "_" ++ n.id) = η.under n.id

theorem Renaming.formula (h : Renaming m p ns ρ η) (flat : ∀ n ∈ ns, Leaf n) (o : ExtOracle) :
    let src := nodesFormula ns
    let dst := nodesFormula (remapNodesHygienic m p ns)
    (dst.Accepts o ρ ↔ src.Accepts o η) ∧ (dst.Rejects o ρ ↔ src.Rejects o η) := by
  induction ns with
  | nil => simp [remapNodesHygienic, nodesFormula, Formula.Accepts, Formula.Rejects, Formula.empty, satCore, evalOpaques]
  | cons n ns ih =>
    rw [List.forall_mem_cons] at flat
    have priv := h.locals n (by simp)
    have tail := ih ⟨h.values, fun x hx => h.locals x (List.mem_cons_of_mem _ hx)⟩ flat.2
    have bound : satCore ρ ((rename m p n).attachment []).core ↔ satCore η (n.attachment []).core := by
      rw [flat.1.rename.binding, flat.1.binding]
      simp only [satCore_append, props priv]
      simp only [rename, List.zip_map_right, List.foldl_map,
        satCore_foldBindings, Prod.map, id, port priv h.values,
        show satCore ρ [] ↔ satCore η [] by simp [satCore]]
    have eq : remapNodesHygienic m p (n :: ns) = rename m p n :: remapNodesHygienic m p ns := by
      simp [remapNodesHygienic, rename, flat.1.regions, flat.1.successors, remapRegionsHygienic]
    have single (x : IRNode) (xs : List IRNode) :
        nodesFormula (x :: xs) = (nodesFormula [x]).append (nodesFormula xs) :=
      BlockContext.nodes_append [x] xs []
    have a := Formula.prefixVars_spec (p ++ "_" ++ n.id) ρ o n.schema.formula
    have b := Formula.prefixVars_spec n.id η o n.schema.formula
    rw [priv] at a
    have empty : ((rename m p n).attachment []).opaques = (n.attachment []).opaques := by
      rw [flat.1.rename.binding, flat.1.binding]
    have noHooks : (n.attachment []).opaques = [] := by rw [flat.1.binding]
    dsimp only at tail ⊢
    rw [eq, single, single n, IRNode.single_formula, IRNode.single_formula]
    simp only [Formula.append_accepts_iff, Formula.append_rejects_iff, tail.1, tail.2,
      show (rename m p n).id = p ++ "_" ++ n.id from rfl,
      show (rename m p n).schema = n.schema from rfl, a.1, a.2, b.1, b.2]
    simp only [Formula.Accepts, Formula.Rejects, bound, empty, noHooks, evalOpaques, iff_self, and_self]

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
  values (x y) : key x ≠ valTVar y

theorem Apart.insert {key : VarId → VarId} {f : Formula} {e : ExtVars} (h : Apart key f e)
    (inj : Function.Injective key) (ρ η : Env) :
    ∃ δ : Env, Env.agreeOnExt f.support ρ δ ∧ Env.agreeOnExt e ρ δ ∧
      (∀ x, δ.tVal (valTVar x) = ρ.tVal (valTVar x)) ∧
      (∀ x, δ.tVal (key x) = η.tVal x) ∧ (∀ x, δ.iVal (key x) = η.iVal x) ∧
      (∀ x, δ.rVal (key x) = η.rVal x) := by
  obtain ⟨t, ht, kt⟩ := extendValues key η.tVal ρ.tVal (fun _ _ eq => congrArg _ (inj eq))
  obtain ⟨i, hi, ki⟩ := extendValues key η.iVal ρ.iVal (fun _ _ eq => congrArg _ (inj eq))
  obtain ⟨r, hr, kr⟩ := extendValues key η.rVal ρ.rVal (fun _ _ eq => congrArg _ (inj eq))
  refine ⟨⟨t, i, r⟩, ?_, ?_, fun x => kt _ (fun y => h.values y x), ht, hi, hr⟩
  · exact ⟨fun v hv => (kt v (fun x eq => h.terms x (eq ▸ List.mem_append_left _ hv))).symm,
      fun v hv => (ki v (fun x eq => h.ints x (eq ▸ List.mem_append_left _ hv))).symm,
      fun v hv => (kr v (fun x eq => h.ranges x (eq ▸ List.mem_append_left _ hv))).symm⟩
  · exact ⟨fun v hv => (kt v (fun x eq => h.terms x (eq ▸ List.mem_append_right _ hv))).symm,
      fun v hv => (ki v (fun x eq => h.ints x (eq ▸ List.mem_append_right _ hv))).symm,
      fun v hv => (kr v (fun x eq => h.ranges x (eq ▸ List.mem_append_right _ hv))).symm⟩

def privateName (p : String) (x : VarId) := p ++ "_" ++ x

/-- Private values cannot capture a bound value or a variable of the caller. -/
structure Fresh (m : SSAMap) (p : String) (f : Formula) (e : ExtVars) : Prop where
  nodes : Apart (privateName p) f e
  privateSSA (x) : m.lookup x = none → valTVar (mapHygienicVal m p x) ∉ f.support.tVars ++ e.tVars
  bound (x y) : m.lookup x = none → m.lookup y ≠ some (mapHygienicVal m p x)

theorem agree {e : ExtVars} {a b c : Env} (ab : Env.agreeOnExt e a b) (bc : Env.agreeOnExt e b c) :
    Env.agreeOnExt e a c := ⟨fun v h => (ab.1 v h).trans (bc.1 v h),
      fun v h => (ab.2.1 v h).trans (bc.2.1 v h), fun v h => (ab.2.2 v h).trans (bc.2.2 v h)⟩

theorem Realizes.push {n d σ τ f e} (h : Realizes n d ρ η σ m τ) (fresh : Fresh m p f e)
    (ns : List IRNode) : ∃ δ, Renaming m p ns δ η ∧ Env.agreeOnExt f.support ρ δ ∧ Env.agreeOnExt e ρ δ := by
  have same (x y : ValueId) (eq : valTVar (mapHygienicVal m p x) = valTVar (mapHygienicVal m p y)) :
      η.tVal (valTVar x) = η.tVal (valTVar y) := by
    simp only [valTVar, String.append_right_inj] at eq
    cases hx : m.lookup x <;> cases hy : m.lookup y
    · rw [(mapHygienicVal_private p hx hy).mp eq]
    · exact False.elim (fresh.bound x y hx (by rw [eq]; simp [mapHygienicVal, hy]))
    · exact False.elim (fresh.bound y x hy (by rw [← eq]; simp [mapHygienicVal, hx]))
    · simp [mapHygienicVal, hx, hy] at eq
      rw [h.types _ _ hx, h.types _ _ hy, eq]
  obtain ⟨t, ht, keep⟩ := extendValues (fun x => valTVar (mapHygienicVal m p x))
    (fun x => η.tVal (valTVar x)) ρ.tVal same
  have stable (v) (hv : v ∈ f.support.tVars ++ e.tVars) : ρ.tVal v = t v := by
    by_cases ex : ∃ x, valTVar (mapHygienicVal m p x) = v
    · obtain ⟨x, rfl⟩ := ex
      rw [ht]
      cases hx : m.lookup x with
      | none => exact False.elim (fresh.privateSSA _ hx hv)
      | some w => simp [mapHygienicVal, hx, h.types _ _ hx]
    · exact (keep _ (not_exists.mp ex)).symm
  obtain ⟨δ, hf, he, vals, terms, ints, ranges⟩ := fresh.nodes.insert
    (fun _ _ eq => (String.append_right_inj _).mp eq) { ρ with tVal := t } η
  refine ⟨δ, ⟨fun x => (vals _).trans (ht x), fun a _ => ?_⟩,
    agree (b := { ρ with tVal := t })
      ⟨fun v hv => stable v (List.mem_append_left _ hv), fun _ _ => rfl, fun _ _ => rfl⟩ hf,
    agree (b := { ρ with tVal := t })
      ⟨fun v hv => stable v (List.mem_append_right _ hv), fun _ _ => rfl, fun _ _ => rfl⟩ he⟩
  have name (v) : nsVar (p ++ "_" ++ a.id) v = privateName p (nsVar a.id v) := by
    simp [nsVar, privateName, String.append_assoc]
  simp only [Env.under, Function.comp_def, name, terms, ints, ranges]

/-- Reconstruct the private assignment even when several inputs use the same
    caller value. Only the inverse on the private node namespace is needed. -/
theorem pull (m : SSAMap) (p : String) (ρ : Env)
    (sep : ∀ n ∈ ns, ∀ x y, nsVar n.id x ≠ valTVar y) : ∃ η, Renaming m p ns ρ η := by
  obtain ⟨t, ht, keep⟩ := extendValues valTVar (fun x => ρ.tVal (valTVar (mapHygienicVal m p x)))
    (ρ.tVal ∘ privateName p) (fun x y eq => by simp only [valTVar, String.append_right_inj] at eq; rw [eq])
  refine ⟨⟨t, ρ.iVal ∘ privateName p, ρ.rVal ∘ privateName p⟩, fun x => (ht x).symm, fun a ha => ?_⟩
  have name (v) : nsVar (p ++ "_" ++ a.id) v = privateName p (nsVar a.id v) := by
    simp [nsVar, privateName, String.append_assoc]
  have eq (x) := keep (nsVar a.id x) (fun y => (sep a ha x y).symm)
  simp only [Function.comp_def] at eq
  simp only [Env.under, Function.comp_def, name, eq]

end Essence.Inline
