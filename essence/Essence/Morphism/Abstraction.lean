import Essence.Morphism.Instantiation

/-! Use a graph definition with its own private witness at an actual call site. -/

namespace Essence

private theorem boundValues {ρ : Env} {r : VarId} {vs : List ValueId}
    (h : satCore ρ (bindValues r vs)) : vs.map (ρ.tVal ∘ valTVar) = ρ.rVal r := by
  have len := h (.rangeLenEq r (.const vs.length)) (by simp [bindValues])
  simp only [satConstraint, IntExpr.eval, Int.ofNat_inj] at len
  apply List.ext_getElem (by simpa using len.symm)
  intro i hi hj
  have hv : i < vs.length := by simpa using hi
  have mem : (vs[i], i) ∈ vs.zipIdx := by
    have m := List.getElem_mem (l := vs.zipIdx 0) (n := i) (by simpa using hv)
    rw [List.getElem_zipIdx, Nat.zero_add] at m
    exact m
  have eq := h (.rangeAt r (.const i) (valTVar vs[i]))
    (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, mem, rfl⟩))
  simpa [satConstraint, IntExpr.eval, List.getElem?_eq_getElem hj] using eq.2.symm

theorem satCore_foldBindings {α : Type} (ρ : Env) (f : α → List Constraint) (xs : List α)
    (a : List Constraint) : satCore ρ (xs.foldl (fun cs x => cs ++ f x) a) ↔
      satCore ρ a ∧ ∀ x ∈ xs, satCore ρ (f x) := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih => simp only [List.foldl_cons, ih, satCore_append, List.forall_mem_cons, and_assoc]

/-- The two sides use different variable namespaces. Agreement of the range
    variables fixes the type of every SSA value in every group, in order. -/
private theorem groups {ρ η : Env} {p : String} {slots : List (PortSlot × List ValueId)}
    {actual : List (List ValueId)} (len : actual.length = slots.length)
    (agree : ∀ s ∈ slots, ρ.rVal (nsVar p s.1.rangeVar) = η.rVal s.1.rangeVar)
    (site : ∀ s ∈ (slots.map Prod.fst).zip actual, satCore ρ (bindPortSlot p s.1 s.2))
    (body : ∀ s ∈ slots, satCore η (bindValues s.1.rangeVar s.2)) :
    actual.map (List.map (ρ.tVal ∘ valTVar)) = slots.map (fun s => s.2.map (η.tVal ∘ valTVar)) := by
  induction slots generalizing actual with
  | nil => simp_all
  | cons s slots ih =>
    cases actual with
    | nil => simp at len
    | cons vs rest =>
      simp only [List.map_cons, List.zip_cons_cons, List.forall_mem_cons, List.length_cons,
        Nat.succ.injEq, List.cons.injEq] at *
      exact ⟨(boundValues ((satCore_append ..).mp site.1).1).trans
        (agree.1.trans (boundValues body.1).symm), ih len agree.2 site.2 body.2⟩

def IRNode.BoundTo (n : IRNode) (d : CompositeDef) (ρ η : Env) : Prop :=
    let types := fun (vs : List ValueId) => vs.map (ρ.tVal ∘ valTVar)
    let inner := fun (s : PortSlot × List ValueId) => s.2.map (η.tVal ∘ valTVar)
    Env.agreeOnExt d.extVars (ρ.under n.id) η ∧
    n.operandVals.map types = d.boundary.operands.map inner ∧
    n.resultVals.map types = d.boundary.results.map inner

/-- Actual operand and result groups agree with the definition even when a
    verifier stays opaque. Only satisfaction of the two cores is needed. -/
theorem IRNode.bound_groups {n : IRNode} {d : CompositeDef} {k : Nat} {ρ η : Env}
    (decl : n.schema = (deriveComposite d k).schema) (shape : checkNodeSegments_L3 n = true)
    (ports : Env.agreeOnExt d.extVars (ρ.under n.id) η)
    (site : satCore ρ (n.bindingFormula []).core) (body : satCore η d.bindingFormula.core) :
    n.BoundTo d ρ η := by
  have ops : n.schema.operands = d.boundary.operands.map Prod.fst := by rw [decl]; rfl
  have res : n.schema.results = d.boundary.results.map Prod.fst := by rw [decl]; rfl
  simp only [checkNodeSegments_L3, ops, res, List.length_map, Bool.and_eq_true, beq_iff_eq] at shape
  simp only [bindingFormula, ops, res, satCore_append, satCore_foldBindings] at site
  simp only [CompositeDef.bindingFormula, boundaryBindings, satCore_append, satCore_foldBindings] at body
  obtain ⟨⟨_, a⟩, _, b⟩ := body.1.1.1
  obtain ⟨⟨⟨⟨opLen, _⟩, resLen, _⟩, _⟩, _⟩ := shape
  obtain ⟨⟨_, opGroups⟩, _, resGroups⟩ := site.1.1.1
  refine ⟨ports, groups (p := n.id) opLen ?_ opGroups (fun s hs => (a s hs).1),
    groups (p := n.id) resLen ?_ resGroups (fun s hs => (b s hs).1)⟩
  all_goals
    intro s hs
    apply ports.2.2
    simp only [CompositeDef.extVars, CompositeBoundary.extVars, List.mem_append, List.mem_map]
    grind

/-- A bound call selects precisely the definition's specialization. Length
    agreement follows from the shared types, even with empty groups. -/
theorem IRNode.BoundTo.elements {n : IRNode} {d : CompositeDef} {k : Nat} {ρ η : Env}
    (h : n.BoundTo d ρ η) (decl : n.schema = (deriveComposite d k).schema) :
    n.elements = d.elementBindings (collectEscapeEdgesRegion d.body) := by
  have ops := congrArg (List.map List.length) h.2.1
  have res := congrArg (List.map List.length) h.2.2
  simp [Function.comp_def] at ops res
  have eff : n.schema.mechanisms.effect.elements = d.elementBindings (collectEscapeEdgesRegion d.body) := by
    rw [decl]; rfl
  rw [IRNode.elements, eff]
  unfold CompositeDef.elementBindings
  dsimp only
  split <;> simp [ops, res]

namespace BlockContext

/-- All constraints except the reusable schema itself. -/
def useFrame (ctx : BlockContext) (n : IRNode) := (n.attachment []).append (ctx.frame [n])

/-- Independent caller and body witnesses share just the declared interface.
    The actual SSA groups then agree, including repeated exports. -/
theorem abstraction (ctx : BlockContext) {n : IRNode} {d : CompositeDef} {k : Nat}
    (decl : n.schema = (deriveComposite d k).schema) (shape : checkNodeSegments_L3 n = true)
    (fresh : (n.schema.contract.prefixed n.id).Hygienic (ctx.useFrame n)
      (ctx.plug [n]).extVars.tVars (ctx.plug [n]).extVars.rVars)
    (rounds : Nat) (o : ExtOracle) (ρ : Env) :
    let host := ctx.plug [n]
    let whole := (deriveComposite host rounds).schema.formula
    let rest := ctx.useFrame n
    let body := compositeInlinedFormula d
    (whole.ExistsAccepts host.extVars o ρ ↔
      ∃ δ η, Env.agreeOnExt host.extVars ρ δ ∧ n.BoundTo d δ η ∧ rest.Accepts o δ ∧ body.Accepts o η) ∧
    (whole.AllReject host.extVars o ρ ↔
      ∀ δ η, Env.agreeOnExt host.extVars ρ δ → n.BoundTo d δ η → rest.Rejects o δ ∨ body.Rejects o η) := by
  intro host whole rest body
  rw [show whole = (deriveComposite host rounds).schema.formula from rfl,
    composite_inline_accepts_equiv host rounds, composite_inline_rejects_equiv host rounds]
  let f := compositeInlinedFormula host
  let sc := (deriveComposite d k).schema.formula
  have split (δ : Env) :
      (f.Accepts o δ ↔ rest.Accepts o δ ∧ sc.Accepts o (δ.under n.id)) ∧
      (f.Rejects o δ ↔ rest.Rejects o δ ∨ sc.Rejects o (δ.under n.id)) := by
    have h := ctx.split_formula [n] o δ
    rw [IRNode.single_formula, decl] at h
    have pref := Formula.prefixVars_spec n.id δ o sc
    simp only [Formula.append_accepts_iff, Formula.append_rejects_iff] at h
    simp only [rest, useFrame, Formula.append_accepts_iff, Formula.append_rejects_iff]
    exact ⟨h.1.trans (by rw [and_assoc, and_comm, pref.1]), h.2.trans (by rw [or_assoc, or_comm, pref.2])⟩
  have bind {δ η : Env} (p : Env.agreeOnExt d.extVars (δ.under n.id) η)
      (hs : satCore δ rest.core) (hb : satCore η body.core) : n.BoundTo d δ η := by
    exact n.bound_groups decl shape p ((satCore_append ..).mp ((satCore_append ..).mp hs).1).1
      ((satCore_append ..).mp hb).2
  have join (δ σ : Env) (ext : Env.agreeOnExt host.extVars ρ δ)
      (p : Env.agreeOnExt d.extVars (δ.under n.id) σ) :
      ∃ τ, Env.agreeOnExt host.extVars ρ τ ∧
        (f.Accepts o τ ↔ rest.Accepts o δ ∧ sc.Accepts o σ) ∧
        (f.Rejects o τ ↔ rest.Rejects o δ ∨ sc.Rejects o σ) := by
    obtain ⟨γ, eq⟩ := Env.under_surjective n.id σ
    change γ.under n.id = σ at eq
    subst σ
    rw [decl, OpSchema.contract, CompositeDef.derived_contractOn] at fresh
    obtain ⟨τ, same, keep, take⟩ := fresh.join (δ := δ) (σ := γ)
      (by intro v hv; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact p.1 x hx)
      (by intro v hv; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact p.2.2 x hx)
    have a := rest.congr_support o keep
    have b := (sc.prefixVars n.id).congr_support o take
    have c := Formula.prefixVars_spec n.id γ o sc
    have e := Formula.prefixVars_spec n.id τ o sc
    refine ⟨τ, ⟨fun v h => (ext.1 v h).trans (same.1 v h), by simp [CompositeDef.extVars, CompositeBoundary.extVars],
      fun v h => (ext.2.2 v h).trans (same.2.2 v h)⟩, ?_, ?_⟩
    · rw [(split τ).1, ← a.1, ← e.1, ← b.1, c.1]
    · rw [(split τ).2, ← a.2, ← e.2, ← b.2, c.2]
  constructor
  · constructor
    · rintro ⟨δ, he, ok⟩
      obtain ⟨a, b⟩ := (split δ).1.mp ok
      obtain ⟨η, p, h⟩ := (composite_inline_accepts_equiv d k o (δ.under n.id)).mp
        ⟨_, Env.agreeOnExt_refl _ _, b⟩
      exact ⟨δ, η, he, bind p a.1 h.1, a, h⟩
    · rintro ⟨δ, η, he, p, a, b⟩
      obtain ⟨σ, q, h⟩ := (composite_inline_accepts_equiv d k o (δ.under n.id)).mpr ⟨η, p.1, b⟩
      obtain ⟨τ, ht, ok, _⟩ := join δ σ he q
      exact ⟨τ, ht, ok.mpr ⟨a, h⟩⟩
  · constructor
    · intro reject δ η he p
      by_cases hr : rest.Rejects o δ
      · exact .inl hr
      right
      apply (composite_inline_rejects_equiv d k o (δ.under n.id)).mp _ η p.1
      intro σ q
      obtain ⟨τ, ht, _, bad⟩ := join δ σ he q
      exact (bad.mp (reject τ ht)).resolve_left hr
    · intro reject δ he
      apply (split δ).2.mpr
      by_cases hr : rest.Rejects o δ
      · exact .inl hr
      right
      apply (composite_inline_rejects_equiv d k o (δ.under n.id)).mpr _ _ (Env.agreeOnExt_refl _ _)
      intro η p
      by_cases hb : satCore η body.core
      · have ha : satCore δ rest.core := Classical.byContradiction fun h => hr (.inl h)
        exact (reject δ η he (bind p ha hb)).resolve_left hr
      · exact .inl hb

end BlockContext
end Essence
