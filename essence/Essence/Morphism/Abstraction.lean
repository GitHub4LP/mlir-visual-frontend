module

public import Essence.Morphism.Aliasing
public import Essence.Morphism.Instantiation
public import Essence.Composition.Witness
public import Essence.Morphism.Block.Formula
import Essence.MetaTheory.Principal

/-! Use a graph definition with its own private witness at an actual call site. -/

@[expose] public section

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

def IRNode.BoundTo (n : IRNode) (d : CompositeDef) (ρ η : Env)
    (coord : VarId → VarId := _root_.id) : Prop :=
    let types := fun (vs : List ValueId) => vs.map (ρ.tVal ∘ valTVar)
    let inner := fun (s : PortSlot × List ValueId) => s.2.map (η.tVal ∘ valTVar)
    Env.agreeOnExt d.retainedVars ((ρ.under n.id).pull coord) η ∧
    n.operandVals.map types = d.boundary.operands.map inner ∧
    n.resultVals.map types = d.boundary.results.map inner

variable {coord : VarId → VarId}

/-- Actual operand and result groups agree with the definition even when a
    verifier stays opaque. Only satisfaction of the two cores is needed. -/
theorem IRNode.bound_groups {n : IRNode} {d : CompositeDef} {k : Nat} {ρ η : Env} {scope : List String}
    (decl : n.schema.Presents d k coord) (shape : checkNodeSegments_L3 n = true)
    (ports : Env.agreeOnExt d.retainedVars ((ρ.under n.id).pull coord) η)
    (site : satCore ρ (n.bindingFormula scope).core) (body : satCore η d.bindingFormula.core) :
    n.BoundTo d ρ η coord := by
  have ops := decl.operands
  have res := decl.results
  simp only [checkNodeSegments_L3_groups, ops, res, List.length_map] at shape
  simp only [bindingFormula, ops, res, satCore_append, satCore_foldBindings] at site
  simp only [CompositeDef.bindingFormula, boundaryBindings, PortSlot.bind, satCore_append, satCore_foldBindings] at body
  obtain ⟨⟨_, a⟩, _, b⟩ := body.1.1.1
  obtain ⟨⟨opLen, _⟩, ⟨resLen, _⟩, _⟩ := shape
  obtain ⟨⟨_, opGroups⟩, _, resGroups⟩ := site.1.1.1
  refine ⟨ports, groups (p := n.id) opLen ?_ opGroups (fun s hs => (a s hs).1),
    groups (p := n.id) resLen ?_ resGroups (fun s hs => (b s hs).1)⟩
  all_goals
    intro s hs
    have hv : s.1.rangeVar ∈ d.boundary.extVars.rVars := by
      simp only [CompositeBoundary.extVars, List.mem_append, List.mem_map]
      grind
    have keep := decl.ports s.1.rangeVar (List.mem_append_right _ hv)
    have same := (Env.agreeOnExt_append.mp ports).1.2.2 _ hv
    simpa only [Env.pull, Env.under, Function.comp_apply, keep] using same

theorem IRNode.BoundTo.boundary {n : IRNode} {d : CompositeDef} {k : Nat} {ρ η : Env}
    (h : n.BoundTo d ρ η coord) (decl : n.schema.Presents d k coord) :
    Env.agreeOnExt d.boundary.extVars (ρ.under n.id) η := by
  have base := (Env.agreeOnExt_append.mp h.1).1
  refine ⟨?_, by simp [CompositeBoundary.extVars], ?_⟩
  · intro v hv
    have keep := decl.ports v (by simp [ExtVars.names, hv])
    simpa only [Env.pull, Function.comp_apply, keep] using base.1 v (List.mem_append_left _ hv)
  · intro v hv
    have keep := decl.ports v (by simp [ExtVars.names, hv])
    simpa only [Env.pull, Function.comp_apply, keep] using base.2.2 v hv

/-- A bound call selects precisely the definition's specialization. Length
    agreement follows from the shared types, even with empty groups. -/
theorem IRNode.BoundTo.elements {n : IRNode} {d : CompositeDef} {k : Nat} {ρ η : Env}
    (h : n.BoundTo d ρ η coord) (decl : n.schema.Presents d k coord) :
    n.elements = d.elementBindings (collectEscapeEdgesRegion d.body) := by
  have ops := congrArg (List.map List.length) h.2.1
  have res := congrArg (List.map List.length) h.2.2
  simp [Function.comp_def] at ops res
  exact IRNode.elements_of_sizes decl ops res

/-- From a single actual use recover both the attachment and the private
    body assignment. This direction does not need an independence premise. -/
theorem IRNode.realize {n : IRNode} {d : CompositeDef} {k : Nat} {scope : List String}
    {strict : Bool} {o : ExtOracle} {ρ : Env}
    (decl : n.schema.Presents d k coord) (shape : checkNodeSegments_L3 n = true)
    (site : Holds strict o ρ (nodesFormula [n] scope)) :
    ∃ η, n.BoundTo d ρ η coord ∧ Holds strict o ρ (n.attachment scope) ∧
      Holds strict o η (compositeInlinedFormula d) := by
  rw [single_formula, Holds.append] at site
  have localOk := (Holds.congr (n.schema.formula.prefixVars_spec n.id ρ o)).mp site.1
  obtain ⟨η, same, body⟩ := (decl.formula.witnesses strict o (ρ.under n.id)).mp
    ⟨_, Env.agreeOnExt_refl _ _, localOk⟩
  exact ⟨η, n.bound_groups decl shape same ((satCore_append ..).mp site.2.core).1
    ((satCore_append ..).mp body.core).2, site.2, body⟩

#print axioms IRNode.realize

namespace BlockContext

/-- All constraints except the reusable schema itself. -/
def useFrame (ctx : BlockContext) (n : IRNode) := (n.attachment []).append (ctx.frame [n])

/-- Independent caller and body witnesses share just the declared interface.
    The actual SSA groups then agree, including repeated exports. -/
theorem abstraction (ctx : BlockContext) {n : IRNode} {d : CompositeDef} {k : Nat}
    (decl : n.schema.Presents d k coord) (shape : checkNodeSegments_L3 n = true)
    (fresh : n.schema.formula.ApartFrom (d.retainedVars.mapVars coord) n.id (ctx.useFrame n)
      (ctx.plug [n]).extVars)
    (rounds : Nat) (strict : Bool) (o : ExtOracle) (ρ : Env) :
    let host := ctx.plug [n]
    (∃ σ, Env.agreeOnExt host.extVars ρ σ ∧ Holds strict o σ (deriveComposite host rounds).schema.formula) ↔
    ∃ δ η, Env.agreeOnExt host.extVars ρ δ ∧ n.BoundTo d δ η coord ∧
      Holds strict o δ (ctx.useFrame n) ∧ Holds strict o η (compositeInlinedFormula d) := by
  intro host
  rw [← Formula.extEquiv_iff_witnesses.mp (composite_inline_extEquiv host rounds)]
  have split (δ) : Holds strict o δ (compositeInlinedFormula host) ↔
      Holds strict o δ (nodesFormula [n]) ∧ Holds strict o δ (ctx.frame [n]) :=
    (Holds.congr (ctx.split_formula [n] o δ)).trans Holds.append
  constructor
  · rintro ⟨δ, ext, ok⟩
    obtain ⟨use, frame⟩ := (split δ).mp ok
    obtain ⟨η, bound, site, body⟩ := n.realize decl shape use
    exact ⟨δ, η, ext, bound, Holds.append.mpr ⟨site, frame⟩, body⟩
  · rintro ⟨δ, η, ext, bound, frame, body⟩
    obtain ⟨σ, same, localOk⟩ := (decl.formula.witnesses strict o (δ.under n.id)).mpr
      ⟨η, bound.1, body⟩
    obtain ⟨τ, keep, full⟩ := fresh.attach same localOk frame
    rw [useFrame, Holds.append, Holds.append] at full
    refine ⟨τ, ExtVars.read_eq.mp ((ExtVars.read_eq.mpr ext).trans (ExtVars.read_eq.mpr keep)),
      (split τ).mpr ⟨?_, full.2.2⟩⟩
    rw [IRNode.single_formula, Holds.append]
    exact ⟨full.1, full.2.1⟩

end BlockContext
end Essence
