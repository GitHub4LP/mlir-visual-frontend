module

public import Essence.Morphism.RewriteContract
public import Essence.Morphism.SSA
public import Essence.Interface

/-! Concrete, fixed-arity rewrite instances. Witness search is incomplete. Only a
    model of the original inlined core, including the supplied SSA pins, counts. -/

public section

namespace Essence

/-- Concrete SSA evidence belongs to the invocation, never to the reusable schema. -/
def CompositeDef.instanceFormula (c : CompositeDef) (types : List (ValueId × Term)) : Formula :=
  let pins := types.map fun (v, t) => Constraint.termSat (valTVar v) (.eqConst t)
  Formula.append ⟨pins, []⟩ (compositeInlinedFormula c)

/-- A veto for a proved contradiction. Its failure is not a satisfiability proof. -/
def CompositeDef.instanceUnsat (c : CompositeDef) (types : List (ValueId × Term)) : Bool :=
  (canonicalize c.retainedVars (c.instanceFormula types)).unsat

theorem CompositeDef.instanceUnsat_sound (c : CompositeDef) (types : List (ValueId × Term))
    (h : c.instanceUnsat types = true) :
    ∀ 𝒪 ρ, ¬ (c.instanceFormula types).Accepts 𝒪 ρ :=
  canonicalize_unsat_orig_no_accept c.retainedVars _ 8 h

/-- Check the graph as derived and again with any extra concrete evidence.
    The search is incomplete, so a successful guard is only a veto check. -/
def CompositeDef.passesConstraints (c : CompositeDef) (types : List (ValueId × Term)) : Bool :=
  !c.instanceUnsat [] && (types.isEmpty || !c.instanceUnsat types)

theorem CompositeDef.passesConstraints_spec (c : CompositeDef) (types : List (ValueId × Term))
    (h : c.passesConstraints types) :
    (deriveComposite c).unsat = false ∧ c.instanceUnsat types = false := by
  change c.instanceUnsat [] = false ∧ _
  cases types <;> simp_all [passesConstraints]

/- Entity references in guards are resolved against the actual match. -/
namespace RewriteGuard

private def width? (t : Term) : Option Int :=
  match (defaultShapedTypeRegistry.getElementType? t).getD t with
  | .ctor "builtin" "int" [.atom (.int w), _]
  | .ctor "builtin" "float" [_, .atom (.int w)] => some w
  | _ => none

private def staticShape? (t : Term) : Option Bool := do
  let some dims ← defaultShapedTypeRegistry.getShape? t | return false
  -- A builtin ranked shape carries its dimensions in a list term.
  let ds := match dims with | [.list xs] => xs | _ => dims
  let statics ← ds.mapM fun d => match d with
    | .atom (.int _) => some true
    | .atom .dynDim => some false
    | _ => none
  return statics.all id

def test (typeOf : ValueId → Option Term) (nodes : List IRNode) : RewriteGuard → Option Bool
  | .sameType x y => do return (← typeOf x) == (← typeOf y)
  | .wider x y => do
    let a ← width? (← typeOf x)
    let b ← width? (← typeOf y)
    return decide (a > b ∧ b > 0)
  | .staticShape v => (typeOf v).bind staticShape?
  | .absent i k => do return (getNodeProp (← nodes[i]?) k).isNone
  | .attrIn i k choices => do
    let some (.atom (.int v)) := getNodeProp (← nodes[i]?) k | none
    return choices.contains (.atom (.int v))

def verdict (typeOf : ValueId → Option Term) (nodes : List IRNode) (gs : List RewriteGuard) : Verdict :=
  Verdict.all (gs.map fun g => Verdict.ofOptionBool (test typeOf nodes g))

theorem verdict_accept_iff (typeOf : ValueId → Option Term) (nodes : List IRNode) (gs : List RewriteGuard) :
    verdict typeOf nodes gs = .accept ↔ ∀ g ∈ gs, test typeOf nodes g = some true := by
  have h (b : Option Bool) : Verdict.ofOptionBool b = .accept ↔ b = some true := by
    cases b with
    | none => simp [Verdict.ofOptionBool]
    | some b => cases b <;> simp [Verdict.ofOptionBool]
  simp [verdict, Verdict.all_accept_iff, h]

end RewriteGuard

/-- A specialized rule must hold on the concrete providers of all its
    observed positions, including results and repeated occurrences. -/
def CompositeBoundary.pinsMatch (b : CompositeBoundary) (ins outs : List ValueId)
    (typeOf : ValueId → Option Term) : Bool :=
  b.typePins.all fun (p, d) =>
    ((p.read? ins outs).bind typeOf).any fun t => termCSubsumes (.eqConst t) d

theorem CompositeBoundary.pinsMatch_sound {b : CompositeBoundary} {ins outs typeOf}
    (ok : b.pinsMatch ins outs typeOf) (ρ : Env) :
    ∀ a ∈ b.typePins, ∃ v t, a.1.read? ins outs = some v ∧ typeOf v = some t ∧ satTermC ρ t a.2 := by
  intro a mem
  have valid := List.all_eq_true.mp ok a mem
  simp only [Option.any_eq_true, Option.bind_eq_some_iff] at valid
  obtain ⟨t, ⟨v, pos, known⟩, sub⟩ := valid
  exact ⟨v, t, pos, known, termCSubsumes_sound ρ t (.eqConst t) a.2 sub (by simp [satTermC])⟩

#print axioms CompositeBoundary.pinsMatch_sound

namespace Concrete

/-- Every SSA value participating in the replacement must have type evidence. -/
def values (before after : List IRNode) (redirects : List (ValueId × ValueId)) : List ValueId :=
  ((before ++ after).flatMap (fun n => nodeAllOperands n ++ nodeAllResults n) ++
    redirects.flatMap (fun (x, y) => [x, y])).eraseDups

/-- Check the original cores in two environments with identical concrete SSA types.
    Conflicting pins, missing evidence and inconclusive searches all fail closed. -/
def checkAt (vs : List ValueId) (evidence : List (ValueId × Term)) (before after : List IRNode)
    (redirects : SSAMap) : Bool :=
  let types := evidence.filter fun p => vs.contains p.1
  let pins := types.map fun (v, t) => Constraint.termSat (valTVar v) (.eqConst t)
  let eqs := SSA.equalities redirects
  vs.all (fun v => types.any (·.1 == v)) &&
    hasModel pins (nodesFormula before).core && hasModel pins ((nodesFormula after).core ++ eqs)

theorem checkAt_sound (vs : List ValueId) (evidence : List (ValueId × Term)) (before after : List IRNode)
    (redirects : List (ValueId × ValueId)) (h : checkAt vs evidence before after redirects = true) :
    ∃ ρ₁ ρ₂, satCore ρ₁ (nodesFormula before).core ∧ satCore ρ₂ (nodesFormula after).core ∧
      (∀ v ∈ vs, ∃ t, (v, t) ∈ evidence ∧
        ρ₁.tVal (valTVar v) = t ∧ ρ₂.tVal (valTVar v) = t) ∧
      ∀ x y, (x, y) ∈ redirects → ρ₂.tVal (valTVar x) = ρ₂.tVal (valTVar y) := by
  simp only [checkAt, Bool.and_eq_true] at h
  obtain ⟨ρ₁, hp₁, hb⟩ := hasModel_sound _ _ h.1.2
  obtain ⟨ρ₂, hp₂, ha⟩ := hasModel_sound _ _ h.2
  obtain ⟨ha, he⟩ := (satCore_append _ _ _).mp ha
  refine ⟨ρ₁, ρ₂, hb, ha, ?_, ?_⟩
  · intro v hv
    obtain ⟨⟨w, t⟩, hw, hwv⟩ := List.any_eq_true.mp (List.all_eq_true.mp h.1.1 v hv)
    have : w = v := beq_iff_eq.mp hwv
    subst w
    refine ⟨t, (List.mem_filter.mp hw).1, ?_⟩
    have pin := fun (p : List Constraint) (ρ : Env) (hs : satCore ρ p)
        (hm : Constraint.termSat (valTVar v) (.eqConst t) ∈ p) => hs _ hm
    have h1 := pin _ _ hp₁ (List.mem_map.mpr ⟨(v, t), hw, rfl⟩)
    have h2 := pin _ _ hp₂ (List.mem_map.mpr ⟨(v, t), hw, rfl⟩)
    simpa only [satConstraint, satTermC] using And.intro h1 h2
  · intro x y hxy
    exact he (.termEq (valTVar x) (valTVar y)) (List.mem_map.mpr ⟨(x, y), hxy, rfl⟩)

def checkMatch (evidence : List (ValueId × Term)) (before after : List IRNode)
    (redirects : SSAMap) : Bool :=
  checkAt (values before after redirects) evidence before after redirects

theorem checkMatch_sound (evidence : List (ValueId × Term)) (before after : List IRNode)
    (redirects : List (ValueId × ValueId)) (h : checkMatch evidence before after redirects = true) :
    ∃ ρ₁ ρ₂, satCore ρ₁ (nodesFormula before).core ∧ satCore ρ₂ (nodesFormula after).core ∧
      (∀ v ∈ values before after redirects, ∃ t, (v, t) ∈ evidence ∧
        ρ₁.tVal (valTVar v) = t ∧ ρ₂.tVal (valTVar v) = t) ∧
      ∀ x y, (x, y) ∈ redirects → ρ₂.tVal (valTVar x) = ρ₂.tVal (valTVar y) := by
  exact checkAt_sound _ _ _ _ _ h

end Concrete
end Essence
