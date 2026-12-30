import Essence.Morphism.Properties
import Essence.Morphism.Occurrence
import Essence.Morphism.Splice

/-! Factor property expansion into specialization and a value-only splice. -/

namespace Essence.Inline

variable {call bare : IRNode} {d out : CompositeDef} {ctx : BlockContext} {k : Nat}

/-- The specialized call carries the same SSA bindings. Its property pins
    have moved into the definition. -/
structure Specialization (ctx : BlockContext) (call bare : IRNode)
    (d out : CompositeDef) (k : Nat) : Prop where
  checked : specializeProperties call d = .ok out
  decl : bare.schema = (deriveComposite out k).schema
  original : Leaf call
  specialized : Leaf bare
  name : call.id = bare.id
  operands : call.schema.operands = bare.schema.operands
  results : call.schema.results = bare.schema.results
  ins : call.operandVals = bare.operandVals
  outs : call.resultVals = bare.resultVals
  closed : bare.schema.properties = []
  frame : ctx.frame [call] = ctx.frame [bare]
  visible : (ctx.plug [call]).extVars = (ctx.plug [bare]).extVars
  before : (propertyInstance call).ApartFrom out.extVars bare.id (ctx.useFrame bare)
    (ctx.plug [bare]).extVars
  after : bare.schema.formula.ApartFrom out.extVars bare.id (ctx.useFrame bare)
    (ctx.plug [bare]).extVars

private theorem Specialization.pins (s : Specialization ctx call bare d out k) :
    call.attachment [] =
      (bare.attachment []).append ((propertyPins call).prefixVars bare.id) := by
  rw [s.original.binding, s.specialized.binding]
  simp [s.name, s.operands, s.results, s.ins, s.outs, s.closed, Formula.append, propertyPins,
    Formula.prefixVars, bindNodeProps, PropertySlot.pins, PropertySlot.pending, List.map_map,
    Function.comp_def, Constraint.prefixVars, TermConstraint.prefixVars]

private theorem splitUse (ctx : BlockContext) (n : IRNode) (e : ExtVars) :
    (compositeInlinedFormula (ctx.plug [n])).ExtEquiv e
      ((n.schema.formula.prefixVars n.id).append (ctx.useFrame n)) := by
  have step (o : ExtOracle) (ρ : Env) := ctx.split_formula [n] o ρ
  simp only [IRNode.single_formula, Formula.append_accepts_iff,
    Formula.append_rejects_iff, and_assoc, or_assoc] at step
  constructor
  · intro o ρ
    simp only [Formula.ExistsAccepts, (step o _).1, BlockContext.useFrame, Formula.append_accepts_iff]
  · intro o ρ
    simp only [Formula.AllReject, (step o _).2, BlockContext.useFrame, Formula.append_rejects_iff]

private theorem reframe (f g h r : Formula) (p : String) (e : ExtVars) :
    ((f.prefixVars p).append ((g.append (h.prefixVars p)).append r)).ExtEquiv e
      (((f.append h).prefixVars p).append (g.append r)) := by
  have dist : (f.append h).prefixVars p = (f.prefixVars p).append (h.prefixVars p) := by
    simp [Formula.prefixVars, Formula.append]
  rw [dist]
  constructor
  · intro o ρ
    simp only [Formula.ExistsAccepts, Formula.append_accepts_iff, and_assoc, and_left_comm, and_comm]
  · intro o ρ
    simp only [Formula.AllReject, Formula.append_rejects_iff, or_assoc, or_left_comm, or_comm]

theorem Specialization.equiv (s : Specialization ctx call bare d out k) (rounds : Nat) :
    Formula.ExtEquiv (ctx.plug [bare]).extVars (deriveComposite (ctx.plug [call]) rounds).schema.formula
      (deriveComposite (ctx.plug [bare]) rounds).schema.formula := by
  have localEq := (specializeProperties_equiv s.checked).trans (composite_inline_extEquiv out k)
  rw [← s.decl] at localEq
  have atSite := localEq.atOccurrence rfl s.before s.after
  have orig := (composite_inline_extEquiv (ctx.plug [call]) rounds).symm
  rw [s.visible] at orig
  refine orig.trans ((splitUse ctx call _).trans (Formula.ExtEquiv.trans ?_ (atSite.trans
    ((splitUse ctx bare _).symm.trans (composite_inline_extEquiv (ctx.plug [bare]) rounds)))))
  rw [s.name, BlockContext.useFrame, s.pins, s.frame]
  exact reframe _ _ _ _ _ _

/-- Only the local specialization check and the ordinary splice premises
    are required. No check of the resulting whole graph is assumed. -/
theorem Specialization.splice {m τ : SSAMap} {p : String} {ns xs : List IRNode}
    (s : Specialization ctx call bare d out k) (plan : Splice ctx bare out k m τ p ns xs)
    (cut : trim out xs = .ok ns) (rounds : Nat) :
    Formula.ExtEquiv (ctx.plug [call]).extVars (deriveComposite (ctx.plug [call]) rounds).schema.formula
      (deriveComposite (expanded ctx m τ p ns) rounds).schema.formula := by
  rw [s.visible]
  exact (s.equiv rounds).trans (plan.equiv rounds cut)

#print axioms Specialization.equiv
#print axioms Specialization.splice

end Essence.Inline
