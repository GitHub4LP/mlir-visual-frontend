import Essence.Morphism.Properties
import Essence.Morphism.Occurrence
import Essence.Morphism.Splice

/-! Bind fixed fields and forward public fields through a single-block expansion. -/

namespace Essence.Inline

variable {call bare : IRNode} {d out : CompositeDef} {ctx : BlockContext} {k : Nat}

/-- A public link may bypass the call once the body is bound. This
    equality includes both the payload and any declared type. -/
theorem Renaming.forward_link {m p ns ρ η γ} (r : Renaming m p ns γ η)
    {owner : IRNode} (mem : owner ∈ ns) {outer mid inner : PropertySlot}
    (slot : mid ∈ d.boundary.properties.map Prod.fst)
    (ab : outer.typeVar?.isSome = mid.typeVar?.isSome)
    (bc : mid.typeVar?.isSome = inner.typeVar?.isSome)
    (site : call.BoundTo d ρ η)
    (link : satCore η (mid.links inner (nsVar owner.id)))
    (fixed : ∀ v ∈ outer.variables, ρ.tVal v = γ.tVal v) :
    satCore ρ (outer.links mid (nsVar call.id)) ↔
      satCore γ (outer.links inner (nsVar (p ++ "_" ++ owner.id))) := by
  have obs (s : PropertySlot) (f g : VarId → Term) (eq : ∀ v ∈ s.variables, f v = g v) :
      s.observe f = s.observe g := by
    cases h : s.typeVar? <;> simp [PropertySlot.variables, h] at eq <;>
      simp [PropertySlot.observe, h, eq]
  have bound : mid.observe (ρ.under call.id).tVal = mid.observe η.tVal := by
    apply obs
    intro v hv
    apply site.1.1
    obtain ⟨pair, member, rfl⟩ := List.mem_map.mp slot
    exact List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨pair, member, hv⟩))
  rw [outer.links_iff _ _ _ ab, outer.links_iff _ _ _ (ab.trans bc), obs outer _ _ fixed]
  change (_ = mid.observe (ρ.under call.id).tVal) ↔
    (_ = inner.observe (γ.under (p ++ "_" ++ owner.id)).tVal)
  rw [bound, r.locals owner mem, (mid.links_iff _ _ _ bc).mp link]
  rfl

#print axioms Renaming.forward_link

/-- The specialized call carries the same SSA bindings. Its property pins
    have moved into the definition. -/
structure Specialization (ctx : BlockContext) (call bare : IRNode)
    (d out : CompositeDef) (k : Nat) : Prop where
  checked : specializeProperties call d (ctx.plug [call]).boundary.properties = .ok out
  decl : bare.schema = (deriveComposite out k).schema
  original : Leaf call
  specialized : Leaf bare
  name : call.id = bare.id
  operands : call.schema.operands = bare.schema.operands
  results : call.schema.results = bare.schema.results
  ins : call.operandVals = bare.operandVals
  outs : call.resultVals = bare.resultVals
  unpinned : propertyPins bare = .empty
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
  have pins (n : IRNode) : bindNodeProps n = ((propertyPins n).prefixVars n.id).core := by
    simp [bindNodeProps, propertyPins, PropertySlot.pins, Formula.prefixVars, List.map_map,
      Function.comp_def, Constraint.prefixVars, TermConstraint.prefixVars]
  have hooks (n : IRNode) : PropertySlot.pending n.schema.properties n.propTerms n.propTypes =
      (propertyPins n).opaques := rfl
  simp only [pins, hooks, s.name, s.operands, s.results, s.ins, s.outs, s.unpinned,
    Formula.append, Formula.empty, Formula.prefixVars, List.map_nil, List.append_nil, List.nil_append]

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

/-- Specialize the supplied fields and forward the remaining ones. The
    surrounding blocks are unchanged. No whole-graph verdict is assumed. -/
theorem Specialization.splice {m τ : SSAMap} {p : String} {ns xs : List IRNode}
    {routes : Relay} {common : Formula} {dst : BlockContext}
    (s : Specialization ctx call bare d out k)
    (plan : Splice ctx bare out k m τ p ns xs dst routes common)
    (cut : trim out xs = .ok ns) (rounds : Nat) :
    Formula.ExtEquiv (ctx.plug [call]).extVars (deriveComposite (ctx.plug [call]) rounds).schema.formula
      (deriveComposite (expanded dst m τ p ns) rounds).schema.formula := by
  rw [s.visible]
  exact (s.equiv rounds).trans (plan.equiv rounds cut)

#print axioms Specialization.equiv
#print axioms Specialization.splice

end Essence.Inline
