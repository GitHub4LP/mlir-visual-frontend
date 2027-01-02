module

public import Essence.Morphism.PortAssignment
public import Essence.Morphism.Relay

/-! Separate host equations that change owners from the rest of the frame. -/

@[expose] public section

namespace Essence.Inline

namespace Relay

def after (r : Relay) (p : String) :=
  r.exposed.map fun (z, u) => Constraint.termEq z (privateName p ((r.fields.lookup u).getD u))

variable {r : Relay} {d : CompositeDef} {ns : List IRNode} {e : ExtVars}
variable {n : IRNode} {m : SSAMap} {p : String} {δ η γ ψ : Env}

theorem Valid.renamed (h : r.Valid d ns e) (maps : Renaming m p ns γ ψ) :
    ∀ u w, (u, w) ∈ r.fields → γ.tVal (privateName p w) = ψ.tVal w := by
  intro u w hw
  obtain ⟨a, ha, _, _, v, _, eq⟩ := h.owner (u,w) hw
  change w = _ at eq
  subst w
  simpa only [Env.under, Function.comp_apply, privateName, nsVar] using
    congrArg (fun ρ => ρ.tVal v) (maps.locals a ha)

theorem Valid.route (h : r.Valid d ns e) (b : n.BoundTo d δ η) (links : satCore η r.equations)
    (ext : Env.agreeOnExt e δ γ)
    (maps : ∀ u w, (u, w) ∈ r.fields → γ.tVal (privateName p w) = η.tVal w) :
    satCore δ (r.before n.id) ↔ satCore γ (r.after p) := by
  simp only [satCore, before, after, List.forall_mem_map]
  refine forall_congr' fun ⟨z, u⟩ => forall_congr' fun hz => ?_
  obtain ⟨⟨x, w⟩, hw, hxu⟩ := h.routed (z,u) hz
  change x = u at hxu
  subst x
  have call : δ.tVal (nsVar n.id u) = η.tVal u := (Env.agreeOnExt_append.mp b.1).1.1 u (h.bound _ hw)
  have body : η.tVal u = η.tVal w :=
    links (.termEq u w) (List.mem_map_of_mem (f := fun (u, w) => Constraint.termEq u w) hw)
  simp only [satConstraint, call, body, ext.1 z (h.visible _ hz), h.unique _ hw,
    Option.getD_some, maps u w hw]

#print axioms Valid.renamed
#print axioms Valid.route

end Relay

variable {d : CompositeDef} {ns : List IRNode} {m : SSAMap} {p : String} {ρ ψ : Env}

/-- Fill the public SSA groups without changing body reads or the targets
    of field links. Then read the fields back from their actual owners. -/
theorem Relay.Valid.bind {r : Relay} {e : ExtVars} (h : r.Valid d ns e)
    (ports : Ports (d.boundary.operands ++ d.boundary.results)
      ((nodesFormula ns).append d.delegation.formula)) (maps : Renaming m p ns ρ ψ) :
    ∃ η, Env.agreeOnExt (nodesFormula ns).support ψ η ∧
      (∀ x, η.tVal (valTVar x) = ψ.tVal (valTVar x)) ∧
      (∀ s ∈ d.boundary.operands ++ d.boundary.results, Fits η s) ∧
      satCore η r.equations ∧
      ∀ u w, (u, w) ∈ r.fields → ρ.tVal (privateName p w) = η.tVal w := by
  obtain ⟨θ, stable, ssa, fits⟩ := ports.fill ψ
  have both : Env.agreeOnExt (nodesFormula ns).support ψ θ ∧
      Env.agreeOnExt d.delegation.formula.support ψ θ := by
    exact Formula.agreeOn_append.mp stable
  obtain ⟨η, body, vals, eqs, fields, elem, ranges⟩ := h.fill θ
  refine ⟨η, agree both.1 body, fun x => (vals x).trans (ssa x), ?_, eqs, ?_⟩
  · intro s hs
    have same : η.tVal ∘ valTVar = θ.tVal ∘ valTVar := funext vals
    refine ⟨by rw [ranges, same, (fits s hs).1], ?_⟩
    intro v x hv hx
    rw [elem v (List.mem_filterMap.mpr ⟨s, hs, hv⟩), vals, (fits s hs).2 _ _ hv hx]
  · intro u w hw
    rw [fields _ _ hw, h.renamed maps _ _ hw, both.2.1 _ (h.target_mem _ _ hw)]

/-- A syntactic split of the caller's constraints. The equations can change
    their targets, while the rest and every hook must be retained. -/
structure FramePart (whole rest : Formula) (eqs : List Constraint) : Prop where
  core : whole.core.Perm (rest.core ++ eqs)
  hooks : whole.opaques = rest.opaques

instance (f g cs) : Decidable (FramePart f g cs) :=
  decidable_of_iff (f.core.Perm (g.core ++ cs) ∧ f.opaques = g.opaques)
    ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.core, h.hooks⟩⟩

/-- Remove just one copy of each changed equation. The two FramePart
    checks below verify the proposed decomposition, including duplicates. -/
def Relay.remainder (r : Relay) (ctx : BlockContext) (n : IRNode) : Formula :=
  let f := ctx.frame [n]
  { f with core := (r.before n.id).foldl List.erase f.core }

/-- Both insertion forms keep the same independent constraints and
    change only the owner of each exposed coordinate. -/
def Relay.Across (r : Relay) (ctx : BlockContext) (n : IRNode) (d : CompositeDef)
    (p : String) (ns : List IRNode) (base target : Formula) : Prop :=
  r.Valid d ns (ctx.plug [n]).extVars ∧
  FramePart (ctx.frame [n]) base (r.before n.id) ∧
  FramePart target base (r.after p)

instance (r : Relay) (ctx n d p ns base target) :
    Decidable (r.Across ctx n d p ns base target) := by
  unfold Relay.Across
  infer_instance

abbrev Relay.Matches (r : Relay) (ctx dst : BlockContext) (n : IRNode) (d : CompositeDef)
    (m : SSAMap) (p : String) (ns : List IRNode) (base : Formula) : Prop :=
  r.Across ctx n d p ns base (dst.frame (remapNodesHygienic m p ns))

theorem FramePart.split {whole rest eqs} (part : FramePart whole rest eqs)
    {strict : Bool} {o : ExtOracle} :
    Holds strict o ρ whole ↔ Holds strict o ρ rest ∧ satCore ρ eqs := by
  have core : satCore ρ whole.core ↔ satCore ρ rest.core ∧ satCore ρ eqs := by
    rw [← satCore_append]
    simp only [satCore, part.core.mem_iff]
  cases strict <;> simp only [Holds, Formula.Accepts, Formula.Rejects, core, part.hooks] <;> grind

theorem Relay.Across.holds {r : Relay} {ctx : BlockContext} {n : IRNode} {base target : Formula}
    {δ γ η : Env} {strict : Bool} {o : ExtOracle} (h : r.Across ctx n d p ns base target)
    (bound : n.BoundTo d δ η) (links : satCore η r.equations)
    (same : Env.agreeOnExt (ctx.plug [n]).extVars δ γ)
    (keep : Env.agreeOnExt base.support δ γ)
    (values : ∀ u w, (u, w) ∈ r.fields → γ.tVal (privateName p w) = η.tVal w) :
    Holds strict o δ (ctx.frame [n]) ↔ Holds strict o γ target := by
  rw [h.2.1.split, h.2.2.split, h.1.route bound links same values,
    Holds.congr (base.congr_support o keep)]

theorem Relay.Valid.boundary {r : Relay} {e : ExtVars} (h : r.Valid d ns e)
    (ok : satCore ρ d.bindingFormula.core) : satCore ρ r.equations := by
  rw [CompositeDef.bindingFormula, h.links] at ok
  exact ((satCore_append ..).mp ((satCore_append ..).mp ok).2).2

#print axioms Relay.Across.holds
#print axioms Relay.Valid.boundary

#print axioms Relay.Valid.bind
#print axioms FramePart.split

end Essence.Inline
