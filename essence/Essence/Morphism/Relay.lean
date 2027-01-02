module

public import Essence.Constraints.Boundary
public import Essence.IR.Formula
import Mathlib.Tactic.MkIffOfInductiveProp

@[expose] public section

/-! Public fields follow their call-site bindings to retained node variables.
    Different public names may share a target. -/

namespace Essence.Inline

structure Relay where
  fields : List (VarId × VarId) := []
  exposed : List (VarId × VarId) := []

namespace Relay

def equations (r : Relay) := r.fields.map fun (u, w) => Constraint.termEq u w

def before (r : Relay) (site : NodeId) :=
  r.exposed.map fun (z, u) => Constraint.termEq z (nsVar site u)

/-- Read both steps from resolved boundary declarations, in their original
    order. A property contributes the same coordinates as its slot links. -/
def fromBindings (host : CompositeDef) (site : NodeId) (d : CompositeDef) : Relay where
  fields := d.delegation.properties.reverse.flatMap fun (outer, owner, inner) =>
    outer.variables.zip (inner.variables.map (nsVar owner))
  exposed := host.delegation.properties.reverse.flatMap fun (outer, owner, inner) =>
    if owner == site then outer.variables.zip inner.variables else []

def isValue : VarId → Bool
  | .value _ => true
  | _ => false

@[mk_iff valid_iff] structure Valid (r : Relay) (d : CompositeDef) (ns : List IRNode) (e : ExtVars) : Prop where
  links : d.delegation.formula = ⟨r.equations, []⟩
  unique : ∀ f ∈ r.fields, r.fields.lookup f.1 = some f.2
  owner : ∀ f ∈ r.fields, ∃ a ∈ ns, ∃ s ∈ a.schema.properties, ∃ v ∈ s.variables, f.2 = nsVar a.id v
  privateTarget : ∀ f ∈ r.fields, r.fields.lookup f.2 = none
  localT : ∀ v ∈ (nodesFormula ns).support.tVars, r.fields.lookup v = none
  separate : ∀ f ∈ r.fields, isValue f.1 = false
  ports : ∀ v ∈ (d.boundary.operands ++ d.boundary.results).filterMap (fun s => s.1.elemVar?),
    r.fields.lookup v = none
  bound : ∀ f ∈ r.fields, f.1 ∈ d.extVars.tVars
  visible : ∀ f ∈ r.exposed, f.1 ∈ e.tVars
  routed : ∀ f ∈ r.exposed, ∃ g ∈ r.fields, g.1 = f.2

instance (r d ns e) : Decidable (Valid r d ns e) := decidable_of_iff _ (valid_iff r d ns e).symm

variable {r : Relay} {d : CompositeDef} {ns : List IRNode} {e : ExtVars}

theorem Valid.ssa (h : r.Valid d ns e) (x : ValueId) : r.fields.lookup (valTVar x) = none := by
  rw [List.lookup_eq_none_iff]
  intro f hf
  simp only [bne_iff_ne]
  intro eq
  have := h.separate f hf
  rw [← eq] at this
  contradiction

theorem valid_empty (links : d.delegation.formula = ⟨[], []⟩) :
    ({} : Relay).Valid d ns e := by
  constructor <;> simp [links, equations]

theorem Valid.target_mem (h : r.Valid d ns e) (u w : VarId) (hw : (u, w) ∈ r.fields) :
    w ∈ d.delegation.formula.support.tVars := by
  rw [h.links]
  exact List.mem_append_left _ (List.mem_flatMap.mpr
    ⟨.termEq u w, List.mem_map_of_mem (f := fun (u, w) => Constraint.termEq u w) hw,
      by simp [Constraint.tVars]⟩)

theorem Valid.fill (h : r.Valid d ns e) (ψ : Env) :
    ∃ η, Env.agreeOnExt (nodesFormula ns).support ψ η ∧
      (∀ x, η.tVal (valTVar x) = ψ.tVal (valTVar x)) ∧ satCore η r.equations ∧
      (∀ u w, (u, w) ∈ r.fields → η.tVal w = ψ.tVal w) ∧
      (∀ v ∈ (d.boundary.operands ++ d.boundary.results).filterMap (fun s => s.1.elemVar?),
        η.tVal v = ψ.tVal v) ∧ (∀ v, η.rVal v = ψ.rVal v) := by
  let η := { ψ with tVal := fun v => ψ.tVal ((r.fields.lookup v).getD v) }
  have keep (v) (hv : r.fields.lookup v = none) : η.tVal v = ψ.tVal v := by simp [η, hv]
  have target := fun u w (hw : (u,w) ∈ r.fields) => keep w (h.privateTarget _ hw)
  refine ⟨η, ⟨fun v hv => (keep v (h.localT v hv)).symm, fun _ _ => rfl, fun _ _ => rfl⟩,
    fun x => keep _ (h.ssa x), ?_, target, fun v hv => keep v (h.ports v hv), fun _ => rfl⟩
  rw [satCore, equations, List.forall_mem_map]
  rintro ⟨u, w⟩ hw
  change η.tVal u = η.tVal w
  rw [target u w hw]
  simp [η, h.unique _ hw]

#print axioms valid_empty
#print axioms Valid.target_mem
#print axioms Valid.fill

end Relay
end Essence.Inline
