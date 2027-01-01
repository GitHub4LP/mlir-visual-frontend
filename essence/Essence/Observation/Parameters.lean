import Essence.Observation.Reading
import Essence.Constraints.Substitution
import Essence.Constraints.Derive
import Essence.IR

/-! Resolve fields with the same term sources that determine result types.
    A public field or fixed term can be used again through any number of calls. -/

namespace Essence.Observation

abbrev Parameter := TypeSource
abbrev Input (n : Nat) := Fin n ⊕ Parameter
abbrev Bindings (A : Type) := IRNode → Parameter → A

def fields (s : OpSchema) := s.properties.flatMap PropertySlot.variables

def validFields (n : IRNode) : Bool :=
  let keys := n.propTerms.map Prod.fst
  let types := n.propTypes.map Prod.fst
  let slots := n.schema.properties
  decide keys.Nodup && decide types.Nodup &&
    keys.all (fun k => slots.any (·.name == k)) &&
    types.all (fun k => slots.any (fun p => p.name == k && p.typeVar?.isSome))

private def readThrough (tab : TypeSource.Table) : Bindings (Reading Parameter) :=
  fun n p =>
    let lookup := fun v => tab.lookup (nsVar n.id v)
    match p.subst lookup with
    | some x => .known x.simplify
    | none => .pending (p.inputs.eraseDups.filterMap fun v =>
        if (lookup v).isSome then none else some (.parameter n.schema.dialect n.schema.name v.spelling))

def parameters (c : CompositeDef) : Bindings (Reading Parameter) :=
  let visible := c.boundary.properties.flatMap (fun p => p.1.variables)
  readThrough (TypeSource.derive (compositeInlinedFormula c).core visible)

/-- The same private witness supplies the type relation and the arguments
    of the symbolic computation. Failure of a projection is preserved too. -/
theorem parameters_sound {c : CompositeDef} {n : IRNode} {p q}
    (ok : parameters c n p = .known q) (ρ : Env) (sat : satCore ρ (compositeInlinedFormula c).core)
    (read : TypeSource.Inputs)
    (supplied : ∀ v ∈ c.boundary.properties.flatMap (fun p => p.1.variables), read v = some (ρ.tVal v)) :
    q.eval read = p.eval (some ∘ ρ.tVal ∘ nsVar n.id) := by
  simp only [parameters, readThrough] at ok
  split at ok <;> try contradiction
  rename_i x chosen
  cases ok
  exact TypeSource.compose _ _ chosen (fun _ _ found =>
    TypeSource.forced found sat supplied)

#print axioms parameters_sound

end Essence.Observation
