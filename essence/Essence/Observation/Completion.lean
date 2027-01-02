module

public import Essence.Observation.Wiring
public import Essence.Observation.Parameters

/-! Unavailable results are independent, even across uses with the same
    declaration and operands. A known result holds for every completion. -/

@[expose] public section

namespace Essence.Observation.Wiring

open FirstOrder
variable {L : Language} {M : Type} [L.Structure M]

def tuple (ρ : ValueId → M) (vs : List ValueId) : Fin vs.length → M := ρ ∘ vs.get

/-- Each occurrence constrains only its observed positions. The assignment
    may choose unrelated values at any other positions. -/
def realizes (r : Resolver L) (ns : List IRNode) (ρ : ValueId → M) (localArgs : Bindings M) : Prop :=
  ∀ n ∈ ns, ∀ f, r n = some f →
    f.admits (Sum.elim (tuple ρ n.operandVals.flatten) (localArgs n)) (tuple ρ n.resultVals.flatten)

private theorem run_allows (r : Resolver L) (ns : List IRNode)
    (ρ : ValueId → M) {actual : Bindings M} (valid : realizes r ns ρ actual)
    (params : Bindings (Reading M)) (args : ∀ n ∈ ns, ∀ p, (params n p).allows (actual n p))
    (ins : List ValueId) (v : ValueId) :
    (run r model params ns ins (tuple ρ ins) v).allows (ρ v) := by
  simp only [run, Reading.allows_explain]
  apply Dependency.invariant (fun x (a : Reading M) => a.allows (ρ x))
  · intro x
    unfold seed
    split
    · rename_i h
      simp [Reading.allows, tuple, List.getElem_idxOf h]
    · trivial
  · intro x read ih
    unfold step
    cases h : locate (results ns) x with
    | none => trivial
    | some p =>
      dsimp only
      cases found : r p.node with
      | none => trivial
      | some f =>
        obtain ⟨member, eq⟩ := owner h
        have checks := valid p.node member f found
        rw [← eq]
        apply f.apply_allows _ checks p.index
        rintro (i | param)
        · exact ih _
        · exact args _ member param

variable {r : Resolver L} {ns : List IRNode} {ins outs : List ValueId}
    {ps : Bindings (Reading Parameter)} {s : Outputs L (Input ins.length) (Fin outs.length)}

theorem bind_admits (ok : bind r ps ns ins outs = some s)
    (ρ : ValueId → M) (values : Parameter → M) (actual : Bindings M)
    (valid : realizes r ns ρ actual)
    (args : ∀ n ∈ ns, ∀ p, ((ps n p).map values).allows (actual n p)) :
    s.admits (Sum.elim (tuple ρ ins) values) (tuple ρ outs) := by
  intro i
  rw [bind_sound r ps ns ins outs ok]
  exact run_allows r ns ρ valid (fun n p => (ps n p).map values) args ins (outs.get i)

/-- Use the actual assignment of the static formula for all field arguments.
    No agreement between occurrences is assumed on unresolved reads. -/
def arguments (η : Env) (encode : Option Term → M) : Bindings M :=
  fun n p => encode (p.eval (some ∘ η.tVal ∘ nsVar n.id))

theorem known_output {c : CompositeDef} (ok : bind r (parameters c) ns ins outs = some s)
    (ρ : ValueId → M) (η : Env) (encode : Option Term → M)
    (valid : realizes r ns ρ (arguments η encode))
    (sat : satCore η (compositeInlinedFormula c).core)
    (inputs : TypeSource.Inputs)
    (supplied : ∀ v ∈ c.boundary.properties.flatMap (fun p => p.1.variables), inputs v = some (η.tVal v))
    {i t} (read : s.output i = .known t) :
    t.realize (Sum.elim (tuple ρ ins) (fun p => encode (p.eval inputs))) = ρ (outs.get i) := by
  let field := fun p : Parameter => encode (p.eval inputs)
  have args (n) (_ : n ∈ ns) (p) :
      ((parameters c n p).map field).allows (arguments η encode n p) := by
    cases h : parameters c n p with
    | pending => trivial
    | known w => exact congrArg encode (parameters_sound h η sat inputs supplied)
  have actual := bind_admits ok ρ field _ valid args i
  simpa [Outputs.eval, read, Reading.map, Reading.allows, tuple, field] using actual

#print axioms bind_admits
#print axioms known_output

end Essence.Observation.Wiring
