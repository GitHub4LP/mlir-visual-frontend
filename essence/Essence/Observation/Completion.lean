import Essence.Observation.Wiring

/-! Unavailable results are independent, even across uses with the same
    declaration and operands. A known result holds for every completion. -/

namespace Essence.Observation.Wiring

open FirstOrder
variable {L : Language} {M : Type} [L.Structure M]

def tuple (ρ : ValueId → M) (vs : List ValueId) : Fin vs.length → M := ρ ∘ vs.get

/-- Each occurrence constrains only its observed positions. The assignment
    may choose unrelated values at any other positions. -/
def realizes (r : Resolver L) (ns : List IRNode) (ρ : ValueId → M) (localArgs : Bindings M) : Prop :=
  ∀ n ∈ ns, ∀ f, r n = some f →
    f.admits (Sum.elim (tuple ρ n.operandVals.flatten) (localArgs n)) (tuple ρ n.resultVals.flatten)

private def covers (ρ : ValueId → M) (env : Scope (Reading M)) : Prop :=
  ∀ v a, env v = some a → a.allows (ρ v)

private theorem covers_extend {env : Scope (Reading M)} {ρ : ValueId → M} {vs : List ValueId}
    {ys : Fin vs.length → Reading M} (old : covers ρ env)
    (new : ∀ i, (ys i).allows (tuple ρ vs i)) : covers ρ (extend env vs ys) := by
  intro v a h
  unfold extend at h
  split at h
  · rename_i lt
    rw [← Option.some.inj h]
    have actual := new ⟨_, lt⟩
    simpa [tuple, List.getElem_idxOf lt] using actual
  · exact old _ _ h

private theorem covers_read {env : Scope (Reading M)} {ρ : ValueId → M} {vs : List ValueId}
    {xs} (old : covers ρ env) (ok : read env vs = some xs) :
    ∀ i, (xs i).allows (tuple ρ vs i) := by
  unfold read at ok
  split at ok
  · cases ok
    exact fun i => old (vs.get i) _ (Option.some_get _).symm
  · contradiction

private theorem run_allows (r : Resolver L) (ns : List IRNode) (outs : List ValueId)
    (ρ : ValueId → M) {actual : Bindings M} (valid : realizes r ns ρ actual)
    (args : Bindings (Reading M)) (holds : ∀ n ∈ ns, ∀ p, (args n p).allows (actual n p))
    (env : Scope (Reading M)) (scope : covers ρ env)
    {ys} (ok : run r (evaluate L M) args outs ns env = some ys) :
    ∀ i, (ys i).allows (tuple ρ outs i) := by
  induction ns generalizing env with
  | nil => exact covers_read scope ok
  | cons n ns ih =>
    simp only [run, guard, Option.bind_eq_bind] at ok
    split at ok <;> try contradiction
    simp only [Option.pure_def, Option.bind_some, Option.bind_eq_some_iff] at ok
    obtain ⟨f, hf, xs, hx, step⟩ := ok
    refine ih (fun a ha => valid a (List.mem_cons_of_mem _ ha))
      (fun a ha => holds a (List.mem_cons_of_mem _ ha)) _ (covers_extend scope ?_) step
    apply f.apply_allows _ (valid n (by simp) f hf)
    rintro (i | p)
    · exact covers_read scope hx i
    · exact holds n (by simp) p

variable {r : Resolver L} {ns : List IRNode} {ins outs : List ValueId}
    {ps : Bindings (Reading Parameter)} {s : Outputs L (Input ins.length) (Fin outs.length)}

theorem bind_admits (ok : bind r ps ns ins outs = some s)
    (ρ : ValueId → M) (values : Parameter → M) (actual : Bindings M)
    (valid : realizes r ns ρ actual)
    (args : ∀ n ∈ ns, ∀ p, ((ps n p).map values).allows (actual n p)) :
    s.admits (Sum.elim (tuple ρ ins) values) (tuple ρ outs) :=
  run_allows r ns outs ρ valid (fun n p => (ps n p).map values) args _
    (covers_extend (env := fun _ => none) (vs := ins) (ys := Reading.known ∘ tuple ρ ins)
      (fun _ _ h => by contradiction) (fun _ => rfl))
    (bind_sound r ps ns ins outs ok (Sum.elim (tuple ρ ins) values))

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
