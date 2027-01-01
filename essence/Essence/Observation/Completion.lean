import Essence.Observation.Wiring

/-! Unavailable results are independent, even across uses with the same
    declaration and operands. A known result holds for every completion. -/

namespace Essence.Observation.Wiring

open FirstOrder
variable {L : Language} {M : Type} [L.Structure M]

def tuple (ρ : ValueId → M) (vs : List ValueId) : Fin vs.length → M := ρ ∘ vs.get

/-- Each occurrence constrains only its observed positions. The assignment
    may choose unrelated values at any other positions. -/
def realizes (r : Resolver L) (ns : List IRNode) (ρ : ValueId → M) : Prop :=
  ∀ n ∈ ns, ∀ f, r n = some f →
    f.admits (tuple ρ n.operandVals.flatten) (tuple ρ n.resultVals.flatten)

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
    (ρ : ValueId → M) (valid : realizes r ns ρ) (env : Scope (Reading M)) (scope : covers ρ env)
    {ys} (ok : run r (evaluate L M) outs ns env = some ys) :
    ∀ i, (ys i).allows (tuple ρ outs i) := by
  induction ns generalizing env with
  | nil => exact covers_read scope ok
  | cons n ns ih =>
    simp only [run, guard, Option.bind_eq_bind] at ok
    split at ok <;> try contradiction
    simp only [Option.pure_def, Option.bind_some, Option.bind_eq_some_iff] at ok
    obtain ⟨f, hf, xs, hx, step⟩ := ok
    exact ih (fun a ha => valid a (List.mem_cons_of_mem _ ha)) _
      (covers_extend scope (f.apply_allows (covers_read scope hx) (valid n (by simp) f hf))) step

theorem bind_admits {r : Resolver L} {ns : List IRNode} {ins outs : List ValueId} {s}
    (ok : bind r ns ins outs = some s) (ρ : ValueId → M) (valid : realizes r ns ρ) :
    s.admits (tuple ρ ins) (tuple ρ outs) :=
  run_allows r ns outs ρ valid _
    (covers_extend (env := fun _ => none) (vs := ins) (ys := Reading.known ∘ tuple ρ ins)
      (fun _ _ h => by contradiction) (fun _ => rfl))
    (bind_sound r ns ins outs ok (tuple ρ ins))

theorem known_output {r : Resolver L} {ns : List IRNode} {ins outs : List ValueId} {s}
    (ok : bind r ns ins outs = some s) (ρ : ValueId → M) (valid : realizes r ns ρ)
    {i t} (read : s.output i = .known t) :
    t.realize (tuple ρ ins) = ρ (outs.get i) := by
  have actual := bind_admits ok ρ valid i
  simpa [Outputs.eval, read, Reading.map, Reading.allows, tuple] using actual

#print axioms bind_admits
#print axioms known_output

end Essence.Observation.Wiring
