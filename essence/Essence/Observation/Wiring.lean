import Essence.Observation.Outputs
import Essence.IR

/-! Symbolic substitution along SSA definitions in dependency order. -/

namespace Essence.Observation

open FirstOrder

variable {L : Language} {A B X M : Type}

/-- A use-site assumption or a previously derived contract. Resolution sees
    the actual instance, including properties and group boundaries. -/
abbrev Resolver (L : Language) := (n : IRNode) →
  Option (Outputs L (Fin n.operandVals.flatten.length) (Fin n.resultVals.flatten.length))

namespace Wiring

abbrev Scope (A : Type) := ValueId → Option A

def extend (env : Scope A) (names : List ValueId) (values : Fin names.length → A) : Scope A :=
  fun v => if h : names.idxOf v < names.length then some (values ⟨_, h⟩) else env v

def read (env : Scope A) (names : List ValueId) : Option (Fin names.length → A) :=
  if h : ∀ i : Fin names.length, (env (names.get i)).isSome then
    some fun i => (env (names.get i)).get (h i)
  else none

abbrev Apply (L : Language) (A : Type) :=
  ∀ {n m : Nat}, Outputs L (Fin n) (Fin m) → (Fin n → A) → Fin m → A

/-- Reject missing providers and ambiguous definitions. Inputs may repeat. -/
def run (resolve : Resolver L) (apply : Apply L A) (outs : List ValueId) :
    List IRNode → Scope A → Option (Fin outs.length → A)
  | [], env => read env outs
  | n :: ns, env => do
    let ys := n.resultVals.flatten
    guard (ys.Nodup && ys.all (fun v => (env v).isNone))
    let f ← resolve n
    let xs ← read env n.operandVals.flatten
    run resolve apply outs ns (extend env ys (apply f xs))

/-- The free interpretation keeps only public variables and declaration symbols. -/
def symbolic (L : Language) (X : Type) : Apply L (Reading (L.Term X)) :=
  fun f => f.substitute

def evaluate (L : Language) (M : Type) [L.Structure M] : Apply L (Reading M) :=
  fun f => f.apply model

def bind (resolve : Resolver L) (nodes : List IRNode) (ins outs : List ValueId) :
    Option (Outputs L (Fin ins.length) (Fin outs.length)) := do
  guard ins.Nodup
  let start := extend (fun _ => none) ins (fun i => Reading.known (Language.Term.var (L := L) i))
  return ⟨← run resolve (symbolic L _) outs nodes start⟩

private theorem extend_map (g : A → B) (env : Scope A) (ns : List ValueId)
    (ys : Fin ns.length → A) :
    (fun v => (extend env ns ys v).map g) =
      extend (fun v => (env v).map g) ns (g ∘ ys) := by
  funext v
  unfold extend
  split <;> rfl

private theorem read_map (g : A → B) (env : Scope A) (ns : List ValueId) :
    read (fun v => (env v).map g) ns = (read env ns).map (g ∘ ·) := by
  simp only [read, Option.isSome_map]
  split <;> simp [Function.comp_def]

private theorem run_map (g : A → B) (resolve : Resolver L) (a : Apply L A) (b : Apply L B)
    (natural : ∀ {n m} (f : Outputs L (Fin n) (Fin m)) xs, g ∘ a f xs = b f (g ∘ xs))
    (outs : List ValueId) (ns : List IRNode) (env : Scope A) :
    run resolve b outs ns (fun v => (env v).map g) =
      (run resolve a outs ns env).map (g ∘ ·) := by
  induction ns generalizing env with
  | nil => exact read_map g env outs
  | cons n ns ih =>
    simp only [run, Option.isNone_map, read_map]
    simp only [guard]
    split
    · cases resolve n <;> cases read env n.operandVals.flatten <;> simp
      rw [← natural, ← extend_map, ih]
    · rfl

/-- Interpreting a successful summary gives exactly the observations obtained
    by interpreting each occurrence separately under the same declarations. -/
theorem bind_sound (resolve : Resolver L) (nodes : List IRNode) (ins outs : List ValueId)
    {summary : Outputs L (Fin ins.length) (Fin outs.length)}
    (ok : bind resolve nodes ins outs = some summary) [L.Structure M] (x : Fin ins.length → M) :
    run resolve (evaluate L M) outs nodes (extend (fun _ => none) ins (Reading.known ∘ x)) =
      some (summary.eval x) := by
  let start := extend (fun _ => none) ins (fun i => Reading.known (Language.Term.var (L := L) i))
  have h := run_map (Reading.map (fun t : L.Term (Fin ins.length) => t.realize x)) resolve
    (symbolic L _) (evaluate L M) (fun f xs => f.substitute_eval xs x)
    outs nodes start
  unfold start at h
  rw [extend_map] at h
  unfold bind at ok
  simp only [guard, Option.bind_eq_bind] at ok
  split at ok
  · cases runEq : run resolve (symbolic L _) outs nodes start with
    | none => unfold start at runEq; simp [runEq] at ok
    | some ys =>
      unfold start at runEq
      simp [runEq] at ok
      subst summary
      rw [runEq] at h
      exact h
  · simp at ok

end Wiring
end Essence.Observation
