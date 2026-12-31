module

public import Essence.Constraints.Extract
import all Essence.Term

/-! Close a table of known expressions under the equations in a formula.
    Every entry refers directly to public inputs. A cycle cannot seed itself. -/

@[expose] public section

namespace Essence.TypeSource

def extend (tab : Table) (entry : VarId × TypeSource) : Table :=
  if (tab.lookup entry.1).isSome then tab else entry :: tab

def learn (tab : Table) (v : VarId) (d : TermConstraint) : Table :=
  match tab.lookup v with
  | some src => (extract src d).foldl extend tab
  | none =>
    match build tab d with
    | some src => (v, src) :: tab
    | none => tab

def step (tab : Table) : Constraint → Table
  | .termSat v d => learn tab v d
  | .termEq v w => learn tab v (.var w .any)
  | _ => tab

def close (core : List Constraint) : Nat → Table → Table
  | 0, tab => tab
  | n+1, tab =>
    let next := core.foldl step tab
    if next.length == tab.length then tab else close core n next

def derive (core : List Constraint) (known : List VarId) : Table :=
  close core (core.flatMap Constraint.tVars).length (known.map fun v => (v, .input v))

variable {ρ : Env} {read : Inputs} {tab : Table}

theorem Valid.extendAll (h : Valid ρ read tab) {new : Table} (e : Valid ρ read new) :
    Valid ρ read (new.foldl extend tab) := by
  induction new generalizing tab with
  | nil => exact h
  | cons a xs ih =>
    apply ih _ (fun v src mem => e v src (List.mem_cons_of_mem _ mem))
    unfold extend
    split
    · exact h
    · intro v src mem
      rcases List.mem_cons.mp mem with rfl | old
      · exact e v src (by simp)
      · exact h v src old

theorem Valid.learn (h : Valid ρ read tab) {v : VarId} {d : TermConstraint}
    (sat : satTermC ρ (ρ.tVal v) d) : Valid ρ read (TypeSource.learn tab v d) := by
  unfold TypeSource.learn
  split
  · rename_i src eq
    exact h.extendAll (extract_sound d _ src sat (h.get eq))
  · split
    · rename_i src eq
      intro w val hw
      rcases List.mem_cons.mp hw with same | old
      · cases same
        exact build_sound h _ _ _ sat eq
      · exact h w val old
    · exact h

theorem Valid.round (h : Valid ρ read tab) {core : List Constraint} (sat : satCore ρ core) :
    Valid ρ read (core.foldl step tab) := by
  induction core generalizing tab with
  | nil => exact h
  | cons c cs ih =>
    have hc := sat c (by simp)
    apply ih _ (fun _ mem => sat _ (List.mem_cons_of_mem _ mem))
    cases c with
    | termSat => exact h.learn hc
    | termEq x y =>
      apply h.learn
      simpa [satTermC, satConstraint, eq_comm] using hc
    | _ => exact h

theorem Valid.close (h : Valid ρ read tab) {core : List Constraint} (sat : satCore ρ core)
    (fuel : Nat) : Valid ρ read (TypeSource.close core fuel tab) := by
  induction fuel generalizing tab with
  | zero => exact h
  | succ _ ih =>
    rw [TypeSource.close]
    dsimp only
    split
    · exact h
    · exact ih (h.round sat)

theorem derive_valid {core : List Constraint} {known : List VarId} (sat : satCore ρ core)
    (supplied : ∀ v ∈ known, read v = some (ρ.tVal v)) :
    Valid ρ read (derive core known) := by
  apply Valid.close _ sat
  intro v src h
  simp only [List.mem_map, Prod.mk.injEq] at h
  obtain ⟨_, mem, rfl, rfl⟩ := h
  exact supplied _ mem

/-- The computed expression evaluates to the required term in every model.
    The result does not depend on values outside the public input list. -/
theorem forced {core : List Constraint} {known : List VarId} {v : VarId} {src : TypeSource}
    (h : (derive core known).lookup v = some src) (sat : satCore ρ core)
    (supplied : ∀ x ∈ known, read x = some (ρ.tVal x)) : src.eval read = some (ρ.tVal v) :=
  (derive_valid sat supplied).get h

theorem determined {core : List Constraint} {known : List VarId} {v : VarId} {src : TypeSource}
    (h : (derive core known).lookup v = some src) {σ : Env}
    (a : satCore ρ core) (b : satCore σ core) (agree : ∀ x ∈ known, ρ.tVal x = σ.tVal x) :
    ρ.tVal v = σ.tVal v := by
  let values := fun x => some (ρ.tVal x)
  have left := forced (read := values) h a (fun _ _ => rfl)
  have right := forced (read := values) h b (fun x hx => congrArg some (agree x hx))
  exact Option.some.inj (left.symm.trans right)

#print axioms forced
#print axioms determined

end Essence.TypeSource
