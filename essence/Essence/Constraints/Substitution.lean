module

public import Essence.Constraints.TypeSource

/-! Read a term source through another binding, including partial reads. -/

@[expose] public section
namespace Essence.TypeSource

mutual
def decideSource (x y : TypeSource) : Decidable (x = y) := by
  cases x <;> cases y <;> try (apply isFalse; intro h; cases h; done)
  · rename_i x y
    exact decidable_of_iff (x = y) (by simp)
  · rename_i x y
    exact decidable_of_iff (x = y) (by simp)
  · rename_i d n xs e m ys
    haveI : Decidable (xs = ys) := decideSources xs ys
    exact decidable_of_iff (d = e ∧ n = m ∧ xs = ys) (by simp)
  · rename_i d n i a e m j b
    haveI : Decidable (a = b) := decideSource a b
    exact decidable_of_iff (d = e ∧ n = m ∧ i = j ∧ a = b) (by simp)

def decideSources (xs ys : List TypeSource) : Decidable (xs = ys) := by
  cases xs <;> cases ys <;> try (apply isFalse; intro h; cases h; done)
  · exact isTrue rfl
  · rename_i x xs y ys
    haveI : Decidable (x = y) := decideSource x y
    haveI : Decidable (xs = ys) := decideSources xs ys
    exact decidable_of_iff (x = y ∧ xs = ys) (by simp)
end

instance : DecidableEq TypeSource := decideSource

mutual
def inputs : TypeSource → List VarId
  | .input v => [v]
  | .literal _ => []
  | .make _ _ xs => inputsList xs
  | .field _ _ _ x => x.inputs

def inputsList : List TypeSource → List VarId
  | [] => []
  | x :: xs => x.inputs ++ inputsList xs
end

abbrev Substitution := VarId → Option TypeSource

mutual
def subst (σ : Substitution) : TypeSource → Option TypeSource
  | .input v => σ v
  | .literal t => some (.literal t)
  | .make d n xs => (substList σ xs).map (.make d n)
  | .field d n i x => (subst σ x).map (.field d n i)

def substList (σ : Substitution) : List TypeSource → Option (List TypeSource)
  | [] => some []
  | x :: xs => return (← subst σ x) :: (← substList σ xs)
end

variable (σ : Substitution) (read : Inputs)

mutual
theorem subst_eval : ∀ t : TypeSource, (t.subst σ).bind (eval read) =
    t.eval (fun v => (σ v).bind (eval read))
  | .input _ | .literal _ => rfl
  | .make d n xs => by
    rw [subst, eval, ← substList_eval]
    cases substList σ xs <;> simp [eval]
  | .field d n i t => by
    rw [subst, eval, ← subst_eval]
    cases subst σ t <;> simp [eval]

theorem substList_eval : ∀ xs, (substList σ xs).bind (evalArgs read) =
    evalArgs (fun v => (σ v).bind (eval read)) xs
  | [] => rfl
  | t :: ts => by
    rw [substList, evalArgs, ← subst_eval, ← substList_eval]
    cases subst σ t <;> cases substList σ ts <;> simp [evalArgs]
end

mutual
theorem subst_iff : ∀ t : TypeSource, (t.subst σ).isSome ↔ ∀ v ∈ t.inputs, (σ v).isSome
  | .literal _ | .input _ => by simp [subst, inputs]
  | .make _ _ xs => by simp [subst, inputs, substList_iff]
  | .field _ _ _ x => by simp [subst, inputs, subst_iff x]

theorem substList_iff : ∀ xs, (substList σ xs).isSome ↔ ∀ v ∈ inputsList xs, (σ v).isSome
  | [] => by simp [substList, inputsList]
  | x :: xs => by
    rw [inputsList, List.forall_mem_append, ← subst_iff, ← substList_iff, substList]
    cases subst σ x <;> cases substList σ xs <;> simp
end

variable {a b : Inputs}
mutual
theorem eval_congr : ∀ s : TypeSource, (∀ v ∈ s.inputs, a v = b v) → s.eval a = s.eval b
  | .literal _, _ => rfl
  | .input v, h => h v (by simp [inputs])
  | .make d n xs, h => by rw [eval, eval, evalArgs_congr xs h]
  | .field d n i x, h => by rw [eval, eval, eval_congr x h]
theorem evalArgs_congr : ∀ xs, (∀ v ∈ inputsList xs, a v = b v) → evalArgs a xs = evalArgs b xs
  | [], _ => rfl
  | x :: xs, h => by
    rw [inputsList, List.forall_mem_append] at h
    rw [evalArgs, evalArgs, eval_congr x h.1, evalArgs_congr xs h.2]
end

/-- Collapse a closed expression when its constructor reads succeed. -/
def simplify (s : TypeSource) :=
  if s.inputs.isEmpty then
    match s.eval (fun _ => none) with
    | some t => .literal t
    | none => s
  else s

theorem simplify_eval (s : TypeSource) : s.simplify.eval read = s.eval read := by
  unfold simplify
  split
  · rename_i closed
    split
    · rename_i value he
      rw [eval_congr (a := read) (b := fun _ => none) s (by simp [List.isEmpty_iff.mp closed]), he]
      rfl
    · rfl
  · rfl

/-- Substitution is exact even for a projection whose source is partial. -/
theorem compose {s t : TypeSource} {f : Inputs} (ok : s.subst σ = some t)
    (sound : ∀ v u, σ v = some u → u.eval read = f v) :
    t.simplify.eval read = s.eval f := by
  have used := (subst_iff σ s).mp (by simp [ok])
  have eq := subst_eval σ read s
  rw [ok, Option.bind_some] at eq
  rw [simplify_eval, eq]
  apply eval_congr
  intro v hv
  obtain ⟨u, h⟩ := Option.isSome_iff_exists.mp (used v hv)
  rw [h, Option.bind_some]
  exact sound v u h

#print axioms compose
#print axioms simplify_eval

#print axioms subst_eval
#print axioms subst_iff

end Essence.TypeSource
