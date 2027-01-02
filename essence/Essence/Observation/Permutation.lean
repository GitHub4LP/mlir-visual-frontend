module

public import Essence.Observation.Program

/-! An ordered selection generates symmetries by adjacent transpositions.
    The selection can depend on the actual specialization of the declaration. -/

public section

namespace Essence.Observation

open FirstOrder

namespace Laws

variable {L : Language} {M : Type}

abbrev Select (L : Language) := ∀ {n}, L.Functions n → List (Fin n)

def adjacent {n} (xs : List (Fin n)) := xs.zip xs.tail

private def exchange {n} (f : L.Functions n) (p : Fin n × Fin n) : Clause L n :=
  .ordinary ⟨.func f (fun i => .var (Equiv.swap p.1 p.2 i)), .proved⟩

/-- Generate only the moves of the selected positions. -/
def permute (base : Laws L) (select : Select L) : Laws L where
  alternatives f := (adjacent (select f)).map (exchange f) ++ base.alternatives f

theorem permute_sound [L.Structure M] {base : Laws L} (ok : base.Holds M) (select : Select L)
    (law : ∀ {n} (f : L.Functions n) i j, (i,j) ∈ adjacent (select f) →
      ∀ x : Fin n → M, Language.Structure.funMap f x =
        Language.Structure.funMap f (x ∘ Equiv.swap i j)) : (base.permute select).Holds M := by
  intro n f rule mem
  rcases List.mem_append.mp mem with new | old
  · obtain ⟨⟨i,j⟩, pair, rfl⟩ := List.mem_map.mp new
    exact fun x _ => law f i j pair x
  · exact ok _ _ old

theorem adjacent_fixed {n} {xs : List (Fin n)} {i j k}
    (step : (i,j) ∈ adjacent xs) (fixed : k ∉ xs) : Equiv.swap i j k = k := by
  obtain ⟨hi, hj⟩ := List.of_mem_zip step
  exact Equiv.swap_apply_of_ne_of_ne (fun h => fixed (h.symm ▸ hi))
    (fun h => fixed (List.mem_of_mem_tail (h.symm ▸ hj)))

#print axioms adjacent_fixed
#print axioms permute_sound

end Laws

/-- Only declared data positions participate. Fields are still arguments
    of the symbol and must agree when comparing two uses. -/
def dataPositions (s : OpSchema) : Laws.Select signature := fun {n} f =>
  let sym : Symbol := f
  if sym.dialect == s.dialect && sym.name == s.name &&
      fitsGroups s.operands sym.inputs && fitsGroups s.results sym.outputs &&
      sym.position < sym.outputs.sum && n == sym.inputs.sum + (fields s).length then
    (List.finRange n).filter fun i => i.val < sym.inputs.sum
  else []

end Essence.Observation
