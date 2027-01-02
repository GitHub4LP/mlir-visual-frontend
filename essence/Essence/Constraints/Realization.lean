module

public import Essence.Constraints.Witness
import Std.Data.String.ToNat
import Mathlib.Logic.Function.Basic
import Essence.Term.Locality

/-! Quantify the new terms without changing any original binding.
    The caller chooses whether a missing oracle answer is admissible. -/

public section
namespace Essence.OpaquePred
open Function

variable (q : OpaquePred) (vs : List VarId) (ds : List TermConstraint)

theorem name_injective : Injective (q.name vs ds) := by
  intro i j h
  exact Nat.repr_injective ((String.append_right_inj _).mp (VarId.named.inj h))

/-- Preserve every old read and vary only the private term witnesses.
    Taking P to be equality to true checks acceptance. Excluding false
    checks non-rejection with exactly the same binding. -/
theorem witness_iff (ρ : Env) (o : ExtOracle) (P : Option Bool → Prop) :
    let f := q.withWitnesses vs ds
    (∃ η : Env, (∀ v ∈ q.reserved vs ds, η.tVal v = ρ.tVal v) ∧
      η.iVal = ρ.iVal ∧ η.rVal = ρ.rVal ∧ satCore η f.core ∧ P (evalOpaques o η f.opaques)) ↔
    ∃ values : Nat → Term, (∀ i d, ds[i]? = some d → satTermC ρ (values i) d) ∧
      P (o q.id (q.termDeps.map ρ.tVal ++ (List.range ds.length).map values)
        (q.intDeps.map (·.eval ρ.iVal)) (q.rangeDeps.map ρ.rVal)) := by
  let x := q.name vs ds
  have realize (η : Env) (values : Nat → Term)
      (t : ∀ v ∈ q.reserved vs ds, η.tVal v = ρ.tVal v)
      (i : η.iVal = ρ.iVal) (r : η.rVal = ρ.rVal) (read : η.tVal ∘ x = values) :
      (satCore η (q.withWitnesses vs ds).core ∧ P (evalOpaques o η (q.withWitnesses vs ds).opaques)) ↔
      (∀ j d, ds[j]? = some d → satTermC ρ (values j) d) ∧
        P (o q.id (q.termDeps.map ρ.tVal ++ (List.range ds.length).map values)
          (q.intDeps.map (·.eval ρ.iVal)) (q.rangeDeps.map ρ.rVal)) := by
    have domain (j d) (h : ds[j]? = some d) :
        satTermC η (η.tVal (x j)) d ↔ satTermC ρ (values j) d := by
      rw [← read]
      have mem : d ∈ ds := List.mem_of_getElem? h
      exact satTermC_congr d _ (fun v hv => t _ (by
        simp only [reserved, List.mem_append]
        exact .inr (List.mem_flatMap.mpr ⟨_, mem, hv⟩))) (by simp [i])
    have one (p : OpaquePred) : evalOpaques o η [p] = p.eval o η := by
      cases h : p.eval o η with
      | none => simp [evalOpaques, h]
      | some b => cases b <;> simp [evalOpaques, h]
    have old : q.termDeps.map η.tVal = q.termDeps.map ρ.tVal :=
      List.map_congr_left fun _ h => t _ (by simp [reserved, h])
    refine and_congr ?_ ?_
    · simp only [withWitnesses, satCore, List.forall_mem_map, Prod.forall,
        List.mem_zipIdx_iff_getElem?, satConstraint]
      exact ⟨fun h j d hd => (domain j d hd).mp (h d j hd),
        fun h d j hd => (domain j d hd).mpr (h j d hd)⟩
    · simp only [withWitnesses, one, eval, List.map_append, List.map_map, old, i, r, ← read, x]
  dsimp only
  constructor
  · rintro ⟨η, t, i, r, ok⟩
    exact ⟨_, (realize η _ t i r rfl).mp ok⟩
  · rintro ⟨values, ok⟩
    let η : Env := { ρ with tVal := extend x values ρ.tVal }
    have t : ∀ v ∈ q.reserved vs ds, η.tVal v = ρ.tVal v := by
      intro v hv
      apply extend_apply'
      rintro ⟨i, rfl⟩
      exact q.name_fresh vs ds i hv
    have read : η.tVal ∘ x = values := funext fun _ => (q.name_injective vs ds).extend_apply _ _ _
    exact ⟨η, t, rfl, rfl, (realize η _ t rfl rfl read).mpr ok⟩

#print axioms name_injective
#print axioms witness_iff

end Essence.OpaquePred
