module

public import Batteries.Data.List.Lemmas

/-! Finite reachability shared by equality and escape analysis. -/

@[expose] public section
namespace Essence

/-- Least backward closure. An edge points from a visible destination to a
    possible source. Zero steps cover a boundary input returned unchanged. -/
inductive Escapes {α : Type} (edges : List (α × α)) (seeds : List α) : α → Prop
  | seed {v} : v ∈ seeds → Escapes edges seeds v
  | step {d s} : (d, s) ∈ edges → Escapes edges seeds d → Escapes edges seeds s

/-- Each step discharges an edge and adds one previously unseen source. -/
def computeEscapingValues {α : Type} [BEq α] [LawfulBEq α] (edges : List (α × α)) (seeds : List α) : List α :=
  match _h : edges.find? (fun e => seeds.contains e.1 && !seeds.contains e.2) with
  | none => seeds
  | some e => computeEscapingValues (edges.erase e) (e.2 :: seeds)
termination_by edges.length
decreasing_by
  have he := List.mem_of_find?_eq_some _h
  rw [List.length_erase_of_mem he]
  have := List.length_pos_of_mem he
  omega

theorem mem_computeEscapingValues_iff {α : Type} [BEq α] [LawfulBEq α]
    (edges : List (α × α)) (seeds : List α)
    (v : α) : v ∈ computeEscapingValues edges seeds ↔ Escapes edges seeds v := by
  fun_induction computeEscapingValues edges seeds with
  | case1 edges seeds h =>
    refine ⟨.seed, fun hv => ?_⟩
    induction hv with
    | seed hx => exact hx
    | @step d s he _ ih =>
      have hclosed := List.find?_eq_none.mp h _ he
      simpa [ih] using hclosed
  | case2 edges seeds e h ih =>
    rw [ih]
    clear ih
    have he := List.mem_of_find?_eq_some h
    have hd : e.1 ∈ seeds := by
      have := List.find?_some h
      simp at this
      exact this.1
    constructor
    · intro hv
      induction hv with
      | seed hx =>
        rcases List.mem_cons.mp hx with rfl | hx
        · exact .step he (.seed hd)
        · exact .seed hx
      | step hs _ ihs => exact .step (List.mem_of_mem_erase hs) ihs
    · intro hv
      induction hv with
      | seed hx => exact .seed (List.mem_cons_of_mem _ hx)
      | @step d s hs _ ihs =>
        by_cases hds : (d, s) = e
        · subst e
          exact .seed (by simp)
        · exact .step ((List.mem_erase_of_ne hds).mpr hs) ihs

end Essence
