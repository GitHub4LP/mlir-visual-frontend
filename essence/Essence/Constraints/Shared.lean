module

public import Essence.Constraints.Boundary
public import Essence.Constraints.Selection

/-! One hidden term shared across heterogeneous projections. -/

@[expose] public section

namespace Essence

namespace Formula

/-- Choose a local name longer than any term variable the declaration reads. -/
def witness (f : Formula) (reserved : List VarId) (xs : List Selection) : VarId :=
  let vs := reserved ++ f.support.tVars ++ xs.flatMap Selection.tVars
  let n := (0 :: vs.map String.length).max (by simp)
  String.ofList (List.replicate (n + 1) '_')

theorem witness_fresh (f : Formula) (reserved : List VarId) (xs : List Selection) :
    f.witness reserved xs ∉ reserved ∧ f.witness reserved xs ∉ f.support.tVars ∧
      f.witness reserved xs ∉ xs.flatMap Selection.tVars := by
  let vs := reserved ++ f.support.tVars ++ xs.flatMap Selection.tVars
  let n := (0 :: vs.map String.length).max (by simp)
  suffices f.witness reserved xs ∉ vs by
    simpa only [vs, List.mem_append, not_or, and_assoc] using this
  intro h
  have le : (f.witness reserved xs).length ≤ n :=
    List.le_max_of_mem (List.mem_cons_of_mem _ (List.mem_map_of_mem h))
  rw [show (f.witness reserved xs).length = n + 1 by
    simp [witness, n, vs]] at le
  exact Nat.not_succ_le_self _ le

def sharing (f : Formula) (reserved : List VarId) (xs : List Selection) : Formula :=
  f.append (Selection.each xs (.var (f.witness reserved xs) .any))

variable {ext : ExtVars} {reserved : List VarId}
  (f : Formula) (xs : List Selection) (o : ExtOracle) (b : Env)

private theorem hide (visible : ext.tVars ⊆ reserved) (P : Env → Prop)
    (stable : ∀ ρ x, P (ρ.setT (f.witness reserved xs) x) ↔ P ρ) :
    (∃ ρ, Env.agreeOnExt ext b ρ ∧ P ρ ∧ Selection.common xs ρ (ρ.tVal (f.witness reserved xs))) ↔
    ∃ ρ, Env.agreeOnExt ext b ρ ∧ P ρ ∧ ∃ u, Selection.common xs ρ u := by
  obtain ⟨hr, _, hx⟩ := witness_fresh f reserved xs
  constructor
  · rintro ⟨ρ, h, p, r⟩
    exact ⟨ρ, h, p, _, r⟩
  · rintro ⟨ρ, h, p, u, r⟩
    refine ⟨ρ.setT (f.witness reserved xs) u,
      Env.agreeOnExt_setT_not_mem h (fun hv => hr (visible hv)), (stable ρ u).mpr p, ?_⟩
    rw [Selection.common_setT _ _ _ _ _ hx]
    simpa [Env.setT] using r

theorem accepts_sharing (visible : ext.tVars ⊆ reserved) :
    (f.sharing reserved xs).ExistsAccepts ext o b ↔
    ∃ ρ, Env.agreeOnExt ext b ρ ∧ f.Accepts o ρ ∧ ∃ u, Selection.common xs ρ u := by
  simp only [ExistsAccepts, sharing, append_accepts_iff, Selection.accepts_each,
    Selection.satisfies_bind]
  apply hide f xs b visible
  exact fun _ _ => (f.congr_support o (Env.agreeOn_setT_not_mem
    (witness_fresh f reserved xs).2.1)).1

theorem rejects_sharing (visible : ext.tVars ⊆ reserved) :
    (f.sharing reserved xs).AllReject ext o b ↔
    ∀ ρ, Env.agreeOnExt ext b ρ → f.Rejects o ρ ∨ ¬ ∃ u, Selection.common xs ρ u := by
  classical
  apply Decidable.not_iff_not.mp
  simp only [AllReject, sharing, append_rejects_iff, Selection.rejects_each,
    Selection.satisfies_bind, Classical.not_forall, exists_prop, not_or, Classical.not_not]
  apply hide f xs b visible
  exact fun _ _ => not_congr (f.congr_support o (Env.agreeOn_setT_not_mem
    (witness_fresh f reserved xs).2.1)).2

#print axioms witness_fresh
#print axioms accepts_sharing
#print axioms rejects_sharing

end Formula

namespace OpSchema

def requireEach (s : OpSchema) (xs : List Selection) (p : TermConstraint) : OpSchema :=
  { s with formula := s.formula.append (Selection.each xs p) }

/-- Include dependencies that appear only when instantiating a symbol use. -/
def reservedTerms (s : OpSchema) : List VarId :=
  s.contract.terms ++ s.mechanisms.symbol.symbolUses.flatMap fun use =>
    use.expectedSig.toList.flatMap TermConstraint.tVars

def share (s : OpSchema) (xs : List Selection) : OpSchema :=
  { s with formula := s.formula.sharing s.reservedTerms xs }

end OpSchema
end Essence
