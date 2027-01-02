module

public import Essence.Constraints.Membership
public import Essence.Constraints.Fixed
public import Essence.Unify.Intersection
public import Essence.Verdict
import Essence.Unify.MeetSpec

/-! Sufficient inclusion rules for domains. A determined value decides a
    closed target. Boolean structure and products transport the remaining
    judgments under one assignment. -/

@[expose] public section

namespace Essence

namespace TermConstraint

def byValue (a b : TermConstraint) := a.fixed?.any b.includes

theorem byValue_sound (a b : TermConstraint) (ok : a.byValue b) (ρ : Env) (t : Term)
    (h : satTermC ρ t a) : satTermC ρ t b := by
  unfold byValue at ok
  cases fixed : a.fixed? with
  | none => simp [fixed] at ok
  | some x =>
    rw [fixed_sound ρ a t x h fixed]
    exact ((includes_iff ρ b x).mp (by simpa [fixed] using ok)).2

/-- The source may still constrain its parameters. One model rules out
    vacuity and makes inclusion into a closed target decidable. -/
theorem byValue_iff {a b : TermConstraint} {x : Term} (fixed : a.fixed? = some x)
    (target : b.closed) (inhabited : ∃ ρ t, satTermC ρ t a) :
    a.byValue b ↔ ∀ ρ t, satTermC ρ t a → satTermC ρ t b := by
  refine ⟨byValue_sound a b, fun transfer => ?_⟩
  obtain ⟨ρ, t, h⟩ := inhabited
  have eq := fixed_sound ρ a t x h fixed
  simpa [byValue, fixed, includes_iff ρ, target, ← eq] using transfer ρ t h

#print axioms byValue_iff

end TermConstraint

mutual
def termCSubsumes (a b : TermConstraint) : Bool :=
  a == b || a.byValue b ||
  match a, b with
  | _, .any => true
  | .anyOf xs, c => xs.attach.all fun x => termCSubsumes x.val c
  | c, .allOf ys => ys.attach.all fun y => termCSubsumes c y.val
  | c, .anyOf ys => ys.attach.any fun y => termCSubsumes c y.val
  | .allOf xs, c => xs.attach.any fun x => termCSubsumes x.val c
  | .var x c, .var y d => x == y && termCSubsumes c d
  | .var _ c, d => termCSubsumes c d
  | .base d n, .test g => g.eval (.ctor d n [])
  | .product k ps, .test g => g.product k ps.length
  | .product k _, .base d n => k == .ctor d n
  | .product k ps, .product l qs => k == l && termCSubsumesParams ps qs
  | .eqConst t, .product k qs =>
    match h : k.unpack t with
    | some ts =>
      have := TermHead.sizeOf_unpack h
      termSatParamsConst ts qs
    | none => false
  | .listOf c m, .listOf d n => (n.isNone || m == n) && termCSubsumes c d
  | _, _ => false
termination_by sizeOf a + sizeOf b
decreasing_by all_goals grind [→ List.sizeOf_lt_of_mem]

def termCSubsumesParams : List TermConstraint → List TermConstraint → Bool
  | [], [] => true
  | c :: cs, d :: ds => termCSubsumes c d && termCSubsumesParams cs ds
  | _, _ => false
termination_by cs ds => sizeOf cs + sizeOf ds

def termSatParamsConst : List Term → List TermConstraint → Bool
  | [], [] => true
  | t :: ts, c :: cs => termCSubsumes (.eqConst t) c && termSatParamsConst ts cs
  | _, _ => false
termination_by ts cs => sizeOf ts + sizeOf cs + 1
end

private theorem list_lift (ρ : Env) (t : Term) (a b : TermConstraint) (m n : Option IntExpr)
    (len : n.isNone || m == n)
    (sub : ∀ x, satTermC ρ x a → satTermC ρ x b) :
    satTermC ρ t (.listOf a m) → satTermC ρ t (.listOf b n) := by
  have all (ts : List Term) : satTermCListOf ρ ts a → satTermCListOf ρ ts b := by
    induction ts with
    | nil => simp [satTermCListOf]
    | cons x xs ih =>
      simp only [satTermCListOf]
      exact fun h => ⟨sub x h.1, ih h.2⟩
  intro h
  cases t <;> unfold satTermC at h ⊢ <;> dsimp only at h ⊢ <;> try contradiction
  refine ⟨all _ h.1, ?_⟩
  cases n with
  | none => trivial
  | some i =>
    have eq : m = some i := by simpa using len
    subst m
    exact h.2

mutual
theorem termCSubsumes_sound (ρ : Env) (t : Term) (sub sup : TermConstraint)
    (hsub : termCSubsumes sub sup = true) (hsat : satTermC ρ t sub) : satTermC ρ t sup := by
  unfold termCSubsumes at hsub
  simp only [Bool.or_eq_true, beq_iff_eq] at hsub
  rcases hsub with (rfl | forced) | ok
  · exact hsat
  · exact TermConstraint.byValue_sound sub sup forced ρ t hsat
  split at ok <;> try contradiction
  · simp [satTermC]
  · rw [satTermC, satTermCAny_iff_exists] at hsat
    obtain ⟨c, mem, sat⟩ := hsat
    exact termCSubsumes_sound ρ t c _ (List.all_eq_true.mp ok ⟨c, mem⟩ (List.mem_attach ..)) sat
  · rw [satTermC, satTermCAll_iff_forall]
    intro d mem
    exact termCSubsumes_sound ρ t _ d (List.all_eq_true.mp ok ⟨d, mem⟩ (List.mem_attach ..)) hsat
  · rw [satTermC, satTermCAny_iff_exists]
    obtain ⟨⟨d, mem⟩, _, yes⟩ := List.any_eq_true.mp ok
    exact ⟨d, mem, termCSubsumes_sound ρ t _ d yes hsat⟩
  · rw [satTermC, satTermCAll_iff_forall] at hsat
    obtain ⟨⟨c, mem⟩, _, yes⟩ := List.any_eq_true.mp ok
    exact termCSubsumes_sound ρ t c _ yes (hsat c mem)
  · rw [satTermC] at hsat ⊢
    simp only [Bool.and_eq_true, beq_iff_eq] at ok
    exact ⟨ok.1 ▸ hsat.1, termCSubsumes_sound ρ t _ _ ok.2 hsat.2⟩
  · rw [satTermC] at hsat
    exact termCSubsumes_sound ρ t _ _ ok hsat.2
  · simp only [satTermC] at hsat ⊢
    obtain ⟨ps, rfl⟩ := hsat
    simpa only [TermTest.eval_ctor] using ok
  · rw [satTermC, TermTest.product_eq _ hsat]
    exact ok
  · obtain ⟨ts, rfl, _⟩ := (satTermC_product ..).mp hsat
    simp only [beq_iff_eq.mp ok, satTermC]
    exact ⟨ts, rfl⟩
  · obtain ⟨ts, rfl, sat⟩ := (satTermC_product ..).mp hsat
    simp only [Bool.and_eq_true, beq_iff_eq] at ok
    exact (satTermC_product ..).mpr ⟨ts, by rw [ok.1], termCSubsumesParams_sound ρ ts _ _ ok.2 sat⟩
  · rw [satTermC] at hsat
    subst t
    split at ok <;> try contradiction
    rename_i ts unpack
    have := TermHead.sizeOf_unpack unpack
    exact (satTermC_product ..).mpr ⟨ts, TermHead.unpack_iff.mp unpack, termSatParamsConst_sound ρ ts _ ok⟩
  · rw [Bool.and_eq_true] at ok
    exact list_lift ρ t _ _ _ _ ok.1 (fun x => termCSubsumes_sound ρ x _ _ ok.2) hsat
termination_by sizeOf sub + sizeOf sup
decreasing_by all_goals grind [→ List.sizeOf_lt_of_mem]

theorem termCSubsumesParams_sound (ρ : Env) (ts : List Term) (cs ds : List TermConstraint)
    (h : termCSubsumesParams cs ds) (sat : satTermCParams ρ ts cs) : satTermCParams ρ ts ds := by
  cases cs <;> cases ds <;> cases ts <;> simp only [termCSubsumesParams, satTermCParams,
    Bool.and_eq_true] at * <;> try contradiction
  exact ⟨termCSubsumes_sound ρ _ _ _ h.1 sat.1, termCSubsumesParams_sound ρ _ _ _ h.2 sat.2⟩
termination_by sizeOf cs + sizeOf ds

theorem termSatParamsConst_sound (ρ : Env) (ts : List Term) (ps : List TermConstraint)
    (h : termSatParamsConst ts ps = true) : satTermCParams ρ ts ps := by
  cases ts <;> cases ps <;> simp only [termSatParamsConst, satTermCParams,
    Bool.and_eq_true] at * <;> try contradiction
  exact ⟨termCSubsumes_sound ρ _ _ _ h.1 (by simp [satTermC]), termSatParamsConst_sound ρ _ _ h.2⟩
termination_by sizeOf ts + sizeOf ps + 1
end

theorem termCSubsumes_fixed_iff {a b : TermConstraint} {x : Term} (fixed : a.fixed? = some x)
    (target : b.closed) (inhabited : ∃ ρ t, satTermC ρ t a) :
    termCSubsumes a b ↔ ∀ ρ t, satTermC ρ t a → satTermC ρ t b := by
  refine ⟨fun h ρ t => termCSubsumes_sound ρ t a b h, fun h => ?_⟩
  unfold termCSubsumes
  simp only [Bool.or_eq_true]
  exact .inl (.inr ((TermConstraint.byValue_iff fixed target inhabited).mpr h))

/-- Three-valued domain agreement between a supplied value domain `dSup` and an expected
    target domain `dExp`:
    - `.reject`  when `meetTermC dSup dExp = none` (provably disjoint across all models);
    - `.accept`  when `dSup ≠ .any` and `termCSubsumes dSup dExp` (every model of `dSup`
      semantically satisfies `dExp`);
    - `.unknown` otherwise (unconstrained `.any` or overlapping non-subsuming domains). -/
def domainAgreementVerdict (dSup dExp : TermConstraint) : Verdict :=
  if (meetTermC dSup dExp).isNone then .reject
  else if dSup != .any && termCSubsumes dSup dExp then .accept
  else .unknown

theorem domainAgreementVerdict_sound (dSup dExp : TermConstraint) :
    (domainAgreementVerdict dSup dExp = .accept →
      ∀ ρ t, satTermC ρ t dSup → satTermC ρ t dExp) ∧
    (domainAgreementVerdict dSup dExp = .reject →
      ∀ ρ t, satTermC ρ t dSup → ¬ satTermC ρ t dExp) := by
  constructor
  · intro hacc ρ t hsat
    unfold domainAgreementVerdict at hacc
    split at hacc
    · cases hacc
    · split at hacc
      · rename_i hcond
        simp only [Bool.and_eq_true] at hcond
        exact termCSubsumes_sound ρ t dSup dExp hcond.2 hsat
      · cases hacc
  · intro hrej ρ t hsat hexp
    unfold domainAgreementVerdict at hrej
    split at hrej
    · rename_i hnone
      have hm := (meetTermC_spec ρ t dSup dExp).mp ⟨hsat, hexp⟩
      cases hmeet : meetTermC dSup dExp with
      | none => rw [hmeet] at hm; exact hm
      | some m => rw [hmeet] at hnone; cases hnone
    · split at hrej <;> cases hrej

#print axioms termCSubsumes_sound
#print axioms termCSubsumes_fixed_iff

end Essence
