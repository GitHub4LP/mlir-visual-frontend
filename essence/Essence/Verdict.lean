module

@[expose] public section

/-!
# MLIR Essence — Three-Valued Verdict & Two-Axis Exactness (`Essence.Verdict`)

Three-valued Kleene judgment (`accept | reject | unknown`) and two-axis exactness
(`declaration` axis vs `body` axis) ensuring that unknown facts never silently collapse
to booleans and declaration-level fidelity never borrows body-level exactness.

- Kleene logic (`not`, `and`, `or`, `implies`, `all`) with full algebraic laws;
- Multi-channel `consensus` (an `unknown` claim does not weaken a decided claim,
  while `accept` vs `reject` conflicts to `unknown`);
- Binding unanimity `agree` (all `accept` → `accept`, all `reject` → `reject`,
  split or empty → `unknown`);
- Two-axis exactness (`ExactnessAxis`, `DowngradeRecord`, `TwoAxisStatus`):
  unrecognized downgrade reasons fail closed onto the `declaration` axis, and
  unqualified `exact` requires both axes to be free of downgrades.
-/

namespace Essence

-- ============================================================================
-- 1. Three-Valued Verdict (Kleene Logic + Consensus + Agreement)
-- ============================================================================

/-- Three-valued kernel judgment: `unknown` never collapses to `false`. -/
inductive Verdict where
  | accept
  | reject
  | unknown
  deriving DecidableEq, Repr

namespace Verdict

def not : Verdict → Verdict
  | .accept  => .reject
  | .reject  => .accept
  | .unknown => .unknown

/-- Kleene conjunction: `reject` dominates, then `unknown`. -/
def and : Verdict → Verdict → Verdict
  | .reject, _       => .reject
  | _, .reject       => .reject
  | .accept, .accept => .accept
  | _, _             => .unknown

/-- Kleene disjunction: `accept` dominates, then `unknown`. -/
def or : Verdict → Verdict → Verdict
  | .accept, _       => .accept
  | _, .accept       => .accept
  | .reject, .reject => .reject
  | _, _             => .unknown

/-- Kleene implication: `not a ∨ b`. -/
def implies (a b : Verdict) : Verdict := or (not a) b

/-- Lift a decided `Bool` into `Verdict`. -/
def ofBool : Bool → Verdict
  | true  => .accept
  | false => .reject

/-- Lift an `Option Bool` (e.g. `ExtOracle` result) into `Verdict`. -/
def ofOptionBool : Option Bool → Verdict
  | some true  => .accept
  | some false => .reject
  | none       => .unknown

/-- Conjunction over a list of verdicts. -/
def all : List Verdict → Verdict
  | []      => .accept
  | v :: vs => and v (all vs)

/-- Multi-channel consensus over independent claims about one fact:
    - `unknown` does not weaken a decided claim;
    - `accept` and `reject` conflict and yield `unknown`;
    - empty claim list yields `unknown`. -/
def consensus (vs : List Verdict) : Verdict :=
  let hasAccept := vs.any (· == .accept)
  let hasReject := vs.any (· == .reject)
  match hasAccept, hasReject with
  | true,  false => .accept
  | false, true  => .reject
  | _,     _     => .unknown

/-- Unanimity over feasible bindings:
    - non-empty and all `accept` → `accept`;
    - non-empty and all `reject` → `reject`;
    - empty, split, or containing `unknown` → `unknown`. -/
def agree : List Verdict → Verdict
  | [] => .unknown
  | v :: vs =>
      if (v :: vs).all (· == .accept) then .accept
      else if (v :: vs).all (· == .reject) then .reject
      else .unknown

-- Algebraic & characterization theorems

theorem not_not (v : Verdict) : not (not v) = v := by
  cases v <;> rfl

theorem and_comm (a b : Verdict) : and a b = and b a := by
  cases a <;> cases b <;> rfl

theorem and_assoc (a b c : Verdict) : and (and a b) c = and a (and b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem or_comm (a b : Verdict) : or a b = or b a := by
  cases a <;> cases b <;> rfl

theorem or_assoc (a b c : Verdict) : or (or a b) c = or a (or b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem and_accept_iff {a b : Verdict} :
    and a b = .accept ↔ a = .accept ∧ b = .accept := by
  cases a <;> cases b <;> simp [and]

theorem and_reject_iff {a b : Verdict} :
    and a b = .reject ↔ a = .reject ∨ b = .reject := by
  cases a <;> cases b <;> simp [and]

theorem or_accept_iff {a b : Verdict} :
    or a b = .accept ↔ a = .accept ∨ b = .accept := by
  cases a <;> cases b <;> simp [or]

theorem or_reject_iff {a b : Verdict} :
    or a b = .reject ↔ a = .reject ∧ b = .reject := by
  cases a <;> cases b <;> simp [or]

theorem implies_accept_iff {a b : Verdict} :
    implies a b = .accept ↔ a = .reject ∨ b = .accept := by
  cases a <;> cases b <;> simp [implies, or, not]

theorem implies_reject_iff {a b : Verdict} :
    implies a b = .reject ↔ a = .accept ∧ b = .reject := by
  cases a <;> cases b <;> simp [implies, or, not]

theorem all_accept_iff (vs : List Verdict) :
    all vs = .accept ↔ ∀ v ∈ vs, v = .accept := by
  induction vs with
  | nil => simp [all]
  | cons v vs ih =>
      simp only [all, and_accept_iff, ih, List.mem_cons, forall_eq_or_imp]

theorem all_reject_iff (vs : List Verdict) :
    all vs = .reject ↔ ∃ v ∈ vs, v = .reject := by
  induction vs with
  | nil => simp [all]
  | cons v vs ih =>
      simp only [all, and_reject_iff, ih, List.mem_cons]
      constructor
      · intro h
        rcases h with rfl | ⟨w, hw, rfl⟩
        · exact ⟨.reject, Or.inl rfl, rfl⟩
        · exact ⟨.reject, Or.inr hw, rfl⟩
      · rintro ⟨w, rfl | hw, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨.reject, hw, rfl⟩

theorem consensus_conflict_unknown {vs : List Verdict}
    (ha : .accept ∈ vs) (hr : .reject ∈ vs) :
    consensus vs = .unknown := by
  have h1 : vs.any (· == .accept) = true := List.any_eq_true.mpr ⟨.accept, ha, rfl⟩
  have h2 : vs.any (· == .reject) = true := List.any_eq_true.mpr ⟨.reject, hr, rfl⟩
  simp [consensus, h1, h2]

theorem agree_accept_iff {vs : List Verdict} :
    agree vs = .accept ↔ vs ≠ [] ∧ ∀ v ∈ vs, v = .accept := by
  cases vs with
  | nil => simp [agree]
  | cons v rest =>
      simp only [agree, ne_eq, reduceCtorEq, not_false_eq_true, true_and]
      split
      · rename_i hall
        simp only [true_iff]
        intro x hx
        exact beq_iff_eq.mp (List.all_eq_true.mp hall x hx)
      · rename_i hnot
        split
        · simp only [reduceCtorEq, false_iff]
          intro hall
          exact hnot (List.all_eq_true.mpr fun x hx => beq_iff_eq.mpr (hall x hx))
        · simp only [reduceCtorEq, false_iff]
          intro hall
          exact hnot (List.all_eq_true.mpr fun x hx => beq_iff_eq.mpr (hall x hx))

theorem agree_reject_iff {vs : List Verdict} :
    agree vs = .reject ↔ vs ≠ [] ∧ ∀ v ∈ vs, v = .reject := by
  cases vs with
  | nil => simp [agree]
  | cons v rest =>
      simp only [agree, ne_eq, reduceCtorEq, not_false_eq_true, true_and]
      split
      · rename_i hallA
        simp only [reduceCtorEq, false_iff]
        intro hallR
        have hvA : v = .accept := beq_iff_eq.mp (List.all_eq_true.mp hallA v (by simp))
        have hvR : v = .reject := hallR v (by simp)
        rw [hvA] at hvR
        cases hvR
      · rename_i hnotA
        split
        · rename_i hallR
          simp only [true_iff]
          intro x hx
          exact beq_iff_eq.mp (List.all_eq_true.mp hallR x hx)
        · rename_i hnotR
          simp only [reduceCtorEq, false_iff]
          intro hallR
          exact hnotR (List.all_eq_true.mpr fun x hx => beq_iff_eq.mpr (hallR x hx))

-- ============================================================================
-- 1b. Two-Sided Three-Valued Refinement Relation (`Refines3`)
-- ============================================================================

/-- **Two-Sided Three-Valued Refinement** between Kleene verdicts:
    `Refines3 lhs rhs` (`rhs` refines `lhs` across all instances `x : α`) holds iff:
    1. Every instance accepted by `rhs` is accepted by `lhs` (`accept(rhs) ⊆ accept(lhs)`), AND
    2. Every instance rejected by `lhs` is rejected by `rhs` (`reject(lhs) ⊆ reject(rhs)`).
    Neither clause is redundant under 3 values: acceptance inclusion alone could let
    `unknown` absorb a definite rejection, and rejection inclusion alone could let
    `unknown` absorb a definite acceptance. -/
def Refines3 {α : Type u} (lhs rhs : α → Verdict) : Prop :=
  (∀ x, rhs x = .accept → lhs x = .accept) ∧
  (∀ x, lhs x = .reject → rhs x = .reject)

theorem Refines3.refl {α : Type u} (p : α → Verdict) : Refines3 p p :=
  ⟨fun _ h => h, fun _ h => h⟩

theorem Refines3.trans {α : Type u} {p q r : α → Verdict}
    (hpq : Refines3 p q) (hqr : Refines3 q r) : Refines3 p r :=
  ⟨fun x h => hpq.1 x (hqr.1 x h),
   fun x h => hqr.2 x (hpq.2 x h)⟩

theorem Refines3.and_mono {α : Type u} {p₁ p₂ q₁ q₂ : α → Verdict}
    (h1 : Refines3 p₁ q₁) (h2 : Refines3 p₂ q₂) :
    Refines3 (fun x => Verdict.and (p₁ x) (p₂ x)) (fun x => Verdict.and (q₁ x) (q₂ x)) := by
  constructor
  · intro x h
    rw [and_accept_iff] at h ⊢
    exact ⟨h1.1 x h.1, h2.1 x h.2⟩
  · intro x h
    rw [and_reject_iff] at h ⊢
    exact h.elim (fun h1r => Or.inl (h1.2 x h1r)) (fun h2r => Or.inr (h2.2 x h2r))

/-- A definite `accept` on `rhs` can NEVER refine a definite `reject` on `lhs`. -/
theorem Refines3.no_accept_of_reject {α : Type u} {lhs rhs : α → Verdict}
    (href : Refines3 lhs rhs) {x : α} (hrej : lhs x = .reject) :
    rhs x ≠ .accept := by
  have hr := href.2 x hrej
  rw [hr]; decide

/-- `unknown` on `rhs` can NEVER absorb a definite `reject` on `lhs`. -/
theorem Refines3.no_unknown_of_reject {α : Type u} {lhs rhs : α → Verdict}
    (href : Refines3 lhs rhs) {x : α} (hrej : lhs x = .reject) :
    rhs x ≠ .unknown := by
  have hr := href.2 x hrej
  rw [hr]; decide

end Verdict

-- ============================================================================
-- 2. Two-Axis Exactness (Declaration Axis vs Body Axis, Fail-Closed)
-- ============================================================================

/-- Exactness splits into two non-borrowing axes:
    - `declaration`: whether declaration structure (identity, slots, traits, interfaces,
      hook existence, source inventory) was captured without loss;
    - `body`: whether C++ verifier/folder/canonicalizer/predicate/interface bodies
      behind declared names are modeled. -/
inductive ExactnessAxis where
  | declaration
  | body
  deriving DecidableEq, Repr

/-- Known downgrade reason tags; unrecognized reasons fail closed onto `.declaration`.
    Single authoritative classifier for both ODS and IR import auditing. -/
def classifyDowngradeAxis (reasonKind : String) : ExactnessAxis :=
  match reasonKind with
  | "opaque_cpred"
  | "opaque_verifier_body"
  | "opaque_folder_body"
  | "opaque_canonicalizer_body"
  | "opaque_interface_body"
  | "opaque_native_trait_contract"
  | "opaque_affine_attr"
  | "ods.type"
  | "ods.attr"
  | "ods.property"
  | "ods.cpp_verifier"
  | "ods.cpp_region_verifier"
  | "ods.interface_verifier"
  | "ods.trait"
  | "ods.pred" => .body
  | _ => .declaration

/-- Single recorded downgrade event with its classified axis and source detail. -/
structure DowngradeEvent where
  kind   : String
  detail : String
  deriving DecidableEq, Repr

/-- Derived overall import fidelity tier. -/
inductive FidelityTier where
  | exact
  | opaqueBoundary
  | fallback
  deriving DecidableEq, Repr

/-- Two-axis exactness status: `exact` requires BOTH `declarationExact` and `bodyModeled`. -/
structure TwoAxisStatus where
  events            : List DowngradeEvent
  hasFallback       : Bool := false
  unaccountedCount  : Nat  := 0
  deriving DecidableEq, Repr

namespace TwoAxisStatus

def declarationReasons (s : TwoAxisStatus) : List DowngradeEvent :=
  s.events.filter (fun e => classifyDowngradeAxis e.kind == .declaration)

def bodyReasons (s : TwoAxisStatus) : List DowngradeEvent :=
  s.events.filter (fun e => classifyDowngradeAxis e.kind == .body)

def declarationExact (s : TwoAxisStatus) : Bool :=
  !s.hasFallback && s.unaccountedCount == 0 && s.declarationReasons.isEmpty

def bodyModeled (s : TwoAxisStatus) : Bool :=
  s.bodyReasons.isEmpty

def overallTier (s : TwoAxisStatus) : FidelityTier :=
  if s.hasFallback || s.unaccountedCount > 0 then .fallback
  else if !s.declarationReasons.isEmpty || !s.bodyReasons.isEmpty then .opaqueBoundary
  else .exact

/-- Unrecognized downgrade reasons ALWAYS fail closed onto the `declaration` axis
    and prevent `declarationExact = true`. -/
theorem unknown_reason_fails_closed_on_declaration (s : TwoAxisStatus) (e : DowngradeEvent)
    (hmem : e ∈ s.events) (hdecl : classifyDowngradeAxis e.kind = .declaration) :
    s.declarationExact = false := by
  have hmemD : e ∈ s.declarationReasons := by
    simp [declarationReasons, hmem, hdecl]
  have hne : s.declarationReasons.isEmpty = false := by
    cases hd : s.declarationReasons with
    | nil => rw [hd] at hmemD; cases hmemD
    | cons _ _ => rfl
  simp [declarationExact, hne]

/-- Unqualified `exact` holds if and only if BOTH axes are exact (zero borrowing across axes). -/
theorem overallTier_exact_iff (s : TwoAxisStatus) :
    s.overallTier = .exact ↔ s.declarationExact = true ∧ s.bodyModeled = true := by
  unfold overallTier declarationExact bodyModeled
  cases hfb : s.hasFallback <;> cases huc : s.unaccountedCount <;>
    cases hd : s.declarationReasons.isEmpty <;> cases hb : s.bodyReasons.isEmpty <;>
    simp

end TwoAxisStatus

#print axioms Verdict.and_comm
#print axioms Verdict.and_assoc
#print axioms Verdict.all_accept_iff
#print axioms Verdict.all_reject_iff
#print axioms Verdict.consensus_conflict_unknown
#print axioms Verdict.agree_accept_iff
#print axioms Verdict.agree_reject_iff
#print axioms Verdict.Refines3.refl
#print axioms Verdict.Refines3.trans
#print axioms Verdict.Refines3.and_mono
#print axioms Verdict.Refines3.no_accept_of_reject
#print axioms Verdict.Refines3.no_unknown_of_reject
#print axioms TwoAxisStatus.unknown_reason_fails_closed_on_declaration
#print axioms TwoAxisStatus.overallTier_exact_iff

end Essence
