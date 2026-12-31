import Essence.Unify.Propagate
import Essence.Constraints.Groups

/-!
# MLIR Essence — Difference-Logic Closure & Exact Elimination (`Unify/DiffLogic.lean`)

`IntVar` difference-constraint closure (`closeDiffEdges`), negative-cycle / core contradiction
detection (`hasNegCycle_unsat`, `checkCoreContradiction_sound`), and exact internal variable
elimination (`pickTermElim?`, `pickRangeElim?`, `pickIntElim?`, `elimLoop_extEquiv`).
-/

namespace Essence

-- ============================================================================
-- 5. Difference-Constraint Closure (`IntVar`) & Sound Contradiction Checker
-- ============================================================================

def zeroNode : VarId := "$0"

/-- Weighted difference edge `(u, v, w)` denoting `val(u) - val(v) ≤ w`,
    where `val("$0") = 0` and `val(x) = ρ.iVal x` for `x ≠ "$0"`. -/
abbrev DiffEdge := VarId × VarId × Int

def evalDiffNode (ρ : Env) (v : VarId) : Int :=
  if v == zeroNode then 0 else ρ.iVal v

def diffEdgeHolds (ρ : Env) (e : DiffEdge) : Prop :=
  evalDiffNode ρ e.1 - evalDiffNode ρ e.2.1 ≤ e.2.2

/-- Extract sound difference edges from `Constraint.intRel` constraints. -/
def extractDiffEdgesOne : Constraint → List DiffEdge
  | .intRel cmp (.var u) (.var v) =>
      if u == zeroNode || v == zeroNode then []
      else
        match cmp with
        | .lt => [(u, v, -1)]
        | .le => [(u, v, 0)]
        | .eq => [(u, v, 0), (v, u, 0)]
        | .ne => []
  | .intRel cmp (.var u) (.const k) =>
      if u == zeroNode then []
      else
        match cmp with
        | .lt => [(u, zeroNode, k - 1)]
        | .le => [(u, zeroNode, k)]
        | .eq => [(u, zeroNode, k), (zeroNode, u, -k)]
        | .ne => []
  | .intRel cmp (.const k) (.var u) =>
      if u == zeroNode then []
      else
        match cmp with
        | .lt => [(zeroNode, u, -(k + 1))]
        | .le => [(zeroNode, u, -k)]
        | .eq => [(u, zeroNode, k), (zeroNode, u, -k)]
        | .ne => []
  | _ => []

def extractDiffEdges (cs : List Constraint) : List DiffEdge :=
  cs.foldr (fun c acc => extractDiffEdgesOne c ++ acc) []

theorem extractDiffEdgesOne_sound (ρ : Env) (c : Constraint) (hsat : satConstraint ρ c) :
    ∀ e ∈ extractDiffEdgesOne c, diffEdgeHolds ρ e := by
  intro e he
  cases c with
  | intRel cmp a b =>
      cases a with
      | const k =>
          cases b with
          | var u =>
              simp only [extractDiffEdgesOne] at he
              by_cases hz : u == zeroNode
              · simp [hz] at he
              · simp only [hz, Bool.false_eq_true, ↓reduceIte] at he
                simp only [satConstraint, IntExpr.eval] at hsat
                cases cmp <;> simp [IntCmp.eval] at hsat he
                · rcases he with rfl | rfl <;>
                  simp [diffEdgeHolds, evalDiffNode, hz] <;> omega
                · subst he; simp [diffEdgeHolds, evalDiffNode, hz]; omega
                · subst he; simp [diffEdgeHolds, evalDiffNode, hz]; omega
          | _ => simp [extractDiffEdgesOne] at he
      | var u =>
          cases b with
          | const k =>
              simp only [extractDiffEdgesOne] at he
              by_cases hz : u == zeroNode
              · simp [hz] at he
              · simp only [hz, Bool.false_eq_true, ↓reduceIte] at he
                simp only [satConstraint, IntExpr.eval] at hsat
                cases cmp <;> simp [IntCmp.eval] at hsat he
                · rcases he with rfl | rfl <;>
                  simp [diffEdgeHolds, evalDiffNode, hz] <;> omega
                · subst he; simp [diffEdgeHolds, evalDiffNode, hz]; omega
                · subst he; simp [diffEdgeHolds, evalDiffNode, hz]; omega
          | var v =>
              simp only [extractDiffEdgesOne] at he
              by_cases hz : u == zeroNode || v == zeroNode
              · simp [hz] at he
              · simp only [hz, Bool.false_eq_true, ↓reduceIte] at he
                simp only [Bool.or_eq_true, not_or] at hz
                have hu : (u == zeroNode) = false := Bool.eq_false_iff.mpr hz.1
                have hv : (v == zeroNode) = false := Bool.eq_false_iff.mpr hz.2
                simp only [satConstraint, IntExpr.eval] at hsat
                cases cmp <;> simp [IntCmp.eval] at hsat he
                · rcases he with rfl | rfl <;>
                  simp [diffEdgeHolds, evalDiffNode, hu, hv] <;> omega
                · subst he; simp [diffEdgeHolds, evalDiffNode, hu, hv]; omega
                · subst he; simp [diffEdgeHolds, evalDiffNode, hu, hv]; omega
          | _ => simp [extractDiffEdgesOne] at he
      | _ => simp [extractDiffEdgesOne] at he
  | _ => simp [extractDiffEdgesOne] at he

theorem extractDiffEdges_sound (ρ : Env) (cs : List Constraint) (hsat : satCore ρ cs) :
    ∀ e ∈ extractDiffEdges cs, diffEdgeHolds ρ e := by
  intro e he
  obtain ⟨c, hc, hme⟩ := (foldr_append_mem extractDiffEdgesOne cs e).mp he
  exact extractDiffEdgesOne_sound ρ c (hsat c hc) e hme

def tightenEdge (u v : VarId) (w : Int) : List DiffEdge → List DiffEdge
  | [] => [(u, v, w)]
  | (u', v', w') :: rest =>
      if u' == u && v' == v then
        (u', v', min w w') :: rest
      else
        (u', v', w') :: tightenEdge u v w rest

theorem tightenEdge_sound (ρ : Env) (u v : VarId) (w : Int) (es : List DiffEdge)
    (hw : diffEdgeHolds ρ (u, v, w)) (hes : ∀ e ∈ es, diffEdgeHolds ρ e) :
    ∀ e ∈ tightenEdge u v w es, diffEdgeHolds ρ e := by
  induction es with
  | nil =>
      intro e he; simp only [tightenEdge, List.mem_singleton] at he; subst he; exact hw
  | cons hd tl ih =>
      rcases hd with ⟨u', v', w'⟩
      intro e he
      simp only [tightenEdge] at he
      by_cases hcond : u' == u && v' == v
      · simp only [hcond, ↓reduceIte, List.mem_cons] at he
        simp only [Bool.and_eq_true, _root_.beq_iff_eq] at hcond
        rcases hcond with ⟨rfl, rfl⟩
        cases he with
        | inl heq =>
            subst heq
            have hhd := hes (u', v', w') (by simp)
            simp only [diffEdgeHolds] at hw hhd ⊢
            exact Int.le_min.mpr ⟨hw, hhd⟩
        | inr htl => exact hes e (by simp [htl])
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at he
        cases he with
        | inl heq => subst heq; exact hes _ (by simp)
        | inr htl => exact ih (fun x hx => hes x (by simp [hx])) e htl

def relaxEdgesOnce (es : List DiffEdge) : List DiffEdge :=
  es.foldl (fun acc (u, k, w1) =>
    es.foldl (fun acc2 (k2, v, w2) =>
      if k == k2 then tightenEdge u v (w1 + w2) acc2 else acc2) acc) es

theorem relaxEdgesOnce_sound (ρ : Env) (es : List DiffEdge)
    (hes : ∀ e ∈ es, diffEdgeHolds ρ e) :
    ∀ e ∈ relaxEdgesOnce es, diffEdgeHolds ρ e := by
  have hinner : ∀ (u k : VarId) (w1 : Int), diffEdgeHolds ρ (u, k, w1) →
      ∀ (ys acc : List DiffEdge),
        (∀ y ∈ ys, diffEdgeHolds ρ y) →
        (∀ x ∈ acc, diffEdgeHolds ρ x) →
        ∀ e ∈ ys.foldl (fun acc2 (k2, v, w2) =>
          if k == k2 then tightenEdge u v (w1 + w2) acc2 else acc2) acc,
          diffEdgeHolds ρ e := by
    intro u k w1 hw1 ys
    induction ys with
    | nil => intro acc _ hacc e he; exact hacc e he
    | cons y rest ih =>
        rcases y with ⟨k2, v, w2⟩
        intro acc hys hacc e he
        apply ih _ (fun z hz => hys z (by simp [hz])) _ e he
        by_cases hk : k == k2
        · simp only [hk, ↓reduceIte]
          have hkeq : k = k2 := _root_.beq_iff_eq.mp hk; subst hkeq
          have hw2 := hys (k, v, w2) (by simp)
          apply tightenEdge_sound ρ u v (w1 + w2) acc _ hacc
          simp only [diffEdgeHolds] at hw1 hw2 ⊢; omega
        · simp only [hk, Bool.false_eq_true, ↓reduceIte]; exact hacc
  have houter : ∀ (xs acc : List DiffEdge),
      (∀ x ∈ xs, diffEdgeHolds ρ x) →
      (∀ y ∈ acc, diffEdgeHolds ρ y) →
      ∀ e ∈ xs.foldl (fun acc (u, k, w1) =>
        es.foldl (fun acc2 (k2, v, w2) =>
          if k == k2 then tightenEdge u v (w1 + w2) acc2 else acc2) acc) acc,
        diffEdgeHolds ρ e := by
    intro xs
    induction xs with
    | nil => intro acc _ hacc e he; exact hacc e he
    | cons x rest ih =>
        rcases x with ⟨u, k, w1⟩
        intro acc hxs hacc e he
        apply ih _ (fun z hz => hxs z (by simp [hz])) _ e he
        exact hinner u k w1 (hxs (u, k, w1) (by simp)) es acc hes hacc
  exact houter es es hes hes

def closeDiffEdges (edges : List DiffEdge) : List DiffEdge :=
  let init := edges.foldl (fun acc (u, v, w) => tightenEdge u v w acc) []
  let rec loop : Nat → List DiffEdge → List DiffEdge
    | 0, cur => cur
    | k + 1, cur =>
        let nxt := relaxEdgesOnce cur
        if nxt == cur then cur else loop k nxt
  loop (init.length + 1) init

theorem closeDiffEdges_sound (ρ : Env) (edges : List DiffEdge)
    (hes : ∀ e ∈ edges, diffEdgeHolds ρ e) :
    ∀ e ∈ closeDiffEdges edges, diffEdgeHolds ρ e := by
  have hinit : ∀ (xs acc : List DiffEdge),
      (∀ x ∈ xs, diffEdgeHolds ρ x) →
      (∀ y ∈ acc, diffEdgeHolds ρ y) →
      ∀ e ∈ xs.foldl (fun acc (u, v, w) => tightenEdge u v w acc) acc,
        diffEdgeHolds ρ e := by
    intro xs
    induction xs with
    | nil => intro acc _ hacc e he; exact hacc e he
    | cons x rest ih =>
        rcases x with ⟨u, v, w⟩
        intro acc hxs hacc e he
        apply ih _ (fun z hz => hxs z (by simp [hz])) _ e he
        exact tightenEdge_sound ρ u v w acc (hxs (u, v, w) (by simp)) hacc
  have hloop : ∀ (k : Nat) (cur : List DiffEdge),
      (∀ x ∈ cur, diffEdgeHolds ρ x) →
      ∀ e ∈ closeDiffEdges.loop k cur, diffEdgeHolds ρ e := by
    intro k
    induction k with
    | zero => intro cur hcur e he; exact hcur e he
    | succ n ih =>
        intro cur hcur e he
        simp only [closeDiffEdges.loop] at he
        split at he
        · exact hcur e he
        · exact ih (relaxEdgesOnce cur) (relaxEdgesOnce_sound ρ cur hcur) e he
  exact hloop _ _ (hinit edges [] hes (fun _ h => by cases h))

def hasNegCycle (es : List DiffEdge) : Bool :=
  es.any fun (u, v, w) => u == v && w < 0

theorem hasNegCycle_unsat (ρ : Env) (es : List DiffEdge)
    (hes : ∀ e ∈ es, diffEdgeHolds ρ e) (hneg : hasNegCycle es = true) : False := by
  simp only [hasNegCycle, List.any_eq_true, Bool.and_eq_true, _root_.beq_iff_eq, decide_eq_true_eq] at hneg
  rcases hneg with ⟨⟨u, v, w⟩, hmem, huv, hlt⟩
  dsimp only at huv hlt
  subst huv
  have hh := hes (u, u, w) hmem
  simp only [diffEdgeHolds] at hh
  omega

/-- A coefficient supplies a candidate modulus. Even non-affine subterms
    disappear when multiplied by a known multiple of that modulus. -/
private def scales : IntExpr → List Int
  | .mul (.const k) _ | .mul _ (.const k) => [k]
  | .add a b | .sub a b => scales a ++ scales b
  | _ => []

private def residue (m : Int) : IntExpr → Option Int
  | .const k => some (k % m)
  | .add a b => do return ((← residue m a) + (← residue m b)) % m
  | .sub a b => do return ((← residue m a) - (← residue m b)) % m
  | .mul a b => if residue m a == some 0 || residue m b == some 0 then some 0 else none
  | _ => none

private theorem residue_sound (m : Int) (ρ : VarId → Int) (e : IntExpr) (r : Int)
    (h : residue m e = some r) : e.eval ρ % m = r := by
  induction e generalizing r with
  | const k => simpa [residue, IntExpr.eval] using h
  | add a b ha hb | sub a b ha hb =>
    cases h₁ : residue m a <;> cases h₂ : residue m b <;> simp [residue, h₁, h₂] at h
    subst r
    simp only [IntExpr.eval]
    first | rw [Int.add_emod, ha _ h₁, hb _ h₂] | rw [Int.sub_emod, ha _ h₁, hb _ h₂]
  | mul a b ha hb =>
    simp [residue] at h
    obtain ⟨h, rfl⟩ := h
    rw [IntExpr.eval, Int.mul_emod]
    rcases h with h | h
    · simp [ha _ h]
    · simp [hb _ h]
  | _ => simp [residue] at h

def incompatibleResidues : Constraint → Bool
  | .intRel .eq a b => (scales a ++ scales b).any fun m =>
      match residue m a, residue m b with
      | some x, some y => x != y
      | _, _ => false
  | _ => false

theorem incompatibleResidues_sound (ρ : Env) (c : Constraint) (h : satConstraint ρ c) :
    incompatibleResidues c = false := by
  cases c with
  | intRel cmp a b =>
    cases cmp <;> try rfl
    change a.eval ρ.iVal = b.eval ρ.iVal at h
    simp only [incompatibleResidues, List.any_eq_false]
    intro m _
    cases hx : residue m a <;> cases hy : residue m b <;> simp
    rw [← residue_sound m ρ.iVal a _ hx, ← residue_sound m ρ.iVal b _ hy, h]
  | _ => rfl

/-- Sound core contradiction checker across all 3 constraint sorts. -/
def checkCoreContradiction (cs : List Constraint) (closedDiff : List DiffEdge) : Bool :=
  let emptyAny := cs.any fun c =>
    match c with
    | .termSat _ (.anyOf []) => true
    | _ => false
  let badInt := cs.any fun c =>
    match c with
    | .intRel cmp (.const k₁) (.const k₂) => !cmp.evalBool k₁ k₂
    | _ => false
  let badRangeLen := cs.any fun c1 =>
    match c1 with
    | .rangeLenEq r1 (.const k1) =>
        decide (k1 < 0) ||
        cs.any fun c2 =>
          match c2 with
          | .rangeLenEq r2 (.const k2) => r1 == r2 && k1 != k2
          | .rangeAt r2 (.const i2) _  => r1 == r2 && (decide (i2 < 0) || decide (i2 ≥ k1))
          | _ => false
    | _ => false
  cs.any (conflictsWithGroups cs) || cs.any incompatibleResidues ||
    (emptyAny || badInt || badRangeLen || hasNegCycle closedDiff)

theorem checkCoreContradiction_sound (ρ : Env) (cs : List Constraint)
    (hsat : satCore ρ cs) :
    checkCoreContradiction cs (closeDiffEdges (extractDiffEdges cs)) = false := by
  cases h : checkCoreContradiction cs (closeDiffEdges (extractDiffEdges cs)) with
  | false => rfl
  | true =>
      exfalso
      simp only [checkCoreContradiction, Bool.or_eq_true] at h
      rcases h with (hg | h) | (((h1 | h2) | h3) | h4)
      · obtain ⟨c, hc, bad⟩ := List.any_eq_true.mp hg
        rw [conflictsWithGroups_sound ρ cs hsat c hc] at bad
        contradiction
      · obtain ⟨c, hc, hbad⟩ := List.any_eq_true.mp h
        rw [incompatibleResidues_sound ρ c (hsat _ hc)] at hbad
        contradiction
      · simp only [List.any_eq_true] at h1
        rcases h1 with ⟨c, hc, hcb⟩
        cases c with
        | termSat v tc =>
            cases tc with
            | anyOf ds =>
                cases ds with
                | nil =>
                    have hs := hsat _ hc
                    simp only [satConstraint, satTermC, satTermCAny] at hs
                | cons _ _ => simp at hcb
            | _ => simp at hcb
        | _ => simp at hcb
      · simp only [List.any_eq_true] at h2
        rcases h2 with ⟨c, hc, hcb⟩
        cases c with
        | intRel cmp a b =>
            cases a <;> cases b <;> simp at hcb
            rename_i k1 k2
            have hs := hsat _ hc
            simp only [satConstraint, IntExpr.eval] at hs
            have ht := (IntCmp.evalBool_iff cmp k1 k2).mpr hs
            rw [ht] at hcb; cases hcb
        | _ => simp at hcb
      · simp only [List.any_eq_true] at h3
        rcases h3 with ⟨c1, hc1, h1b⟩
        cases c1 with
        | rangeLenEq r1 le1 =>
            cases le1 with
            | const k1 =>
                simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at h1b
                have hs1 := hsat _ hc1
                simp only [satConstraint, IntExpr.eval] at hs1
                rcases h1b with hneg | ⟨c2, hc2, h2b⟩
                · omega
                · cases c2 with
                  | rangeLenEq r2 le2 =>
                      cases le2 with
                      | const k2 =>
                          simp only [Bool.and_eq_true, _root_.beq_iff_eq, bne_iff_ne] at h2b
                          rcases h2b with ⟨rfl, hne⟩
                          have hs2 := hsat _ hc2
                          simp only [satConstraint, IntExpr.eval] at hs2
                          exact hne (hs1.symm.trans hs2)
                      | _ => simp at h2b
                  | rangeAt r2 idx2 v2 =>
                      cases idx2 with
                      | const i2 =>
                          simp only [Bool.and_eq_true, _root_.beq_iff_eq, Bool.or_eq_true,
                            decide_eq_true_eq] at h2b
                          rcases h2b with ⟨rfl, hlt | hge⟩
                          · have hs2 := hsat _ hc2
                            simp only [satConstraint, IntExpr.eval] at hs2
                            omega
                          · have hs2 := hsat _ hc2
                            simp only [satConstraint, IntExpr.eval] at hs2
                            rcases hs2 with ⟨hi0, hget⟩
                            have hltlen : i2.toNat < (ρ.rVal r1).length := by
                              cases hopt : (ρ.rVal r1)[i2.toNat]? with
                              | none => rw [hopt] at hget; cases hget
                              | some _ => exact (List.getElem?_eq_some_iff.mp hopt).1
                            omega
                      | _ => simp at h2b
                  | _ => simp at h2b
            | _ => simp at h1b
        | _ => simp at h1b
      · exact hasNegCycle_unsat ρ _ (closeDiffEdges_sound ρ _ (extractDiffEdges_sound ρ cs hsat)) h4

-- ============================================================================
-- 6. Internal Equality Elimination Passes & Canonical Fixed-Point Loop
-- ============================================================================

def pickTermElim? (ext : ExtVars) (cs : List Constraint) : Option (VarId × VarId) :=
  cs.findSome? fun c =>
    match c with
    | .termEq v₁ v₂ =>
        if v₁ == v₂ then none
        else
          let ext1 := ext.tVars.contains v₁
          let ext2 := ext.tVars.contains v₂
          if !ext1 && ext2 then some (v₁, v₂)
          else if ext1 && !ext2 then some (v₂, v₁)
          else if !ext1 && !ext2 then some (v₁, v₂)
          else none
    | _ => none

def pickRangeElim? (ext : ExtVars) (cs : List Constraint) : Option (VarId × VarId) :=
  cs.findSome? fun c =>
    match c with
    | .rangeEq r₁ r₂ =>
        if r₁ == r₂ then none
        else
          let ext1 := ext.rVars.contains r₁
          let ext2 := ext.rVars.contains r₂
          if !ext1 && ext2 then some (r₁, r₂)
          else if ext1 && !ext2 then some (r₂, r₁)
          else if !ext1 && !ext2 then some (r₁, r₂)
          else none
    | _ => none

def pickIntElim? (ext : ExtVars) (cs : List Constraint) : Option (VarId × IntExpr × Bool) :=
  cs.findSome? fun c =>
    match c with
    | .intRel .eq (.var v) (.var u) =>
        if v == u then none
        else
          let extv := ext.iVars.contains v
          let extu := ext.iVars.contains u
          if !extv && extu then some (v, .var u, true)
          else if extv && !extu then some (u, .var v, false)
          else if !extv && !extu then some (v, .var u, true)
          else none
    | .intRel .eq (.var v) repl =>
        if !ext.iVars.contains v && !repl.vars.contains v then some (v, repl, true)
        else none
    | .intRel .eq repl (.var v) =>
        if !ext.iVars.contains v && !repl.vars.contains v then some (v, repl, false)
        else none
    | _ => none

theorem pickTermElim_sound (ext : ExtVars) (Φ : Formula) (src dst : VarId)
    (h : pickTermElim? ext Φ.core = some (src, dst)) :
    Formula.ExtEquiv ext Φ (Φ.substT src dst) := by
  simp only [pickTermElim?, List.findSome?_eq_some_iff] at h
  rcases h with ⟨l1, c, l2, hsplit, hsome, _⟩
  have hmem : c ∈ Φ.core := by rw [hsplit]; simp
  cases c with
  | termEq v₁ v₂ =>
      simp only at hsome
      by_cases heq : v₁ == v₂
      · simp [heq] at hsome
      · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hsome
        cases e1 : ext.tVars.contains v₁ <;> cases e2 : ext.tVars.contains v₂
        · simp only [e1, e2, Bool.not_false, Bool.and_false, Bool.false_and, Bool.and_self,
            Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsome
          rcases hsome with ⟨rfl, rfl⟩
          have hnm : v₁ ∉ ext.tVars := fun hm => by
            have := List.contains_iff_mem.mpr hm; rw [this] at e1; cases e1
          exact Formula.ExtEquiv.elimTermEq hmem hnm
        · simp only [e1, e2, Bool.not_false, Bool.and_self, ↓reduceIte, Option.some.injEq,
            Prod.mk.injEq] at hsome
          rcases hsome with ⟨rfl, rfl⟩
          have hnm : v₁ ∉ ext.tVars := fun hm => by
            have := List.contains_iff_mem.mpr hm; rw [this] at e1; cases e1
          exact Formula.ExtEquiv.elimTermEq hmem hnm
        · simp only [e1, e2, Bool.not_true, Bool.not_false, Bool.and_self,
            Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsome
          rcases hsome with ⟨rfl, rfl⟩
          have hnm : v₂ ∉ ext.tVars := fun hm => by
            have := List.contains_iff_mem.mpr hm; rw [this] at e2; cases e2
          have hswap : Formula.ExtEquiv ext Φ ⟨Constraint.termEq v₂ v₁ :: Φ.core, Φ.opaques⟩ := by
            refine Formula.ExtEquiv.of_satCore_iff ?_ rfl
            intro ρ
            simp only [satCore, List.mem_cons, forall_eq_or_imp, satConstraint]
            exact ⟨fun hs => ⟨(hs _ hmem).symm, hs⟩, And.right⟩
          have helim := Formula.ExtEquiv.elimTermEq
            (Φ := ⟨Constraint.termEq v₂ v₁ :: Φ.core, Φ.opaques⟩)
            (src := v₂) (dst := v₁) (by simp) hnm
          have hdrop : Formula.ExtEquiv ext
              (Formula.substT v₂ v₁ ⟨Constraint.termEq v₂ v₁ :: Φ.core, Φ.opaques⟩)
              (Φ.substT v₂ v₁) := by
            refine Formula.ExtEquiv.of_satCore_iff ?_ rfl
            intro ρ
            simp only [Formula.substT, List.map_cons, Constraint.substT, beq_self_eq_true,
              ↓reduceIte, satCore, List.mem_cons, forall_eq_or_imp, satConstraint]
            by_cases hd : v₁ == v₂ <;> simp [hd]
          exact hswap.trans (helim.trans hdrop)
        · simp only [e1, e2, Bool.not_true, Bool.false_and, Bool.and_false, Bool.false_eq_true,
            ↓reduceIte] at hsome
          cases hsome
  | _ => simp at hsome

theorem pickRangeElim_sound (ext : ExtVars) (Φ : Formula) (src dst : VarId)
    (h : pickRangeElim? ext Φ.core = some (src, dst)) :
    Formula.ExtEquiv ext Φ (Φ.substR src dst) := by
  simp only [pickRangeElim?, List.findSome?_eq_some_iff] at h
  rcases h with ⟨l1, c, l2, hsplit, hsome, _⟩
  have hmem : c ∈ Φ.core := by rw [hsplit]; simp
  cases c with
  | rangeEq r₁ r₂ =>
      simp only at hsome
      by_cases heq : r₁ == r₂
      · simp [heq] at hsome
      · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hsome
        cases e1 : ext.rVars.contains r₁ <;> cases e2 : ext.rVars.contains r₂
        · simp only [e1, e2, Bool.not_false, Bool.and_false, Bool.false_and, Bool.and_self,
            Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsome
          rcases hsome with ⟨rfl, rfl⟩
          have hnm : r₁ ∉ ext.rVars := fun hm => by
            have := List.contains_iff_mem.mpr hm; rw [this] at e1; cases e1
          exact Formula.ExtEquiv.elimRangeEq hmem hnm
        · simp only [e1, e2, Bool.not_false, Bool.and_self, ↓reduceIte, Option.some.injEq,
            Prod.mk.injEq] at hsome
          rcases hsome with ⟨rfl, rfl⟩
          have hnm : r₁ ∉ ext.rVars := fun hm => by
            have := List.contains_iff_mem.mpr hm; rw [this] at e1; cases e1
          exact Formula.ExtEquiv.elimRangeEq hmem hnm
        · simp only [e1, e2, Bool.not_true, Bool.not_false, Bool.and_self,
            Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsome
          rcases hsome with ⟨rfl, rfl⟩
          have hnm : r₂ ∉ ext.rVars := fun hm => by
            have := List.contains_iff_mem.mpr hm; rw [this] at e2; cases e2
          have hswap : Formula.ExtEquiv ext Φ ⟨Constraint.rangeEq r₂ r₁ :: Φ.core, Φ.opaques⟩ := by
            refine Formula.ExtEquiv.of_satCore_iff ?_ rfl
            intro ρ
            simp only [satCore, List.mem_cons, forall_eq_or_imp, satConstraint]
            exact ⟨fun hs => ⟨(hs _ hmem).symm, hs⟩, And.right⟩
          have helim := Formula.ExtEquiv.elimRangeEq
            (Φ := ⟨Constraint.rangeEq r₂ r₁ :: Φ.core, Φ.opaques⟩)
            (src := r₂) (dst := r₁) (by simp) hnm
          have hdrop : Formula.ExtEquiv ext
              (Formula.substR r₂ r₁ ⟨Constraint.rangeEq r₂ r₁ :: Φ.core, Φ.opaques⟩)
              (Φ.substR r₂ r₁) := by
            refine Formula.ExtEquiv.of_satCore_iff ?_ rfl
            intro ρ
            simp only [Formula.substR, List.map_cons, Constraint.substR, beq_self_eq_true,
              ↓reduceIte, satCore, List.mem_cons, forall_eq_or_imp, satConstraint]
            by_cases hd : r₁ == r₂ <;> simp [hd]
          exact hswap.trans (helim.trans hdrop)
        · simp only [e1, e2, Bool.not_true, Bool.false_and, Bool.and_false, Bool.false_eq_true,
            ↓reduceIte] at hsome
          cases hsome
  | _ => simp at hsome

theorem pickIntElim_sound (ext : ExtVars) (Φ : Formula) (src : VarId) (repl : IntExpr) (isLeft : Bool)
    (h : pickIntElim? ext Φ.core = some (src, repl, isLeft)) :
    Formula.ExtEquiv ext Φ (Φ.substI src repl) := by
  simp only [pickIntElim?, List.findSome?_eq_some_iff] at h
  rcases h with ⟨l1, c, l2, hsplit, hsome, _⟩
  have hmem : c ∈ Φ.core := by rw [hsplit]; simp
  cases c with
  | intRel cmp a b =>
      cases cmp with
      | ne | lt | le => simp at hsome
      | eq =>
          cases a with
          | var v =>
              cases b with
              | var u =>
                  simp only at hsome
                  by_cases heq : v == u
                  · simp [heq] at hsome
                  · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hsome
                    cases e1 : ext.iVars.contains v <;> cases e2 : ext.iVars.contains u
                    · simp only [e1, e2, Bool.not_false, Bool.and_false, Bool.false_and, Bool.and_self,
                        Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsome
                      rcases hsome with ⟨rfl, rfl, _⟩
                      have hnm : v ∉ ext.iVars := fun hm => by
                        have := List.contains_iff_mem.mpr hm; rw [this] at e1; cases e1
                      exact Formula.ExtEquiv.elimIntEq hmem hnm
                    · simp only [e1, e2, Bool.not_false, Bool.and_self, ↓reduceIte, Option.some.injEq,
                        Prod.mk.injEq] at hsome
                      rcases hsome with ⟨rfl, rfl, _⟩
                      have hnm : v ∉ ext.iVars := fun hm => by
                        have := List.contains_iff_mem.mpr hm; rw [this] at e1; cases e1
                      exact Formula.ExtEquiv.elimIntEq hmem hnm
                    · simp only [e1, e2, Bool.not_true, Bool.not_false, Bool.and_self,
                        Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsome
                      rcases hsome with ⟨rfl, rfl, _⟩
                      have hnm : u ∉ ext.iVars := fun hm => by
                        have := List.contains_iff_mem.mpr hm; rw [this] at e2; cases e2
                      exact Formula.ExtEquiv.elimIntEqRight hmem hnm
                    · simp only [e1, e2, Bool.not_true, Bool.false_and, Bool.and_false,
                        Bool.false_eq_true, ↓reduceIte] at hsome
                      cases hsome
              | _ =>
                  simp only at hsome
                  split at hsome
                  · rename_i hcond
                    simp only [Option.some.injEq, Prod.mk.injEq] at hsome
                    rcases hsome with ⟨rfl, rfl, _⟩
                    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
                    have hnm : v ∉ ext.iVars := fun hm => by
                      have := List.contains_iff_mem.mpr hm; rw [this] at hcond; cases hcond.1
                    exact Formula.ExtEquiv.elimIntEq hmem hnm
                  · cases hsome
          | _ =>
              cases b with
              | var v =>
                  simp only at hsome
                  split at hsome
                  · rename_i hcond
                    simp only [Option.some.injEq, Prod.mk.injEq] at hsome
                    rcases hsome with ⟨rfl, rfl, _⟩
                    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
                    have hnm : v ∉ ext.iVars := fun hm => by
                      have := List.contains_iff_mem.mpr hm; rw [this] at hcond; cases hcond.1
                    exact Formula.ExtEquiv.elimIntEqRight hmem hnm
                  · cases hsome
              | _ => simp at hsome
  | _ => simp at hsome

def elimLoop (ext : ExtVars) : Nat → Formula → Formula
  | 0, Φ => Φ
  | k + 1, Φ =>
      let Φ0 : Formula := ⟨unpackCore Φ.core, Φ.opaques⟩
      match pickTermElim? ext Φ0.core with
      | some (src, dst) => elimLoop ext k (Φ0.substT src dst)
      | none =>
          match pickRangeElim? ext Φ0.core with
          | some (src, dst) => elimLoop ext k (Φ0.substR src dst)
          | none =>
              match pickIntElim? ext Φ0.core with
              | some (src, repl, _) => elimLoop ext k (Φ0.substI src repl)
              | none => Φ0

theorem elimLoop_extEquiv (ext : ExtVars) :
    ∀ (k : Nat) (Φ : Formula), Formula.ExtEquiv ext Φ (elimLoop ext k Φ)
  | 0, Φ => Formula.ExtEquiv.refl ext Φ
  | k + 1, Φ => by
      simp only [elimLoop]
      have h0 : Formula.ExtEquiv ext Φ ⟨unpackCore Φ.core, Φ.opaques⟩ :=
        Formula.ExtEquiv.of_satCore_iff (fun ρ => (satCore_unpackCore ρ Φ.core).symm) rfl
      cases ht : pickTermElim? ext (unpackCore Φ.core) with
      | some p =>
          rcases p with ⟨src, dst⟩
          have h1 := pickTermElim_sound ext ⟨unpackCore Φ.core, Φ.opaques⟩ src dst ht
          exact h0.trans (h1.trans (elimLoop_extEquiv ext k _))
      | none =>
          cases hr : pickRangeElim? ext (unpackCore Φ.core) with
          | some p =>
              rcases p with ⟨src, dst⟩
              have h1 := pickRangeElim_sound ext ⟨unpackCore Φ.core, Φ.opaques⟩ src dst hr
              exact h0.trans (h1.trans (elimLoop_extEquiv ext k _))
          | none =>
              cases hi : pickIntElim? ext (unpackCore Φ.core) with
              | some p =>
                  rcases p with ⟨src, repl, isL⟩
                  have h1 := pickIntElim_sound ext ⟨unpackCore Φ.core, Φ.opaques⟩ src repl isL hi
                  exact h0.trans (h1.trans (elimLoop_extEquiv ext k _))
              | none => exact h0


end Essence
