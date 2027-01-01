import Essence.Unify.Meet
import Essence.Constraints.Consequences
import Essence.Constraints.Rows

/-!
# MLIR Essence — Implication Extraction & Constraint Propagation (`Unify/Propagate.lean`)

Polymorphic implication extraction (`implicationsOfTermC`), structural unpacking (`unpackCore`),
`TermConstraint` map merging (`mergeTermSats`), and fixed-point propagation (`propagateDerived`).
-/

namespace Essence

-- ============================================================================
-- 3. Polymorphic Implication Extraction (`implicationsOfTermC`)
-- ============================================================================

mutual
def collectTopVars : TermConstraint → List VarId
  | .var v inner => v :: collectTopVars inner
  | .allOf cs    => collectTopVarsList cs
  | _            => []

def collectTopVarsList : List TermConstraint → List VarId
  | [] => []
  | c :: cs => collectTopVars c ++ collectTopVarsList cs
end

mutual
def collectTopIntExprs : TermConstraint → List IntExpr
  | .intVal e                 => [e]
  | .eqConst (.atom (.int k)) => [.const k]
  | .var _ inner              => collectTopIntExprs inner
  | .allOf cs                 => collectTopIntExprsList cs
  | _                         => []

def collectTopIntExprsList : List TermConstraint → List IntExpr
  | [] => []
  | c :: cs => collectTopIntExprs c ++ collectTopIntExprsList cs
end

mutual
theorem satTermC_collectTopVars (ρ : Env) (t : Term) :
    ∀ (c : TermConstraint), satTermC ρ t c → ∀ v ∈ collectTopVars c, ρ.tVal v = t
  | .var v inner, h, x, hx => by
      simp only [satTermC] at h
      rcases h with ⟨hv, hi⟩
      simp only [collectTopVars, List.mem_cons] at hx
      cases hx with
      | inl h => subst h; exact hv
      | inr h => exact satTermC_collectTopVars ρ t inner hi x h
  | .allOf cs, hall, x, hx => satTermC_collectTopVarsList ρ t cs (by simpa [satTermC] using hall) x hx
  | .any, _, _, hx | .eqConst _, _, _, hx | .base _ _, _, _, hx | .test _, _, _, hx
  | .param _ _ _, _, _, hx | .listOf _ _, _, _, hx | .intVal _, _, _, hx
  | .anyOf _, _, _, hx => by simp [collectTopVars] at hx

theorem satTermC_collectTopVarsList (ρ : Env) (t : Term) :
    ∀ (cs : List TermConstraint), satTermCAll ρ t cs → ∀ v ∈ collectTopVarsList cs, ρ.tVal v = t
  | [], _, _, hx => by simp [collectTopVarsList] at hx
  | c :: cs, h, x, hx => by
      simp only [satTermCAll] at h
      rcases h with ⟨h1, h2⟩
      simp only [collectTopVarsList, List.mem_append] at hx
      cases hx with
      | inl hx1 => exact satTermC_collectTopVars ρ t c h1 x hx1
      | inr hx2 => exact satTermC_collectTopVarsList ρ t cs h2 x hx2
end

mutual
theorem satTermC_collectTopIntExprs (ρ : Env) (t : Term) :
    ∀ (c : TermConstraint), satTermC ρ t c →
      ∀ e ∈ collectTopIntExprs c, t = .atom (.int (e.eval ρ.iVal))
  | .intVal e, h, x, hx => by
      simp only [collectTopIntExprs, List.mem_singleton] at hx
      subst hx; simp only [satTermC] at h; exact h
  | .eqConst (.atom (.int k)), h, x, hx => by
      simp only [collectTopIntExprs, List.mem_singleton] at hx
      subst hx; simp only [satTermC, IntExpr.eval] at h ⊢; exact h
  | .var _ inner, h, x, hx => by
      simp only [satTermC] at h
      exact satTermC_collectTopIntExprs ρ t inner h.2 x hx
  | .allOf cs, hall, x, hx => satTermC_collectTopIntExprsList ρ t cs (by simpa [satTermC] using hall) x hx
  | .any, _, _, hx | .eqConst (.atom (.bool _)), _, _, hx | .eqConst (.atom (.str _)), _, _, hx
  | .eqConst (.atom (.symRef _)), _, _, hx | .eqConst (.atom .unit), _, _, hx
  | .eqConst (.atom .dynDim), _, _, hx | .eqConst (.ctor _ _ _), _, _, hx
  | .eqConst (.list _), _, _, hx | .eqConst (.dict _), _, _, hx
  | .eqConst (.affine _), _, _, hx | .eqConst (.intSet _), _, _, hx
  | .test _, _, _, hx | .base _ _, _, _, hx | .param _ _ _, _, _, hx | .listOf _ _, _, _, hx
  | .anyOf _, _, _, hx => by simp [collectTopIntExprs] at hx

theorem satTermC_collectTopIntExprsList (ρ : Env) (t : Term) :
    ∀ (cs : List TermConstraint), satTermCAll ρ t cs →
      ∀ e ∈ collectTopIntExprsList cs, t = .atom (.int (e.eval ρ.iVal))
  | [], _, _, hx => by simp [collectTopIntExprsList] at hx
  | c :: cs, h, x, hx => by
      simp only [satTermCAll] at h
      rcases h with ⟨h1, h2⟩
      simp only [collectTopIntExprsList, List.mem_append] at hx
      cases hx with
      | inl hx1 => exact satTermC_collectTopIntExprs ρ t c h1 x hx1
      | inr hx2 => exact satTermC_collectTopIntExprsList ρ t cs h2 x hx2
end

def pairwiseTermEqs : List VarId → List Constraint
  | [] => []
  | v0 :: vs => vs.map (Constraint.termEq v0)

def pairwiseIntEqs : List IntExpr → List Constraint
  | [] => []
  | e0 :: es => es.map (Constraint.intRel .eq e0)

theorem pairwiseTermEqs_sound (ρ : Env) (t : Term) (vs : List VarId)
    (h : ∀ v ∈ vs, ρ.tVal v = t) :
    ∀ c ∈ pairwiseTermEqs vs, satConstraint ρ c := by
  cases vs with
  | nil => intro c hc; simp [pairwiseTermEqs] at hc
  | cons v0 rest =>
      intro c hc
      simp only [pairwiseTermEqs, List.mem_map] at hc
      rcases hc with ⟨v, hv, rfl⟩
      simp only [satConstraint]
      rw [h v0 (by simp), h v (by simp [hv])]

theorem pairwiseIntEqs_sound (ρ : Env) (t : Term) (es : List IntExpr)
    (h : ∀ e ∈ es, t = .atom (.int (e.eval ρ.iVal))) :
    ∀ c ∈ pairwiseIntEqs es, satConstraint ρ c := by
  cases es with
  | nil => intro c hc; simp [pairwiseIntEqs] at hc
  | cons e0 rest =>
      intro c hc
      simp only [pairwiseIntEqs, List.mem_map] at hc
      rcases hc with ⟨e, he, rfl⟩
      simp only [satConstraint, IntCmp.eval]
      have h1 := h e0 (by simp)
      have h2 := h e (by simp [he])
      rw [h1] at h2
      injection h2 with ha
      injection ha

-- Extract sound logical consequences from a `TermConstraint`, including across `anyOf`
-- branches via exact intersection (enabling polymorphic container unification such as
-- `arith.extsi → arith.addi` without any ad-hoc rules!).
mutual
def implicationsOfTermC : TermConstraint → List Constraint
  | .var v inner =>
      let eqs := pairwiseTermEqs (v :: collectTopVars inner)
      let ieqs := pairwiseIntEqs (collectTopIntExprs inner)
      let selfSat := match inner with
        | .any => []
        | _    => [Constraint.termSat v inner]
      selfSat ++ eqs ++ ieqs ++ implicationsOfTermC inner
  | .param _ _ pcs => implicationsOfTermCParams pcs
  | .allOf cs =>
      pairwiseTermEqs (collectTopVarsList cs) ++
      pairwiseIntEqs (collectTopIntExprsList cs) ++
      implicationsOfTermCAll cs
  | .anyOf [] => []
  | .anyOf (c :: cs) => implicationsOfTermCAny (implicationsOfTermC c) cs
  | _ => []

def implicationsOfTermCParams : List TermConstraint → List Constraint
  | [] => []
  | p :: ps => implicationsOfTermC p ++ implicationsOfTermCParams ps

def implicationsOfTermCAll : List TermConstraint → List Constraint
  | [] => []
  | c :: cs => implicationsOfTermC c ++ implicationsOfTermCAll cs

def implicationsOfTermCAny (acc : List Constraint) : List TermConstraint → List Constraint
  | [] => acc
  | c :: cs => implicationsOfTermCAny (acc ∩ implicationsOfTermC c) cs
end

theorem implicationsOfTermCAny_subset_acc (acc : List Constraint) (cs : List TermConstraint) :
    ∀ ic ∈ implicationsOfTermCAny acc cs, ic ∈ acc := by
  induction cs generalizing acc with
  | nil => intro ic h; exact h
  | cons c rest ih =>
      intro ic h
      have h1 := ih (acc ∩ implicationsOfTermC c) ic h
      exact (List.mem_inter_iff.mp h1).1

theorem implicationsOfTermCAny_subset_mem (acc : List Constraint) (cs : List TermConstraint)
    (c : TermConstraint) (hc : c ∈ cs) :
    ∀ ic ∈ implicationsOfTermCAny acc cs, ic ∈ implicationsOfTermC c := by
  induction cs generalizing acc with
  | nil => cases hc
  | cons hd tl ih =>
      intro ic hic
      simp only [List.mem_cons] at hc
      cases hc with
      | inl heq =>
          subst heq
          have h1 := implicationsOfTermCAny_subset_acc (acc ∩ implicationsOfTermC c) tl ic hic
          exact (List.mem_inter_iff.mp h1).2
      | inr htl =>
          exact ih (acc ∩ implicationsOfTermC hd) htl ic hic

-- (`satTermCAny_iff_exists` proved in Section 2 above)

mutual
theorem implicationsOfTermC_sound (ρ : Env) :
    ∀ (t : Term) (c : TermConstraint),
      satTermC ρ t c → ∀ ic ∈ implicationsOfTermC c, satConstraint ρ ic
  | t, .var v inner, h, ic, hic => by
      simp only [satTermC] at h
      rcases h with ⟨hv, hi⟩
      simp only [implicationsOfTermC, List.mem_append] at hic
      rcases hic with ((hself | heq) | hieq) | hrec
      · cases inner <;> simp at hself
        all_goals subst hself; simp only [satConstraint, hv]; exact hi
      · exact pairwiseTermEqs_sound ρ t (v :: collectTopVars inner) (fun x hx => by
          simp only [List.mem_cons] at hx
          cases hx with
          | inl h => subst h; exact hv
          | inr h => exact satTermC_collectTopVars ρ t inner hi x h) ic heq
      · exact pairwiseIntEqs_sound ρ t (collectTopIntExprs inner)
          (satTermC_collectTopIntExprs ρ t inner hi) ic hieq
      · exact implicationsOfTermC_sound ρ t inner hi ic hrec
  | .ctor _ _ ts, .param _ _ pcs, h, ic, hic => by
      simp only [satTermC] at h
      exact implicationsOfTermCParams_sound ρ ts pcs h.2.2 ic hic
  | .atom _, .param _ _ _, h, _, _ => by simp [satTermC] at h
  | .list _, .param _ _ _, h, _, _ => by simp [satTermC] at h
  | .dict _, .param _ _ _, h, _, _ => by simp [satTermC] at h
  | .affine _, .param _ _ _, h, _, _ => by simp [satTermC] at h
  | .intSet _, .param _ _ _, h, _, _ => by simp [satTermC] at h
  | t, .allOf cs, hall, ic, hic => by
      have hall' : satTermCAll ρ t cs := by simpa [satTermC] using hall
      simp only [implicationsOfTermC, List.mem_append] at hic
      rcases hic with (heq | hieq) | hrec
      · exact pairwiseTermEqs_sound ρ t (collectTopVarsList cs)
          (satTermC_collectTopVarsList ρ t cs hall') ic heq
      · exact pairwiseIntEqs_sound ρ t (collectTopIntExprsList cs)
          (satTermC_collectTopIntExprsList ρ t cs hall') ic hieq
      · exact implicationsOfTermCAll_sound ρ t cs hall' ic hrec
  | _, .anyOf [], h, _, _ => by simp [satTermC, satTermCAny] at h
  | t, .anyOf (c :: cs), hany, ic, hic => by
      simp only [satTermC, satTermCAny] at hany
      cases hany with
      | inl hc =>
          have hmem := implicationsOfTermCAny_subset_acc (implicationsOfTermC c) cs ic hic
          exact implicationsOfTermC_sound ρ t c hc ic hmem
      | inr hcs =>
          obtain ⟨c', hc'mem, hc'sat⟩ := (satTermCAny_iff_exists ρ t cs).mp hcs
          have hmem := implicationsOfTermCAny_subset_mem (implicationsOfTermC c) cs c' hc'mem ic hic
          exact implicationsOfTermC_sound ρ t c' hc'sat ic hmem
  | _, .any, _, _, hic | _, .eqConst _, _, _, hic | _, .base _ _, _, _, hic | _, .test _, _, _, hic
  | _, .listOf _ _, _, _, hic | _, .intVal _, _, _, hic => by
      simp [implicationsOfTermC] at hic

theorem implicationsOfTermCParams_sound (ρ : Env) :
    ∀ (ts : List Term) (pcs : List TermConstraint),
      satTermCParams ρ ts pcs → ∀ ic ∈ implicationsOfTermCParams pcs, satConstraint ρ ic
  | [], [], _, _, hic => by simp [implicationsOfTermCParams] at hic
  | t :: ts, p :: pcs, h, ic, hic => by
      simp only [satTermCParams] at h
      rcases h with ⟨h1, h2⟩
      simp only [implicationsOfTermCParams, List.mem_append] at hic
      cases hic with
      | inl h => exact implicationsOfTermC_sound ρ t p h1 ic h
      | inr h => exact implicationsOfTermCParams_sound ρ ts pcs h2 ic h
  | [], _ :: _, h, _, _ => by simp [satTermCParams] at h
  | _ :: _, [], h, _, _ => by simp [satTermCParams] at h

theorem implicationsOfTermCAll_sound (ρ : Env) (t : Term) :
    ∀ (cs : List TermConstraint),
      satTermCAll ρ t cs → ∀ ic ∈ implicationsOfTermCAll cs, satConstraint ρ ic
  | [], _, _, hic => by simp [implicationsOfTermCAll] at hic
  | c :: cs, h, ic, hic => by
      simp only [satTermCAll] at h
      rcases h with ⟨h1, h2⟩
      simp only [implicationsOfTermCAll, List.mem_append] at hic
      cases hic with
      | inl h => exact implicationsOfTermC_sound ρ t c h1 ic h
      | inr h => exact implicationsOfTermCAll_sound ρ t cs h2 ic h
end

-- ============================================================================
-- 4. Core Unpacking, Merging (`meetTermC`) & Range/Eq Propagation
-- ============================================================================

def unpackOne : Constraint → List Constraint
  | .termSat v tc =>
      match simplifyTC tc with
      | .any          => []
      | .allOf cs     => cs.map (Constraint.termSat v)
      | .var u inner  => [.termEq u v, .termSat v inner]
      | other         => [.termSat v other]
  | .termEq v₁ v₂              => if v₁ == v₂ then [] else [.termEq v₁ v₂]
  | .rangeEq r₁ r₂             => if r₁ == r₂ then [] else [.rangeEq r₁ r₂]
  | .intRel cmp a b            =>
      let a' := a.simplify
      let b' := b.simplify
      match a', b' with
      | .const k₁, .const k₂ =>
          if cmp.evalBool k₁ k₂ then [] else [.intRel cmp a' b']
      | _, _ => [.intRel cmp a' b']
  | .rangeLenEq r le           => [.rangeLenEq r le.simplify]
  | .rangeAt r idx v           => [.rangeAt r idx.simplify v]
  | .dimSum r ax out           => [.dimSum r ax.simplify out.simplify]
  | other                      => [other]

def unpackCore (cs : List Constraint) : List Constraint :=
  RelationEvidence.exposeRows (cs.flatMap unpackOne)

theorem satCore_unpackOne (ρ : Env) (c : Constraint) :
    satCore ρ (unpackOne c) ↔ satConstraint ρ c := by
  cases c with
  | termSat v tc =>
      simp only [unpackOne, satConstraint]
      have hs := satTermC_simplifyTC ρ (ρ.tVal v) tc
      cases htc : simplifyTC tc with
      | any =>
          rw [htc] at hs; simp only [satTermC] at hs
          simp only [satCore, List.not_mem_nil, false_implies]
          exact ⟨fun _ => hs.mp trivial, fun _ _ => trivial⟩
      | allOf ds =>
          rw [htc] at hs; simp only [satTermC, satTermCAll_iff_forall] at hs
          rw [← hs]
          simp only [satCore, List.mem_map, satConstraint]
          exact ⟨fun h d hd => h (Constraint.termSat v d) ⟨d, hd, rfl⟩,
                 fun h c ⟨d, hd, hEq⟩ => hEq ▸ h d hd⟩
      | var u inner =>
          rw [htc] at hs; simp only [satTermC] at hs
          rw [← hs]
          simp only [satCore, List.mem_cons, List.not_mem_nil, or_false,
            forall_eq_or_imp, forall_eq, satConstraint]
      | eqConst _ | test _ | base _ _ | param _ _ _ | listOf _ _ | intVal _ | anyOf _ =>
          rw [htc] at hs
          simp only [satCore, List.mem_singleton, forall_eq, satConstraint]
          exact hs
  | termEq v₁ v₂ =>
      simp only [unpackOne, satConstraint]
      by_cases h : v₁ == v₂
      · have heq : v₁ = v₂ := _root_.beq_iff_eq.mp h; subst heq; simp [satCore]
      · simp [h, satCore, satConstraint]
  | rangeEq r₁ r₂ =>
      simp only [unpackOne, satConstraint]
      by_cases h : r₁ == r₂
      · have heq : r₁ = r₂ := _root_.beq_iff_eq.mp h; subst heq; simp [satCore]
      · simp [h, satCore, satConstraint]
  | intRel cmp a b =>
      simp only [unpackOne]
      have ha : a.simplify.eval ρ.iVal = a.eval ρ.iVal := IntExpr.eval_simplify ρ.iVal a
      have hb : b.simplify.eval ρ.iVal = b.eval ρ.iVal := IntExpr.eval_simplify ρ.iVal b
      cases ha' : a.simplify <;> cases hb' : b.simplify
      all_goals
        try (simp only [satCore, List.mem_singleton, forall_eq, satConstraint, ← ha', ← hb', ha, hb]; done)
      rename_i k1 k2
      by_cases hk : cmp.evalBool k1 k2
      · simp only [hk, ↓reduceIte, satCore, List.not_mem_nil, false_implies, satConstraint]
        have he := (IntCmp.evalBool_iff cmp k1 k2).mp hk
        exact ⟨fun _ => by rw [← ha, ← hb, ha', hb']; exact he, fun _ _ => trivial⟩
      · simp only [hk, Bool.false_eq_true, ↓reduceIte, satCore, List.mem_singleton, forall_eq,
          satConstraint, ← ha', ← hb', ha, hb]
  | rangeLenEq r le =>
      simp only [unpackOne, satCore, List.mem_singleton, forall_eq, satConstraint, IntExpr.eval_simplify]
  | rangeAt r idx v =>
      simp only [unpackOne, satCore, List.mem_singleton, forall_eq, satConstraint, IntExpr.eval_simplify]
  | dimSum r ax out =>
      simp only [unpackOne, satCore, List.mem_singleton, forall_eq, satConstraint, IntExpr.eval_simplify]
  | relate _ _ | rangeSat _ _ =>
      simp [unpackOne, satCore]

theorem satCore_append (ρ : Env) (a b : List Constraint) :
    satCore ρ (a ++ b) ↔ satCore ρ a ∧ satCore ρ b := by
  simp only [satCore, List.mem_append]
  constructor
  · intro h; exact ⟨fun c hc => h c (Or.inl hc), fun c hc => h c (Or.inr hc)⟩
  · rintro ⟨h1, h2⟩ c (hc | hc); exact h1 c hc; exact h2 c hc

theorem satCore_foldBindings {α : Type} (ρ : Env) (f : α → List Constraint) (xs : List α)
    (a : List Constraint) : satCore ρ (xs.foldl (fun cs x => cs ++ f x) a) ↔
      satCore ρ a ∧ ∀ x ∈ xs, satCore ρ (f x) := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih => simp only [List.foldl_cons, ih, satCore_append, List.forall_mem_cons, and_assoc]

theorem satCore_unpackCore (ρ : Env) (cs : List Constraint) :
    satCore ρ (unpackCore cs) ↔ satCore ρ cs := by
  rw [unpackCore, RelationEvidence.exposeRows_iff]
  constructor
  · exact fun h c hc => (satCore_unpackOne ρ c).mp fun d hd =>
      h d (List.mem_flatMap.mpr ⟨c, hc, hd⟩)
  · intro h d hd
    obtain ⟨c, hc, mem⟩ := List.mem_flatMap.mp hd
    exact (satCore_unpackOne ρ c).mpr (h c hc) d mem

/-- Merge all `termSat v tc` constraints per variable `v` via `meetTermC`. -/
def insertTermSatMap (v : VarId) (tc : TermConstraint) :
    List (VarId × TermConstraint) → Option (List (VarId × TermConstraint))
  | [] => some [(v, simplifyTC tc)]
  | (u, cur) :: rest =>
      if u == v then
        if cur == tc then some ((u, cur) :: rest)
        else (meetTermC cur tc).map fun m => (u, simplifyTC m) :: rest
      else
        (insertTermSatMap v tc rest).map fun r => (u, cur) :: r

def satTermMap (ρ : Env) (m : List (VarId × TermConstraint)) : Prop :=
  ∀ p ∈ m, satTermC ρ (ρ.tVal p.1) p.2

theorem insertTermSatMap_spec (ρ : Env) (v : VarId) (tc : TermConstraint)
    (m : List (VarId × TermConstraint)) :
    (satTermC ρ (ρ.tVal v) tc ∧ satTermMap ρ m) ↔
    match insertTermSatMap v tc m with
    | some m' => satTermMap ρ m'
    | none    => False := by
  induction m with
  | nil =>
      simp only [insertTermSatMap, satTermMap, List.mem_singleton, forall_eq,
        List.not_mem_nil, false_implies, satTermC_simplifyTC]
      exact ⟨fun ⟨h, _⟩ => h, fun h => ⟨h, fun _ => trivial⟩⟩
  | cons hd tl ih =>
      rcases hd with ⟨u, cur⟩
      simp only [insertTermSatMap]
      by_cases huv : u == v
      · have heq : u = v := _root_.beq_iff_eq.mp huv
        subst heq
        simp only [huv, ↓reduceIte]
        by_cases hsame : cur == tc
        · have hce : cur = tc := _root_.beq_iff_eq.mp hsame
          subst hce
          simp only [hsame, ↓reduceIte, satTermMap, List.mem_cons, forall_eq_or_imp]
          exact ⟨fun ⟨_, hcur, htl⟩ => ⟨hcur, htl⟩, fun ⟨hcur, htl⟩ => ⟨hcur, hcur, htl⟩⟩
        · simp only [hsame, Bool.false_eq_true, ↓reduceIte]
          have hm := meetTermC_spec ρ (ρ.tVal u) cur tc
          cases hres : meetTermC cur tc with
          | none =>
              rw [hres] at hm
              simp only [Option.map_none]
              exact ⟨fun ⟨h1, h2⟩ => hm.mp ⟨h2 (u, cur) (by simp), h1⟩, False.elim⟩
          | some mc =>
              rw [hres] at hm
              simp only [Option.map_some, satTermMap, List.mem_cons, forall_eq_or_imp, satTermC_simplifyTC]
              exact ⟨fun ⟨h1, ⟨hcur, htl⟩⟩ => ⟨hm.mp ⟨hcur, h1⟩, htl⟩,
                     fun ⟨hmc, htl⟩ => let ⟨hcur, h1⟩ := hm.mpr hmc; ⟨h1, ⟨hcur, htl⟩⟩⟩
      · simp only [huv, Bool.false_eq_true, ↓reduceIte]
        cases hres : insertTermSatMap v tc tl with
        | none =>
            rw [hres] at ih
            simp only [Option.map_none, satTermMap, List.mem_cons, forall_eq_or_imp] at ih ⊢
            exact ⟨fun ⟨h1, ⟨_, htl⟩⟩ => ih.mp ⟨h1, htl⟩, False.elim⟩
        | some tl' =>
            rw [hres] at ih
            simp only [Option.map_some, satTermMap, List.mem_cons, forall_eq_or_imp] at ih ⊢
            exact ⟨fun ⟨h1, ⟨hcur, htl⟩⟩ => ⟨hcur, ih.mp ⟨h1, htl⟩⟩,
                   fun ⟨hcur, htl'⟩ => let ⟨h1, htl⟩ := ih.mpr htl'; ⟨h1, ⟨hcur, htl⟩⟩⟩

def mergeTermSatsLoop :
    List Constraint → List (VarId × TermConstraint) → List Constraint →
    Option (List (VarId × TermConstraint) × List Constraint)
  | [], tmap, others => some (tmap, others.reverse)
  | .termSat v tc :: rest, tmap, others =>
      match insertTermSatMap v tc tmap with
      | none => none
      | some tmap' => mergeTermSatsLoop rest tmap' others
  | c :: rest, tmap, others =>
      mergeTermSatsLoop rest tmap (c :: others)

def mergeTermSats (cs : List Constraint) : Option (List Constraint) :=
  (mergeTermSatsLoop cs [] []).map fun (tmap, others) =>
    tmap.map (fun (v, tc) => Constraint.termSat v tc) ++ others

theorem mergeTermSatsLoop_spec (ρ : Env) (cs : List Constraint)
    (tmap : List (VarId × TermConstraint)) (others : List Constraint) :
    (satCore ρ cs ∧ satTermMap ρ tmap ∧ satCore ρ others) ↔
    match mergeTermSatsLoop cs tmap others with
    | some (tm, os) => satTermMap ρ tm ∧ satCore ρ os
    | none          => False := by
  induction cs generalizing tmap others with
  | nil =>
      simp only [mergeTermSatsLoop, satCore, List.mem_reverse]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨fun _ hc => (by cases hc), h⟩⟩
  | cons c rest ih =>
      have hother := ih tmap (c :: others)
      cases c with
      | termSat v tc =>
          simp only [mergeTermSatsLoop]
          have hins := insertTermSatMap_spec ρ v tc tmap
          cases h1 : insertTermSatMap v tc tmap with
          | none =>
              rw [h1] at hins
              exact ⟨fun ⟨hc, htm, _⟩ => hins.mp ⟨hc (Constraint.termSat v tc) (by simp), htm⟩, False.elim⟩
          | some tmap' =>
              rw [h1] at hins
              have h2 := ih tmap' others
              have hc_iff : satCore ρ (Constraint.termSat v tc :: rest) ↔
                  satTermC ρ (ρ.tVal v) tc ∧ satCore ρ rest := by
                simp only [satCore, List.mem_cons, forall_eq_or_imp, satConstraint]
              rw [hc_iff]
              refine Iff.trans ?_ h2
              exact ⟨fun ⟨⟨hv, hr⟩, ⟨htm, ho⟩⟩ => ⟨hr, hins.mp ⟨hv, htm⟩, ho⟩,
                     fun ⟨hr, htm', ho⟩ => let ⟨hv, htm⟩ := hins.mpr htm'; ⟨⟨hv, hr⟩, ⟨htm, ho⟩⟩⟩
      | termEq _ _ | relate _ _ | rangeSat _ _ | rangeEq _ _
      | rangeAt _ _ _ | rangeLenEq _ _ | intRel _ _ _ | dimSum _ _ _ =>
          simp only [mergeTermSatsLoop]
          simp only [satCore, List.mem_cons, forall_eq_or_imp] at hother ⊢
          refine Iff.trans ?_ hother
          exact ⟨fun ⟨⟨hc, hr⟩, ⟨htm, ho⟩⟩ => ⟨hr, htm, ⟨hc, ho⟩⟩,
                 fun ⟨hr, htm, ⟨hc, ho⟩⟩ => ⟨⟨hc, hr⟩, ⟨htm, ho⟩⟩⟩

theorem mergeTermSats_spec (ρ : Env) (cs : List Constraint) :
    satCore ρ cs ↔
    match mergeTermSats cs with
    | some cs' => satCore ρ cs'
    | none     => False := by
  simp only [mergeTermSats]
  have h := mergeTermSatsLoop_spec ρ cs [] []
  have hnil1 : satTermMap ρ [] := fun _ hx => by cases hx
  have hnil2 : satCore ρ [] := fun _ hx => by cases hx
  have hsimp : satCore ρ cs ↔
      match mergeTermSatsLoop cs [] [] with
      | some (tm, os) => satTermMap ρ tm ∧ satCore ρ os
      | none          => False :=
    ⟨fun hc => h.mp ⟨hc, hnil1, hnil2⟩, fun hr => (h.mpr hr).1⟩
  cases hl : mergeTermSatsLoop cs [] [] with
  | none => rw [hl] at hsimp; simp only [Option.map_none]; exact hsimp
  | some p =>
      rcases p with ⟨tm, os⟩
      rw [hl] at hsimp
      simp only [Option.map_some, satCore_append]
      have htm : satCore ρ (tm.map fun x => Constraint.termSat x.1 x.2) ↔ satTermMap ρ tm := by
        simp only [satCore, satTermMap, List.mem_map]
        constructor
        · intro h1 x hx; exact h1 _ ⟨x, hx, rfl⟩
        · rintro h1 _ ⟨x, hx, rfl⟩; exact h1 x hx
      rw [htm]; exact hsimp

theorem satTermCListOf_getElem? (ρ : Env) (ts : List Term) (tc : TermConstraint) (i : Nat) (t : Term)
    (hlist : satTermCListOf ρ ts tc) (hget : ts[i]? = some t) :
    satTermC ρ t tc := by
  induction ts generalizing i with
  | nil => simp at hget
  | cons hd tl ih =>
      simp only [satTermCListOf] at hlist
      cases i with
      | zero => simp at hget; subst hget; exact hlist.1
      | succ k => simp at hget; exact ih k hlist.2 hget

def propTermSatOne : Constraint → List Constraint
  | .termSat _ tc => implicationsOfTermC tc
  | _ => []

def propRangeAtEqOne (cs : List Constraint) : Constraint → List Constraint
  | .rangeAt r1 (.const i1) v1 =>
      cs.filterMap fun c2 =>
        match c2 with
        | .rangeAt r2 (.const i2) v2 =>
            if r1 == r2 && i1 == i2 && v1 != v2 then some (Constraint.termEq v1 v2) else none
        | _ => none
  | _ => []

def propRangeSatOne (cs : List Constraint) : Constraint → List Constraint
  | .rangeLenEq r (.var v) =>
      cs.filterMap fun c => match c with
        | .rangeLenEq s (.const k) =>
          if r == s then some (.intRel .eq (.var v) (.const k)) else none
        | _ => none
  | .rangeSat r1 (.rangeOf tc) =>
      cs.filterMap fun c2 =>
        match c2 with
        | .rangeAt r2 _ v => if r1 == r2 then some (Constraint.termSat v tc) else none
        | _ => none
  | .rangeSat r1 (.single tc) =>
      Constraint.rangeLenEq r1 (.const 1) ::
      cs.filterMap fun c2 =>
        match c2 with
        | .rangeAt r2 (.const 0) v => if r1 == r2 then some (Constraint.termSat v tc) else none
        | _ => none
  | _ => []

def propTermEqOne (cs : List Constraint) : Constraint → List Constraint
  | .termEq v1 v2 =>
      cs.filterMap fun c2 =>
        match c2 with
        | .termSat u tc =>
            if u == v1 then some (Constraint.termSat v2 tc)
            else if u == v2 then some (Constraint.termSat v1 tc)
            else none
        | _ => none
  | _ => []

def propagateDerived (cs : List Constraint) : List Constraint :=
  let fromTermSat := cs.foldr (fun c acc => propTermSatOne c ++ acc) []
  let fromRangeAtEq := cs.foldr (fun c acc => propRangeAtEqOne cs c ++ acc) []
  let fromRangeSat := cs.foldr (fun c acc => propRangeSatOne cs c ++ acc) []
  let fromTermEq := cs.foldr (fun c acc => propTermEqOne cs c ++ acc) []
  dedupAdd cs (cs.flatMap (GroupRelation.equalities cs) ++
    (fromTermSat ++ fromRangeAtEq ++ fromRangeSat ++ fromTermEq))

theorem foldr_append_mem {α β : Type} (f : α → List β) (xs : List α) (y : β) :
    y ∈ xs.foldr (fun a acc => f a ++ acc) [] ↔ ∃ a ∈ xs, y ∈ f a := by
  induction xs with
  | nil => simp
  | cons hd tl ih =>
      simp only [List.foldr_cons, List.mem_append, List.mem_cons, ih]
      constructor
      · rintro (h | ⟨a, ha, hy⟩)
        · exact ⟨hd, Or.inl rfl, h⟩
        · exact ⟨a, Or.inr ha, hy⟩
      · rintro ⟨a, rfl | ha, hy⟩
        · exact Or.inl hy
        · exact Or.inr ⟨a, ha, hy⟩

theorem propagateDerived_sound (ρ : Env) (cs : List Constraint) (hsat : satCore ρ cs) :
    ∀ c ∈ propagateDerived cs, satConstraint ρ c := by
  intro c hc
  simp only [propagateDerived, dedupAdd, List.mem_filter, List.mem_append] at hc
  rcases hc with ⟨hrel | (((h1 | h2) | h3) | h4), _⟩
  · obtain ⟨d, hd, mem⟩ := List.mem_flatMap.mp hrel
    exact GroupRelation.equalities_sound hsat d hd c mem
  · obtain ⟨c0, hc0, hmem⟩ := (foldr_append_mem propTermSatOne cs c).mp h1
    cases c0 with
    | termSat v tc =>
        exact implicationsOfTermC_sound ρ (ρ.tVal v) tc (hsat _ hc0) c hmem
    | _ => simp [propTermSatOne] at hmem
  · obtain ⟨c1, hc1, hmem⟩ := (foldr_append_mem (propRangeAtEqOne cs) cs c).mp h2
    cases c1 with
    | rangeAt r1 idx1 v1 =>
        cases idx1 with
        | const i1 =>
            simp only [propRangeAtEqOne, List.mem_filterMap] at hmem
            rcases hmem with ⟨c2, hc2, hopt⟩
            cases c2 with
            | rangeAt r2 idx2 v2 =>
                cases idx2 with
                | const i2 =>
                    by_cases hcond : r1 == r2 && i1 == i2 && v1 != v2
                    · simp only [hcond, ↓reduceIte, Option.some.injEq] at hopt
                      subst hopt
                      simp only [Bool.and_eq_true, _root_.beq_iff_eq] at hcond
                      rcases hcond with ⟨⟨rfl, rfl⟩, _⟩
                      have hsat1 := hsat _ hc1
                      have hsat2 := hsat _ hc2
                      simp only [satConstraint, IntExpr.eval] at hsat1 hsat2 ⊢
                      have heq : some (ρ.tVal v1) = some (ρ.tVal v2) := hsat1.2.symm.trans hsat2.2
                      injection heq
                    · simp [hcond] at hopt
                | _ => cases hopt
            | _ => cases hopt
        | _ => simp [propRangeAtEqOne] at hmem
    | _ => simp [propRangeAtEqOne] at hmem
  · obtain ⟨c1, hc1, hmem⟩ := (foldr_append_mem (propRangeSatOne cs) cs c).mp h3
    cases c1 with
    | rangeLenEq r e =>
        cases e with
        | var v =>
          simp only [propRangeSatOne, List.mem_filterMap] at hmem
          obtain ⟨d, hd, h⟩ := hmem
          cases d with
          | rangeLenEq s len =>
            cases len with
            | const k =>
              by_cases eq : r = s
              · subst s
                simp at h
                subst c
                have hv := hsat _ hc1
                have hk := hsat _ hd
                simp only [satConstraint, IntCmp.eval] at hv hk ⊢
                exact hv.symm.trans hk
              · simp [eq] at h
            | _ => cases h
          | _ => cases h
        | _ => simp [propRangeSatOne] at hmem
    | rangeSat r1 rc1 =>
        cases rc1 with
        | rangeOf tc =>
            simp only [propRangeSatOne, List.mem_filterMap] at hmem
            rcases hmem with ⟨c2, hc2, hopt⟩
            cases c2 with
            | rangeAt r2 idx2 v =>
                by_cases hreq : r1 == r2
                · simp only [hreq, ↓reduceIte, Option.some.injEq] at hopt
                  subst hopt
                  have hr : r1 = r2 := _root_.beq_iff_eq.mp hreq; subst hr
                  have hsat1 := hsat _ hc1
                  have hsat2 := hsat _ hc2
                  simp only [satConstraint, satRangeC] at hsat1 hsat2 ⊢
                  exact satTermCListOf_getElem? ρ (ρ.rVal r1) tc (idx2.eval ρ.iVal).toNat (ρ.tVal v)
                    hsat1 hsat2.2
                · simp [hreq] at hopt
            | _ => cases hopt
        | single tc =>
            simp only [propRangeSatOne, List.mem_cons, List.mem_filterMap] at hmem
            rcases hmem with rfl | ⟨c2, hc2, hopt⟩
            · have hsat1 := hsat _ hc1
              simp only [satConstraint, satRangeC, IntExpr.eval] at hsat1 ⊢
              rcases hsat1 with ⟨t, ht, _⟩
              rw [ht]; rfl
            · cases c2 with
              | rangeAt r2 idx2 v =>
                  cases idx2 with
                  | const i2 =>
                      cases i2 with
                      | ofNat n =>
                          cases n with
                          | zero =>
                              change (if r1 == r2 then some (Constraint.termSat v tc) else none) = some c at hopt
                              by_cases hreq : r1 == r2
                              · simp only [hreq, ↓reduceIte, Option.some.injEq] at hopt
                                subst hopt
                                have hr : r1 = r2 := _root_.beq_iff_eq.mp hreq; subst hr
                                have hsat1 := hsat _ hc1
                                have hsat2 := hsat _ hc2
                                simp only [satConstraint, satRangeC, IntExpr.eval] at hsat1 hsat2 ⊢
                                rcases hsat1 with ⟨t, ht, htc⟩
                                rw [ht] at hsat2
                                simp at hsat2
                                rw [← hsat2]; exact htc
                              · simp [hreq] at hopt
                          | succ _ => cases hopt
                      | negSucc _ => cases hopt
                  | _ => cases hopt
              | _ => cases hopt
        | _ => simp [propRangeSatOne] at hmem
    | _ => simp [propRangeSatOne] at hmem
  · obtain ⟨c1, hc1, hmem⟩ := (foldr_append_mem (propTermEqOne cs) cs c).mp h4
    cases c1 with
    | termEq v1 v2 =>
        have heq : ρ.tVal v1 = ρ.tVal v2 := hsat _ hc1
        simp only [propTermEqOne, List.mem_filterMap] at hmem
        rcases hmem with ⟨c2, hc2, hopt⟩
        cases c2 with
        | termSat u tc =>
            by_cases hu1 : u == v1
            · simp only [hu1, ↓reduceIte, Option.some.injEq] at hopt
              subst hopt
              have hu : u = v1 := _root_.beq_iff_eq.mp hu1; subst hu
              have hsat2 := hsat _ hc2
              simp only [satConstraint] at hsat2 ⊢
              rwa [← heq]
            · simp only [hu1, Bool.false_eq_true, ↓reduceIte] at hopt
              by_cases hu2 : u == v2
              · simp only [hu2, ↓reduceIte, Option.some.injEq] at hopt
                subst hopt
                have hu : u = v2 := _root_.beq_iff_eq.mp hu2; subst hu
                have hsat2 := hsat _ hc2
                simp only [satConstraint] at hsat2 ⊢
                rwa [heq]
              · simp [hu2] at hopt
        | _ => cases hopt
    | _ => simp [propTermEqOne] at hmem


end Essence
