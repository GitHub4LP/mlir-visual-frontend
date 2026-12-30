import Essence.Unify.DiffLogic
import Essence.Unify.Conjunction

/-!
# MLIR Essence — Contextual Refinement, Canonicalizer & `deriveComposite` (`Unify/Canonical.lean`)

Contextual `.var`-across-`anyOf` refinement (`refineCoreWithDoms`), main canonicalization loop
(`canonicalize`, `canonicalize_extEquiv`, `canonicalize_unsat_sound`), principal-signature
projections, and `deriveComposite`.
-/

namespace Essence

-- ============================================================================
-- 6b. Contextual Refinement of Nested `.var` Binders Across `anyOf` Branches
-- ============================================================================

mutual
private def tcHasVar : TermConstraint → Bool
  | .var _ _ => true
  | .param _ _ pcs => tcHasVarList pcs
  | .listOf e _ => tcHasVar e
  | .allOf cs => tcHasVarList cs
  | .anyOf cs => tcHasVarList cs
  | _ => false

private def tcHasVarList : List TermConstraint → Bool
  | [] => false
  | c :: cs => tcHasVar c || tcHasVarList cs
end

private def isCompactNoVarDom (d : TermConstraint) : Bool :=
  if tcHasVar d then false
  else match d with
    | .any => false
    | .anyOf cs => cs.length ≤ 6
    | .allOf cs => cs.length ≤ 6
    | _ => true

private def lookupCoreDom (cs : List Constraint) (v : VarId) : TermConstraint :=
  match cs.find? (fun c => match c with | .termSat u _ => u == v | _ => false) with
  | some (.termSat _ tc) => tc
  | _ => .any

private theorem lookupCoreDom_sound (ρ : Env) (cs : List Constraint) (v : VarId)
    (hsat : satCore ρ cs) :
    satTermC ρ (ρ.tVal v) (lookupCoreDom cs v) := by
  unfold lookupCoreDom
  cases h : cs.find? (fun c => match c with | .termSat u _ => u == v | _ => false) with
  | none => simp [satTermC]
  | some c =>
      have hmem := List.mem_of_find?_eq_some h
      have hpred := List.find?_some h
      cases c with
      | termSat u tc =>
          simp only [_root_.beq_iff_eq] at hpred
          subst hpred
          exact hsat _ hmem
      | _ => simp at hpred

mutual
/-- Contextually refine nested `.var v inner` binders inside `tc` (including inside
    polymorphic `anyOf` branches!) by meeting `inner` with `doms v` whenever `doms v`
    is a compact var-free domain, pruning contradictory branches soundly. -/
def refineTermCWithDoms (doms : VarId → TermConstraint) : TermConstraint → Option TermConstraint
  | .any => some .any
  | .eqConst t => some (.eqConst t)
  | .base d n => some (.base d n)
  | .test g => some (.test g)
  | .intVal e => some (.intVal e)
  | .param d n pcs => (refineTermCParams doms pcs).map (.param d n)
  | .listOf e len? =>
      match refineTermCWithDoms doms e with
      | some e' => some (.listOf e' len?)
      | none    => some (.listOf (.anyOf []) len?)
  | .var v inner =>
      match refineTermCWithDoms doms inner with
      | none => none
      | some inner' =>
          let dv := doms v
          if isCompactNoVarDom dv && inner' != dv then
            (meetTermC inner' dv).map (.var v)
          else
            some (.var v inner')
  | .allOf cs => (refineTermCParams doms cs).bind intersectAll
  | .anyOf cs => mkAnyOf (refineTermCAny doms cs)
termination_by c => sizeOf c

def refineTermCParams (doms : VarId → TermConstraint) :
    List TermConstraint → Option (List TermConstraint)
  | [] => some []
  | c :: cs =>
      match refineTermCWithDoms doms c, refineTermCParams doms cs with
      | some c', some cs' => some (c' :: cs')
      | _, _ => none
termination_by cs => sizeOf cs

def refineTermCAny (doms : VarId → TermConstraint) :
    List TermConstraint → List TermConstraint
  | [] => []
  | c :: cs =>
      match refineTermCWithDoms doms c with
      | some c' => c' :: refineTermCAny doms cs
      | none    => refineTermCAny doms cs
termination_by cs => sizeOf cs
end

mutual
private theorem refineTermCWithDoms_imp (doms : VarId → TermConstraint) (ρ : Env) :
    ∀ (c c' : TermConstraint), refineTermCWithDoms doms c = some c' →
      ∀ t, satTermC ρ t c' → satTermC ρ t c
  | .any, _, h, _, _ => by simp [satTermC]
  | .eqConst t₀, c', h, t, hsat => by
      simp only [refineTermCWithDoms, Option.some.injEq] at h; subst h; exact hsat
  | .base _ _, c', h, t, hsat | .test _, c', h, t, hsat => by
      simp only [refineTermCWithDoms, Option.some.injEq] at h; subst h; exact hsat
  | .intVal e, c', h, t, hsat => by
      simp only [refineTermCWithDoms, Option.some.injEq] at h; subst h; exact hsat
  | .param d n pcs, c', h, t, hsat => by
      simp only [refineTermCWithDoms] at h
      cases hp : refineTermCParams doms pcs with
      | none => simp [hp] at h
      | some pcs' =>
          simp only [hp, Option.map_some, Option.some.injEq] at h
          subst h
          cases t with
          | ctor d' n' ts =>
              simp only [satTermC] at hsat ⊢
              exact ⟨hsat.1, hsat.2.1, refineTermCParams_imp doms ρ pcs pcs' hp ts hsat.2.2⟩
          | _ => simp [satTermC] at hsat
  | .listOf e len?, c', h, t, hsat => by
      simp only [refineTermCWithDoms] at h
      cases he : refineTermCWithDoms doms e with
      | some e' =>
          simp only [he, Option.some.injEq] at h
          subst h
          cases t with
          | list ts =>
              unfold satTermC at hsat ⊢
              dsimp only at hsat ⊢
              refine ⟨?_, hsat.2⟩
              have hl : ∀ xs, satTermCListOf ρ xs e' → satTermCListOf ρ xs e := by
                intro xs
                induction xs with
                | nil => intro _; simp [satTermCListOf]
                | cons x xs ih =>
                    intro hx; simp only [satTermCListOf] at hx ⊢
                    exact ⟨refineTermCWithDoms_imp doms ρ e e' he x hx.1, ih hx.2⟩
              exact hl ts hsat.1
          | _ => unfold satTermC at hsat; cases hsat
      | none =>
          simp only [he, Option.some.injEq] at h
          subst h
          cases t with
          | list ts =>
              unfold satTermC at hsat ⊢
              dsimp only at hsat ⊢
              refine ⟨?_, hsat.2⟩
              cases ts with
              | nil => simp [satTermCListOf]
              | cons x xs =>
                  have hx := hsat.1
                  simp only [satTermCListOf, satTermC, satTermCAny] at hx
                  exact False.elim hx.1
          | _ => unfold satTermC at hsat; cases hsat
  | .var v inner, c', h, t, hsat => by
      simp only [refineTermCWithDoms] at h
      cases hi : refineTermCWithDoms doms inner with
      | none => simp [hi] at h
      | some inner' =>
          simp only [hi] at h
          by_cases hcond : (isCompactNoVarDom (doms v) && inner' != doms v) = true
          · simp only [hcond, ↓reduceIte] at h
            cases hm : meetTermC inner' (doms v) with
            | none => simp [hm] at h
            | some m =>
                simp only [hm, Option.map_some, Option.some.injEq] at h
                subst h
                simp only [satTermC] at hsat ⊢
                have hspec := (meetTermC_spec ρ t inner' (doms v)).mpr (by rw [hm]; exact hsat.2)
                exact ⟨hsat.1, refineTermCWithDoms_imp doms ρ inner inner' hi t hspec.1⟩
          · simp only [hcond, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
            subst h
            simp only [satTermC] at hsat ⊢
            exact ⟨hsat.1, refineTermCWithDoms_imp doms ρ inner inner' hi t hsat.2⟩
  | .allOf cs, c', h, t, hsat => by
      simp only [refineTermCWithDoms] at h
      cases hp : refineTermCParams doms cs with
      | none => simp [hp] at h
      | some cs' =>
          simp only [hp, Option.bind_some] at h
          have hall : satTermCAll ρ t cs' :=
            (satTermC_intersectAll ρ t cs').mpr (by rw [h]; exact hsat)
          simp only [satTermC]
          exact refineTermCAll_imp doms ρ cs cs' hp t hall
  | .anyOf cs, c', h, t, hsat => by
      simp only [refineTermCWithDoms] at h
      have hany : satTermCAny ρ t (refineTermCAny doms cs) :=
        (satTermC_mkAnyOf ρ t (refineTermCAny doms cs)).mpr (by rw [h]; exact hsat)
      simp only [satTermC]
      exact refineTermCAny_imp doms ρ cs t hany
termination_by c => sizeOf c

private theorem refineTermCParams_imp (doms : VarId → TermConstraint) (ρ : Env) :
    ∀ (cs cs' : List TermConstraint), refineTermCParams doms cs = some cs' →
      ∀ ts, satTermCParams ρ ts cs' → satTermCParams ρ ts cs
  | [], cs', h, ts, hsat => by
      simp only [refineTermCParams, Option.some.injEq] at h; subst h; exact hsat
  | c :: cs, cs', h, ts, hsat => by
      simp only [refineTermCParams] at h
      cases h1 : refineTermCWithDoms doms c with
      | none => simp [h1] at h
      | some c1 =>
          cases h2 : refineTermCParams doms cs with
          | none => simp [h1, h2] at h
          | some cs1 =>
              simp only [h1, h2, Option.some.injEq] at h; subst h
              cases ts with
              | nil => simp [satTermCParams] at hsat
              | cons t ts' =>
                  simp only [satTermCParams] at hsat ⊢
                  exact ⟨refineTermCWithDoms_imp doms ρ c c1 h1 t hsat.1,
                    refineTermCParams_imp doms ρ cs cs1 h2 ts' hsat.2⟩
termination_by cs => sizeOf cs

private theorem refineTermCAll_imp (doms : VarId → TermConstraint) (ρ : Env) :
    ∀ (cs cs' : List TermConstraint), refineTermCParams doms cs = some cs' →
      ∀ t, satTermCAll ρ t cs' → satTermCAll ρ t cs
  | [], cs', h, _, _ => by simp [satTermCAll]
  | c :: cs, cs', h, t, hsat => by
      simp only [refineTermCParams] at h
      cases h1 : refineTermCWithDoms doms c with
      | none => simp [h1] at h
      | some c1 =>
          cases h2 : refineTermCParams doms cs with
          | none => simp [h1, h2] at h
          | some cs1 =>
              simp only [h1, h2, Option.some.injEq] at h; subst h
              simp only [satTermCAll] at hsat ⊢
              exact ⟨refineTermCWithDoms_imp doms ρ c c1 h1 t hsat.1,
                refineTermCAll_imp doms ρ cs cs1 h2 t hsat.2⟩
termination_by cs => sizeOf cs

private theorem refineTermCAny_imp (doms : VarId → TermConstraint) (ρ : Env) :
    ∀ (cs : List TermConstraint) (t : Term),
      satTermCAny ρ t (refineTermCAny doms cs) → satTermCAny ρ t cs
  | [], _, hsat => by simpa [refineTermCAny] using hsat
  | c :: cs, t, hsat => by
      simp only [refineTermCAny] at hsat
      cases h1 : refineTermCWithDoms doms c with
      | none =>
          simp only [h1] at hsat
          simp only [satTermCAny]
          exact Or.inr (refineTermCAny_imp doms ρ cs t hsat)
      | some c1 =>
          simp only [h1, satTermCAny] at hsat
          simp only [satTermCAny]
          cases hsat with
          | inl hc => exact Or.inl (refineTermCWithDoms_imp doms ρ c c1 h1 t hc)
          | inr hr => exact Or.inr (refineTermCAny_imp doms ρ cs t hr)
termination_by cs => sizeOf cs
end

mutual
private theorem refineTermCWithDoms_complete (doms : VarId → TermConstraint) (ρ : Env)
    (hdom : ∀ v, satTermC ρ (ρ.tVal v) (doms v)) :
    ∀ (c : TermConstraint) (t : Term), satTermC ρ t c →
      match refineTermCWithDoms doms c with
      | some c' => satTermC ρ t c'
      | none    => False
  | .any, _, _ => by simp [refineTermCWithDoms, satTermC]
  | .eqConst t₀, _, hsat => by simpa [refineTermCWithDoms] using hsat
  | .base _ _, _, hsat | .test _, _, hsat => by simpa [refineTermCWithDoms] using hsat
  | .intVal e, _, hsat => by simpa [refineTermCWithDoms] using hsat
  | .param d n pcs, t, hsat => by
      cases t with
      | ctor d' n' ts =>
          simp only [satTermC] at hsat
          rcases hsat with ⟨rfl, rfl, hps⟩
          have hp := refineTermCParams_complete doms ρ hdom pcs ts hps
          simp only [refineTermCWithDoms]
          cases h : refineTermCParams doms pcs with
          | none => rw [h] at hp; exact hp
          | some pcs' =>
              simp only [h] at hp
              simp only [Option.map_some, satTermC]
              exact ⟨trivial, trivial, hp⟩
      | _ => simp [satTermC] at hsat
  | .listOf e len?, t, hsat => by
      cases t with
      | list ts =>
          unfold satTermC at hsat
          dsimp only at hsat
          simp only [refineTermCWithDoms]
          cases he : refineTermCWithDoms doms e with
          | some e' =>
              unfold satTermC; dsimp only
              refine ⟨?_, hsat.2⟩
              have hl : ∀ xs, satTermCListOf ρ xs e → satTermCListOf ρ xs e' := by
                intro xs
                induction xs with
                | nil => intro _; simp [satTermCListOf]
                | cons x xs ih =>
                    intro hx; simp only [satTermCListOf] at hx ⊢
                    have h1 := refineTermCWithDoms_complete doms ρ hdom e x hx.1
                    rw [he] at h1
                    exact ⟨h1, ih hx.2⟩
              exact hl ts hsat.1
          | none =>
              unfold satTermC; dsimp only
              refine ⟨?_, hsat.2⟩
              cases ts with
              | nil => simp [satTermCListOf]
              | cons x xs =>
                  have hx := hsat.1
                  simp only [satTermCListOf] at hx
                  have h1 := refineTermCWithDoms_complete doms ρ hdom e x hx.1
                  rw [he] at h1
                  exact False.elim h1
      | _ => unfold satTermC at hsat; cases hsat
  | .var v inner, t, hsat => by
      simp only [satTermC] at hsat
      rcases hsat with ⟨hvt, hi⟩
      have hih := refineTermCWithDoms_complete doms ρ hdom inner t hi
      simp only [refineTermCWithDoms]
      cases h1 : refineTermCWithDoms doms inner with
      | none => rw [h1] at hih; exact hih
      | some inner' =>
          rw [h1] at hih
          by_cases hcond : (isCompactNoVarDom (doms v) && inner' != doms v) = true
          · simp only [hcond, ↓reduceIte]
            have hdv : satTermC ρ t (doms v) := hvt ▸ hdom v
            have hm := (meetTermC_spec ρ t inner' (doms v)).mp ⟨hih, hdv⟩
            cases h2 : meetTermC inner' (doms v) with
            | none => rw [h2] at hm; exact hm
            | some m =>
                rw [h2] at hm
                simp only [Option.map_some, satTermC]
                exact ⟨hvt, hm⟩
          · simp only [hcond, Bool.false_eq_true, ↓reduceIte, satTermC]
            exact ⟨hvt, hih⟩
  | .allOf cs, t, hsat => by
      simp only [satTermC] at hsat
      have ha := refineTermCAll_complete doms ρ hdom cs t hsat
      simp only [refineTermCWithDoms]
      cases h : refineTermCParams doms cs with
      | none => simp only [h] at ha
      | some cs' =>
          simp only [h] at ha
          simp only [Option.bind_some]
          exact (satTermC_intersectAll ρ t cs').mp ha
  | .anyOf cs, t, hsat => by
      simp only [satTermC] at hsat
      have ha := refineTermCAny_complete doms ρ hdom cs t hsat
      simp only [refineTermCWithDoms]
      exact (satTermC_mkAnyOf ρ t (refineTermCAny doms cs)).mp ha
termination_by c => sizeOf c

private theorem refineTermCParams_complete (doms : VarId → TermConstraint) (ρ : Env)
    (hdom : ∀ v, satTermC ρ (ρ.tVal v) (doms v)) :
    ∀ (cs : List TermConstraint) (ts : List Term), satTermCParams ρ ts cs →
      match refineTermCParams doms cs with
      | some cs' => satTermCParams ρ ts cs'
      | none     => False
  | [], ts, hsat => by simpa [refineTermCParams] using hsat
  | c :: cs, ts, hsat => by
      cases ts with
      | nil => simp [satTermCParams] at hsat
      | cons t ts' =>
          simp only [satTermCParams] at hsat
          have h1 := refineTermCWithDoms_complete doms ρ hdom c t hsat.1
          have h2 := refineTermCParams_complete doms ρ hdom cs ts' hsat.2
          simp only [refineTermCParams]
          cases hc : refineTermCWithDoms doms c with
          | none => simp only [hc] at h1
          | some c1 =>
              simp only [hc] at h1
              cases hcs : refineTermCParams doms cs with
              | none => simp only [hcs] at h2
              | some cs1 =>
                  simp only [hcs] at h2
                  simp only [satTermCParams]
                  exact ⟨h1, h2⟩
termination_by cs => sizeOf cs

private theorem refineTermCAll_complete (doms : VarId → TermConstraint) (ρ : Env)
    (hdom : ∀ v, satTermC ρ (ρ.tVal v) (doms v)) :
    ∀ (cs : List TermConstraint) (t : Term), satTermCAll ρ t cs →
      match refineTermCParams doms cs with
      | some cs' => satTermCAll ρ t cs'
      | none     => False
  | [], _, _ => by simp [refineTermCParams, satTermCAll]
  | c :: cs, t, hsat => by
      simp only [satTermCAll] at hsat
      have h1 := refineTermCWithDoms_complete doms ρ hdom c t hsat.1
      have h2 := refineTermCAll_complete doms ρ hdom cs t hsat.2
      simp only [refineTermCParams]
      cases hc : refineTermCWithDoms doms c with
      | none => simp only [hc] at h1
      | some c1 =>
          simp only [hc] at h1
          cases hcs : refineTermCParams doms cs with
          | none => simp only [hcs] at h2
          | some cs1 =>
              simp only [hcs] at h2
              simp only [satTermCAll]
              exact ⟨h1, h2⟩
termination_by cs => sizeOf cs

private theorem refineTermCAny_complete (doms : VarId → TermConstraint) (ρ : Env)
    (hdom : ∀ v, satTermC ρ (ρ.tVal v) (doms v)) :
    ∀ (cs : List TermConstraint) (t : Term), satTermCAny ρ t cs →
      satTermCAny ρ t (refineTermCAny doms cs)
  | [], _, hsat => by simpa [refineTermCAny] using hsat
  | c :: cs, t, hsat => by
      simp only [satTermCAny] at hsat
      simp only [refineTermCAny]
      cases hsat with
      | inl hc =>
          have h1 := refineTermCWithDoms_complete doms ρ hdom c t hc
          cases hr : refineTermCWithDoms doms c with
          | none => simp only [hr] at h1
          | some c1 => simp only [hr] at h1; simp only [satTermCAny]; exact Or.inl h1
      | inr hrest =>
          have h2 := refineTermCAny_complete doms ρ hdom cs t hrest
          cases refineTermCWithDoms doms c with
          | none => exact h2
          | some _ => simp only [satTermCAny]; exact Or.inr h2
termination_by cs => sizeOf cs
end

/-- Normalize a declaration before it is copied into each group and graph use. -/
def TermConstraint.normalize (c : TermConstraint) : TermConstraint :=
  (refineTermCWithDoms (fun _ => .any) c).getD (.anyOf [])

theorem TermConstraint.normalize_iff (ρ : Env) (t : Term) (c : TermConstraint) :
    satTermC ρ t c.normalize ↔ satTermC ρ t c := by
  have complete := refineTermCWithDoms_complete (fun _ => .any) ρ
    (by intro; simp [satTermC]) c t
  unfold normalize
  cases h : refineTermCWithDoms (fun _ => .any) c with
  | none =>
    rw [h] at complete
    simp [satTermC, satTermCAny, show ¬ satTermC ρ t c from complete]
  | some m =>
    rw [h] at complete
    exact ⟨refineTermCWithDoms_imp _ ρ c m h t, complete⟩

#print axioms TermConstraint.normalize_iff

private def refineConstraintWithDoms (doms : VarId → TermConstraint) : Constraint → Constraint
  | .termSat v tc =>
      match refineTermCWithDoms doms tc with
      | some tc' => .termSat v tc'
      | none     => .termSat v (.anyOf [])
  | other => other

/-- Refine every `.termSat` constraint in `cs` against the known var-free domains in `cs`. -/
def refineCoreWithDoms (cs : List Constraint) : List Constraint :=
  cs.map (refineConstraintWithDoms (lookupCoreDom cs))

theorem satCore_refineCoreWithDoms (ρ : Env) (cs : List Constraint) :
    satCore ρ (refineCoreWithDoms cs) ↔ satCore ρ cs := by
  constructor
  · intro href c hc
    have hmem : refineConstraintWithDoms (lookupCoreDom cs) c ∈ refineCoreWithDoms cs :=
      List.mem_map_of_mem hc
    have hsat := href _ hmem
    cases c with
    | termSat v tc =>
        simp only [refineConstraintWithDoms] at hsat
        cases hr : refineTermCWithDoms (lookupCoreDom cs) tc with
        | none =>
            simp only [hr, satConstraint, satTermC, satTermCAny] at hsat
        | some tc' =>
            simp only [hr, satConstraint] at hsat ⊢
            exact refineTermCWithDoms_imp (lookupCoreDom cs) ρ tc tc' hr (ρ.tVal v) hsat
    | termEq _ _ | compatShp _ _ | rangeSat _ _ | rangeEq _ _
    | rangeAt _ _ _ | rangeLenEq _ _ | intRel _ _ _ | dimSum _ _ _ =>
        simpa [refineConstraintWithDoms] using hsat
  · intro hsat c' hc'
    unfold refineCoreWithDoms at hc'
    rw [List.mem_map] at hc'
    obtain ⟨c, hc, rfl⟩ := hc'
    have hsc := hsat c hc
    have hdom : ∀ v, satTermC ρ (ρ.tVal v) (lookupCoreDom cs v) :=
      fun v => lookupCoreDom_sound ρ cs v hsat
    cases c with
    | termSat v tc =>
        simp only [refineConstraintWithDoms]
        have hcomp := refineTermCWithDoms_complete (lookupCoreDom cs) ρ hdom tc (ρ.tVal v) hsc
        cases hr : refineTermCWithDoms (lookupCoreDom cs) tc with
        | none => simp only [hr] at hcomp
        | some tc' => simp only [hr] at hcomp; exact hcomp
    | termEq _ _ | compatShp _ _ | rangeSat _ _ | rangeEq _ _
    | rangeAt _ _ _ | rangeLenEq _ _ | intRel _ _ _ | dimSum _ _ _ =>
        simpa [refineConstraintWithDoms] using hsc

structure CanonicalResult where
  formula   : Formula
  unsat     : Bool
  diffEdges : List DiffEdge
  deriving Repr

def canonRound (ext : ExtVars) (Φ : Formula) : Formula × Bool :=
  let Φ1 := elimLoop ext (Φ.core.length + 16) Φ
  let core2 := unpackCore Φ1.core
  match mergeTermSats core2 with
  | none => (Φ1, true)
  | some core3 =>
      let core3b := refineCoreWithDoms core3
      let extra := propagateDerived core3b
      let Φ4 : Formula := ⟨core3b ++ extra, Φ1.opaques⟩
      let Φ5 := elimLoop ext (Φ4.core.length + 16) Φ4
      let core6 := unpackCore Φ5.core
      match mergeTermSats core6 with
      | none => (Φ5, true)
      | some core7 =>
          let core7b := refineCoreWithDoms core7
          let diff := closeDiffEdges (extractDiffEdges core7b)
          let uns := checkCoreContradiction core7b diff
          (⟨core7b, Φ5.opaques⟩, uns)

theorem canonRound_spec (ext : ExtVars) (Φ : Formula) :
    Formula.ExtEquiv ext Φ (canonRound ext Φ).1 ∧
    ((canonRound ext Φ).2 = true → ∀ ρ, ¬ satCore ρ (canonRound ext Φ).1.core) := by
  unfold canonRound
  dsimp only
  have h1 := elimLoop_extEquiv ext (Φ.core.length + 16) Φ
  generalize hΦ1 : elimLoop ext (Φ.core.length + 16) Φ = Φ1 at h1 ⊢
  cases hm1 : mergeTermSats (unpackCore Φ1.core) with
  | none =>
      refine ⟨h1, fun _ ρ hsat => ?_⟩
      have hspec := mergeTermSats_spec ρ (unpackCore Φ1.core)
      rw [hm1] at hspec
      exact hspec.mp ((satCore_unpackCore ρ Φ1.core).mpr hsat)
  | some core3 =>
      dsimp only
      have h13 : Formula.ExtEquiv ext Φ1 ⟨core3, Φ1.opaques⟩ := by
        refine Formula.ExtEquiv.of_satCore_iff ?_ rfl
        intro ρ
        have hm := mergeTermSats_spec ρ (unpackCore Φ1.core)
        rw [hm1] at hm
        exact (satCore_unpackCore ρ Φ1.core).symm.trans hm
      have h33b : Formula.ExtEquiv ext ⟨core3, Φ1.opaques⟩ ⟨refineCoreWithDoms core3, Φ1.opaques⟩ :=
        Formula.ExtEquiv.of_satCore_iff (fun ρ => (satCore_refineCoreWithDoms ρ core3).symm) rfl
      have h34 : Formula.ExtEquiv ext ⟨refineCoreWithDoms core3, Φ1.opaques⟩
          ⟨refineCoreWithDoms core3 ++ propagateDerived (refineCoreWithDoms core3), Φ1.opaques⟩ :=
        Formula.ExtEquiv.addImplied (fun ρ hsat => propagateDerived_sound ρ (refineCoreWithDoms core3) hsat)
      have h45 := elimLoop_extEquiv ext
        ((refineCoreWithDoms core3 ++ propagateDerived (refineCoreWithDoms core3)).length + 16)
        ⟨refineCoreWithDoms core3 ++ propagateDerived (refineCoreWithDoms core3), Φ1.opaques⟩
      generalize hΦ5 : elimLoop ext
        ((refineCoreWithDoms core3 ++ propagateDerived (refineCoreWithDoms core3)).length + 16)
        ⟨refineCoreWithDoms core3 ++ propagateDerived (refineCoreWithDoms core3), Φ1.opaques⟩ = Φ5 at h45 ⊢
      cases hm2 : mergeTermSats (unpackCore Φ5.core) with
      | none =>
          dsimp only
          refine ⟨h1.trans (h13.trans (h33b.trans (h34.trans h45))), fun _ ρ hsat => ?_⟩
          have hspec := mergeTermSats_spec ρ (unpackCore Φ5.core)
          rw [hm2] at hspec
          exact hspec.mp ((satCore_unpackCore ρ Φ5.core).mpr hsat)
      | some core7 =>
          dsimp only
          have h57 : Formula.ExtEquiv ext Φ5 ⟨core7, Φ5.opaques⟩ := by
            refine Formula.ExtEquiv.of_satCore_iff ?_ rfl
            intro ρ
            have hm := mergeTermSats_spec ρ (unpackCore Φ5.core)
            rw [hm2] at hm
            exact (satCore_unpackCore ρ Φ5.core).symm.trans hm
          have h77b : Formula.ExtEquiv ext ⟨core7, Φ5.opaques⟩ ⟨refineCoreWithDoms core7, Φ5.opaques⟩ :=
            Formula.ExtEquiv.of_satCore_iff (fun ρ => (satCore_refineCoreWithDoms ρ core7).symm) rfl
          refine ⟨h1.trans (h13.trans (h33b.trans (h34.trans (h45.trans (h57.trans h77b))))), ?_⟩
          intro huns ρ hsat
          have hcf := checkCoreContradiction_sound ρ (refineCoreWithDoms core7) hsat
          rw [huns] at hcf; cases hcf

def canonLoop (ext : ExtVars) : Nat → Formula → Formula × Bool
  | 0, Φ => (Φ, false)
  | k + 1, Φ =>
      let (Φ', uns) := canonRound ext Φ
      if uns then (Φ', true)
      else if Φ'.core == Φ.core then (Φ', false)
      else canonLoop ext k Φ'

theorem canonLoop_spec (ext : ExtVars) :
    ∀ (k : Nat) (Φ : Formula),
      Formula.ExtEquiv ext Φ (canonLoop ext k Φ).1 ∧
      ((canonLoop ext k Φ).2 = true → ∀ ρ, ¬ satCore ρ (canonLoop ext k Φ).1.core)
  | 0, Φ => ⟨Formula.ExtEquiv.refl ext Φ, fun h => by cases h⟩
  | k + 1, Φ => by
      simp only [canonLoop]
      have ⟨heq, huns⟩ := canonRound_spec ext Φ
      cases hr : canonRound ext Φ with
      | mk Φ' uns =>
          rw [hr] at heq huns
          dsimp only at heq huns
          cases uns with
          | true => exact ⟨heq, huns⟩
          | false =>
              dsimp only
              by_cases hfix : Φ'.core == Φ.core
              · simp only [hfix, ↓reduceIte]
                exact ⟨heq, fun h => by cases h⟩
              · simp only [hfix, Bool.false_eq_true, ↓reduceIte]
                have ⟨heq2, huns2⟩ := canonLoop_spec ext k Φ'
                exact ⟨heq.trans heq2, huns2⟩

def canonicalize (ext : ExtVars) (Φ : Formula) (rounds : Nat := 8) : CanonicalResult :=
  let (Φ', uns) := canonLoop ext rounds Φ
  let diff := closeDiffEdges (extractDiffEdges Φ'.core)
  let unsFinal := uns || checkCoreContradiction Φ'.core diff
  { formula := Φ', unsat := unsFinal, diffEdges := diff }

theorem canonicalize_extEquiv (ext : ExtVars) (Φ : Formula) (rounds : Nat := 8) :
    Formula.ExtEquiv ext Φ (canonicalize ext Φ rounds).formula :=
  (canonLoop_spec ext rounds Φ).1

theorem canonicalize_unsat_sound (ext : ExtVars) (Φ : Formula) (rounds : Nat := 8)
    (huns : (canonicalize ext Φ rounds).unsat = true) :
    ∀ ρ, ¬ satCore ρ (canonicalize ext Φ rounds).formula.core := by
  simp only [canonicalize, Bool.or_eq_true] at huns
  intro ρ hsat
  cases huns with
  | inl h1 => exact (canonLoop_spec ext rounds Φ).2 h1 ρ hsat
  | inr h2 =>
      have hcf := checkCoreContradiction_sound ρ (canonLoop ext rounds Φ).1.core hsat
      rw [h2] at hcf; cases hcf

theorem canonicalize_unsat_orig_no_accept (ext : ExtVars) (Φ : Formula) (rounds : Nat := 8)
    (huns : (canonicalize ext Φ rounds).unsat = true) :
    ∀ 𝒪 ρ, ¬ Φ.Accepts 𝒪 ρ := by
  intro 𝒪 ρ hacc
  have hex : Φ.ExistsAccepts ext 𝒪 ρ := ⟨ρ, Env.agreeOnExt_refl ext ρ, hacc⟩
  have hex' := ((canonicalize_extEquiv ext Φ rounds).1 𝒪 ρ).mp hex
  rcases hex' with ⟨ρ', _, hacc'⟩
  exact canonicalize_unsat_sound ext Φ rounds huns ρ' hacc'.1

theorem canonicalize_diffEdges_sound (ext : ExtVars) (Φ : Formula) (rounds : Nat := 8)
    (ρ : Env) (hsat : satCore ρ (canonicalize ext Φ rounds).formula.core) :
    ∀ e ∈ (canonicalize ext Φ rounds).diffEdges, diffEdgeHolds ρ e :=
  closeDiffEdges_sound ρ _ (extractDiffEdges_sound ρ _ hsat)

-- ============================================================================
-- 7. Principal-Signature Projections & 6-Family Typeclass Synthesis
-- ============================================================================

structure PortProjection where
  slotName : String
  varId    : VarId
  domain   : TermConstraint
  deriving Repr

structure InterPortEq where
  lhs : VarId
  rhs : VarId
  deriving DecidableEq, Repr

structure IntBoundProjection where
  varId  : VarId
  lower? : Option Int
  upper? : Option Int
  deriving DecidableEq, Repr

structure IntOrderProjection where
  lhs    : VarId
  rhs    : VarId
  strict : Bool
  deriving DecidableEq, Repr

def lookupPortDomain (cs : List Constraint) (v : VarId) : TermConstraint :=
  match cs.find? (fun c => match c with | .termSat u _ => u == v | _ => false) with
  | some (.termSat _ tc) => tc
  | _ => .any

theorem lookupPortDomain_sound (ρ : Env) (cs : List Constraint) (v : VarId)
    (hsat : satCore ρ cs) :
    satTermC ρ (ρ.tVal v) (lookupPortDomain cs v) := by
  simp only [lookupPortDomain]
  cases h : cs.find? (fun c => match c with | .termSat u _ => u == v | _ => false) with
  | none => simp [satTermC]
  | some c =>
      have hmem := List.mem_of_find?_eq_some h
      have hpred := List.find?_some h
      cases c with
      | termSat u tc =>
          simp only [_root_.beq_iff_eq] at hpred
          subst hpred
          exact hsat _ hmem
      | _ => simp at hpred

def extractInterPortEqs (ext : ExtVars) (cs : List Constraint) : List InterPortEq :=
  cs.filterMap fun c =>
    match c with
    | .termEq v₁ v₂ =>
        if ext.tVars.contains v₁ && ext.tVars.contains v₂ && v₁ != v₂ then
          some ⟨v₁, v₂⟩
        else none
    | _ => none

theorem extractInterPortEqs_sound (ρ : Env) (ext : ExtVars) (cs : List Constraint)
    (hsat : satCore ρ cs) :
    ∀ eq ∈ extractInterPortEqs ext cs, ρ.tVal eq.lhs = ρ.tVal eq.rhs := by
  intro eq heq
  simp only [extractInterPortEqs, List.mem_filterMap] at heq
  rcases heq with ⟨c, hc, hopt⟩
  cases c with
  | termEq v₁ v₂ =>
      by_cases hcond : ext.tVars.contains v₁ && ext.tVars.contains v₂ && v₁ != v₂
      · simp only [hcond, ↓reduceIte, Option.some.injEq] at hopt
        subst hopt; exact hsat _ hc
      · simp only [hcond] at hopt; cases hopt
  | _ => cases hopt

def extractIntOrders (edges : List DiffEdge) : List IntOrderProjection :=
  edges.filterMap fun (u, v, w) =>
    if u != zeroNode && v != zeroNode && u != v then
      if w ≤ -1 then some ⟨u, v, true⟩
      else if w == 0 then some ⟨u, v, false⟩
      else none
    else none

theorem extractIntOrders_sound (ρ : Env) (edges : List DiffEdge)
    (hes : ∀ e ∈ edges, diffEdgeHolds ρ e) :
    ∀ ord ∈ extractIntOrders edges,
      if ord.strict then ρ.iVal ord.lhs < ρ.iVal ord.rhs
      else ρ.iVal ord.lhs ≤ ρ.iVal ord.rhs := by
  intro ord hord
  simp only [extractIntOrders, List.mem_filterMap] at hord
  rcases hord with ⟨⟨u, v, w⟩, hmem, hopt⟩
  by_cases hcond : u != zeroNode && v != zeroNode && u != v
  · simp only [hcond, ↓reduceIte] at hopt
    simp only [Bool.and_eq_true, bne_iff_ne] at hcond
    have hu : (u == zeroNode) = false := Bool.eq_false_iff.mpr (fun h => hcond.1.1 (_root_.beq_iff_eq.mp h))
    have hv : (v == zeroNode) = false := Bool.eq_false_iff.mpr (fun h => hcond.1.2 (_root_.beq_iff_eq.mp h))
    have hh := hes (u, v, w) hmem
    simp only [diffEdgeHolds, evalDiffNode, hu, hv, Bool.false_eq_true, ↓reduceIte] at hh
    split at hopt
    · rename_i hlt; injection hopt with h; subst h; simp only [↓reduceIte]; omega
    · split at hopt
      · rename_i h0; injection hopt with h; subst h; simp only [Bool.false_eq_true, ↓reduceIte]
        have hw : w = 0 := _root_.beq_iff_eq.mp h0; omega
      · cases hopt
  · simp [hcond] at hopt

def extractIntBounds (edges : List DiffEdge) : List IntBoundProjection :=
  let vars := (edges.foldl (fun acc (u, v, _) =>
    let a1 := if u != zeroNode && !acc.contains u then u :: acc else acc
    if v != zeroNode && !a1.contains v then v :: a1 else a1) []).reverse
  vars.map fun v =>
    let lo? := edges.foldl (fun best (a, b, w) =>
      if a == zeroNode && b == v then
        match best with
        | none => some (-w)
        | some cur => some (max cur (-w))
      else best) none
    let hi? := edges.foldl (fun best (a, b, w) =>
      if a == v && b == zeroNode then
        match best with
        | none => some w
        | some cur => some (min cur w)
      else best) none
    ⟨v, lo?, hi?⟩

/-- One pass through explicit term equalities, in either direction. -/
private def termEqStep (core : List Constraint) (reach : List VarId) : List VarId :=
  core.foldl (fun acc c => match c with
    | .termEq u v =>
      if acc.contains u then (if acc.contains v then acc else v :: acc)
      else if acc.contains v then u :: acc else acc
    | _ => acc) reach

private theorem termEqStep_sound (ρ : Env) (core : List Constraint) (src : VarId)
    (hsat : satCore ρ core) (reach : List VarId) (hr : ∀ w ∈ reach, ρ.tVal w = ρ.tVal src) :
    ∀ w ∈ termEqStep core reach, ρ.tVal w = ρ.tVal src := by
  induction core generalizing reach with
  | nil => exact hr
  | cons c cs ih =>
    have hc := hsat c (by simp)
    rw [termEqStep, List.foldl_cons]
    apply ih (fun _ h => hsat _ (List.mem_cons_of_mem _ h))
    cases c <;> try exact hr
    simp only [satConstraint] at hc
    simp only [List.contains_iff_mem]
    split <;> split <;> grind

/-- Equality evidence shared by schema derivation, refinement and concrete builders. -/
def coreImpliesTermEq (core : List Constraint) (src target : VarId) : Bool :=
  let rec go : Nat → List VarId → Bool
    | 0, reach => reach.contains target
    | k + 1, reach =>
      if reach.contains target then true else
      let next := termEqStep core reach
      if next == reach then false else go k next
  go core.length [src]

theorem coreImpliesTermEq_sound (ρ : Env) (core : List Constraint) (a b : VarId)
    (h : coreImpliesTermEq core a b = true) (hsat : satCore ρ core) :
    ρ.tVal a = ρ.tVal b := by
  have sound (n reach) (hr : ∀ w ∈ reach, ρ.tVal w = ρ.tVal a)
      (ok : coreImpliesTermEq.go core b n reach = true) : ρ.tVal b = ρ.tVal a := by
    induction n generalizing reach with
    | zero => exact hr b (List.contains_iff_mem.mp ok)
    | succ k ih =>
      rw [coreImpliesTermEq.go] at ok
      split at ok
      · exact hr b (List.contains_iff_mem.mp ‹_›)
      · dsimp only at ok
        split at ok
        · contradiction
        · exact ih _ (termEqStep_sound ρ core a hsat reach hr) ok
  exact (sound core.length [a] (by simp) h).symm

/-- A builder can determine a result from a fixed type or a provably equal
    operand. An interface flag alone supplies no executable type evidence. -/
def resultTypeSource? {α : Type} (core : List Constraint) (result : VarId)
    (inputs : List (VarId × α)) : Option (Term ⊕ α) :=
  match lookupPortDomain core result with
  | .eqConst t => some (.inl t)
  | _ => (inputs.find? fun p => coreImpliesTermEq core result p.1).map (Sum.inr ∘ Prod.snd)

theorem resultTypeSource_sound {α : Type} (core : List Constraint) (result : VarId)
    (inputs : List (VarId × α)) (src : Term ⊕ α)
    (h : resultTypeSource? core result inputs = some src) (ρ : Env) (hs : satCore ρ core) :
    match src with
    | .inl t => ρ.tVal result = t
    | .inr v => ∃ x, (x, v) ∈ inputs ∧ ρ.tVal result = ρ.tVal x := by
  unfold resultTypeSource? at h
  split at h
  · rename_i t ht
    cases h
    simpa only [ht, satTermC] using lookupPortDomain_sound ρ core result hs
  · obtain ⟨⟨x, v⟩, hx, rfl⟩ := Option.map_eq_some_iff.mp h
    have heq := List.find?_some hx
    exact ⟨x, List.mem_of_find?_eq_some hx, coreImpliesTermEq_sound ρ core result x heq hs⟩

def allVarsTermEq (vars : List VarId) (cs : List Constraint) : Bool :=
  match vars with
  | [] => false
  | v :: rest => rest.all (coreImpliesTermEq cs v)

theorem allVarsTermEq_sound (ρ : Env) (vars : List VarId) (cs : List Constraint)
    (hsat : satCore ρ cs) (hall : allVarsTermEq vars cs = true) :
    ∀ v₁ ∈ vars, ∀ v₂ ∈ vars, ρ.tVal v₁ = ρ.tVal v₂ := by
  cases vars with
  | nil => simp
  | cons v vs =>
    have same : ∀ w ∈ v :: vs, ρ.tVal v = ρ.tVal w :=
      List.forall_mem_cons.mpr ⟨rfl, fun w hw => coreImpliesTermEq_sound ρ cs v w
        (List.all_eq_true.mp hall w hw) hsat⟩
    exact fun _ h₁ _ h₂ => (same _ h₁).symm.trans (same _ h₂)

def findTermRep (cs : List Constraint) (v : VarId) : VarId :=
  match cs.find? (fun c => match c with | .termEq x _ => x == v | _ => false) with
  | some (.termEq _ r) => r
  | _ => v

theorem findTermRep_sound (ρ : Env) (cs : List Constraint) (v : VarId)
    (hsat : satCore ρ cs) :
    ρ.tVal v = ρ.tVal (findTermRep cs v) := by
  unfold findTermRep
  cases h : cs.find? (fun c => match c with | .termEq x _ => x == v | _ => false) with
  | none => rfl
  | some c =>
      have hmem := List.mem_of_find?_eq_some h
      have hpred := List.find?_some h
      cases c with
      | termEq x r =>
          simp only [_root_.beq_iff_eq] at hpred
          subst hpred
          exact hsat _ hmem
      | _ => simp at hpred

abbrev coreTermVarsEq := coreImpliesTermEq

theorem coreTermVarsEq_sound (ρ : Env) (cs : List Constraint) (u v : VarId)
    (hsat : satCore ρ cs) (heq : coreTermVarsEq cs u v = true) : ρ.tVal u = ρ.tVal v :=
  coreImpliesTermEq_sound ρ cs u v heq hsat

def detectInferableResults (b : CompositeBoundary) (cs : List Constraint) : List Nat :=
  let inputs := (b.operands.filterMap fun p => p.1.elemVar?).map fun x => (x, x)
  b.results.zipIdx.filterMap fun ((slot, _), idx) => slot.elemVar?.bind fun rv =>
    if (resultTypeSource? cs rv inputs).isSome then some idx else none

structure DerivedComposite where
  schema        : OpSchema
  unsat         : Bool
  wellFormed    : Bool
  wfVerdict     : Verdict
  wfDiagnostics : List WFDiagnostic := []
  environmentChecks : List (EnvironmentUse × Verdict) := []
  portDomains   : List PortProjection
  interPortEqs  : List InterPortEq
  intBounds     : List IntBoundProjection
  intOrders     : List IntOrderProjection
  localAllocs   : List ValueId
  escapingVals  : List ValueId
  deriving Repr

/-- An unknown aggregate still contains individual allocation declarations.
    Results of unknown producers are possible allocations, never evidence
    for eliminating effects. Follow the same recursion policy as L6. -/
private def allocationSources (inputs : List ValueId) (r : IRRegion) : List (ValueId × Bool) :=
  r.blocks.flatMap fun b => b.nodes.flatMap fun n =>
    let own := match instantiateNodeOwnEffects n with
      | .unknown => (nodeAllResults n).map (·, false)
      | .known es => (collectLocalAllocs (.known es) inputs).map (·, true)
    if n.schema.mechanisms.effect.recursiveMemoryEffects then
      own ++ n.regions.flatMap (fun child => allocationSources inputs child)
    else own
termination_by sizeOf r
decreasing_by
  have := r.sizeOf_blocks_lt
  have := b.sizeOf_nodes_lt
  have := n.sizeOf_regions_lt
  grind [→ List.sizeOf_lt_of_mem]

/-- The same escape analysis serves derivation and rewrite commit checks. -/
structure EffectSummary where
  effect : EffectMech
  localAllocs : List ValueId
  possibleAllocs : List ValueId
  escapingVals : List ValueId

def CompositeDef.effectSummary (c : CompositeDef) : EffectSummary :=
  let boundInputs := c.boundary.operands.flatMap Prod.snd
  let rawEffects := effectiveEffectsRegion c.body
  let (localAllocs, possibleAllocs) := match rawEffects with
    | .known _ => (collectLocalAllocs rawEffects boundInputs, [])
    | .unknown =>
      let (known, unresolved) := (allocationSources boundInputs c.body).partition Prod.snd
      ((known.map Prod.fst).eraseDups, unresolved.map Prod.fst)
  let boundaryOutputs := c.boundary.results.flatMap Prod.snd ++ c.body.returnRows.flatten
  let escapeEdges := collectEscapeEdgesRegion c.body
  let escapingVals := (computeEscapingValues escapeEdges boundaryOutputs).eraseDups
  let projection := c.effectProjection
  let aliases := boundaryAliases c.boundary escapeEdges c.body.returnRows
  let netEffects := exportEffects projection (eliminateLocalEffects rawEffects localAllocs escapingVals projection.edges)
  let netSpec := effectiveSpecRegion c.body
  let effMech : EffectMech :=
    { effects                := netEffects
      recursiveMemoryEffects := false
      speculatability        := netSpec
      aliasing               := aliases
      forwarding             := projection.forwarding aliases
      elements               := c.elementBindings escapeEdges }
  ⟨effMech, localAllocs, possibleAllocs, escapingVals⟩

/-- Master Composite Derivation (`deriveComposite`):
    1. Builds exact inlined formula (`compositeInlinedFormula c`);
    2. Canonicalizes with exact residual retention (`canonicalize`);
    3. Projects port domains, inter-port equalities, `IntVar` bounds & transitive orders;
    4. Synthesizes all orthogonal MLIR Mechanism families (Placement, Flow, Symbol,
       Effect+Escape+Speculatability+Pure, Segment, Algebraic, Interfaces). -/
def deriveComposite (c : CompositeDef) (rounds : Nat := 8) : DerivedComposite :=
  let ext := c.extVars
  let inlined := compositeInlinedFormula c
  let canon := canonicalize ext inlined rounds
  -- Family 1: Placement (`IsolatedFromAbove`)
  let boundInputs := c.boundary.operands.foldl (fun acc (_, vs) => acc ++ vs) []
  let freeCaps := collectFreeCapturesRegion boundInputs c.body
  let isIso := freeCaps.isEmpty
  -- Family 2: Flow
  let links := c.delegation
  let flowMech : FlowMech := { regionBranches := links.branches, invocationBounds := links.bounds }
  -- Family 3: Symbol Scoping (unresolved external symbol uses!)
  let unresolvedSyms := collectUnresolvedSymUsesRegion c.boundary.isSymbolTable c.body
  let symMech : SymbolMech :=
    { isSymbolTable := c.boundary.isSymbolTable
      symbolDef?    := none
      symbolNameVar := none
      symbolUses    := unresolvedSyms }
  -- Family 4: Fine-grained Recursive Effects + Escape Closure + Speculatability + Pure
  let summary := c.effectSummary
  let effMech := summary.effect
  let netEffects := effMech.effects
  let localAllocs := summary.localAllocs
  let escapingVals := summary.escapingVals
  -- Family 5: Segment Layout
  let numVarOps := (c.boundary.operands.filter fun p => p.1.variadicity != .single).length
  let numVarRes := (c.boundary.results.filter fun p => p.1.variadicity != .single).length
  let segMech : SegmentMech :=
    { attrSizedOperandSegments := numVarOps > 1
      attrSizedResultSegments  := numVarRes > 1 }
  -- Family 6: Algebraic & Inference (`SameOperandsAndResultType`, `InferTypeOpInterface`)
  let allSingle :=
    c.boundary.operands.all (fun p => p.1.variadicity == .single && p.1.elemVar?.isSome) &&
    c.boundary.results.all (fun p => p.1.variadicity == .single && p.1.elemVar?.isSome) &&
    !c.boundary.operands.isEmpty && !c.boundary.results.isEmpty
  let singlePortVars :=
    c.boundary.operands.filterMap (fun p => p.1.elemVar?) ++
    c.boundary.results.filterMap (fun p => p.1.elemVar?)
  let sameType := allSingle && allVarsTermEq singlePortVars canon.formula.core
  let inferable := detectInferableResults c.boundary canon.formula.core
  let algMech : AlgebraicMech :=
    { sameOperandsAndResultType := sameType
      inferableResultSlots      := inferable }
  -- Family 7: keep derived facts distinct from interface declarations.
  let allResultsInferable :=
    !c.boundary.results.isEmpty && inferable.length == c.boundary.results.length
  let noExternalEffects := netEffects.isEmpty
  let dpsTailOps := c.boundary.operands.drop (c.boundary.operands.length - c.boundary.results.length)
  let trailingTypesEqual :=
    !c.boundary.results.isEmpty &&
    c.boundary.operands.length >= c.boundary.results.length &&
    (dpsTailOps.zip c.boundary.results).all fun (opP, resP) =>
      match opP.1.elemVar?, resP.1.elemVar? with
      | some ov, some rv => coreTermVarsEq canon.formula.core ov rv
      | _, _ => false
  let ifaceMech := InterfaceMech.withFacts {} { trailingTypesEqual, noExternalEffects, allResultsInferable }
  -- Port projections
  let opProjs := c.boundary.operands.filterMap fun (slot, _) =>
    slot.elemVar?.map fun v => ⟨slot.name, v, lookupPortDomain canon.formula.core v⟩
  let resProjs := c.boundary.results.filterMap fun (slot, _) =>
    slot.elemVar?.map fun v => ⟨slot.name, v, lookupPortDomain canon.formula.core v⟩
  let propProjs := c.boundary.properties.flatMap fun (pslot, _) =>
    pslot.variables.map fun v => ⟨pslot.name, v, lookupPortDomain canon.formula.core v⟩
  let derivedSchema : OpSchema :=
    { dialect    := c.dialect
      name       := c.name
      operands   := c.boundary.operands.map Prod.fst
      results    := c.boundary.results.map Prod.fst
      properties := c.boundary.properties.map Prod.fst
      regions    := c.boundary.regions.map Prod.fst
      successors := c.boundary.successors
      formula    := canon.formula
      dependencies := c.environmentUses
      mechanisms :=
        { placement  := { isolatedFromAbove := isIso, isTerminator := !c.boundary.successors.isEmpty }
          flow       := flowMech
          symbol     := symMech
          effect     := effMech
          segment    := segMech
          algebraic  := algMech
          interfaces := ifaceMech } }
  let wfRep := diagnoseCompositeWF c
  { schema        := derivedSchema
    unsat         := canon.unsat
    wellFormed    := wfRep.wellFormed
    wfVerdict     := wfRep.verdict
    wfDiagnostics := wfRep.diagnostics
    environmentChecks := wfRep.environmentChecks
    portDomains   := opProjs ++ resProjs ++ propProjs
    interPortEqs  := extractInterPortEqs ext canon.formula.core
    intBounds     := extractIntBounds canon.diffEdges
    intOrders     := extractIntOrders canon.diffEdges
    localAllocs   := localAllocs
    escapingVals  := escapingVals }

end Essence
