module

public import Essence.Unify.Conjunction
import Essence.Unify.MeetSpec

/-! Refine nested variable domains using facts in the same conjunction. -/

public section

namespace Essence

mutual
private def tcHasVar : TermConstraint → Bool
  | .var _ _ => true
  | .product _ pcs => tcHasVarList pcs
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
  | .product k pcs => (refineTermCParams doms pcs).map (.product k)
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
  | .product k pcs, c', h, t, hsat => by
      rw [refineTermCWithDoms] at h
      obtain ⟨ps, hp, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨ts, rfl, sat⟩ := (satTermC_product ..).mp hsat
      exact (satTermC_product ..).mpr ⟨ts, rfl, refineTermCParams_imp doms ρ pcs ps hp ts sat⟩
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
  | .product k pcs, t, hsat => by
      obtain ⟨ts, rfl, sat⟩ := (satTermC_product ..).mp hsat
      have hp := refineTermCParams_complete doms ρ hdom pcs ts sat
      simp only [refineTermCWithDoms]
      cases h : refineTermCParams doms pcs with
      | none => simp [h] at hp
      | some _ => simpa [h, satTermC] using hp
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
    | termEq _ _ | relate _ _ | rangeSat _ _ | rangeEq _ _
    | rangeAt _ _ _ | rangeLenEq _ _ | intRel _ _ _ | sum _ _ _ =>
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
    | termEq _ _ | relate _ _ | rangeSat _ _ | rangeEq _ _
    | rangeAt _ _ _ | rangeLenEq _ _ | intRel _ _ _ | sum _ _ _ =>
        simpa [refineConstraintWithDoms] using hsc

end Essence
