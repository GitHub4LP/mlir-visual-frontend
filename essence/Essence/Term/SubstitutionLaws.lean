module

public import Essence.Term.Substitution
public import Essence.Term.Locality
import all Essence.Term.Substitution

/-! Satisfaction after substitution equals satisfaction in the updated environment. -/

public section

namespace Essence

mutual
theorem satTermC_substT (src dst : VarId) (ρ : Env) :
    ∀ (c : TermConstraint) (t : Term),
      satTermC ρ t (c.substT src dst) ↔ satTermC (ρ.setT src (ρ.tVal dst)) t c
  | .any, _ => by simp [TermConstraint.substT, satTermC]
  | .eqConst _, _ => by simp [TermConstraint.substT, satTermC]
  | .base _ _, _ | .test _, _ => by simp [TermConstraint.substT, satTermC]
  | .product k pcs, t => by
      simp only [TermConstraint.substT, satTermC_product, satTermCParams_substT src dst ρ pcs]
  | .listOf e len?, t => by
      cases t with
      | list ts =>
          simp only [TermConstraint.substT]
          unfold satTermC
          simp only [Env.setT]
          exact and_congr_left fun _ => satTermCListOf_substT src dst ρ e ts
      | _ => simp only [TermConstraint.substT]; unfold satTermC; exact Iff.rfl
  | .intVal _, _ => by simp [TermConstraint.substT, satTermC, Env.setT]
  | .var v inner, t => by
      simp only [TermConstraint.substT, satTermC, Env.setT]
      by_cases h : v == src
      · simp only [h, ↓reduceIte]
        exact and_congr_right fun _ => satTermC_substT src dst ρ inner t
      · simp only [h, Bool.false_eq_true, ↓reduceIte]
        exact and_congr_right fun _ => satTermC_substT src dst ρ inner t
  | .allOf cs, t => by simp only [TermConstraint.substT, satTermC]; exact satTermCAll_substT src dst ρ cs t
  | .anyOf cs, t => by simp only [TermConstraint.substT, satTermC]; exact satTermCAny_substT src dst ρ cs t

theorem satTermCParams_substT (src dst : VarId) (ρ : Env) :
    ∀ (pcs : List TermConstraint) (ts : List Term),
      satTermCParams ρ ts (TermConstraint.substTList src dst pcs) ↔
      satTermCParams (ρ.setT src (ρ.tVal dst)) ts pcs
  | [], [] => by simp [TermConstraint.substTList, satTermCParams]
  | c :: cs, t :: ts => by
      simp only [TermConstraint.substTList, satTermCParams]
      exact and_congr (satTermC_substT src dst ρ c t) (satTermCParams_substT src dst ρ cs ts)
  | [], _ :: _ => by simp [TermConstraint.substTList, satTermCParams]
  | _ :: _, [] => by simp [TermConstraint.substTList, satTermCParams]

theorem satTermCListOf_substT (src dst : VarId) (ρ : Env) (c : TermConstraint) :
    ∀ (ts : List Term),
      satTermCListOf ρ ts (c.substT src dst) ↔
      satTermCListOf (ρ.setT src (ρ.tVal dst)) ts c
  | [] => by simp [satTermCListOf]
  | t :: ts => by
      simp only [satTermCListOf]
      exact and_congr (satTermC_substT src dst ρ c t) (satTermCListOf_substT src dst ρ c ts)

theorem satTermCAll_substT (src dst : VarId) (ρ : Env) :
    ∀ (cs : List TermConstraint) (t : Term),
      satTermCAll ρ t (TermConstraint.substTList src dst cs) ↔
      satTermCAll (ρ.setT src (ρ.tVal dst)) t cs
  | [], _ => by simp [TermConstraint.substTList, satTermCAll]
  | c :: cs, t => by
      simp only [TermConstraint.substTList, satTermCAll]
      exact and_congr (satTermC_substT src dst ρ c t) (satTermCAll_substT src dst ρ cs t)

theorem satTermCAny_substT (src dst : VarId) (ρ : Env) :
    ∀ (cs : List TermConstraint) (t : Term),
      satTermCAny ρ t (TermConstraint.substTList src dst cs) ↔
      satTermCAny (ρ.setT src (ρ.tVal dst)) t cs
  | [], _ => by simp [TermConstraint.substTList, satTermCAny]
  | c :: cs, t => by
      simp only [TermConstraint.substTList, satTermCAny]
      exact or_congr (satTermC_substT src dst ρ c t) (satTermCAny_substT src dst ρ cs t)
end

mutual
theorem satRangeC_substT (src dst : VarId) (ρ : Env) :
    ∀ (rc : RangeConstraint) (ts : List Term),
      satRangeC ρ ts (rc.substT src dst) ↔ satRangeC (ρ.setT src (ρ.tVal dst)) ts rc
  | .anyRange, _ => Iff.rfl
  | .single c, ts => by
      simp only [RangeConstraint.substT, satRangeC]
      exact exists_congr fun t => and_congr_right fun _ => satTermC_substT src dst ρ c t
  | .rangeOf c, ts => satTermCListOf_substT src dst ρ c ts
  | .rangeLen inner le, ts => by
      simp only [RangeConstraint.substT, satRangeC, Env.setT]
      exact and_congr_left fun _ => satRangeC_substT src dst ρ inner ts
  | .rangeVar r inner, ts => by
      simp only [RangeConstraint.substT, satRangeC, Env.setT]
      exact and_congr_right fun _ => satRangeC_substT src dst ρ inner ts
  | .concat parts, ts => satRangeConcat_substT src dst ρ parts ts

theorem satRangeConcat_substT (src dst : VarId) (ρ : Env) :
    ∀ (parts : List RangeConstraint) (ts : List Term),
      satRangeConcat ρ ts (RangeConstraint.substTList src dst parts) ↔
      satRangeConcat (ρ.setT src (ρ.tVal dst)) ts parts
  | [], _ => Iff.rfl
  | p :: ps, ts => by
      simp only [RangeConstraint.substTList, satRangeConcat]
      exact exists_congr fun pre => exists_congr fun suf =>
        and_congr_right fun _ =>
          and_congr (satRangeC_substT src dst ρ p pre) (satRangeConcat_substT src dst ρ ps suf)
end

theorem satConstraint_substT (src dst : VarId) (ρ : Env) (c : Constraint) :
    satConstraint ρ (c.substT src dst) ↔ satConstraint (ρ.setT src (ρ.tVal dst)) c := by
  cases c with
  | termSat v tc =>
      simp only [Constraint.substT, satConstraint, Env.setT]
      by_cases h : v == src
      · simp only [h, ↓reduceIte]; exact satTermC_substT src dst ρ tc (ρ.tVal dst)
      · simp only [h, Bool.false_eq_true, ↓reduceIte]; exact satTermC_substT src dst ρ tc (ρ.tVal v)
  | termEq v₁ v₂ =>
      simp only [Constraint.substT, satConstraint, Env.setT]
      by_cases h1 : v₁ == src <;> by_cases h2 : v₂ == src <;> simp [h1, h2]
  | relate p xs =>
      simp only [Constraint.substT, satConstraint, BindingRef.rename_values]
      simp [Function.comp_def, Env.setT, apply_ite]
  | rangeSat r rc =>
      simp only [Constraint.substT, satConstraint, Env.setT]
      exact satRangeC_substT src dst ρ rc (ρ.rVal r)
  | rangeEq _ _ => simp [Constraint.substT, satConstraint, Env.setT]
  | rangeAt r idx v =>
      simp only [Constraint.substT, satConstraint, Env.setT]
      by_cases h : v == src <;> simp [h]
  | rangeLenEq _ _ => simp [Constraint.substT, satConstraint, Env.setT]
  | intRel _ _ _ => simp [Constraint.substT, satConstraint, Env.setT]
  | sum r p out =>
      simp only [Constraint.substT, satConstraint, BindingRef.family_rename, Env.setT]
      have eq : ρ.tVal ∘ (fun x => if x == src then dst else x) =
          (fun x => if x == src then ρ.tVal dst else ρ.tVal x) := by
        funext x
        by_cases h : x == src <;> simp only [Function.comp_apply, h, ↓reduceIte, Bool.false_eq_true]
      rw [eq]; rfl

-- Integer substitution preservation
mutual
theorem satTermC_substI (src : VarId) (repl : IntExpr) (ρ : Env) :
    ∀ (c : TermConstraint) (t : Term),
      satTermC ρ t (c.substI src repl) ↔ satTermC (ρ.setI src (repl.eval ρ.iVal)) t c
  | .any, _ => by simp [TermConstraint.substI, satTermC]
  | .eqConst _, _ => by simp [TermConstraint.substI, satTermC]
  | .base _ _, _ | .test _, _ => by simp [TermConstraint.substI, satTermC]
  | .product k pcs, t => by
      simp only [TermConstraint.substI, satTermC_product, satTermCParams_substI src repl ρ pcs]
  | .listOf e len?, t => by
      cases t with
      | list ts =>
          simp only [TermConstraint.substI]
          unfold satTermC
          have h1 := satTermCListOf_substI src repl ρ e ts
          cases len? with
          | none =>
              simp only [Option.map_none]
              exact and_congr_left fun _ => h1
          | some le =>
              simp only [Option.map_some, Env.setI, IntExpr.eval_substVar]
              exact and_congr_left fun _ => h1
      | _ => simp only [TermConstraint.substI]; unfold satTermC; exact Iff.rfl
  | .intVal e, _ => by
      simp only [TermConstraint.substI, satTermC, Env.setI, IntExpr.eval_substVar]
  | .var v inner, t => by
      simp only [TermConstraint.substI, satTermC, Env.setI]
      exact and_congr_right fun _ => satTermC_substI src repl ρ inner t
  | .allOf cs, t => by simp only [TermConstraint.substI, satTermC]; exact satTermCAll_substI src repl ρ cs t
  | .anyOf cs, t => by simp only [TermConstraint.substI, satTermC]; exact satTermCAny_substI src repl ρ cs t

theorem satTermCParams_substI (src : VarId) (repl : IntExpr) (ρ : Env) :
    ∀ (pcs : List TermConstraint) (ts : List Term),
      satTermCParams ρ ts (TermConstraint.substIList src repl pcs) ↔
      satTermCParams (ρ.setI src (repl.eval ρ.iVal)) ts pcs
  | [], [] => by simp [TermConstraint.substIList, satTermCParams]
  | c :: cs, t :: ts => by
      simp only [TermConstraint.substIList, satTermCParams]
      exact and_congr (satTermC_substI src repl ρ c t) (satTermCParams_substI src repl ρ cs ts)
  | [], _ :: _ => by simp [TermConstraint.substIList, satTermCParams]
  | _ :: _, [] => by simp [TermConstraint.substIList, satTermCParams]

theorem satTermCListOf_substI (src : VarId) (repl : IntExpr) (ρ : Env) (c : TermConstraint) :
    ∀ (ts : List Term),
      satTermCListOf ρ ts (c.substI src repl) ↔
      satTermCListOf (ρ.setI src (repl.eval ρ.iVal)) ts c
  | [] => by simp [satTermCListOf]
  | t :: ts => by
      simp only [satTermCListOf]
      exact and_congr (satTermC_substI src repl ρ c t) (satTermCListOf_substI src repl ρ c ts)

theorem satTermCAll_substI (src : VarId) (repl : IntExpr) (ρ : Env) :
    ∀ (cs : List TermConstraint) (t : Term),
      satTermCAll ρ t (TermConstraint.substIList src repl cs) ↔
      satTermCAll (ρ.setI src (repl.eval ρ.iVal)) t cs
  | [], _ => by simp [TermConstraint.substIList, satTermCAll]
  | c :: cs, t => by
      simp only [TermConstraint.substIList, satTermCAll]
      exact and_congr (satTermC_substI src repl ρ c t) (satTermCAll_substI src repl ρ cs t)

theorem satTermCAny_substI (src : VarId) (repl : IntExpr) (ρ : Env) :
    ∀ (cs : List TermConstraint) (t : Term),
      satTermCAny ρ t (TermConstraint.substIList src repl cs) ↔
      satTermCAny (ρ.setI src (repl.eval ρ.iVal)) t cs
  | [], _ => by simp [TermConstraint.substIList, satTermCAny]
  | c :: cs, t => by
      simp only [TermConstraint.substIList, satTermCAny]
      exact or_congr (satTermC_substI src repl ρ c t) (satTermCAny_substI src repl ρ cs t)
end

mutual
theorem satRangeC_substI (src : VarId) (repl : IntExpr) (ρ : Env) :
    ∀ (rc : RangeConstraint) (ts : List Term),
      satRangeC ρ ts (rc.substI src repl) ↔
      satRangeC (ρ.setI src (repl.eval ρ.iVal)) ts rc
  | .anyRange, _ => Iff.rfl
  | .single c, ts => by
      simp only [RangeConstraint.substI, satRangeC]
      exact exists_congr fun t => and_congr_right fun _ => satTermC_substI src repl ρ c t
  | .rangeOf c, ts => satTermCListOf_substI src repl ρ c ts
  | .rangeLen inner le, ts => by
      simp only [RangeConstraint.substI, satRangeC, Env.setI, IntExpr.eval_substVar]
      exact and_congr_left fun _ => satRangeC_substI src repl ρ inner ts
  | .rangeVar r inner, ts => by
      simp only [RangeConstraint.substI, satRangeC, Env.setI]
      exact and_congr_right fun _ => satRangeC_substI src repl ρ inner ts
  | .concat parts, ts => satRangeConcat_substI src repl ρ parts ts

theorem satRangeConcat_substI (src : VarId) (repl : IntExpr) (ρ : Env) :
    ∀ (parts : List RangeConstraint) (ts : List Term),
      satRangeConcat ρ ts (RangeConstraint.substIList src repl parts) ↔
      satRangeConcat (ρ.setI src (repl.eval ρ.iVal)) ts parts
  | [], _ => Iff.rfl
  | p :: ps, ts => by
      simp only [RangeConstraint.substIList, satRangeConcat]
      exact exists_congr fun pre => exists_congr fun suf =>
        and_congr_right fun _ =>
          and_congr (satRangeC_substI src repl ρ p pre) (satRangeConcat_substI src repl ρ ps suf)
end

theorem satConstraint_substI (src : VarId) (repl : IntExpr) (ρ : Env) (c : Constraint) :
    satConstraint ρ (c.substI src repl) ↔
    satConstraint (ρ.setI src (repl.eval ρ.iVal)) c := by
  cases c with
  | termSat v tc =>
      simp only [Constraint.substI, satConstraint, Env.setI]
      exact satTermC_substI src repl ρ tc (ρ.tVal v)
  | termEq _ _ => simp [Constraint.substI, satConstraint, Env.setI]
  | relate _ _ => simp [Constraint.substI, satConstraint, Env.setI]
  | rangeSat r rc =>
      simp only [Constraint.substI, satConstraint, Env.setI]
      exact satRangeC_substI src repl ρ rc (ρ.rVal r)
  | rangeEq _ _ => simp [Constraint.substI, satConstraint, Env.setI]
  | rangeAt r idx v =>
      simp only [Constraint.substI, satConstraint, Env.setI, IntExpr.eval_substVar]
  | rangeLenEq r le =>
      simp only [Constraint.substI, satConstraint, Env.setI, IntExpr.eval_substVar]
  | intRel cmp a b =>
      simp only [Constraint.substI, satConstraint, Env.setI, IntExpr.eval_substVar]
  | sum r p out =>
      cases p <;> simp only [Constraint.substI, IntProjection.map, satConstraint, IntProjection.read,
        Env.setI, IntExpr.eval_substVar]

-- Range substitution preservation
mutual
theorem satRangeC_substR (src dst : VarId) (ρ : Env) :
    ∀ (rc : RangeConstraint) (ts : List Term),
      satRangeC ρ ts (rc.substR src dst) ↔ satRangeC (ρ.setR src (ρ.rVal dst)) ts rc
  | .anyRange, _ => Iff.rfl
  | .single c, ts => by
      simp only [RangeConstraint.substR, satRangeC]
      exact exists_congr fun t => and_congr_right fun _ =>
        satTermC_congr c t (fun _ _ => rfl) (fun _ _ => rfl)
  | .rangeOf c, ts => satTermCListOf_congr c ts (fun _ _ => rfl) (fun _ _ => rfl)
  | .rangeLen inner le, ts => by
      simp only [RangeConstraint.substR, satRangeC, Env.setR]
      exact and_congr_left fun _ => satRangeC_substR src dst ρ inner ts
  | .rangeVar r inner, ts => by
      simp only [RangeConstraint.substR, satRangeC, Env.setR]
      by_cases h : r == src
      · simp only [h, ↓reduceIte]
        exact and_congr_right fun _ => satRangeC_substR src dst ρ inner ts
      · simp only [h, Bool.false_eq_true, ↓reduceIte]
        exact and_congr_right fun _ => satRangeC_substR src dst ρ inner ts
  | .concat parts, ts => satRangeConcat_substR src dst ρ parts ts

theorem satRangeConcat_substR (src dst : VarId) (ρ : Env) :
    ∀ (parts : List RangeConstraint) (ts : List Term),
      satRangeConcat ρ ts (RangeConstraint.substRList src dst parts) ↔
      satRangeConcat (ρ.setR src (ρ.rVal dst)) ts parts
  | [], _ => Iff.rfl
  | p :: ps, ts => by
      simp only [RangeConstraint.substRList, satRangeConcat]
      exact exists_congr fun pre => exists_congr fun suf =>
        and_congr_right fun _ =>
          and_congr (satRangeC_substR src dst ρ p pre) (satRangeConcat_substR src dst ρ ps suf)
end

theorem satConstraint_substR (src dst : VarId) (ρ : Env) (c : Constraint) :
    satConstraint ρ (c.substR src dst) ↔ satConstraint (ρ.setR src (ρ.rVal dst)) c := by
  cases c with
  | termSat v tc =>
      simp only [Constraint.substR, satConstraint]
      exact satTermC_congr tc (ρ.tVal v) (fun _ _ => rfl) (fun _ _ => rfl)
  | termEq _ _ => simp [Constraint.substR, satConstraint, Env.setR]
  | relate _ _ =>
      simp only [Constraint.substR, satConstraint, BindingRef.rename_values]
      simp [Function.comp_def, Env.setR, apply_ite]
  | rangeSat r rc =>
      simp only [Constraint.substR, satConstraint, Env.setR]
      by_cases h : r == src
      · simp only [h, ↓reduceIte]; exact satRangeC_substR src dst ρ rc (ρ.rVal dst)
      · simp only [h, Bool.false_eq_true, ↓reduceIte]; exact satRangeC_substR src dst ρ rc (ρ.rVal r)
  | rangeEq r₁ r₂ =>
      simp only [Constraint.substR, satConstraint, Env.setR]
      by_cases h1 : r₁ == src <;> by_cases h2 : r₂ == src <;> simp [h1, h2]
  | rangeAt r idx v =>
      simp only [Constraint.substR, satConstraint, Env.setR]
      by_cases h : r == src <;> simp [h]
  | rangeLenEq r le =>
      simp only [Constraint.substR, satConstraint, Env.setR]
      by_cases h : r == src <;> simp [h]
  | intRel _ _ _ => simp [Constraint.substR, satConstraint, Env.setR]
  | sum r p out =>
      simp only [Constraint.substR, satConstraint, BindingRef.family_rename, Env.setR]
      have eq : ρ.rVal ∘ (fun x => if x == src then dst else x) =
          (fun x => if x == src then ρ.rVal dst else ρ.rVal x) := by
        funext x
        by_cases h : x == src <;> simp only [Function.comp_apply, h, ↓reduceIte, Bool.false_eq_true]
      rw [eq]; rfl

theorem OpaquePred.eval_substT (src dst : VarId) (𝒪 : ExtOracle) (ρ : Env) (o : OpaquePred) :
    (o.substT src dst).eval 𝒪 ρ = o.eval 𝒪 (ρ.setT src (ρ.tVal dst)) := by
  simp only [OpaquePred.eval, OpaquePred.substT, Env.setT, List.map_map]
  congr 1
  apply List.map_congr_left
  intro v _
  simp only [Function.comp_apply]
  by_cases h : v == src <;> simp [h]

theorem OpaquePred.eval_substI (src : VarId) (repl : IntExpr) (𝒪 : ExtOracle) (ρ : Env) (o : OpaquePred) :
    (o.substI src repl).eval 𝒪 ρ = o.eval 𝒪 (ρ.setI src (repl.eval ρ.iVal)) := by
  simp only [OpaquePred.eval, OpaquePred.substI, Env.setI, List.map_map]
  congr 1
  apply List.map_congr_left
  intro e _
  simp only [Function.comp_apply, IntExpr.eval_substVar]

theorem OpaquePred.eval_substR (src dst : VarId) (𝒪 : ExtOracle) (ρ : Env) (o : OpaquePred) :
    (o.substR src dst).eval 𝒪 ρ = o.eval 𝒪 (ρ.setR src (ρ.rVal dst)) := by
  simp only [OpaquePred.eval, OpaquePred.substR, Env.setR, List.map_map]
  congr 1
  apply List.map_congr_left
  intro r _
  simp only [Function.comp_apply]
  by_cases h : r == src <;> simp [h]

theorem evalOpaques_map_substT (src dst : VarId) (𝒪 : ExtOracle) (ρ : Env) (ops : List OpaquePred) :
    evalOpaques 𝒪 ρ (ops.map (OpaquePred.substT src dst)) =
    evalOpaques 𝒪 (ρ.setT src (ρ.tVal dst)) ops := by
  induction ops with
  | nil => rfl
  | cons o rest ih =>
      simp only [List.map_cons, evalOpaques, OpaquePred.eval_substT, ih]

theorem evalOpaques_map_substI (src : VarId) (repl : IntExpr) (𝒪 : ExtOracle) (ρ : Env) (ops : List OpaquePred) :
    evalOpaques 𝒪 ρ (ops.map (OpaquePred.substI src repl)) =
    evalOpaques 𝒪 (ρ.setI src (repl.eval ρ.iVal)) ops := by
  induction ops with
  | nil => rfl
  | cons o rest ih =>
      simp only [List.map_cons, evalOpaques, OpaquePred.eval_substI, ih]

theorem evalOpaques_map_substR (src dst : VarId) (𝒪 : ExtOracle) (ρ : Env) (ops : List OpaquePred) :
    evalOpaques 𝒪 ρ (ops.map (OpaquePred.substR src dst)) =
    evalOpaques 𝒪 (ρ.setR src (ρ.rVal dst)) ops := by
  induction ops with
  | nil => rfl
  | cons o rest ih =>
      simp only [List.map_cons, evalOpaques, OpaquePred.eval_substR, ih]

theorem satCore_map_substT (src dst : VarId) (ρ : Env) (cs : List Constraint) :
    satCore ρ (cs.map (Constraint.substT src dst)) ↔ satCore (ρ.setT src (ρ.tVal dst)) cs := by
  simp only [satCore, List.mem_map]
  constructor
  · intro h c hc
    exact (satConstraint_substT src dst ρ c).mp (h _ ⟨c, hc, rfl⟩)
  · rintro h _ ⟨c, hc, rfl⟩
    exact (satConstraint_substT src dst ρ c).mpr (h c hc)

theorem satCore_map_substI (src : VarId) (repl : IntExpr) (ρ : Env) (cs : List Constraint) :
    satCore ρ (cs.map (Constraint.substI src repl)) ↔ satCore (ρ.setI src (repl.eval ρ.iVal)) cs := by
  simp only [satCore, List.mem_map]
  constructor
  · intro h c hc
    exact (satConstraint_substI src repl ρ c).mp (h _ ⟨c, hc, rfl⟩)
  · rintro h _ ⟨c, hc, rfl⟩
    exact (satConstraint_substI src repl ρ c).mpr (h c hc)

theorem satCore_map_substR (src dst : VarId) (ρ : Env) (cs : List Constraint) :
    satCore ρ (cs.map (Constraint.substR src dst)) ↔ satCore (ρ.setR src (ρ.rVal dst)) cs := by
  simp only [satCore, List.mem_map]
  constructor
  · intro h c hc
    exact (satConstraint_substR src dst ρ c).mp (h _ ⟨c, hc, rfl⟩)
  · rintro h _ ⟨c, hc, rfl⟩
    exact (satConstraint_substR src dst ρ c).mpr (h c hc)

theorem Formula.accepts_substT (src dst : VarId) (𝒪 : ExtOracle) (ρ : Env) (f : Formula) :
    (f.substT src dst).Accepts 𝒪 ρ ↔ f.Accepts 𝒪 (ρ.setT src (ρ.tVal dst)) := by
  simp only [Formula.Accepts, Formula.substT, satCore_map_substT, evalOpaques_map_substT]

theorem Formula.accepts_substI (src : VarId) (repl : IntExpr) (𝒪 : ExtOracle) (ρ : Env) (f : Formula) :
    (f.substI src repl).Accepts 𝒪 ρ ↔ f.Accepts 𝒪 (ρ.setI src (repl.eval ρ.iVal)) := by
  simp only [Formula.Accepts, Formula.substI, satCore_map_substI, evalOpaques_map_substI]

theorem Formula.accepts_substR (src dst : VarId) (𝒪 : ExtOracle) (ρ : Env) (f : Formula) :
    (f.substR src dst).Accepts 𝒪 ρ ↔ f.Accepts 𝒪 (ρ.setR src (ρ.rVal dst)) := by
  simp only [Formula.Accepts, Formula.substR, satCore_map_substR, evalOpaques_map_substR]

theorem Formula.rejects_substT (src dst : VarId) (𝒪 : ExtOracle) (ρ : Env) (f : Formula) :
    (f.substT src dst).Rejects 𝒪 ρ ↔ f.Rejects 𝒪 (ρ.setT src (ρ.tVal dst)) := by
  simp only [Formula.Rejects, Formula.substT, satCore_map_substT, evalOpaques_map_substT]

theorem Formula.rejects_substI (src : VarId) (repl : IntExpr) (𝒪 : ExtOracle) (ρ : Env) (f : Formula) :
    (f.substI src repl).Rejects 𝒪 ρ ↔ f.Rejects 𝒪 (ρ.setI src (repl.eval ρ.iVal)) := by
  simp only [Formula.Rejects, Formula.substI, satCore_map_substI, evalOpaques_map_substI]

theorem Formula.rejects_substR (src dst : VarId) (𝒪 : ExtOracle) (ρ : Env) (f : Formula) :
    (f.substR src dst).Rejects 𝒪 ρ ↔ f.Rejects 𝒪 (ρ.setR src (ρ.rVal dst)) := by
  simp only [Formula.Rejects, Formula.substR, satCore_map_substR, evalOpaques_map_substR]

theorem Formula.providers_substT (f : Formula) (src dst) :
    (f.substT src dst).providers = f.providers := by
  simp [providers, substT, OpaquePred.substT, Function.comp_def]

theorem Formula.providers_substI (f : Formula) (src dst) :
    (f.substI src dst).providers = f.providers := by
  simp [providers, substI, OpaquePred.substI, Function.comp_def]

theorem Formula.providers_substR (f : Formula) (src dst) :
    (f.substR src dst).providers = f.providers := by
  simp [providers, substR, OpaquePred.substR, Function.comp_def]

end Essence
