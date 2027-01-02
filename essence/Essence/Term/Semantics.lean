module

public import Essence.Term.Constraint

/-! Assignments, satisfaction and the three answers of an external verifier. -/

@[expose] public section

namespace Essence

structure Env where
  tVal : VarId → Term
  iVal : VarId → Int
  rVal : VarId → List Term

namespace Env

def default : Env :=
  { tVal := fun _ => .atom .unit
    iVal := fun _ => 0
    rVal := fun _ => [] }

def setT (ρ : Env) (v : VarId) (t : Term) : Env :=
  { ρ with tVal := fun x => if x == v then t else ρ.tVal x }

def setI (ρ : Env) (v : VarId) (k : Int) : Env :=
  { ρ with iVal := fun x => if x == v then k else ρ.iVal x }

def setR (ρ : Env) (r : VarId) (ts : List Term) : Env :=
  { ρ with rVal := fun x => if x == r then ts else ρ.rVal x }

def agreeOn (tVars iVars rVars : List VarId) (ρ₁ ρ₂ : Env) : Prop :=
  (∀ v ∈ tVars, ρ₁.tVal v = ρ₂.tVal v) ∧
  (∀ v ∈ iVars, ρ₁.iVal v = ρ₂.iVal v) ∧
  (∀ r ∈ rVars, ρ₁.rVal r = ρ₂.rVal r)

theorem agreeOn_refl (tV iV rV : List VarId) (ρ : Env) :
    agreeOn tV iV rV ρ ρ :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem agreeOn_symm {tV iV rV : List VarId} {ρ₁ ρ₂ : Env}
    (h : agreeOn tV iV rV ρ₁ ρ₂) : agreeOn tV iV rV ρ₂ ρ₁ :=
  ⟨fun v hv => (h.1 v hv).symm, fun v hv => (h.2.1 v hv).symm, fun r hr => (h.2.2 r hr).symm⟩

theorem agreeOn_setT_not_mem {tV iV rV : List VarId} {ρ : Env} {v : VarId} {t : Term}
    (hnot : v ∉ tV) : agreeOn tV iV rV (ρ.setT v t) ρ := by
  refine ⟨?_, fun _ _ => rfl, fun _ _ => rfl⟩
  intro x hx
  simp only [setT]
  have hne : x ≠ v := fun heq => hnot (heq ▸ hx)
  simp [hne]

theorem agreeOn_setI_not_mem {tV iV rV : List VarId} {ρ : Env} {v : VarId} {k : Int}
    (hnot : v ∉ iV) : agreeOn tV iV rV (ρ.setI v k) ρ := by
  refine ⟨fun _ _ => rfl, ?_, fun _ _ => rfl⟩
  intro x hx
  simp only [setI]
  have hne : x ≠ v := fun heq => hnot (heq ▸ hx)
  simp [hne]

theorem agreeOn_setR_not_mem {tV iV rV : List VarId} {ρ : Env} {r : VarId} {ts : List Term}
    (hnot : r ∉ rV) : agreeOn tV iV rV (ρ.setR r ts) ρ := by
  refine ⟨fun _ _ => rfl, fun _ _ => rfl, ?_⟩
  intro x hx
  simp only [setR]
  have hne : x ≠ r := fun heq => hnot (heq ▸ hx)
  simp [hne]

end Env

mutual
def satTermC (ρ : Env) (t : Term) : TermConstraint → Prop
  | .any => True
  | .eqConst t₀ => t = t₀
  | .base d n => ∃ ps, t = .ctor d n ps
  | .test g => g.eval t = true
  | .product k pcs =>
      match k.unpack t with
      | some ts => satTermCParams ρ ts pcs
      | none => False
  | .listOf elemC len? =>
      match t with
      | .list ts =>
          satTermCListOf ρ ts elemC ∧
          match len? with
          | none => True
          | some le => (ts.length : Int) = le.eval ρ.iVal
      | _ => False
  | .intVal e => t = .atom (.int (e.eval ρ.iVal))
  | .var v inner => ρ.tVal v = t ∧ satTermC ρ t inner
  | .allOf cs => satTermCAll ρ t cs
  | .anyOf cs => satTermCAny ρ t cs

def satTermCParams (ρ : Env) : List Term → List TermConstraint → Prop
  | [], [] => True
  | t :: ts, c :: cs => satTermC ρ t c ∧ satTermCParams ρ ts cs
  | _, _ => False

def satTermCListOf (ρ : Env) : List Term → TermConstraint → Prop
  | [], _ => True
  | t :: ts, c => satTermC ρ t c ∧ satTermCListOf ρ ts c

def satTermCAll (ρ : Env) (t : Term) : List TermConstraint → Prop
  | [] => True
  | c :: cs => satTermC ρ t c ∧ satTermCAll ρ t cs

def satTermCAny (ρ : Env) (t : Term) : List TermConstraint → Prop
  | [] => False
  | c :: cs => satTermC ρ t c ∨ satTermCAny ρ t cs
end

theorem satTermC_product (ρ : Env) (t : Term) (k : TermHead) (cs : List TermConstraint) :
    satTermC ρ t (.product k cs) ↔ ∃ ts, t = k.pack ts ∧ satTermCParams ρ ts cs := by
  rw [satTermC]
  simp only [← TermHead.unpack_iff]
  cases k.unpack t <;> simp

#print axioms satTermC_product

mutual
def satRangeC (ρ : Env) (ts : List Term) : RangeConstraint → Prop
  | .anyRange => True
  | .single c => ∃ t, ts = [t] ∧ satTermC ρ t c
  | .rangeOf c => satTermCListOf ρ ts c
  | .rangeLen inner le => satRangeC ρ ts inner ∧ (ts.length : Int) = le.eval ρ.iVal
  | .rangeVar r inner => ρ.rVal r = ts ∧ satRangeC ρ ts inner
  | .concat parts => satRangeConcat ρ ts parts

def satRangeConcat (ρ : Env) (ts : List Term) : List RangeConstraint → Prop
  | [] => ts = []
  | p :: ps => ∃ pre suf, ts = pre ++ suf ∧ satRangeC ρ pre p ∧ satRangeConcat ρ suf ps
end

def satConstraint (ρ : Env) : Constraint → Prop
  | .termSat v c       => satTermC ρ (ρ.tVal v) c
  | .termEq v₁ v₂      => ρ.tVal v₁ = ρ.tVal v₂
  | .relate test refs  => test.checkGroups (refs.map (BindingRef.values ρ.tVal ρ.rVal)) = true
  | .rangeSat r c      => satRangeC ρ (ρ.rVal r) c
  | .rangeEq r₁ r₂     => ρ.rVal r₁ = ρ.rVal r₂
  | .rangeAt r idx v   =>
      let i := idx.eval ρ.iVal
      0 ≤ i ∧ (ρ.rVal r)[i.toNat]? = some (ρ.tVal v)
  | .rangeLenEq r le   => ((ρ.rVal r).length : Int) = le.eval ρ.iVal
  | .intRel cmp a b    => cmp.eval (a.eval ρ.iVal) (b.eval ρ.iVal)
  | .sum src p out => sumOf (src.family ρ.tVal ρ.rVal) (p.read ρ.iVal) = some (out.eval ρ.iVal)

def satCore (ρ : Env) (cs : List Constraint) : Prop :=
  ∀ c ∈ cs, satConstraint ρ c

/-- External oracle mapping a verifier ID + concrete dependency arguments to 3-valued truth:
    `some true` = verified accept, `some false` = verified reject, `none` = unknown/unresolved. -/
abbrev ExtOracle := String → List Term → List Int → List (List Term) → Option Bool

def OpaquePred.eval (𝒪 : ExtOracle) (ρ : Env) (o : OpaquePred) : Option Bool :=
  𝒪 o.id (o.termDeps.map ρ.tVal) (o.intDeps.map fun e => e.eval ρ.iVal) (o.rangeDeps.map ρ.rVal)

def evalOpaques (𝒪 : ExtOracle) (ρ : Env) : List OpaquePred → Option Bool
  | [] => some true
  | o :: rest =>
      match o.eval 𝒪 ρ with
      | some false => some false
      | some true  => evalOpaques 𝒪 ρ rest
      | none =>
          match evalOpaques 𝒪 ρ rest with
          | some false => some false
          | _ => none

def Formula.Accepts (𝒪 : ExtOracle) (ρ : Env) (Φ : Formula) : Prop :=
  satCore ρ Φ.core ∧ evalOpaques 𝒪 ρ Φ.opaques = some true

def Formula.Rejects (𝒪 : ExtOracle) (ρ : Env) (Φ : Formula) : Prop :=
  ¬ satCore ρ Φ.core ∨ evalOpaques 𝒪 ρ Φ.opaques = some false

end Essence
