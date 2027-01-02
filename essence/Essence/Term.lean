module

public import Essence.Term.Aggregate
public import Essence.Term.Product

public section

/-! Three-sorted constraints, external verification, substitution and locality. -/

namespace Essence

-- ============================================================================
-- 3. Three-Sort Assignment Environment & Constraint Grammar
-- ============================================================================

structure Env where
  tVal : VarId → Term
  iVal : VarId → Int
  rVal : VarId → List Term

@[expose] public section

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

inductive IntCmp where
  | eq | ne | lt | le
  deriving DecidableEq, Repr

namespace IntCmp

def eval : IntCmp → Int → Int → Prop
  | .eq, a, b => a = b
  | .ne, a, b => a ≠ b
  | .lt, a, b => a < b
  | .le, a, b => a ≤ b

def evalBool : IntCmp → Int → Int → Bool
  | .eq, a, b => decide (a = b)
  | .ne, a, b => decide (a ≠ b)
  | .lt, a, b => decide (a < b)
  | .le, a, b => decide (a ≤ b)

theorem evalBool_iff (cmp : IntCmp) (a b : Int) :
    cmp.evalBool a b = true ↔ cmp.eval a b := by
  cases cmp <;> simp [evalBool, eval]

end IntCmp

/-- Exclude a finite family of constructor heads, leaving all other terms open. -/
def Term.outside (t : Term) (heads : List (DialectName × CtorName)) : Bool :=
  match t with
  | .ctor d n _ => !heads.contains (d, n)
  | _ => true

inductive TermTest where
  | outside (heads : List (DialectName × CtorName))
  | compare (measure : TermMeasure) (cmp : IntCmp) (bound : Int)
  deriving DecidableEq, Repr

def TermTest.eval (g : TermTest) (t : Term) : Bool :=
  match g with
  | .outside hs => t.outside hs
  | .compare m cmp bound => (m.read t).any (cmp.evalBool bound)

theorem TermTest.compare_iff (m : TermMeasure) (cmp : IntCmp) (bound : Int) (t : Term) :
    (TermTest.compare m cmp bound).eval t = true ↔
    ∃ k, m.read t = some k ∧ cmp.eval bound k := by
  cases h : m.read t <;> simp [eval, h, IntCmp.evalBool_iff]

theorem TermTest.eval_ctor (g : TermTest) (d n : String) (ts : List Term) :
    g.eval (.ctor d n ts) = g.eval (.ctor d n []) := by
  cases g with
  | outside => rfl
  | compare m => cases m <;> rfl

#print axioms TermTest.compare_iff
#print axioms TermTest.eval_ctor

/-- Structural parametric constraint on a compile-time `Term`. -/
inductive TermConstraint where
  | any
  | eqConst (t : Term)
  | base    (dialect : DialectName) (name : CtorName)
  | test    (g : TermTest)
  | product (head : TermHead) (params : List TermConstraint)
  | listOf  (elem : TermConstraint) (len : Option IntExpr)
  | intVal  (e : IntExpr)
  | var     (v : VarId) (inner : TermConstraint)
  | allOf   (cs : List TermConstraint)
  | anyOf   (cs : List TermConstraint)
  deriving Repr

@[match_pattern] abbrev TermConstraint.param (d n : String) (ps : List TermConstraint) :=
  TermConstraint.product (.ctor d n) ps

@[match_pattern] abbrev TermConstraint.items (ps : List TermConstraint) :=
  TermConstraint.product .list ps

@[match_pattern] abbrev TermConstraint.outside (heads : List (DialectName × CtorName)) :
    TermConstraint := .test (.outside heads)

/-- Constraint on a variadic / optional sequence of `Term`s. -/
inductive RangeConstraint where
  | anyRange
  | single   (c : TermConstraint)
  | rangeOf  (c : TermConstraint)
  | rangeLen (inner : RangeConstraint) (len : IntExpr)
  | rangeVar (r : VarId) (inner : RangeConstraint)
  | concat   (parts : List RangeConstraint)
  deriving Repr

/-- Atomic declarative constraint over the 3 variable sorts. -/
inductive Constraint where
  | termSat    (v : VarId) (c : TermConstraint)
  | termEq     (v₁ v₂ : VarId)
  | relate     (test : GroupRelation) (refs : List BindingRef)
  | rangeSat   (r : VarId) (c : RangeConstraint)
  | rangeEq    (r₁ r₂ : VarId)
  | rangeAt    (r : VarId) (idx : IntExpr) (v : VarId)
  | rangeLenEq (r : VarId) (len : IntExpr)
  | intRel     (cmp : IntCmp) (lhs rhs : IntExpr)
  | sum (source : BindingRef) (project : IntProjection) (out : IntExpr)
  deriving Repr

@[match_pattern] abbrev Constraint.dimSum (r : VarId) (ax out : IntExpr) :=
  Constraint.sum (.range r) (.dimension ax) out

def Constraint.compatShp (x y : VarId) : Constraint :=
  .relate { scope := .first, aspects := [.shaped, .dimensions] } [.term x, .term y]

/-- Explicit 3-valued boundary for opaque C++ dialect verifiers.
    Dependencies are explicit arguments passed to the external oracle, making
    locality and exact substitution preservation hold unconditionally! -/
structure OpaquePred where
  id        : String
  termDeps  : List VarId
  intDeps   : List IntExpr
  rangeDeps : List VarId
  deriving DecidableEq, Repr

/-- Closed core constraints + open opaque dialect boundary. -/
structure Formula where
  core    : List Constraint
  opaques : List OpaquePred
  deriving Repr

namespace Formula

def empty : Formula := ⟨[], []⟩

def append (f₁ f₂ : Formula) : Formula :=
  ⟨f₁.core ++ f₂.core, f₁.opaques ++ f₂.opaques⟩

end Formula

-- ============================================================================
-- 4. Exact Denotational Semantics & 3-Valued Opaque Semantics
-- ============================================================================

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

def OpaquePred.iVars (o : OpaquePred) : List VarId :=
  o.intDeps.foldr (fun e acc => e.vars ++ acc) []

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

theorem Formula.accepts_not_rejects {𝒪 : ExtOracle} {ρ : Env} {Φ : Formula}
    (h : Φ.Accepts 𝒪 ρ) : ¬ Φ.Rejects 𝒪 ρ := by
  intro hr
  cases hr with
  | inl hnc => exact hnc h.1
  | inr hnf => rw [h.2] at hnf; cases hnf

theorem evalOpaques_append_true (𝒪 : ExtOracle) (ρ : Env) (l₁ l₂ : List OpaquePred) :
    evalOpaques 𝒪 ρ (l₁ ++ l₂) = some true ↔
    evalOpaques 𝒪 ρ l₁ = some true ∧ evalOpaques 𝒪 ρ l₂ = some true := by
  induction l₁ with
  | nil => simp [evalOpaques]
  | cons o rest ih =>
      simp only [List.cons_append, evalOpaques]
      cases h : o.eval 𝒪 ρ with
      | none =>
          constructor
          · intro h1
            cases h2 : evalOpaques 𝒪 ρ (rest ++ l₂) with
            | none => rw [h2] at h1; cases h1
            | some b => cases b <;> (rw [h2] at h1; cases h1)
          · rintro ⟨h1, _⟩
            cases h2 : evalOpaques 𝒪 ρ rest with
            | none => rw [h2] at h1; cases h1
            | some b => cases b <;> (rw [h2] at h1; cases h1)
      | some b =>
          cases b with
          | false => simp
          | true => exact ih

theorem evalOpaques_append_false (𝒪 : ExtOracle) (ρ : Env) (l₁ l₂ : List OpaquePred) :
    evalOpaques 𝒪 ρ (l₁ ++ l₂) = some false ↔
    evalOpaques 𝒪 ρ l₁ = some false ∨ evalOpaques 𝒪 ρ l₂ = some false := by
  induction l₁ with
  | nil => simp [evalOpaques]
  | cons o rest ih =>
      simp only [List.cons_append, evalOpaques]
      cases h : o.eval 𝒪 ρ with
      | none =>
          constructor
          · intro h1
            cases h2 : evalOpaques 𝒪 ρ (rest ++ l₂) with
            | none => rw [h2] at h1; cases h1
            | some b =>
                cases b with
                | true => rw [h2] at h1; cases h1
                | false =>
                    rcases ih.mp h2 with hr | hl2
                    · left; rw [hr]
                    · right; exact hl2
          · intro h1
            have hf : evalOpaques 𝒪 ρ (rest ++ l₂) = some false := by
              apply ih.mpr
              rcases h1 with hr | hl2
              · left
                cases h2 : evalOpaques 𝒪 ρ rest with
                | none => rw [h2] at hr; cases hr
                | some b => cases b with
                  | false => rfl
                  | true => rw [h2] at hr; cases hr
              · exact Or.inr hl2
            rw [hf]
      | some b =>
          cases b with
          | false => simp
          | true => exact ih

theorem Formula.append_accepts_iff (𝒪 : ExtOracle) (ρ : Env) (f₁ f₂ : Formula) :
    (f₁.append f₂).Accepts 𝒪 ρ ↔ f₁.Accepts 𝒪 ρ ∧ f₂.Accepts 𝒪 ρ := by
  simp only [Formula.Accepts, Formula.append, satCore, List.mem_append,
    evalOpaques_append_true]
  constructor
  · rintro ⟨hc, h1, h2⟩
    exact ⟨⟨fun c h => hc c (Or.inl h), h1⟩, ⟨fun c h => hc c (Or.inr h), h2⟩⟩
  · rintro ⟨⟨hc1, h1⟩, ⟨hc2, h2⟩⟩
    exact ⟨fun c h => h.elim (hc1 c) (hc2 c), h1, h2⟩

theorem Formula.append_rejects_iff (𝒪 : ExtOracle) (ρ : Env) (f₁ f₂ : Formula) :
    (f₁.append f₂).Rejects 𝒪 ρ ↔ f₁.Rejects 𝒪 ρ ∨ f₂.Rejects 𝒪 ρ := by
  simp only [Formula.Rejects, Formula.append, satCore, List.mem_append,
    evalOpaques_append_false]
  constructor
  · rintro (hnc | (h1 | h2))
    · by_cases hc1 : ∀ c ∈ f₁.core, satConstraint ρ c
      · right; left; intro hc2
        exact hnc (fun c h => h.elim (hc1 c) (hc2 c))
      · left; left; exact hc1
    · exact Or.inl (Or.inr h1)
    · exact Or.inr (Or.inr h2)
  · rintro ((h1 | h1) | (h2 | h2))
    · left; intro hall; exact h1 (fun c hc => hall c (Or.inl hc))
    · exact Or.inr (Or.inl h1)
    · left; intro hall; exact h2 (fun c hc => hall c (Or.inr hc))
    · exact Or.inr (Or.inr h2)

-- ============================================================================
-- 5. Variable Occurrence Sets, Locality, and Exact Substitution Theorems
-- ============================================================================

mutual
def TermConstraint.tVars : TermConstraint → List VarId
  | .var v inner => v :: inner.tVars
  | .product _ pcs => TermConstraint.tVarsList pcs
  | .listOf elemC _ => elemC.tVars
  | .allOf cs => TermConstraint.tVarsList cs
  | .anyOf cs => TermConstraint.tVarsList cs
  | _ => []

def TermConstraint.tVarsList : List TermConstraint → List VarId
  | [] => []
  | c :: cs => c.tVars ++ TermConstraint.tVarsList cs
end

mutual
def TermConstraint.iVars : TermConstraint → List VarId
  | .product _ pcs => TermConstraint.iVarsList pcs
  | .listOf elemC len? => elemC.iVars ++ (len?.map IntExpr.vars).getD []
  | .intVal e => e.vars
  | .var _ inner => inner.iVars
  | .allOf cs => TermConstraint.iVarsList cs
  | .anyOf cs => TermConstraint.iVarsList cs
  | _ => []

def TermConstraint.iVarsList : List TermConstraint → List VarId
  | [] => []
  | c :: cs => c.iVars ++ TermConstraint.iVarsList cs
end

mutual
def RangeConstraint.tVars : RangeConstraint → List VarId
  | .anyRange => []
  | .single c => c.tVars
  | .rangeOf c => c.tVars
  | .rangeLen inner _ => inner.tVars
  | .rangeVar _ inner => inner.tVars
  | .concat parts => RangeConstraint.tVarsList parts

def RangeConstraint.tVarsList : List RangeConstraint → List VarId
  | [] => []
  | p :: ps => p.tVars ++ RangeConstraint.tVarsList ps
end

mutual
def RangeConstraint.iVars : RangeConstraint → List VarId
  | .anyRange => []
  | .single c => c.iVars
  | .rangeOf c => c.iVars
  | .rangeLen inner le => inner.iVars ++ le.vars
  | .rangeVar _ inner => inner.iVars
  | .concat parts => RangeConstraint.iVarsList parts

def RangeConstraint.iVarsList : List RangeConstraint → List VarId
  | [] => []
  | p :: ps => p.iVars ++ RangeConstraint.iVarsList ps
end

mutual
def RangeConstraint.rVars : RangeConstraint → List VarId
  | .rangeVar r inner => r :: inner.rVars
  | .rangeLen inner _ => inner.rVars
  | .concat parts => RangeConstraint.rVarsList parts
  | _ => []

def RangeConstraint.rVarsList : List RangeConstraint → List VarId
  | [] => []
  | p :: ps => p.rVars ++ RangeConstraint.rVarsList ps
end

def Constraint.tVars : Constraint → List VarId
  | .termSat v c     => v :: c.tVars
  | .termEq v₁ v₂    => [v₁, v₂]
  | .relate _ refs   => refs.filterMap BindingRef.term?
  | .rangeSat _ c    => c.tVars
  | .rangeAt _ _ v   => [v]
  | .sum src _ _ => src.term?.toList
  | _                => []

def Constraint.iVars : Constraint → List VarId
  | .termSat _ c       => c.iVars
  | .rangeSat _ c      => c.iVars
  | .rangeAt _ idx _   => idx.vars
  | .rangeLenEq _ le   => le.vars
  | .intRel _ a b      => a.vars ++ b.vars
  | .sum _ p out => p.vars ++ out.vars
  | _                  => []

def Constraint.rVars : Constraint → List VarId
  | .rangeSat r c    => r :: c.rVars
  | .rangeEq r₁ r₂   => [r₁, r₂]
  | .relate _ refs   => refs.filterMap BindingRef.range?
  | .rangeAt r _ _   => [r]
  | .rangeLenEq r _  => [r]
  | .sum src _ _ => src.range?.toList
  | _                => []

-- Substitution on TermConstraint / RangeConstraint / Constraint / OpaquePred / Formula
mutual
def TermConstraint.substT (src dst : VarId) : TermConstraint → TermConstraint
  | .any => .any
  | .eqConst t => .eqConst t
  | .base d n => .base d n
  | .test g => .test g
  | .product k pcs => .product k (TermConstraint.substTList src dst pcs)
  | .listOf e len? => .listOf (e.substT src dst) len?
  | .intVal e => .intVal e
  | .var v inner => .var (if v == src then dst else v) (inner.substT src dst)
  | .allOf cs => .allOf (TermConstraint.substTList src dst cs)
  | .anyOf cs => .anyOf (TermConstraint.substTList src dst cs)

def TermConstraint.substTList (src dst : VarId) : List TermConstraint → List TermConstraint
  | [] => []
  | c :: cs => c.substT src dst :: TermConstraint.substTList src dst cs
end

mutual
def TermConstraint.substI (src : VarId) (repl : IntExpr) : TermConstraint → TermConstraint
  | .any => .any
  | .eqConst t => .eqConst t
  | .base d n => .base d n
  | .test g => .test g
  | .product k pcs => .product k (TermConstraint.substIList src repl pcs)
  | .listOf e len? => .listOf (e.substI src repl) (len?.map (fun le => le.substVar src repl))
  | .intVal e => .intVal (e.substVar src repl)
  | .var v inner => .var v (inner.substI src repl)
  | .allOf cs => .allOf (TermConstraint.substIList src repl cs)
  | .anyOf cs => .anyOf (TermConstraint.substIList src repl cs)

def TermConstraint.substIList (src : VarId) (repl : IntExpr) : List TermConstraint → List TermConstraint
  | [] => []
  | c :: cs => c.substI src repl :: TermConstraint.substIList src repl cs
end

mutual
def RangeConstraint.substT (src dst : VarId) : RangeConstraint → RangeConstraint
  | .anyRange => .anyRange
  | .single c => .single (c.substT src dst)
  | .rangeOf c => .rangeOf (c.substT src dst)
  | .rangeLen inner le => .rangeLen (inner.substT src dst) le
  | .rangeVar r inner => .rangeVar r (inner.substT src dst)
  | .concat ps => .concat (RangeConstraint.substTList src dst ps)

def RangeConstraint.substTList (src dst : VarId) : List RangeConstraint → List RangeConstraint
  | [] => []
  | p :: ps => p.substT src dst :: RangeConstraint.substTList src dst ps
end

mutual
def RangeConstraint.substI (src : VarId) (repl : IntExpr) : RangeConstraint → RangeConstraint
  | .anyRange => .anyRange
  | .single c => .single (c.substI src repl)
  | .rangeOf c => .rangeOf (c.substI src repl)
  | .rangeLen inner le => .rangeLen (inner.substI src repl) (le.substVar src repl)
  | .rangeVar r inner => .rangeVar r (inner.substI src repl)
  | .concat ps => .concat (RangeConstraint.substIList src repl ps)

def RangeConstraint.substIList (src : VarId) (repl : IntExpr) : List RangeConstraint → List RangeConstraint
  | [] => []
  | p :: ps => p.substI src repl :: RangeConstraint.substIList src repl ps
end

mutual
def RangeConstraint.substR (src dst : VarId) : RangeConstraint → RangeConstraint
  | .anyRange => .anyRange
  | .single c => .single c
  | .rangeOf c => .rangeOf c
  | .rangeLen inner le => .rangeLen (inner.substR src dst) le
  | .rangeVar r inner => .rangeVar (if r == src then dst else r) (inner.substR src dst)
  | .concat ps => .concat (RangeConstraint.substRList src dst ps)

def RangeConstraint.substRList (src dst : VarId) : List RangeConstraint → List RangeConstraint
  | [] => []
  | p :: ps => p.substR src dst :: RangeConstraint.substRList src dst ps
end

def Constraint.substT (src dst : VarId) : Constraint → Constraint
  | .termSat v c     => .termSat (if v == src then dst else v) (c.substT src dst)
  | .termEq v₁ v₂    => .termEq (if v₁ == src then dst else v₁) (if v₂ == src then dst else v₂)
  | .relate p xs     => .relate p (xs.map (BindingRef.rename (fun v => if v == src then dst else v) id))
  | .rangeSat r c    => .rangeSat r (c.substT src dst)
  | .rangeEq r₁ r₂   => .rangeEq r₁ r₂
  | .rangeAt r idx v => .rangeAt r idx (if v == src then dst else v)
  | .rangeLenEq r le => .rangeLenEq r le
  | .intRel cmp a b  => .intRel cmp a b
  | .sum r p out => .sum (r.rename (fun x => if x == src then dst else x) id) p out

def Constraint.substI (src : VarId) (repl : IntExpr) : Constraint → Constraint
  | .termSat v c     => .termSat v (c.substI src repl)
  | .termEq v₁ v₂    => .termEq v₁ v₂
  | .relate p xs     => .relate p xs
  | .rangeSat r c    => .rangeSat r (c.substI src repl)
  | .rangeEq r₁ r₂   => .rangeEq r₁ r₂
  | .rangeAt r idx v => .rangeAt r (idx.substVar src repl) v
  | .rangeLenEq r le => .rangeLenEq r (le.substVar src repl)
  | .intRel cmp a b  => .intRel cmp (a.substVar src repl) (b.substVar src repl)
  | .sum r p out => .sum r (p.map (·.substVar src repl)) (out.substVar src repl)

def Constraint.substR (src dst : VarId) : Constraint → Constraint
  | .termSat v c     => .termSat v c
  | .termEq v₁ v₂    => .termEq v₁ v₂
  | .relate p xs     => .relate p (xs.map (BindingRef.rename id (fun v => if v == src then dst else v)))
  | .rangeSat r c    => .rangeSat (if r == src then dst else r) (c.substR src dst)
  | .rangeEq r₁ r₂   => .rangeEq (if r₁ == src then dst else r₁) (if r₂ == src then dst else r₂)
  | .rangeAt r idx v => .rangeAt (if r == src then dst else r) idx v
  | .rangeLenEq r le => .rangeLenEq (if r == src then dst else r) le
  | .intRel cmp a b  => .intRel cmp a b
  | .sum r p out => .sum (r.rename id (fun x => if x == src then dst else x)) p out

-- Locality theorems: satisfaction only depends on occurring variables
mutual
theorem satTermC_congr {ρ₁ ρ₂ : Env} :
    ∀ (c : TermConstraint) (t : Term),
      (∀ v ∈ c.tVars, ρ₁.tVal v = ρ₂.tVal v) →
      (∀ v ∈ c.iVars, ρ₁.iVal v = ρ₂.iVal v) →
      (satTermC ρ₁ t c ↔ satTermC ρ₂ t c)
  | .any, _, _, _ => by simp [satTermC]
  | .eqConst _, _, _, _ => by simp [satTermC]
  | .base _ _, _, _, _ | .test _, _, _, _ => by simp [satTermC]
  | .product k pcs, t, ht, hi => by
      rw [satTermC_product, satTermC_product]
      exact exists_congr fun ts => and_congr Iff.rfl (satTermCParams_congr pcs ts ht hi)
  | .listOf e len?, t, ht, hi => by
      cases t with
      | list ts =>
          unfold satTermC; dsimp only
          have h1 := satTermCListOf_congr e ts ht (fun v hv => hi v (by simp [TermConstraint.iVars, hv]))
          cases len? with
          | none => exact and_congr_left fun _ => h1
          | some le =>
              dsimp only
              have h2 : le.eval ρ₁.iVal = le.eval ρ₂.iVal :=
                IntExpr.eval_congr le (fun v hv => hi v (by simp [TermConstraint.iVars, hv]))
              rw [h2]; exact and_congr_left fun _ => h1
      | _ => unfold satTermC; exact Iff.rfl
  | .intVal e, t, _, hi => by
      simp only [satTermC]
      rw [IntExpr.eval_congr e hi]
  | .var v inner, t, ht, hi => by
      simp only [satTermC]
      have hv : ρ₁.tVal v = ρ₂.tVal v := ht v (by simp [TermConstraint.tVars])
      rw [hv]
      exact and_congr_right fun _ =>
        satTermC_congr inner t (fun x hx => ht x (by simp [TermConstraint.tVars, hx])) hi
  | .allOf cs, t, ht, hi => by simp only [satTermC]; exact satTermCAll_congr cs t ht hi
  | .anyOf cs, t, ht, hi => by simp only [satTermC]; exact satTermCAny_congr cs t ht hi

theorem satTermCParams_congr {ρ₁ ρ₂ : Env} :
    ∀ (pcs : List TermConstraint) (ts : List Term),
      (∀ v ∈ TermConstraint.tVarsList pcs, ρ₁.tVal v = ρ₂.tVal v) →
      (∀ v ∈ TermConstraint.iVarsList pcs, ρ₁.iVal v = ρ₂.iVal v) →
      (satTermCParams ρ₁ ts pcs ↔ satTermCParams ρ₂ ts pcs)
  | [], [], _, _ => by simp [satTermCParams]
  | c :: cs, t :: ts, ht, hi => by
      simp only [satTermCParams]
      exact and_congr
        (satTermC_congr c t
          (fun v hv => ht v (by simp [TermConstraint.tVarsList, hv]))
          (fun v hv => hi v (by simp [TermConstraint.iVarsList, hv])))
        (satTermCParams_congr cs ts
          (fun v hv => ht v (by simp [TermConstraint.tVarsList, hv]))
          (fun v hv => hi v (by simp [TermConstraint.iVarsList, hv])))
  | [], _ :: _, _, _ => by simp [satTermCParams]
  | _ :: _, [], _, _ => by simp [satTermCParams]

theorem satTermCListOf_congr {ρ₁ ρ₂ : Env} (c : TermConstraint) :
    ∀ (ts : List Term),
      (∀ v ∈ c.tVars, ρ₁.tVal v = ρ₂.tVal v) →
      (∀ v ∈ c.iVars, ρ₁.iVal v = ρ₂.iVal v) →
      (satTermCListOf ρ₁ ts c ↔ satTermCListOf ρ₂ ts c)
  | [], _, _ => by simp [satTermCListOf]
  | t :: ts, ht, hi => by
      simp only [satTermCListOf]
      exact and_congr (satTermC_congr c t ht hi) (satTermCListOf_congr c ts ht hi)

theorem satTermCAll_congr {ρ₁ ρ₂ : Env} :
    ∀ (cs : List TermConstraint) (t : Term),
      (∀ v ∈ TermConstraint.tVarsList cs, ρ₁.tVal v = ρ₂.tVal v) →
      (∀ v ∈ TermConstraint.iVarsList cs, ρ₁.iVal v = ρ₂.iVal v) →
      (satTermCAll ρ₁ t cs ↔ satTermCAll ρ₂ t cs)
  | [], _, _, _ => by simp [satTermCAll]
  | c :: cs, t, ht, hi => by
      simp only [satTermCAll]
      exact and_congr
        (satTermC_congr c t
          (fun v hv => ht v (by simp [TermConstraint.tVarsList, hv]))
          (fun v hv => hi v (by simp [TermConstraint.iVarsList, hv])))
        (satTermCAll_congr cs t
          (fun v hv => ht v (by simp [TermConstraint.tVarsList, hv]))
          (fun v hv => hi v (by simp [TermConstraint.iVarsList, hv])))

theorem satTermCAny_congr {ρ₁ ρ₂ : Env} :
    ∀ (cs : List TermConstraint) (t : Term),
      (∀ v ∈ TermConstraint.tVarsList cs, ρ₁.tVal v = ρ₂.tVal v) →
      (∀ v ∈ TermConstraint.iVarsList cs, ρ₁.iVal v = ρ₂.iVal v) →
      (satTermCAny ρ₁ t cs ↔ satTermCAny ρ₂ t cs)
  | [], _, _, _ => by simp [satTermCAny]
  | c :: cs, t, ht, hi => by
      simp only [satTermCAny]
      exact or_congr
        (satTermC_congr c t
          (fun v hv => ht v (by simp [TermConstraint.tVarsList, hv]))
          (fun v hv => hi v (by simp [TermConstraint.iVarsList, hv])))
        (satTermCAny_congr cs t
          (fun v hv => ht v (by simp [TermConstraint.tVarsList, hv]))
          (fun v hv => hi v (by simp [TermConstraint.iVarsList, hv])))
end

mutual
theorem satRangeC_congr {ρ₁ ρ₂ : Env} :
    ∀ (rc : RangeConstraint) (ts : List Term),
      (∀ v ∈ rc.tVars, ρ₁.tVal v = ρ₂.tVal v) →
      (∀ v ∈ rc.iVars, ρ₁.iVal v = ρ₂.iVal v) →
      (∀ r ∈ rc.rVars, ρ₁.rVal r = ρ₂.rVal r) →
      (satRangeC ρ₁ ts rc ↔ satRangeC ρ₂ ts rc)
  | .anyRange, _, _, _, _ => Iff.rfl
  | .single c, ts, ht, hi, _ => by
      simp only [satRangeC]
      exact exists_congr fun t => and_congr_right fun _ => satTermC_congr c t ht hi
  | .rangeOf c, ts, ht, hi, _ => satTermCListOf_congr c ts ht hi
  | .rangeLen inner le, ts, ht, hi, hr => by
      simp only [satRangeC]
      have h1 := satRangeC_congr inner ts ht
        (fun v hv => hi v (by simp [RangeConstraint.iVars, hv])) hr
      have h2 := IntExpr.eval_congr le (fun v hv => hi v (by simp [RangeConstraint.iVars, hv]))
      rw [h2]; exact and_congr_left fun _ => h1
  | .rangeVar r inner, ts, ht, hi, hr => by
      simp only [satRangeC]
      have hrv : ρ₁.rVal r = ρ₂.rVal r := hr r (by simp [RangeConstraint.rVars])
      rw [hrv]
      exact and_congr_right fun _ =>
        satRangeC_congr inner ts ht hi (fun x hx => hr x (by simp [RangeConstraint.rVars, hx]))
  | .concat parts, ts, ht, hi, hr => satRangeConcat_congr parts ts ht hi hr

theorem satRangeConcat_congr {ρ₁ ρ₂ : Env} :
    ∀ (parts : List RangeConstraint) (ts : List Term),
      (∀ v ∈ RangeConstraint.tVarsList parts, ρ₁.tVal v = ρ₂.tVal v) →
      (∀ v ∈ RangeConstraint.iVarsList parts, ρ₁.iVal v = ρ₂.iVal v) →
      (∀ r ∈ RangeConstraint.rVarsList parts, ρ₁.rVal r = ρ₂.rVal r) →
      (satRangeConcat ρ₁ ts parts ↔ satRangeConcat ρ₂ ts parts)
  | [], _, _, _, _ => Iff.rfl
  | p :: ps, ts, ht, hi, hr => by
      simp only [satRangeConcat]
      refine exists_congr fun pre => exists_congr fun suf =>
        and_congr_right fun _ => and_congr ?_ ?_
      · exact satRangeC_congr p pre
          (fun v hv => ht v (by simp [RangeConstraint.tVarsList, hv]))
          (fun v hv => hi v (by simp [RangeConstraint.iVarsList, hv]))
          (fun r hr' => hr r (by simp [RangeConstraint.rVarsList, hr']))
      · exact satRangeConcat_congr ps suf
          (fun v hv => ht v (by simp [RangeConstraint.tVarsList, hv]))
          (fun v hv => hi v (by simp [RangeConstraint.iVarsList, hv]))
          (fun r hr' => hr r (by simp [RangeConstraint.rVarsList, hr']))
end

theorem satConstraint_congr {ρ₁ ρ₂ : Env} (c : Constraint)
    (ht : ∀ v ∈ c.tVars, ρ₁.tVal v = ρ₂.tVal v)
    (hi : ∀ v ∈ c.iVars, ρ₁.iVal v = ρ₂.iVal v)
    (hr : ∀ r ∈ c.rVars, ρ₁.rVal r = ρ₂.rVal r) :
    satConstraint ρ₁ c ↔ satConstraint ρ₂ c := by
  cases c with
  | termSat v tc =>
      simp only [satConstraint]
      have hv := ht v (by simp [Constraint.tVars])
      rw [hv]
      exact satTermC_congr tc (ρ₂.tVal v)
        (fun x hx => ht x (by simp [Constraint.tVars, hx])) hi
  | termEq v₁ v₂ =>
      simp only [satConstraint]
      rw [ht v₁ (by simp [Constraint.tVars]), ht v₂ (by simp [Constraint.tVars])]
  | relate p xs =>
      simp only [satConstraint, BindingRef.values_congr xs ht hr]
  | rangeSat r rc =>
      simp only [satConstraint]
      have hrv := hr r (by simp [Constraint.rVars])
      rw [hrv]
      exact satRangeC_congr rc (ρ₂.rVal r) ht hi
        (fun x hx => hr x (by simp [Constraint.rVars, hx]))
  | rangeEq r₁ r₂ =>
      simp only [satConstraint]
      rw [hr r₁ (by simp [Constraint.rVars]), hr r₂ (by simp [Constraint.rVars])]
  | rangeAt r idx v =>
      simp only [satConstraint]
      rw [hr r (by simp [Constraint.rVars]),
          ht v (by simp [Constraint.tVars]),
          IntExpr.eval_congr idx hi]
  | rangeLenEq r le =>
      simp only [satConstraint]
      rw [hr r (by simp [Constraint.rVars]), IntExpr.eval_congr le hi]
  | intRel cmp a b =>
      simp only [satConstraint]
      rw [IntExpr.eval_congr a (fun v hv => hi v (by simp [Constraint.iVars, hv])),
          IntExpr.eval_congr b (fun v hv => hi v (by simp [Constraint.iVars, hv]))]
  | sum r p out =>
      have terms : r.family ρ₁.tVal ρ₁.rVal = r.family ρ₂.tVal ρ₂.rVal := by
        cases r with
        | term v => simp [BindingRef.family, ht v (by simp [Constraint.tVars, BindingRef.term?])]
        | range v => simp [BindingRef.family, hr v (by simp [Constraint.rVars, BindingRef.range?])]
      have projection : p.read ρ₁.iVal = p.read ρ₂.iVal := by
        cases p with
        | measure => rfl
        | dimension ax =>
          simp only [IntProjection.read, IntExpr.eval_congr (ρ₁ := ρ₁.iVal) (ρ₂ := ρ₂.iVal) ax
            (fun v hv => hi v (by simp [Constraint.iVars, IntProjection.vars, hv]))]
      simp only [satConstraint, terms, projection]
      rw [IntExpr.eval_congr out (fun v hv => hi v (by simp [Constraint.iVars, hv]))]

-- Exact Substitution Preservation Theorems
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

-- ============================================================================
-- 6. OpaquePred & Formula Substitution / Locality Preservation
-- ============================================================================

def OpaquePred.substT (src dst : VarId) (o : OpaquePred) : OpaquePred :=
  { o with termDeps := o.termDeps.map fun v => if v == src then dst else v }

def OpaquePred.substI (src : VarId) (repl : IntExpr) (o : OpaquePred) : OpaquePred :=
  { o with intDeps := o.intDeps.map fun e => e.substVar src repl }

def OpaquePred.substR (src dst : VarId) (o : OpaquePred) : OpaquePred :=
  { o with rangeDeps := o.rangeDeps.map fun r => if r == src then dst else r }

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

def Formula.substT (src dst : VarId) (f : Formula) : Formula :=
  ⟨f.core.map (Constraint.substT src dst), f.opaques.map (OpaquePred.substT src dst)⟩

def Formula.substI (src : VarId) (repl : IntExpr) (f : Formula) : Formula :=
  ⟨f.core.map (Constraint.substI src repl), f.opaques.map (OpaquePred.substI src repl)⟩

def Formula.substR (src dst : VarId) (f : Formula) : Formula :=
  ⟨f.core.map (Constraint.substR src dst), f.opaques.map (OpaquePred.substR src dst)⟩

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

-- ============================================================================
-- 7. Structural BEq & Soundness for TermConstraint, RangeConstraint, Constraint
-- ============================================================================

mutual
def TermConstraint.beq : TermConstraint → TermConstraint → Bool
  | .any, .any => true
  | .eqConst t₁, .eqConst t₂ => t₁ == t₂
  | .base d₁ n₁, .base d₂ n₂ => d₁ == d₂ && n₁ == n₂
  | .test xs, .test ys => xs == ys
  | .product k ps₁, .product l ps₂ => k == l && TermConstraint.beqList ps₁ ps₂
  | .listOf e₁ l₁, .listOf e₂ l₂ => e₁.beq e₂ && l₁ == l₂
  | .intVal e₁, .intVal e₂ => e₁ == e₂
  | .var v₁ c₁, .var v₂ c₂ => v₁ == v₂ && c₁.beq c₂
  | .allOf cs₁, .allOf cs₂ => TermConstraint.beqList cs₁ cs₂
  | .anyOf cs₁, .anyOf cs₂ => TermConstraint.beqList cs₁ cs₂
  | _, _ => false

def TermConstraint.beqList : List TermConstraint → List TermConstraint → Bool
  | [], [] => true
  | x :: xs, y :: ys => x.beq y && TermConstraint.beqList xs ys
  | _, _ => false
end

instance : BEq TermConstraint := ⟨TermConstraint.beq⟩

mutual
theorem TermConstraint.beq_eq_true : ∀ (a b : TermConstraint), a.beq b = true → a = b := by
    intro a b h
    cases a <;> cases b <;>
      simp only [TermConstraint.beq, Bool.and_eq_true, _root_.beq_iff_eq,
        Bool.false_eq_true] at h <;> try contradiction
    all_goals
      first
      | rfl
      | exact congrArg _ h
      | exact congrArg _ (TermConstraint.beqList_eq_true _ _ h)
      | rw [h.1, h.2]
      | rw [TermConstraint.beq_eq_true _ _ h.1, h.2]
      | rw [h.1, TermConstraint.beq_eq_true _ _ h.2]
      | rw [h.1, TermConstraint.beqList_eq_true _ _ h.2]

theorem TermConstraint.beqList_eq_true :
    ∀ (xs ys : List TermConstraint), TermConstraint.beqList xs ys = true → xs = ys
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
      simp only [TermConstraint.beqList, Bool.and_eq_true] at h
      rw [TermConstraint.beq_eq_true x y h.1, TermConstraint.beqList_eq_true xs ys h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [TermConstraint.beqList] at h
end

mutual
theorem TermConstraint.beq_refl : ∀ (a : TermConstraint), a.beq a = true
  | .any => rfl
  | .eqConst t => by simp [TermConstraint.beq]
  | .base d n | .test _ => by simp [TermConstraint.beq]
  | .product k ps => by simp [TermConstraint.beq, TermConstraint.beqList_refl ps]
  | .listOf e l => by simp [TermConstraint.beq, TermConstraint.beq_refl e]
  | .intVal e => by simp [TermConstraint.beq]
  | .var v c => by simp [TermConstraint.beq, TermConstraint.beq_refl c]
  | .allOf cs => TermConstraint.beqList_refl cs
  | .anyOf cs => TermConstraint.beqList_refl cs

theorem TermConstraint.beqList_refl : ∀ (xs : List TermConstraint), TermConstraint.beqList xs xs = true
  | [] => rfl
  | x :: xs => by simp [TermConstraint.beqList, TermConstraint.beq_refl x, TermConstraint.beqList_refl xs]
end

instance : LawfulBEq TermConstraint where
  eq_of_beq h := TermConstraint.beq_eq_true _ _ h
  rfl := TermConstraint.beq_refl _

mutual
def RangeConstraint.beq : RangeConstraint → RangeConstraint → Bool
  | .anyRange, .anyRange => true
  | .single c₁, .single c₂ => c₁ == c₂
  | .rangeOf c₁, .rangeOf c₂ => c₁ == c₂
  | .rangeLen i₁ l₁, .rangeLen i₂ l₂ => i₁.beq i₂ && l₁ == l₂
  | .rangeVar r₁ i₁, .rangeVar r₂ i₂ => r₁ == r₂ && i₁.beq i₂
  | .concat ps₁, .concat ps₂ => RangeConstraint.beqList ps₁ ps₂
  | _, _ => false

def RangeConstraint.beqList : List RangeConstraint → List RangeConstraint → Bool
  | [], [] => true
  | x :: xs, y :: ys => x.beq y && RangeConstraint.beqList xs ys
  | _, _ => false
end

instance : BEq RangeConstraint := ⟨RangeConstraint.beq⟩

mutual
theorem RangeConstraint.beq_eq_true : ∀ (a b : RangeConstraint), a.beq b = true → a = b
  | .anyRange, .anyRange, _ => rfl
  | .single c₁, .single c₂, h => by simp only [RangeConstraint.beq, _root_.beq_iff_eq] at h; rw [h]
  | .rangeOf c₁, .rangeOf c₂, h => by simp only [RangeConstraint.beq, _root_.beq_iff_eq] at h; rw [h]
  | .rangeLen i₁ l₁, .rangeLen i₂ l₂, h => by
      simp only [RangeConstraint.beq, Bool.and_eq_true, _root_.beq_iff_eq] at h
      rw [RangeConstraint.beq_eq_true i₁ i₂ h.1, h.2]
  | .rangeVar r₁ i₁, .rangeVar r₂ i₂, h => by
      simp only [RangeConstraint.beq, Bool.and_eq_true, _root_.beq_iff_eq] at h
      rw [h.1, RangeConstraint.beq_eq_true i₁ i₂ h.2]
  | .concat ps₁, .concat ps₂, h => by
      simp only [RangeConstraint.beq] at h
      rw [RangeConstraint.beqList_eq_true ps₁ ps₂ h]
  | .anyRange, .single _, h | .anyRange, .rangeOf _, h | .anyRange, .rangeLen _ _, h
  | .anyRange, .rangeVar _ _, h | .anyRange, .concat _, h
  | .single _, .anyRange, h | .single _, .rangeOf _, h | .single _, .rangeLen _ _, h
  | .single _, .rangeVar _ _, h | .single _, .concat _, h
  | .rangeOf _, .anyRange, h | .rangeOf _, .single _, h | .rangeOf _, .rangeLen _ _, h
  | .rangeOf _, .rangeVar _ _, h | .rangeOf _, .concat _, h
  | .rangeLen _ _, .anyRange, h | .rangeLen _ _, .single _, h | .rangeLen _ _, .rangeOf _, h
  | .rangeLen _ _, .rangeVar _ _, h | .rangeLen _ _, .concat _, h
  | .rangeVar _ _, .anyRange, h | .rangeVar _ _, .single _, h | .rangeVar _ _, .rangeOf _, h
  | .rangeVar _ _, .rangeLen _ _, h | .rangeVar _ _, .concat _, h
  | .concat _, .anyRange, h | .concat _, .single _, h | .concat _, .rangeOf _, h
  | .concat _, .rangeLen _ _, h | .concat _, .rangeVar _ _, h => by
      simp [RangeConstraint.beq] at h

theorem RangeConstraint.beqList_eq_true :
    ∀ (xs ys : List RangeConstraint), RangeConstraint.beqList xs ys = true → xs = ys
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
      simp only [RangeConstraint.beqList, Bool.and_eq_true] at h
      rw [RangeConstraint.beq_eq_true x y h.1, RangeConstraint.beqList_eq_true xs ys h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [RangeConstraint.beqList] at h
end

mutual
theorem RangeConstraint.beq_refl : ∀ (a : RangeConstraint), a.beq a = true
  | .anyRange => rfl
  | .single c => by simp [RangeConstraint.beq]
  | .rangeOf c => by simp [RangeConstraint.beq]
  | .rangeLen i l => by simp [RangeConstraint.beq, RangeConstraint.beq_refl i]
  | .rangeVar r i => by simp [RangeConstraint.beq, RangeConstraint.beq_refl i]
  | .concat ps => RangeConstraint.beqList_refl ps

theorem RangeConstraint.beqList_refl : ∀ (xs : List RangeConstraint), RangeConstraint.beqList xs xs = true
  | [] => rfl
  | x :: xs => by simp [RangeConstraint.beqList, RangeConstraint.beq_refl x, RangeConstraint.beqList_refl xs]
end

instance : LawfulBEq RangeConstraint where
  eq_of_beq h := RangeConstraint.beq_eq_true _ _ h
  rfl := RangeConstraint.beq_refl _

def Constraint.beq : Constraint → Constraint → Bool
  | .termSat v₁ c₁, .termSat v₂ c₂ => v₁ == v₂ && c₁ == c₂
  | .termEq a₁ b₁, .termEq a₂ b₂ => a₁ == a₂ && b₁ == b₂
  | .relate a₁ b₁, .relate a₂ b₂ => decide (a₁ = a₂ ∧ b₁ = b₂)
  | .rangeSat r₁ c₁, .rangeSat r₂ c₂ => r₁ == r₂ && c₁ == c₂
  | .rangeEq a₁ b₁, .rangeEq a₂ b₂ => a₁ == a₂ && b₁ == b₂
  | .rangeAt r₁ i₁ v₁, .rangeAt r₂ i₂ v₂ => r₁ == r₂ && i₁ == i₂ && v₁ == v₂
  | .rangeLenEq r₁ l₁, .rangeLenEq r₂ l₂ => r₁ == r₂ && l₁ == l₂
  | .intRel c₁ a₁ b₁, .intRel c₂ a₂ b₂ => c₁ == c₂ && a₁ == a₂ && b₁ == b₂
  | .sum r₁ a₁ o₁, .sum r₂ a₂ o₂ => r₁ == r₂ && a₁ == a₂ && o₁ == o₂
  | _, _ => false

instance : BEq Constraint := ⟨Constraint.beq⟩

instance : LawfulBEq Constraint where
  eq_of_beq {a b} h := by
    cases a <;> cases b <;> simp [BEq.beq, Constraint.beq] at h ⊢
    all_goals
      try (exact ⟨h.1, TermConstraint.beq_eq_true _ _ h.2⟩)
      try (exact ⟨h.1, RangeConstraint.beq_eq_true _ _ h.2⟩)
      try (exact ⟨h.1.1, h.1.2, h.2⟩)
      try (exact ⟨h.1, h.2⟩)
  rfl {a} := by
    cases a <;> simp [BEq.beq, Constraint.beq, TermConstraint.beq_refl, RangeConstraint.beq_refl]

instance : DecidableEq TermConstraint := fun a b =>
  decidable_of_iff (a == b) _root_.beq_iff_eq

instance : DecidableEq Constraint := fun a b =>
  decidable_of_iff (a == b) _root_.beq_iff_eq

deriving instance DecidableEq for Formula

end

end Essence
