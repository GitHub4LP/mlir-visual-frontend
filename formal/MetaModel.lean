/-
  Formalization of core mathematical invariants of `model/meta`
  (Unified 6-dimensional MLIR Metamodel).

  Zero `sorry`, pure Lean 4 core (no external dependencies).

  Theorems proved:
    1. `eq_subst_sound`: Equality substitution in `simplify.py` preserves exact
       constraint satisfaction.
    2. `nested_equiv_inlined`: Composing a derived composite Op inside an outer
       graph is semantically equivalent to inlining its implementation graph
       (`derive_composite` ≡ `inline_graph`).
    3. `local_effect_elim_sound` & `all_local_is_pure`: Eliminating memory
       effects targeting non-escaping local allocations preserves all
       externally observable effects (sound `Pure` derivation).
-/

namespace MetaModel

-- ============================================================================
-- 1. Core Type & Constraint Semantics (`model/meta/{types,constraints,simplify}.py`)
-- ============================================================================

abbrev Var := String

/-- Abstract concrete MLIR type domain (polymorphic over any concrete type universe). -/
inductive TypeTerm (Ty : Type) where
  | concrete : Ty → TypeTerm Ty
  | var      : Var → TypeTerm Ty
  deriving DecidableEq, Repr

/-- An assignment maps type variables to concrete types. -/
abbrev Env (Ty : Type) := Var → Ty

def evalTerm {Ty : Type} (env : Env Ty) : TypeTerm Ty → Ty
  | .concrete t => t
  | .var x      => env x

/-- Substitute `x ↦ r` inside a `TypeTerm`. -/
def substTerm {Ty : Type} (x : Var) (r : TypeTerm Ty) : TypeTerm Ty → TypeTerm Ty
  | .concrete t => .concrete t
  | .var y      => if y = x then r else .var y

/-- Core constraint language (equality + arbitrary unary/binary predicates). -/
inductive Constraint (Ty : Type) where
  | eq   : TypeTerm Ty → TypeTerm Ty → Constraint Ty
  | pred : (Ty → Prop) → TypeTerm Ty → Constraint Ty
  | rel  : (Ty → Ty → Prop) → TypeTerm Ty → TypeTerm Ty → Constraint Ty

def substConstraint {Ty : Type} (x : Var) (r : TypeTerm Ty) : Constraint Ty → Constraint Ty
  | .eq a b   => .eq (substTerm x r a) (substTerm x r b)
  | .pred p a => .pred p (substTerm x r a)
  | .rel R a b => .rel R (substTerm x r a) (substTerm x r b)

def satConstraint {Ty : Type} (env : Env Ty) : Constraint Ty → Prop
  | .eq a b    => evalTerm env a = evalTerm env b
  | .pred p a  => p (evalTerm env a)
  | .rel R a b => R (evalTerm env a) (evalTerm env b)

def satAll {Ty : Type} (env : Env Ty) (cs : List (Constraint Ty)) : Prop :=
  ∀ c, c ∈ cs → satConstraint env c

theorem evalTerm_subst {Ty : Type} (env : Env Ty) (x : Var) (r t : TypeTerm Ty)
    (hx : env x = evalTerm env r) :
    evalTerm env (substTerm x r t) = evalTerm env t := by
  cases t with
  | concrete _ => rfl
  | var y =>
    simp only [substTerm]
    split
    · next h => subst h; exact hx.symm
    · rfl

theorem satConstraint_subst {Ty : Type} (env : Env Ty) (x : Var) (r : TypeTerm Ty)
    (c : Constraint Ty) (hx : env x = evalTerm env r) :
    satConstraint env (substConstraint x r c) ↔ satConstraint env c := by
  cases c with
  | eq a b =>
    simp only [substConstraint, satConstraint, evalTerm_subst env x r _ hx]
  | pred p a =>
    simp only [substConstraint, satConstraint, evalTerm_subst env x r _ hx]
  | rel R a b =>
    simp only [substConstraint, satConstraint, evalTerm_subst env x r _ hx]

/--
  Theorem 1 (Equality Substitution Soundness — `simplify.py`):
  When `Eq(var x, r)` holds, substituting `x ↦ r` across the remaining
  constraints `cs` produces an exactly equivalent constraint system.
-/
theorem eq_subst_sound {Ty : Type} (env : Env Ty) (x : Var) (r : TypeTerm Ty)
    (cs : List (Constraint Ty)) :
    satAll env (.eq (.var x) r :: cs) ↔
      (env x = evalTerm env r ∧ satAll env (cs.map (substConstraint x r))) := by
  constructor
  · intro h
    have hx : env x = evalTerm env r := h (.eq (.var x) r) (List.Mem.head _)
    refine ⟨hx, ?_⟩
    intro c hc
    rcases List.mem_map.mp hc with ⟨c0, hc0, rfl⟩
    exact (satConstraint_subst env x r c0 hx).mpr (h c0 (List.Mem.tail _ hc0))
  · rintro ⟨hx, hcs⟩ c hc
    cases hc with
    | head => exact hx
    | tail _ hmem =>
      have := hcs (substConstraint x r c) (List.mem_map_of_mem hmem)
      exact (satConstraint_subst env x r c hx).mp this

-- ============================================================================
-- 2. Isomorphic Composite Op Nesting = Inlining (`derive.py` ≡ `inline_graph`)
-- ============================================================================

/--
  Theorem 2 (Composite Nesting Equivalence — `derive.py` / `check.py`):
  Given an outer graph constraint `Outer(ext, mid)` and a composite op whose
  derived schema is `Derived(mid) := ∃ inner, Sub(mid, inner)`:
  Embedding the composite op as a node in the outer graph (quantifying over
  `mid` and using `Derived(mid)`) is logically equivalent to inlining the
  subgraph directly (quantifying jointly over `(mid, inner)`).
-/
theorem nested_equiv_inlined
    {Ext Mid Inner : Type}
    (Outer : Ext → Mid → Prop)
    (Sub   : Mid → Inner → Prop)
    (ext   : Ext) :
    (∃ mid, Outer ext mid ∧ (∃ inner, Sub mid inner)) ↔
    (∃ mid inner, Outer ext mid ∧ Sub mid inner) := by
  constructor
  · rintro ⟨mid, hO, inner, hS⟩
    exact ⟨mid, inner, hO, hS⟩
  · rintro ⟨mid, inner, hO, hS⟩
    exact ⟨mid, hO, inner, hS⟩

-- ============================================================================
-- 3. Sound Local Effect Elimination (`derive.py` -> `Pure`)
-- ============================================================================

inductive EffectKind where
  | Read | Write | Alloc | Free
  deriving DecidableEq, Repr

structure Effect where
  kind   : EffectKind
  target : Option Var  -- `none` = global / unknown target
  deriving DecidableEq, Repr

/-- An effect is externally observable w.r.t. external port set `ext` if its
    target is either global (`none`) or in `ext`. -/
def isObservable (ext : Var → Prop) (e : Effect) : Prop :=
  match e.target with
  | none   => True
  | some v => ext v

/-- Sound local effect elimination filter: drops effects targeting a known
    non-escaping local allocation `v ∈ locals` (where `locals` is disjoint from `ext`). -/
def elimLocalEffects (isLocal : Var → Bool) (effs : List Effect) : List Effect :=
  effs.filter fun e =>
    match e.target with
    | none   => true
    | some v => !isLocal v

/--
  Theorem 3a (Local Effect Elimination Soundness):
  If every local value `v` (with `isLocal v = true`) is non-escaping
  (`¬ ext v`), then filtering out local effects preserves the exact set of
  externally observable effects.
-/
theorem local_effect_elim_sound
    (ext : Var → Prop)
    (isLocal : Var → Bool)
    (hNonEscape : ∀ v, isLocal v = true → ¬ ext v)
    (effs : List Effect)
    (e : Effect)
    (hObs : isObservable ext e) :
    e ∈ elimLocalEffects isLocal effs ↔ e ∈ effs := by
  simp only [elimLocalEffects, List.mem_filter]
  constructor
  · intro h; exact h.1
  · intro hmem
    refine ⟨hmem, ?_⟩
    cases h : e.target with
    | none => rfl
    | some v =>
      simp only [isObservable, h] at hObs
      cases hl : isLocal v with
      | false => simp [hl]
      | true  => exact absurd hObs (hNonEscape v hl)

/--
  Theorem 3b (Sound `Pure` Derivation):
  If every effect in a composite graph targets a non-escaping local allocation,
  then `elimLocalEffects` yields the empty list (`Pure`).
-/
theorem all_local_is_pure
    (isLocal : Var → Bool)
    (effs : List Effect)
    (hAll : ∀ e ∈ effs, ∃ v, e.target = some v ∧ isLocal v = true) :
    elimLocalEffects isLocal effs = [] := by
  induction effs with
  | nil => rfl
  | cons e rest ih =>
    rcases hAll e (List.Mem.head _) with ⟨v, hv, hl⟩
    simp only [elimLocalEffects, List.filter_cons, hv, hl, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte]
    exact ih (fun e' he' => hAll e' (List.Mem.tail _ he'))

-- ============================================================================
-- 4. Attribute Lifting Domain Intersection (`derive.py` / `simplify.py`)
-- ============================================================================

/--
  Theorem 4 (Attribute Domain Intersection Soundness):
  When two internal properties with domains `D1` and `D2` are lifted to the
  same public attribute, an attribute value satisfies both internal constraints
  iff it lies in the intersected domain `fun v => D1 v ∧ D2 v`.
-/
theorem attr_domain_inter_sound {A : Type} (D1 D2 : A → Prop) (v : A) :
    (D1 v ∧ D2 v) ↔ (fun x => D1 x ∧ D2 x) v :=
  Iff.rfl

/-- Narrowing: any value in the intersected domain satisfies each constituent domain. -/
theorem attr_domain_narrow_left {A : Type} (D1 D2 : A → Prop) (v : A)
    (h : D1 v ∧ D2 v) : D1 v :=
  h.1

theorem attr_domain_narrow_right {A : Type} (D1 D2 : A → Prop) (v : A)
    (h : D1 v ∧ D2 v) : D2 v :=
  h.2

-- ============================================================================
-- 5. Nested SymbolTable Visibility (`symbols.py`)
-- ============================================================================

inductive Visibility where
  | pub | nested | priv
  deriving DecidableEq, Repr

structure SymEntry where
  name : String
  vis  : Visibility
  deriving DecidableEq, Repr

/-- Cross-table lookup permits `pub` and `nested`, and rejects `priv`. -/
def canResolveCrossTable (e : SymEntry) : Bool :=
  match e.vis with
  | .priv   => false
  | .pub    => true
  | .nested => true

/--
  Theorem 5 (Private Symbol Isolation):
  A `private` symbol can never be resolved from outside its defining SymbolTable.
-/
theorem private_symbol_isolated (e : SymEntry) (h : e.vis = .priv) :
    canResolveCrossTable e = false := by
  simp [canResolveCrossTable, h]

end MetaModel
