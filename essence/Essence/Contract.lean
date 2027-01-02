module

public import Essence.Constraints.Tuples
public import Essence.Constraints.Transfer
public import Essence.Contract.Builder
public import Essence.Composition.Realization
public import Essence.Contract.Assignment
public import Essence.Term.Substitution
public import Essence.Unify.Witness
public import Essence.Unify.Normalize
import Essence.Term.Append
import Essence.Term.Locality
import Essence.Term.SubstitutionLaws

/-! Boundary observations and witnesses for implication between complete formulas.
    Search proposes a substitution. The caller must check the resulting obligations. -/

public section

namespace Essence

namespace BoundaryContract

private inductive Binding where
  | term (src dst : VarId)
  | int (src : VarId) (expr : IntExpr)
  | range (src dst : VarId)

private def bind (c : BoundaryContract) : Binding → BoundaryContract
  | .term x y => { c with terms := c.terms.map fun v => if v == x then y else v
                          formula := c.formula.substT x y }
  | .int x y => { c with formula := c.formula.substI x y }
  | .range x y => { c with ranges := c.ranges.map fun v => if v == x then y else v
                           formula := c.formula.substR x y }

private theorem bind_entails (c : BoundaryContract) (s : Binding) :
    (bind c s).Entails c := by
  intro ρ
  cases s with
  | term x y =>
    refine ⟨ρ.setT x (ρ.tVal y), ?_, fun o => ⟨(Formula.accepts_substT ..).mp, (Formula.rejects_substT ..).mpr⟩⟩
    simp [bind, observe, Env.setT, Function.comp_def, apply_ite]
  | int x y =>
    refine ⟨ρ.setI x (y.eval ρ.iVal), rfl, fun o => ?_⟩
    exact ⟨(Formula.accepts_substI x y o ρ _).mp, (Formula.rejects_substI x y o ρ _).mpr⟩
  | range x y =>
    refine ⟨ρ.setR x (ρ.rVal y), ?_, fun o => ⟨(Formula.accepts_substR ..).mp, (Formula.rejects_substR ..).mpr⟩⟩
    simp [bind, observe, Env.setR, Function.comp_def, apply_ite]

theorem Entails.trans {a b c : BoundaryContract} (hab : a.Entails b) (hbc : b.Entails c) :
    a.Entails c := by
  rw [entails_iff_transfers] at hab hbc ⊢
  exact hab.comp hbc fun _ _ _ e e' => e.trans e'

/-- Match by first occurrence, boundary first. Temporary names keep swaps
    simultaneous, even when a target has two names for the same group. -/
private def alignNames (mk : VarId → VarId → Binding) (pairs : List (VarId × VarId)) : List Binding :=
  let tmp := VarId.freshPrefix (pairs.flatMap fun (x, y) => [x, y])
  let steps := (pairs.filter fun (x, y) => x != y).zipIdx.map fun ((x, y), i) =>
    let v := tmp ++ toString i
    (mk x v, mk v y)
  steps.map Prod.fst ++ steps.map Prod.snd

private def plan (a b : BoundaryContract) : List Binding :=
  let src := a.formula.support
  let dst := b.formula.support
  let first := alignNames .term ((b.terms ++ dst.tVars).eraseDups.zip (a.terms ++ src.tVars).eraseDups) ++
    alignNames (fun x y => .int x (.var y)) (dst.iVars.eraseDups.zip src.iVars.eraseDups)
  let cs := (first.foldl bind b).formula.core
  let available := (a.formula.core.flatMap Constraint.rVars).eraseDups
  -- Wrapping a graph adds internal groups for the same values. Reuse a group
  -- only if every obligation on it has a corresponding source constraint.
  let extra := (cs.flatMap Constraint.rVars).eraseDups.filterMap fun r => do
    guard (!b.ranges.contains r)
    let uses := cs.filter fun c => c.rVars.contains r
    let s ← available.find? fun s => uses.all fun c => a.formula.core.contains (c.substR r s)
    return (r, s)
  -- A verifier can be the only reader of a private group. Align remaining
  -- names by first occurrence, then check the entire substituted formula.
  let paired := b.ranges.zip a.ranges ++ extra
  let loose := fun (rs seen : List VarId) => rs.eraseDups.filter fun r => !seen.contains r
  let rest := (loose dst.rVars (b.ranges ++ extra.map Prod.fst)).zip
    (loose src.rVars (a.ranges ++ extra.map Prod.snd))
  first ++ alignNames .range (paired ++ rest)

def align (a b : BoundaryContract) : BoundaryContract :=
  (plan a b).foldl bind b

private theorem fold_entails (ss : List Binding) (b : BoundaryContract) :
    (ss.foldl bind b).Entails b := by
  induction ss generalizing b with
  | nil => exact fun ρ => ⟨ρ, rfl, fun _ => ⟨id, id⟩⟩
  | cons s ss ih => exact (ih (bind b s)).trans (bind_entails b s)

theorem align_entails (a b : BoundaryContract) : (align a b).Entails b :=
  fold_entails _ _

/-- A proposal must substitute the same witness in every constraint and
    every opaque argument, including occurrences outside the projected ports. -/
def specialize (b : BoundaryContract) (terms : List (VarId × VarId)) (ints : List (VarId × IntExpr)) :=
  ((terms.map fun (x,y) => Binding.term x y) ++ ints.map fun (x,e) => Binding.int x e).foldl bind b

theorem specialize_entails (b : BoundaryContract) (terms : List (VarId × VarId))
    (ints : List (VarId × IntExpr)) : (specialize b terms ints).Entails b :=
  fold_entails _ _

/-- A target-only component can have its own checked witness when it
    mentions no boundary variable and shares none with the covered part. -/
private def deps (c : Constraint) : List VarId := c.tVars ++ c.iVars ++ c.rVars

/-- A private witness must solve an entire connected component. Keeping a
    redundant known equation on a private variable can otherwise prevent its
    witness from being chosen. The disjointness check below remains decisive. -/
def coupled (t : BoundaryContract) (known : Constraint → Bool) : Constraint → Bool :=
  let seeds := (t.formula.core.filter fun c => !known c).flatMap deps
  if seeds.isEmpty then fun _ => false else
    let edges := t.formula.core.flatMap fun c => match deps c with
      | [] => []
      | v :: vs => vs.flatMap fun w => [(v, w), (w, v)]
    let vars := computeEscapingValues edges seeds
    fun c => (deps c).any vars.contains

def localWitness (t : BoundaryContract) (known : Constraint → Bool) : Bool :=
  let rest := t.formula.core.filter (fun c => !known c)
  let vars := rest.flatMap deps
  let fixed := t.terms ++ t.ranges ++ (t.formula.core.filter known).flatMap deps
  fixed.all (fun v => !vars.contains v) && Concrete.hasModel [] rest

/-- Only observed terms and ranges may be shared with the host. Integers
    are internal to a boundary contract. Test each sort independently. -/
@[expose] def Hygienic (b : BoundaryContract) (frame : Formula) (ts rs : List VarId) : Prop :=
  b.formula.Separated ⟨b.terms, [], b.ranges⟩ frame ⟨ts, [], rs⟩

instance (b : BoundaryContract) (f : Formula) (ts rs : List VarId) : Decidable (b.Hygienic f ts rs) := by
  unfold Hygienic
  infer_instance

/-- Glue independent witnesses without exposing private names to the frame. -/
theorem Hygienic.join {b : BoundaryContract} {g : Formula} {ts rs : List VarId} {δ σ : Env}
    (fresh : b.Hygienic g ts rs)
    (sameT : ∀ v ∈ b.terms, δ.tVal v = σ.tVal v) (sameR : ∀ v ∈ b.ranges, δ.rVal v = σ.rVal v) :
    ∃ τ, Env.agreeOn ts [] rs δ τ ∧ Env.agreeOnExt g.support δ τ ∧
      Env.agreeOnExt b.formula.support σ τ := by
  exact Formula.Separated.join fresh ⟨sameT, by simp, sameR⟩

/-- Attach a second formula at a shared interface. Each side supplies its own
    witness. Only variables on the interface may connect the target witnesses. -/
theorem Entails.attach {a b : BoundaryContract} {ts rs : List VarId} {f g : Formula}
    (h : a.Entails b)
    (bindings : Entails ⟨a.terms ++ ts, a.ranges ++ rs, f⟩ ⟨b.terms ++ ts, b.ranges ++ rs, g⟩)
    (fresh : b.Hygienic g ts rs) :
    Entails ⟨ts, rs, a.formula.append f⟩ ⟨ts, rs, b.formula.append g⟩ := by
  intro ρ
  obtain ⟨σ, eq, step⟩ := h ρ
  obtain ⟨δ, shared, rest⟩ := bindings ρ
  simp only [observe, Prod.mk.injEq, List.map_append] at eq shared
  obtain ⟨ports, extT⟩ := List.append_inj shared.1 (by simpa only [List.length_map] using congrArg List.length eq.1)
  obtain ⟨groups, extR⟩ := List.append_inj shared.2 (by simpa only [List.length_map] using congrArg List.length eq.2)
  have sameT := List.map_inj_left.mp (ports.symm.trans eq.1)
  have sameR := List.map_inj_left.mp (groups.symm.trans eq.2)
  obtain ⟨τ, sharedExt, keep, take⟩ := fresh.join sameT sameR
  refine ⟨τ, ?_, fun o => ?_⟩
  · simp only [observe, Prod.mk.injEq, extT, extR, List.map_inj_left]
    exact ⟨sharedExt.1, sharedExt.2.2⟩
  · obtain ⟨ba, br⟩ := b.formula.congr_support o take
    obtain ⟨ga, gr⟩ := g.congr_support o keep
    simp only [Formula.append_accepts_iff, Formula.append_rejects_iff]
    exact ⟨And.imp (ba.mp ∘ (step o).1) (ga.mp ∘ (rest o).1),
      Or.imp ((step o).2 ∘ br.mpr) ((rest o).2 ∘ gr.mpr)⟩

theorem Entails.refl (a : BoundaryContract) : a.Entails a :=
  fun ρ => ⟨ρ, rfl, fun _ => ⟨id, id⟩⟩

/-- An unchanged host is the identity case of attachment. -/
theorem Entails.frame {a b : Formula} {ports groups ts rs : List VarId} {f : Formula}
    (h : Entails ⟨ports, groups, a⟩ ⟨ports, groups, b⟩)
    (fresh : Hygienic ⟨ports, groups, b⟩ f ts rs) :
    Entails ⟨ts, rs, a.append f⟩ ⟨ts, rs, b.append f⟩ :=
  h.attach (Entails.refl _) fresh

/-- Rebuild a private group from the shared terms. Any second binding of an
    element becomes an equality obligation, including repeated SSA values. -/
private def bindGroup (r : VarId) (vs : List VarId) (c : Constraint) : Option Constraint :=
  match c with
  | .rangeLenEq s (.const k) => if s = r ∧ k = vs.length then none else some c
  | .rangeAt s (.const i) v =>
    if s = r ∧ 0 ≤ i then
      match vs[i.toNat]? with
      | some w => if v == w then none else some (.termEq v w)
      | none => some c
    else some c
  | _ => some c

private theorem bindGroup_sound (r : VarId) (vs : List VarId) (c : Constraint) (ρ : Env)
    (h : ∀ d, bindGroup r vs c = some d → satConstraint ρ d)
    (eq : ρ.rVal r = vs.map ρ.tVal) : satConstraint ρ c := by
  unfold bindGroup at h
  split at h
  · split at h
    · rename_i e; simp [satConstraint, IntExpr.eval, e.1, e.2, eq]
    · exact h _ rfl
  · split at h
    · rename_i e
      split at h
      · rename_i w hw
        split at h
        · rename_i same
          simp [satConstraint, IntExpr.eval, e.1, e.2, eq, hw, beq_iff_eq.mp same]
        · have v := h _ rfl
          simp only [satConstraint] at v
          simp [satConstraint, IntExpr.eval, e.1, e.2, eq, hw, v]
      · exact h _ rfl
    · exact h _ rfl
  · exact h _ rfl

private def instantiateGroup (r : VarId) (vs : List VarId) (c : Constraint) : List Constraint :=
  match c with
  | .rangeSat s (.rangeOf p) =>
    if s = r then vs.map (fun v => .termSat v p) else [c]
  | _ => (bindGroup r vs c).toList

private theorem instantiateGroup_sound (r : VarId) (vs : List VarId) (c : Constraint) (ρ : Env)
    (h : satCore ρ (instantiateGroup r vs c))
    (eq : ρ.rVal r = vs.map ρ.tVal) : satConstraint ρ c := by
  unfold instantiateGroup at h
  split at h
  · rename_i s p
    split at h
    · subst s
      rw [satConstraint, satRangeC, eq]
      simp only [satCore, List.forall_mem_map, satConstraint] at h
      clear eq
      induction vs with
      | nil => simp [satTermCListOf]
      | cons v vs ih =>
        simp only [List.forall_mem_cons] at h
        simpa only [List.map_cons, satTermCListOf] using And.intro h.1 (ih h.2)
    · exact h _ (by simp)
  · exact bindGroup_sound r vs c ρ (fun d hd => h d (by simp [hd])) eq

private def fillGroup (b : BoundaryContract) (r : VarId) (vs : List VarId) : BoundaryContract :=
  let f := { b.formula with core := b.formula.core.flatMap (instantiateGroup r vs) }
  if r ∈ b.ranges ∨ r ∈ f.support.rVars then b else { b with formula := f }

private theorem fillGroup_entails (b : BoundaryContract) (r : VarId) (vs : List VarId) :
    (fillGroup b r vs).Entails b := by
  unfold fillGroup
  dsimp only
  let f := { b.formula with core := b.formula.core.flatMap (instantiateGroup r vs) }
  split
  · exact Entails.refl _
  rename_i fresh
  simp only [not_or] at fresh
  intro ρ
  let σ := ρ.setR r (vs.map ρ.tVal)
  have same (x : VarId) (h : x ≠ r) : ρ.rVal x = σ.rVal x := by simp [σ, Env.setR, h]
  have keep : Env.agreeOnExt f.support ρ σ :=
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun x hx => same x (fun h => fresh.2 (by subst x; exact hx))⟩
  have core (hs : satCore σ f.core) : satCore σ b.formula.core := by
    intro c hc
    apply instantiateGroup_sound r vs c σ (fun d hd => hs d (List.mem_flatMap.mpr ⟨_, hc, hd⟩))
    simp [σ, Env.setR]
  refine ⟨σ, ?_, fun o => ?_⟩
  · exact Prod.ext rfl (List.map_congr_left fun x hx => same x (fun h => fresh.1 (h ▸ hx)))
  · have eq := f.congr_support o keep
    exact ⟨fun ha => let h := eq.1.mp ha; ⟨core h.1, h.2⟩,
      fun hr => eq.2.mpr (Or.imp (mt core) id hr)⟩

private def groupPlan (b : BoundaryContract) : List (VarId × List VarId) :=
  (rangeTuples b.formula.core).filter fun (r, _) => !b.ranges.contains r

def fillGroups (b : BoundaryContract) : BoundaryContract :=
  (groupPlan b).foldl (fun c p => fillGroup c p.1 p.2) b

theorem fillGroups_entails (b : BoundaryContract) : b.fillGroups.Entails b := by
  unfold fillGroups
  generalize groupPlan b = ps
  induction ps generalizing b with
  | nil => exact Entails.refl _
  | cons p ps ih => exact (ih _).trans (fillGroup_entails b p.1 p.2)

/-- Retain the builder's premises when hiding its output. All uses of the
    hidden term must be accounted for by the one defining constraint. -/
private def hideTerm (b : BoundaryContract) (c : Constraint) : BoundaryContract :=
  match c with
  | .termSat v d =>
    match buildTerm d with
    | none => b
    | some plan =>
      let f := { b.formula with core := plan.needs ++ b.formula.core.erase c }
      if v ∈ b.terms ++ d.tVars ++ f.support.tVars then b else { b with formula := f }
  | _ => b

private theorem hideTerm_entails (b : BoundaryContract) (c : Constraint) :
    (b.hideTerm c).Entails b := by
  cases c <;> try exact Entails.refl _
  rename_i v d
  simp only [hideTerm]
  cases buildTerm d with
  | none => exact Entails.refl _
  | some plan =>
    dsimp only
    split
    · exact Entails.refl _
    rename_i fresh
    simp only [List.mem_append, not_or] at fresh
    intro ρ
    let f := { b.formula with core := plan.needs ++ b.formula.core.erase (.termSat v d) }
    let σ := ρ.setT v (plan.make ρ)
    have same (x) (h : x ≠ v) : ρ.tVal x = σ.tVal x := by simp [σ, Env.setT, h]
    have unused : v ∉ f.support.tVars := fresh.2
    have agrees : Env.agreeOnExt f.support ρ σ :=
      ⟨fun x hx => same x (fun h => unused (h ▸ hx)), fun _ _ => rfl, fun _ _ => rfl⟩
    have core (hs : satCore ρ f.core) : satCore σ b.formula.core := by
      intro c hc
      by_cases eq : c = .termSat v d
      · subst c
        have ext := satTermC_congr (ρ₁ := ρ) (ρ₂ := σ) d (plan.make ρ)
          (fun x hx => same x (fun h => fresh.1.2 (h ▸ hx))) (fun _ _ => rfl)
        have h := plan.sound ρ fun _ hu => hs _ (List.mem_append_left _ hu)
        simpa [satConstraint, σ, Env.setT] using ext.mp h
      · have mem : c ∈ f.core := List.mem_append_right _ ((List.mem_erase_of_ne eq).mpr hc)
        exact (satConstraint_congr c
          (fun x hx => agrees.1 x (List.mem_append_left _ (List.mem_flatMap.mpr ⟨c, mem, hx⟩)))
          (fun _ _ => rfl) (fun _ _ => rfl)).mp (hs c mem)
    refine ⟨σ, Prod.ext (List.map_congr_left fun x hx =>
      same x (fun h => fresh.1.1 (h ▸ hx))) rfl, fun o => ?_⟩
    have eq := f.congr_support o agrees
    refine ⟨fun ha => ⟨core ha.1, (eq.1.mp ha).2⟩, ?_⟩
    rintro (bad | op)
    · exact Or.inl (mt core bad)
    · exact eq.2.mpr (Or.inr op)

def projectPrivate (b : BoundaryContract) :=
  b.fillGroups.formula.core.foldl hideTerm b.fillGroups

theorem projectPrivate_entails (b : BoundaryContract) : b.projectPrivate.Entails b := by
  refine Entails.trans ?_ (fillGroups_entails b)
  unfold projectPrivate
  generalize b.fillGroups.formula.core = cs
  generalize b.fillGroups = t
  induction cs generalizing t with
  | nil => exact Entails.refl _
  | cons c cs ih => exact (ih _).trans (hideTerm_entails t c)

theorem localWitness_sound (t : BoundaryContract) (known : Constraint → Bool)
    (h : t.localWitness known) (ρ : Env) (hk : satCore ρ (t.formula.core.filter known)) :
    ∃ σ, t.observe ρ = t.observe σ ∧ satCore σ t.formula.core := by
  let rest := t.formula.core.filter (fun c => !known c)
  let vars := rest.flatMap deps
  simp only [localWitness, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
  obtain ⟨τ, _, hs⟩ := Concrete.hasModel_sound _ _ h.2
  let σ := Env.overlay ⟨vars, vars, vars⟩ ρ τ
  refine ⟨σ, ?_, ?_⟩
  · unfold observe
    congr 1
    · apply List.map_congr_left
      intro x hx
      have hno : vars.contains x = false := h.1 x (by simp [hx])
      simp only [σ, Env.overlay, hno, Bool.false_eq_true, ↓reduceIte]
    · apply List.map_congr_left
      intro x hx
      have hno : vars.contains x = false := h.1 x (by simp [hx])
      simp only [σ, Env.overlay, hno, Bool.false_eq_true, ↓reduceIte]
  · intro c hc
    by_cases good : known c
    · have hmem := List.mem_filter.mpr ⟨hc, good⟩
      have disj (v) (hv : v ∈ deps c) : vars.contains v = false :=
        h.1 v (List.mem_append_right _ (List.mem_flatMap.mpr ⟨c, hmem, hv⟩))
      apply (satConstraint_congr (ρ₁ := ρ) c ?_ ?_ ?_).mp (hk c hmem)
      all_goals intro v hv; simp only [σ, Env.overlay, disj v (by simp [deps, hv]), Bool.false_eq_true, ↓reduceIte]
    · have hm : c ∈ rest := List.mem_filter.mpr ⟨hc, by simp [good]⟩
      have localVar (v) (hv : v ∈ deps c) : vars.contains v = true :=
        List.contains_iff_mem.mpr (List.mem_flatMap.mpr ⟨c, hm, hv⟩)
      apply (satConstraint_congr (ρ₁ := τ) c ?_ ?_ ?_).mp (hs c hm)
      all_goals intro v hv; simp only [σ, Env.overlay, localVar v (by simp [deps, hv]), ↓reduceIte]

@[expose] def CoreEntails (a b : BoundaryContract) : Prop :=
  ∀ ρ, satCore ρ a.formula.core → ∃ σ, a.observe ρ = b.observe σ ∧ satCore σ b.formula.core

/-- Every admitted boundary observation has a completion of all internal
    variables. The two sides need not share any internal variable names. -/
@[expose] def Admits (c : BoundaryContract) (obs : List Term × List (List Term)) : Prop :=
  ∃ ρ, c.observe ρ = obs ∧ satCore ρ c.formula.core

theorem CoreEntails.admits {a b : BoundaryContract} (h : a.CoreEntails b)
    {obs : List Term × List (List Term)} (ha : a.Admits obs) : b.Admits obs := by
  obtain ⟨ρ, rfl, hs⟩ := ha
  obtain ⟨σ, he, hm⟩ := h ρ hs
  exact ⟨σ, he.symm, hm⟩

/-- A shared signature assignment restricts to any subcollection of uses.
    List inclusion also permits repetition and permutations. -/
theorem coreEntails_on {a b : OpSchema} {us vs : List SymbolUseSpec}
    (h : (a.contractOn us).CoreEntails (b.contractOn us)) (sub : vs ⊆ us) :
    (a.contractOn vs).CoreEntails (b.contractOn vs) := by
  intro ρ hs
  obtain ⟨σ, he, ht⟩ := h ρ hs
  refine ⟨σ, ?_, ht⟩
  simp only [observe, OpSchema.contractOn, Prod.mk.injEq, List.map_append] at he ⊢
  obtain ⟨ports, sigs⟩ := List.append_inj he.1 (by
    have len := congrArg List.length he.1
    simpa only [List.length_append, List.length_map, Nat.add_right_cancel_iff] using len)
  refine ⟨?_, he.2⟩
  rw [ports]
  exact congrArg (_ ++ ·) (List.map_inj_left.mpr fun v hv =>
    List.map_inj_left.mp sigs v (List.filterMap_subset _ sub hv))

private theorem allTrue (ρ : Env) (os : List OpaquePred) :
    evalOpaques (fun _ _ _ _ => some true) ρ os = some true := by
  induction os <;> simp_all only [evalOpaques, OpaquePred.eval]

theorem Entails.core {a b : BoundaryContract} (h : a.Entails b) : a.CoreEntails b := by
  intro ρ hs
  obtain ⟨σ, he, ho⟩ := h ρ
  exact ⟨σ, he, ((ho (fun _ _ _ _ => some true)).1 ⟨hs, allTrue ρ _⟩).1⟩

@[expose] def visible (c : BoundaryContract) : ExtVars := ⟨c.terms, [], c.ranges⟩

/-- Fix the target at all the public readings of one source assignment. -/
@[expose] def atValues (c : BoundaryContract) (vs : ExtVars.Values) : Assignment :=
  ⟨c.terms.zip vs.1, c.ranges.zip vs.2.2⟩

theorem atValues_holds (c : BoundaryContract) (ρ : Env) :
    (c.atValues (c.visible.read ρ)).Holds ρ := by
  have pairs {α β : Type} (f : α → β) (xs : List α) :
      ∀ p ∈ xs.zip (xs.map f), f p.1 = p.2 := by
    induction xs with
    | nil => simp
    | cons x xs ih => exact List.forall_mem_cons.mpr ⟨rfl, ih⟩
  exact ⟨pairs ρ.tVal c.terms, pairs ρ.rVal c.ranges⟩

@[expose] def solve (b : BoundaryContract) (a : Assignment) (rounds : Nat := 8) :=
  canonicalize (b.visible.mapVars Assignment.original) (a.restrict b.formula) rounds

def counterexample? (a b : BoundaryContract) : Option BoundaryWitness :=
  Concrete.choices.findSome? fun pick => (Concrete.model? pick a.formula.core).bind fun ρ =>
    let w := a.formula.boundaryWitness a.visible ρ
    if (b.solve (b.atValues w.values)).unsat then some w else none

theorem counterexample_sound {a b : BoundaryContract} {w}
    (h : a.counterexample? b = some w) :
    a.formula.Realizes a.visible w ∧ ∀ σ, b.visible.read σ = w.values → ¬satCore σ b.formula.core := by
  obtain ⟨pick, _, found⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨ρ, model, fail⟩ := Option.bind_eq_some_iff.mp found
  dsimp only at fail
  split at fail <;> try contradiction
  rename_i unsat
  cases fail
  refine ⟨Formula.realizes_witness _ (Concrete.model_sound _ _ _ _ model).2, ?_⟩
  intro σ same valid
  let o : ExtOracle := fun _ _ _ _ => some true
  apply canonicalize_unsat_orig_no_accept _ _ _ unsat o (Assignment.extend σ)
  rw [Assignment.restrict_accepts, Assignment.pull_extend]
  exact ⟨⟨valid, allTrue σ _⟩, Assignment.extend_holds (same ▸ b.atValues_holds σ)⟩

theorem refuted_sound {a b : BoundaryContract} {w}
    (h : a.counterexample? b = some w) : ¬ a.Entails b := by
  obtain ⟨⟨ρ, obs, core, _⟩, bad⟩ := counterexample_sound h
  intro ent
  obtain ⟨σ, same, ok⟩ := ent.core ρ core
  have eq : a.visible.read ρ = b.visible.read σ := by
    simp only [observe, Prod.mk.injEq] at same
    simp [visible, ExtVars.read, same]
  exact bad σ (eq.symm.trans obs) ok

#print axioms counterexample_sound
#print axioms refuted_sound

end BoundaryContract
end Essence
