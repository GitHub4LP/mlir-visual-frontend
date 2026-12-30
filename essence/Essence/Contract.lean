import Essence.Unify

/-! Boundary observations and witnesses for implication between complete formulas.
    Search proposes a substitution. The caller must check the resulting obligations. -/

namespace Essence

/-- All variables read by a formula, including the arguments supplied to hooks. -/
def Formula.support (f : Formula) : ExtVars :=
  ⟨f.core.flatMap Constraint.tVars ++ f.opaques.flatMap (·.termDeps),
   f.core.flatMap Constraint.iVars ++ f.opaques.flatMap (·.iVars),
   f.core.flatMap Constraint.rVars ++ f.opaques.flatMap (·.rangeDeps)⟩

theorem Formula.congr_support (f : Formula) (o : ExtOracle) {ρ σ : Env}
    (h : Env.agreeOnExt f.support ρ σ) :
    (f.Accepts o ρ ↔ f.Accepts o σ) ∧ (f.Rejects o ρ ↔ f.Rejects o σ) := by
  obtain ⟨ht, hi, hr⟩ := h
  have core : satCore ρ f.core ↔ satCore σ f.core := by
    apply forall_congr' fun c => forall_congr' fun hc => satConstraint_congr c ?_ ?_ ?_
    · exact fun v hv => ht v (List.mem_append_left _ (List.mem_flatMap.mpr ⟨c, hc, hv⟩))
    · exact fun v hv => hi v (List.mem_append_left _ (List.mem_flatMap.mpr ⟨c, hc, hv⟩))
    · exact fun v hv => hr v (List.mem_append_left _ (List.mem_flatMap.mpr ⟨c, hc, hv⟩))
  have args (p : OpaquePred) (hp : p ∈ f.opaques) : p.eval o ρ = p.eval o σ := by
    unfold OpaquePred.eval
    congr 1
    · exact List.map_congr_left fun v hv => ht v (List.mem_append_right _ (List.mem_flatMap.mpr ⟨p, hp, hv⟩))
    · apply List.map_congr_left
      intro e he
      apply IntExpr.eval_congr
      intro v hv
      apply hi v (List.mem_append_right _ (List.mem_flatMap.mpr ⟨p, hp, ?_⟩))
      unfold OpaquePred.iVars
      generalize p.intDeps = es at he ⊢
      induction es with
      | nil => contradiction
      | cons x xs ih =>
        rcases List.mem_cons.mp he with rfl | he
        · exact List.mem_append_left _ hv
        · exact List.mem_append_right _ (ih he)
    · exact List.map_congr_left fun v hv => hr v (List.mem_append_right _ (List.mem_flatMap.mpr ⟨p, hp, hv⟩))
  have ops : evalOpaques o ρ f.opaques = evalOpaques o σ f.opaques := by
    generalize f.opaques = ps at args ⊢
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      simp only [evalOpaques, args p (by simp), ih (fun q hq => args q (by simp [hq]))]
  simp only [Accepts, Rejects, core, ops, iff_self, and_self]

/-- Joint refinement of two complete formulas. The relation describes the
    observations that survive. One witness must work for every interpretation
    in the family, including interpretations that leave a hook undecided. -/
def Formula.Transfers {ι : Type} (a b : Formula) (link : Env → Env → Prop)
    (interpret : ι → ExtOracle) : Prop :=
  ∀ ρ, ∃ σ, link ρ σ ∧ ∀ i,
    (a.Accepts (interpret i) ρ → b.Accepts (interpret i) σ) ∧
    (b.Rejects (interpret i) σ → a.Rejects (interpret i) ρ)

namespace Formula.Transfers
variable {a b c : Formula} {R S : Env → Env → Prop} {ι : Type} {o : ι → ExtOracle}

/-- Both steps must use the same intermediate assignment. -/
theorem comp {T : Env → Env → Prop} (h : a.Transfers b R o) (k : b.Transfers c S o)
    (join : ∀ ρ σ δ, R ρ σ → S σ δ → T ρ δ) : a.Transfers c T o := by
  intro ρ
  obtain ⟨σ, r, ab⟩ := h ρ
  obtain ⟨δ, s, bc⟩ := k σ
  exact ⟨δ, join ρ σ δ r s, fun i => ⟨(bc i).1 ∘ (ab i).1, (ab i).2 ∘ (bc i).2⟩⟩

/-- A generic proof applies under additional local assumptions about hooks.
    The converse would silently promote a conditional result to a universal one. -/
theorem restrict {κ : Type} (h : a.Transfers b R o) (f : κ → ι) :
    a.Transfers b R (o ∘ f) := by
  intro ρ
  obtain ⟨σ, r, ok⟩ := h ρ
  exact ⟨σ, r, fun i => ok (f i)⟩

end Formula.Transfers

structure BoundaryContract where
  terms : List VarId
  ranges : List VarId
  formula : Formula

/-- Ports are positional. Observe the same named signature variables on both
    sides of a refinement, including when uses are reordered or removed. -/
def OpSchema.contractOn (s : OpSchema) (uses : List SymbolUseSpec)
    (ports : List PortSlot := s.operands ++ s.results) : BoundaryContract :=
  { terms := ports.filterMap (·.elemVar?) ++ s.properties.map (·.termVar) ++
      uses.filterMap (·.sigVar?)
    ranges := ports.map (·.rangeVar) ++ s.regions.flatMap (fun r => [r.entryArgRange, r.yieldedRange]) ++
      s.successors.map (·.argRange)
    formula := s.formula }

def OpSchema.contract (s : OpSchema) := s.contractOn s.mechanisms.symbol.symbolUses

namespace BoundaryContract

def observe (c : BoundaryContract) (ρ : Env) : List Term × List (List Term) :=
  (c.terms.map ρ.tVal, c.ranges.map ρ.rVal)

/-- Each source assignment must have a target assignment with the same
    boundary. Acceptance travels forward and rejection travels backward
    for every interpretation of the remaining opaque predicates. -/
def Entails (a b : BoundaryContract) : Prop :=
  ∀ ρ, ∃ σ, a.observe ρ = b.observe σ ∧ ∀ o,
    (a.formula.Accepts o ρ → b.formula.Accepts o σ) ∧
    (b.formula.Rejects o σ → a.formula.Rejects o ρ)

theorem entails_iff_transfers (a b : BoundaryContract) :
    a.Entails b ↔ a.formula.Transfers b.formula (fun ρ σ => a.observe ρ = b.observe σ) id :=
  Iff.rfl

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
  let len := pairs.foldl (fun n p => max n (max p.1.length p.2.length)) 0
  let tmp := String.ofList (List.replicate (len + 1) '_')
  let steps := (pairs.filter fun (x, y) => x != y).zipIdx.map fun ((x, y), i) =>
    let v := tmp ++ toString i
    (mk x v, mk v y)
  steps.map Prod.fst ++ steps.map Prod.snd

private def plan (a b : BoundaryContract) : List Binding :=
  let ts := fun (c : BoundaryContract) =>
    (c.terms ++ c.formula.core.flatMap Constraint.tVars ++ c.formula.opaques.flatMap (·.termDeps)).eraseDups
  let ints := fun (c : BoundaryContract) =>
    (c.formula.core.flatMap Constraint.iVars ++ c.formula.opaques.flatMap OpaquePred.iVars).eraseDups
  let first := alignNames .term ((ts b).zip (ts a)) ++ alignNames (fun x y => .int x (.var y)) ((ints b).zip (ints a))
  let cs := (first.foldl bind b).formula.core
  let available := (a.formula.core.flatMap Constraint.rVars).eraseDups
  -- Wrapping a graph adds internal groups for the same values. Reuse a group
  -- only if every obligation on it has a corresponding source constraint.
  let extra := (cs.flatMap Constraint.rVars).eraseDups.filterMap fun r => do
    guard (!b.ranges.contains r)
    let uses := cs.filter fun c => c.rVars.contains r
    let s ← available.find? fun s => uses.all fun c => a.formula.core.contains (c.substR r s)
    return (r, s)
  first ++ alignNames .range (b.ranges.zip a.ranges ++ extra)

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

private def overlay (vars : ExtVars) (base other : Env) : Env :=
  { tVal := fun v => if vars.tVars.contains v then other.tVal v else base.tVal v
    iVal := fun v => if vars.iVars.contains v then other.iVal v else base.iVal v
    rVal := fun v => if vars.rVars.contains v then other.rVal v else base.rVal v }

/-- Only observed terms and ranges may be shared with the host. Integers
    are internal to a boundary contract. Test each sort independently. -/
def Hygienic (b : BoundaryContract) (frame : Formula) (ts rs : List VarId) : Prop :=
  (∀ v ∈ b.formula.support.tVars, v ∈ frame.support.tVars ++ ts → v ∈ b.terms) ∧
  (∀ v ∈ b.formula.support.iVars, v ∉ frame.support.iVars) ∧
  (∀ v ∈ b.formula.support.rVars, v ∈ frame.support.rVars ++ rs → v ∈ b.ranges)

instance (b : BoundaryContract) (f : Formula) (ts rs : List VarId) : Decidable (b.Hygienic f ts rs) := by
  unfold Hygienic
  infer_instance

/-- Glue independent witnesses without exposing private names to the frame. -/
theorem Hygienic.join {b : BoundaryContract} {g : Formula} {ts rs : List VarId} {δ σ : Env}
    (fresh : b.Hygienic g ts rs)
    (sameT : ∀ v ∈ b.terms, δ.tVal v = σ.tVal v) (sameR : ∀ v ∈ b.ranges, δ.rVal v = σ.rVal v) :
    ∃ τ, Env.agreeOn ts [] rs δ τ ∧ Env.agreeOnExt g.support δ τ ∧
      Env.agreeOnExt b.formula.support σ τ := by
  obtain ⟨terms, ints, ranges⟩ := fresh
  let τ := overlay b.formula.support δ σ
  have keepT (v) (hv : v ∈ g.support.tVars ++ ts) : δ.tVal v = τ.tVal v := by
    by_cases hv' : v ∈ b.formula.support.tVars
    · simpa [τ, overlay, hv'] using sameT v (terms v hv' hv)
    · simp [τ, overlay, hv']
  have keepR (v) (hv : v ∈ g.support.rVars ++ rs) : δ.rVal v = τ.rVal v := by
    by_cases hv' : v ∈ b.formula.support.rVars
    · simpa [τ, overlay, hv'] using sameR v (ranges v hv' hv)
    · simp [τ, overlay, hv']
  have keep : Env.agreeOnExt g.support δ τ := by
    refine ⟨fun v hv => keepT v (List.mem_append_left _ hv), ?_, fun v hv => keepR v (List.mem_append_left _ hv)⟩
    intro v hv
    have disj : v ∉ b.formula.support.iVars := fun h' => ints v h' hv
    simp [τ, overlay, disj]
  have take : Env.agreeOnExt b.formula.support σ τ := by
    constructor
    · intro v hv; simp [τ, overlay, hv]
    constructor <;> intro v hv <;> simp [τ, overlay, hv]
  exact ⟨τ, ⟨fun v hv => keepT v (List.mem_append_right _ hv), by simp,
    fun v hv => keepR v (List.mem_append_right _ hv)⟩, keep, take⟩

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

private def fillGroup (b : BoundaryContract) (r : VarId) (vs : List VarId) : BoundaryContract :=
  let f := { b.formula with core := b.formula.core.filterMap (bindGroup r vs) }
  if r ∈ b.ranges ∨ r ∈ f.support.rVars then b else { b with formula := f }

private theorem fillGroup_entails (b : BoundaryContract) (r : VarId) (vs : List VarId) :
    (fillGroup b r vs).Entails b := by
  unfold fillGroup
  dsimp only
  let f := { b.formula with core := b.formula.core.filterMap (bindGroup r vs) }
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
    apply bindGroup_sound r vs c σ (fun d hd => hs d (List.mem_filterMap.mpr ⟨_, hc, hd⟩))
    simp [σ, Env.setR]
  refine ⟨σ, ?_, fun o => ?_⟩
  · exact Prod.ext rfl (List.map_congr_left fun x hx => same x (fun h => fresh.1 (h ▸ hx)))
  · have eq := f.congr_support o keep
    exact ⟨fun ha => let h := eq.1.mp ha; ⟨core h.1, h.2⟩,
      fun hr => eq.2.mpr (Or.imp (mt core) id hr)⟩

/-- Bound the search by the input size, even for untrusted length literals. -/
private def groupPlan (b : BoundaryContract) : List (VarId × List VarId) :=
  let cs := b.formula.core
  let lengths := cs.filterMap fun c => match c with
    | .rangeLenEq r (.const n) => some (r, n.toNat)
    | _ => none
  lengths.eraseDups.filterMap fun (r, n) => do
    guard (!b.ranges.contains r && n ≤ cs.length)
    let vs ← (List.range n).mapM fun i => cs.findSome? fun c => match c with
      | .rangeAt s (.const j) v => if r == s && j == i then some v else none
      | _ => none
    return (r, vs)

def fillGroups (b : BoundaryContract) : BoundaryContract :=
  (groupPlan b).foldl (fun c p => fillGroup c p.1 p.2) b

theorem fillGroups_entails (b : BoundaryContract) : b.fillGroups.Entails b := by
  unfold fillGroups
  generalize groupPlan b = ps
  induction ps generalizing b with
  | nil => exact Entails.refl _
  | cons p ps ih => exact (ih _).trans (fillGroup_entails b p.1 p.2)

mutual
/-- Sufficient evidence that a domain has a witness for every assignment.
    A parameter can refer to another port. No constructor names are special. -/
private def buildTerm : (d : TermConstraint) → Option (∀ ρ : Env, { t // satTermC ρ t d })
  | .any => some fun _ => ⟨Term.unitAttr, by simp [satTermC]⟩
  | .eqConst t => some fun _ => ⟨t, by simp [satTermC]⟩
  | .base d n => some fun _ => ⟨.ctor d n [], by simp [satTermC]⟩
  | .intVal i => some fun ρ => ⟨.atom (.int (i.eval ρ.iVal)), by simp [satTermC]⟩
  | .listOf _ none => some fun _ => ⟨.list [], by simp [satTermC, satTermCListOf]⟩
  | .var v .any => some fun ρ => ⟨ρ.tVal v, by simp [satTermC]⟩
  | .param d n ps => do
    let make ← buildParams ps
    return fun ρ => ⟨.ctor d n (make ρ).val, by simpa [satTermC] using (make ρ).property⟩
  | _ => none

private def buildParams : (ds : List TermConstraint) → Option (∀ ρ : Env, { ts // satTermCParams ρ ts ds })
  | [] => some fun _ => ⟨[], by simp [satTermCParams]⟩
  | d :: ds => do
    let head ← buildTerm d
    let tail ← buildParams ds
    return fun ρ => ⟨(head ρ).val :: (tail ρ).val, by
      rw [satTermCParams]; exact ⟨(head ρ).property, (tail ρ).property⟩⟩
end

/-- Eliminate only a private variable with one defining constraint and no
    remaining uses. Rebuild it from the actual shared assignment. -/
private def hideTerm (b : BoundaryContract) (c : Constraint) : BoundaryContract :=
  match c with
  | .termSat v d =>
    let f := { b.formula with core := b.formula.core.erase c }
    if v ∈ b.terms ++ d.tVars ++ f.support.tVars || (buildTerm d).isNone then b
    else { b with formula := f }
  | _ => b

private theorem hideTerm_entails (b : BoundaryContract) (c : Constraint) :
    (b.hideTerm c).Entails b := by
  cases c <;> try exact Entails.refl _
  rename_i v d
  unfold hideTerm
  dsimp only
  split
  · exact Entails.refl _
  rename_i fresh
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.mem_append, not_or] at fresh
  obtain ⟨make, _⟩ := Option.isSome_iff_exists.mp (by cases h : buildTerm d <;> simp_all : (buildTerm d).isSome)
  intro ρ
  let f := { b.formula with core := b.formula.core.erase (.termSat v d) }
  let σ := ρ.setT v (make ρ).val
  have same (x) (h : x ≠ v) : ρ.tVal x = σ.tVal x := by simp [σ, Env.setT, h]
  have unused : v ∉ f.support.tVars := fresh.1.2
  have agrees : Env.agreeOnExt f.support ρ σ :=
    ⟨fun x hx => same x (fun h => unused (h ▸ hx)), fun _ _ => rfl, fun _ _ => rfl⟩
  have rebuilt : satTermC σ (σ.tVal v) d := by
    have ext := satTermC_congr (ρ₁ := ρ) (ρ₂ := σ) d (make ρ).val
      (fun x hx => same x (fun h => fresh.1.1.2 (h ▸ hx))) (fun _ _ => rfl)
    simpa [σ, Env.setT] using ext.mp (make ρ).property
  have core (hs : satCore σ f.core) : satCore σ b.formula.core := by
    intro c hc
    by_cases eq : c = .termSat v d
    · exact eq.symm ▸ rebuilt
    · exact hs c ((List.mem_erase_of_ne eq).mpr hc)
  refine ⟨σ, Prod.ext (List.map_congr_left fun x hx =>
    same x (fun h => fresh.1.1.1 (h ▸ hx))) rfl, fun o => ?_⟩
  have eq := f.congr_support o agrees
  exact ⟨fun ha => let h := eq.1.mp ha; ⟨core h.1, h.2⟩,
    fun hr => eq.2.mpr (Or.imp (mt core) id hr)⟩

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
  let σ := overlay ⟨vars, vars, vars⟩ ρ τ
  refine ⟨σ, ?_, ?_⟩
  · unfold observe
    congr 1
    · apply List.map_congr_left
      intro x hx
      have hno : vars.contains x = false := h.1 x (by simp [hx])
      simp only [σ, overlay, hno, Bool.false_eq_true, ↓reduceIte]
    · apply List.map_congr_left
      intro x hx
      have hno : vars.contains x = false := h.1 x (by simp [hx])
      simp only [σ, overlay, hno, Bool.false_eq_true, ↓reduceIte]
  · intro c hc
    by_cases good : known c
    · have hmem := List.mem_filter.mpr ⟨hc, good⟩
      have disj (v) (hv : v ∈ deps c) : vars.contains v = false :=
        h.1 v (List.mem_append_right _ (List.mem_flatMap.mpr ⟨c, hmem, hv⟩))
      apply (satConstraint_congr (ρ₁ := ρ) c ?_ ?_ ?_).mp (hk c hmem)
      all_goals intro v hv; simp only [σ, overlay, disj v (by simp [deps, hv]), Bool.false_eq_true, ↓reduceIte]
    · have hm : c ∈ rest := List.mem_filter.mpr ⟨hc, by simp [good]⟩
      have localVar (v) (hv : v ∈ deps c) : vars.contains v = true :=
        List.contains_iff_mem.mpr (List.mem_flatMap.mpr ⟨c, hm, hv⟩)
      apply (satConstraint_congr (ρ₁ := τ) c ?_ ?_ ?_).mp (hs c hm)
      all_goals intro v hv; simp only [σ, overlay, localVar v (by simp [deps, hv]), ↓reduceIte]

def CoreEntails (a b : BoundaryContract) : Prop :=
  ∀ ρ, satCore ρ a.formula.core → ∃ σ, a.observe ρ = b.observe σ ∧ satCore σ b.formula.core

/-- Every admitted boundary observation has a completion of all internal
    variables. The two sides need not share any internal variable names. -/
def Admits (c : BoundaryContract) (obs : List Term × List (List Term)) : Prop :=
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

private def pins (vars : List VarId) (values : List Term) : List Constraint :=
  (vars.zip values).map fun (v, t) => .termSat v (.eqConst t)

private theorem pins_hold (ρ : Env) (vars : List VarId) :
    satCore ρ (pins vars (vars.map ρ.tVal)) := by
  induction vars with
  | nil => simp [pins, satCore]
  | cons x xs ih =>
    simp only [pins, List.map_cons, List.zip_cons_cons] at *
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · simp [satConstraint, satTermC]
    · exact ih _ hc

/-- A counterexample requires a checked source model and a proof that the
    target admits no model with its observed term values. -/
def refuted (a b : BoundaryContract) : Bool :=
  Concrete.choices.any fun pick => (Concrete.model? pick a.formula.core).any fun ρ =>
    let fixed := pins b.terms (a.observe ρ).1
    (canonicalize ⟨[], [], []⟩ ⟨fixed ++ b.formula.core, []⟩).unsat

theorem refuted_sound (a b : BoundaryContract) (h : a.refuted b = true) : ¬ a.Entails b := by
  unfold refuted at h
  obtain ⟨pick, _, h⟩ := List.any_eq_true.mp h
  generalize found : Concrete.model? pick a.formula.core = om at h
  obtain _ | ρ := om
  · contradiction
  simp only [Option.any] at h
  have hs := (Concrete.model_sound _ _ _ _ found).2
  intro hImp
  obtain ⟨σ, he, himp⟩ := hImp ρ
  let o : ExtOracle := fun _ _ _ _ => some true
  have ht := ((himp o).1 ⟨hs, allTrue ρ _⟩).1
  have hc := canonicalize_unsat_orig_no_accept _ _ _ h o σ
  apply hc
  refine ⟨(satCore_append ..).mpr ⟨?_, ht⟩, rfl⟩
  rw [he]
  exact pins_hold σ _

end BoundaryContract
end Essence
