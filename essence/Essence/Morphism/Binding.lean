module

public import Essence.Morphism.Abstraction
public import Essence.Morphism.Block.Formula
public import Essence.Morphism.Match
public import Essence.Morphism.Hygiene
import Essence.Term.Append

/-! Physical SSA bindings at a graph use. Inputs must match. Results may
    forward an input or repeat a prior result, including across nested calls. -/

public section

namespace Essence.Inline

private def reroute (σ : SSAMap) (src dst : ValueId) : SSAMap :=
  (src, dst) :: σ.map fun (v, w) => (v, if w == src then dst else w)

/-- Keep the first provider. A later export redirects all uses to it. -/
def bindResults (m σ : SSAMap) : SSAMap → Except ValueId (SSAMap × SSAMap)
  | [] => .ok (m, σ)
  | (x, y) :: rest =>
    match m.lookup x with
    | none => bindResults ((x, y) :: m) σ rest
    | some w =>
      let dst := redirected σ w
      if y == dst then .error y else bindResults m (reroute σ y dst) rest

private def Typed (f g : ValueId → Term) (m : SSAMap) := ∀ p ∈ m, f p.1 = g p.2

variable {m m' σ τ : SSAMap} {f g : ValueId → Term}

private theorem Typed.lookup (h : Typed f g m) {x y} (e : m.lookup x = some y) : f x = g y := by
  obtain ⟨l, r, eq, _⟩ := List.lookup_eq_some_iff.mp e
  exact h (x, y) (by simp [eq])

private theorem Typed.cons (h : Typed f g m) {x y} (e : f x = g y) : Typed f g ((x, y) :: m) :=
  List.forall_mem_cons.mpr ⟨e, h⟩

private theorem arguments {xs ys : List ValueId} (ok : bindValList m xs ys = some m')
    (types : xs.map f = ys.map g) (hm : Typed f g m) :
    Typed f g m' ∧ ∀ b, envExtends m' b → ∀ p, xs.map (mapHygienicVal b p) = ys := by
  induction xs generalizing m ys with
  | nil => cases ys <;> simp [bindValList] at ok; subst m'; simp [hm]
  | cons x xs ih =>
    cases ys with
    | nil => simp [bindValList] at ok
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at types
      simp only [bindValList] at ok
      split at ok
      · contradiction
      rename_i next step
      have pair : Typed f g next ∧ next.lookup x = some y := by
        unfold bindValPair at step
        split at step
        · split at step
          · cases step; exact ⟨hm, by grind⟩
          · contradiction
        · cases step; exact ⟨hm.cons types.1, by simp⟩
      obtain ⟨ht, eq⟩ := ih ok types.2 pair.1
      refine ⟨ht, fun b ext p => ?_⟩
      have h := envExtends_trans (bindValList_extends _ _ _ _ ok) ext x y pair.2
      rw [List.map_cons, eq b ext p]
      rw [mapHygienicVal_bound h]

private theorem groups {xs ys : List (List ValueId)} (ok : bindValGroups m xs ys = some m')
    (types : xs.map (List.map f) = ys.map (List.map g)) (hm : Typed f g m) :
    Typed f g m' ∧ ∀ b, envExtends m' b → ∀ p, xs.map (List.map (mapHygienicVal b p)) = ys := by
  induction xs generalizing m ys with
  | nil => cases ys <;> simp [bindValGroups] at ok; subst m'; simp [hm]
  | cons x xs ih =>
    cases ys with
    | nil => simp [bindValGroups] at ok
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at types
      simp only [bindValGroups] at ok
      split at ok
      · contradiction
      rename_i next step
      obtain ⟨ht, head⟩ := arguments step types.1 hm
      obtain ⟨ht', tail⟩ := ih ok types.2 ht
      refine ⟨ht', fun b ext p => ?_⟩
      rw [List.map_cons, head b (envExtends_trans (bindValGroups_extends _ _ _ _ ok) ext) p, tail b ext p]

private theorem reroute_apply {src dst : ValueId} (new : σ.lookup src = none) (v : ValueId) :
    redirected (reroute σ src dst) v = if redirected σ v == src then dst else redirected σ v := by
  let sub := fun w : ValueId => if w == src then dst else w
  have step (s : SSAMap) : (s.map (fun (a, b) => (a, sub b))).lookup v = (s.lookup v).map sub := by
    induction s with
    | nil => rfl
    | cons p s ih =>
      cases p with | mk a b =>
      cases eq : v == a <;> simp [List.lookup_cons, eq, ih]
  by_cases eq : v = src
  · subst v; simp [redirected, reroute, new]
  · change redirected ((src, dst) :: σ.map (fun (a, b) => (a, sub b))) v = _
    simp only [redirected, List.lookup_cons, beq_eq_false_iff_ne.mpr eq, step]
    rcases Option.eq_none_or_eq_some (σ.lookup v) with h | ⟨w, h⟩ <;>
      simp [h, sub, beq_eq_false_iff_ne.mpr eq]

private theorem Typed.reroute {src dst} (h : Typed g g σ) (e : g src = g dst) :
    Typed g g (reroute σ src dst) := by
  apply Typed.cons _ e
  intro p hp
  obtain ⟨⟨x,y⟩, mem, rfl⟩ := List.mem_map.mp hp
  change g x = g (if y == src then dst else y)
  have xy : g x = g y := h _ mem
  split <;> grind

private theorem reroute_free {src dst v} (neq : v ≠ src) (free : σ.lookup v = none) :
    (reroute σ src dst).lookup v = none := by
  simp only [reroute, List.lookup_eq_none_iff, List.forall_mem_cons, List.forall_mem_map, bne_iff_ne] at *
  exact ⟨neq, free⟩

/-- Each redirect names its final provider, even after a previously selected
    provider itself becomes a redirected result. -/
def Normalized (σ : SSAMap) : Prop :=
  ∀ a b, (a, b) ∈ σ → redirected σ a = b ∧ redirected σ b = b

private theorem Normalized.reroute {v w} (norm : Normalized σ) (free : σ.lookup v = none)
    (ok : (v == redirected σ w) = false) : Normalized (Inline.reroute σ v (redirected σ w)) := by
  have fixed : redirected σ (redirected σ w) = redirected σ w := by
    rcases SSA.redirected_mem (σ := σ) w with e | mem
    · rw [e, e]
    · exact (norm _ _ mem).2
  have ne := (beq_eq_false_iff_ne.mp ok).symm
  intro a b hab
  rcases List.mem_cons.mp hab with eq | mem
  · cases eq
    simp [reroute_apply free, fixed, show redirected σ v = v by simp [redirected, free], ne]
  · obtain ⟨⟨x, y⟩, xy, eq⟩ := List.mem_map.mp mem
    cases eq
    obtain ⟨hx, hy⟩ := norm _ _ xy
    simp only [reroute_apply free, hx]
    split <;> simp_all

theorem bindResults_normalized {xs ys : List ValueId} (ok : bindResults m σ (xs.zip ys) = .ok (m', τ))
    (norm : Normalized σ) (unique : ys.Nodup) (fresh : ∀ y ∈ ys, σ.lookup y = none) :
    Normalized τ := by
  induction xs generalizing m σ ys with
  | nil => simp [bindResults] at ok; exact ok.2 ▸ norm
  | cons x xs ih =>
    cases ys with
    | nil => simp [bindResults] at ok; exact ok.2 ▸ norm
    | cons y ys =>
      rw [List.nodup_cons] at unique
      rw [List.forall_mem_cons] at fresh
      rw [List.zip_cons_cons, bindResults] at ok
      split at ok
      · exact ih ok norm unique.2 fresh.2
      · dsimp only at ok
        split at ok
        · contradiction
        rename_i ne
        exact ih ok (norm.reroute fresh.1 (Bool.eq_false_iff.mpr ne)) unique.2
          (fun v hv => reroute_free (fun e => unique.1 (e ▸ hv)) (fresh.2 v hv))

/-- A result substitution preserves the equations established by earlier sites. -/
private theorem results {xs ys : List ValueId} (ok : bindResults m σ (xs.zip ys) = .ok (m', τ))
    (types : xs.map f = ys.map g) (hm : Typed f g m) (hs : Typed g g σ)
    (unique : ys.Nodup) (fresh : ∀ y ∈ ys, σ.lookup y = none) :
    envExtends m m' ∧ Typed f g m' ∧ Typed g g τ ∧
    (∀ v, v ∉ ys → σ.lookup v = none → τ.lookup v = none) ∧
    (∀ a b, redirected σ a = redirected σ b → redirected τ a = redirected τ b) ∧
    ∀ p, xs.map (redirected τ ∘ mapHygienicVal m' p) = ys.map (redirected τ) := by
  induction xs generalizing ys m σ with
  | nil =>
    cases ys <;> simp at types
    simp [bindResults] at ok
    obtain ⟨rfl, rfl⟩ := ok
    exact ⟨envExtends_refl _, hm, hs, fun _ _ e => e, fun _ _ e => e, by simp⟩
  | cons x xs ih =>
    cases ys with
    | nil => simp at types
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at types
      rw [List.nodup_cons] at unique
      rw [List.forall_mem_cons] at fresh
      rw [List.zip_cons_cons, bindResults] at ok
      split at ok
      · rename_i free
        obtain ⟨ext, b, t, fixed, keep, rest⟩ := ih ok types.2 (hm.cons types.1) hs unique.2 fresh.2
        have bound := ext x y (by simp)
        refine ⟨envExtends_trans (envExtends_cons _ free) ext, b, t,
          fun v h => fixed v (fun hv => h (List.mem_cons_of_mem y hv)), keep, fun p => ?_⟩
        rw [List.map_cons, List.map_cons, rest]
        simp [mapHygienicVal_bound bound]
      · rename_i w bound
        dsimp only at ok
        split at ok
        · contradiction
        rename_i acyclic
        have eq : g y = g (redirected σ w) := by
          rw [← types.1, hm.lookup bound, redirected]
          cases hw : σ.lookup w with
          | none => rfl
          | some v => exact hs.lookup hw
        have free (v) (hv : v ∈ ys) : (reroute σ y (redirected σ w)).lookup v = none :=
          reroute_free (fun e => unique.1 (e ▸ hv)) (fresh.2 v hv)
        obtain ⟨ext, b, t, fixed, keep, rest⟩ := ih ok types.2 hm (hs.reroute eq) unique.2 free
        refine ⟨ext, b, t, ?_, fun a b e => keep a b ?_, fun p => ?_⟩
        · intro v h
          rw [List.mem_cons, not_or] at h
          exact fun hv => fixed v h.2 (reroute_free h.1 hv)
        · rw [reroute_apply fresh.1, reroute_apply fresh.1, e]
        · rw [List.map_cons, List.map_cons, rest, Function.comp_apply, mapHygienicVal_bound (ext _ _ bound)]
          apply congrArg (· :: ys.map (redirected τ))
          apply keep w y
          rw [reroute_apply fresh.1, reroute_apply fresh.1]
          have : redirected σ y = y := by simp [redirected, fresh.1]
          grind

/-- Recover the ordered groups from the actual segment sizes, even with
    empty groups or repeated providers. -/
theorem regroup {α : Type} {xs ys : List (List ValueId)} {a b : ValueId → α}
    (sizes : xs.map List.length = ys.map List.length)
    (flat : xs.flatten.map a = ys.flatten.map b) : xs.map (List.map a) = ys.map (List.map b) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at sizes
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at sizes ⊢
      simp only [List.flatten_cons, List.map_append] at flat
      obtain ⟨head, tail⟩ := List.append_inj flat (by simpa using sizes.1)
      exact ⟨head, ih sizes.2 tail⟩

theorem inputTypes {n : IRNode} {d : CompositeDef} {ρ η : Env} (h : n.BoundTo d ρ η)
    (args : bindValGroups [] (d.boundary.operands.map Prod.snd) n.operandVals = some m) :
    ∀ x y, m.lookup x = some y → η.tVal (valTVar x) = ρ.tVal (valTVar y) := by
  have ins : (d.boundary.operands.map Prod.snd).map (List.map (η.tVal ∘ valTVar)) =
      n.operandVals.map (List.map (ρ.tVal ∘ valTVar)) := by rw [List.map_map]; exact h.2.1.symm
  exact fun _ _ => (groups args ins (by simp [Typed])).1.lookup

theorem defaultGroups {xs ys : List (List ValueId)} (sizes : xs.map List.length = ys.map List.length) :
    xs.map (List.map (Env.default.tVal ∘ valTVar)) = ys.map (List.map (Env.default.tVal ∘ valTVar)) := by
  have const : List.map (Env.default.tVal ∘ valTVar) = fun vs => List.replicate vs.length (Term.atom .unit) := by
    funext vs; simp [Env.default, Function.comp_def, List.map_const']
  rw [const]
  simpa [Function.comp_def] using congrArg (List.map (fun k => List.replicate k (Term.atom .unit))) sizes

/-- Input substitution cannot bind any other name in the definition. -/
theorem inputKey {xs ys : List (List ValueId)} (args : bindValGroups [] xs ys = some m)
    {x : ValueId} (bound : m.lookup x ≠ none) : x ∈ xs.flatten := by
  have one {as bs s t} (ok : bindValList s as bs = some t) (free : s.lookup x = none)
      (absent : x ∉ as) : t.lookup x = none := by
    induction as generalizing s bs with
    | nil => cases bs <;> cases ok; exact free
    | cons a as ih =>
      cases bs with
      | nil => contradiction
      | cons b bs =>
        simp only [bindValList] at ok
        simp only [List.mem_cons, not_or] at absent
        split at ok <;> try contradiction
        rename_i next step
        apply ih ok _ absent.2
        unfold bindValPair at step
        split at step
        · split at step <;> cases step; exact free
        · cases step; simp only [List.lookup_cons, beq_eq_false_iff_ne.mpr absent.1, free]
  suffices ∀ s, bindValGroups s xs ys = some m → s.lookup x = none → x ∈ xs.flatten from
    this [] args rfl
  clear args
  induction xs generalizing ys with
  | nil => intro s ok h; cases ys <;> cases ok; contradiction
  | cons a as ih =>
    intro s ok h
    cases ys with
    | nil => contradiction
    | cons b bs =>
      simp only [bindValGroups] at ok
      split at ok <;> try contradiction
      rw [List.flatten_cons, List.mem_append]
      by_cases missing : x ∈ a
      · exact .inl missing
      · exact .inr (ih _ ok (one ‹_› h missing))

theorem inputOrder {xs ys : List (List ValueId)} (args : bindValGroups [] xs ys = some m)
    (sizes : xs.map List.length = ys.map List.length) (p : String) :
    xs.map (List.map (mapHygienicVal m p)) = ys := by
  exact (groups args (defaultGroups sizes) (by simp [Typed])).2 m (envExtends_refl _) p

/-- Facts about the two actual maps consumed by the single-block splice. -/
structure Realizes (n : IRNode) (d : CompositeDef) (ρ η : Env) (prior m σ : SSAMap) : Prop where
  operands (p : String) : d.boundary.operands.map (fun s => s.2.map (mapHygienicVal m p)) = n.operandVals
  results (p : String) : d.boundary.results.map (fun s => s.2.map (redirected σ ∘ mapHygienicVal m p)) =
    n.resultVals.map (List.map (redirected σ))
  types : ∀ x y, m.lookup x = some y → η.tVal (valTVar x) = ρ.tVal (valTVar y)
  equations : satCore ρ (SSA.equalities σ)
  fixed : ∀ v, v ∉ nodeAllResults n → prior.lookup v = none → σ.lookup v = none
  preserves : ∀ a b, redirected prior a = redirected prior b → redirected σ a = redirected σ b

private theorem typed_iff (ρ : Env) (s : SSAMap) :
    Typed (ρ.tVal ∘ valTVar) (ρ.tVal ∘ valTVar) s ↔ satCore ρ (SSA.equalities s) := by
  rw [satCore, SSA.equalities, List.forall_mem_map]; rfl

/-- Compile a compatible pair of witnesses from block abstraction to SSA equations.
    No comparison of the rewritten graphs or assumption about their verdicts is needed. -/
theorem realizes {n : IRNode} {d : CompositeDef} {ρ η : Env} (h : n.BoundTo d ρ η)
    (args : bindValGroups [] (d.boundary.operands.map Prod.snd) n.operandVals = some m)
    (outs : bindResults m σ ((d.boundary.results.flatMap Prod.snd).zip (nodeAllResults n)) = .ok (m', τ))
    (prior : satCore ρ (SSA.equalities σ)) (unique : (nodeAllResults n).Nodup)
    (fresh : ∀ y ∈ nodeAllResults n, σ.lookup y = none) : Realizes n d ρ η σ m' τ := by
  let f := η.tVal ∘ valTVar
  let g := ρ.tVal ∘ valTVar
  have ins : (d.boundary.operands.map Prod.snd).map (List.map f) = n.operandVals.map (List.map g) := by
    rw [List.map_map]; exact h.2.1.symm
  have res : (d.boundary.results.map Prod.snd).map (List.map f) = n.resultVals.map (List.map g) := by
    rw [List.map_map]; exact h.2.2.symm
  obtain ⟨hm, matchArgs⟩ := groups args ins (by simp [Typed])
  have flat : (d.boundary.results.flatMap Prod.snd).map f = (nodeAllResults n).map g := by
    rw [List.flatMap_def, nodeAllResults, List.map_flatten, List.map_flatten, res]
  obtain ⟨ext, bound, ht, fixed, keep, matchRes⟩ := results outs flat hm ((typed_iff ..).mpr prior) unique fresh
  refine ⟨fun p => ?_, fun p => ?_, fun _ _ => bound.lookup, (typed_iff ..).mp ht, fixed, keep⟩
  · simpa [Function.comp_def] using matchArgs m' ext p
  · have e := matchRes p
    rw [List.flatMap_def, nodeAllResults] at e
    simpa only [List.map_map, Function.comp_def] using regroup (by simpa [Function.comp_def] using congrArg (List.map List.length) res) e

variable (m : SSAMap) (p : String) in
mutual
private theorem region (r : IRRegion) :
    collectUsedValsRegion (remapRegionHygienic m p r) = (collectUsedValsRegion r).map (mapHygienicVal m p) ∧
    regionAllDefined (remapRegionHygienic m p r) = (regionAllDefined r).map (mapHygienicVal m p) := by
  simp only [remapRegionHygienic, collectUsedValsRegion, regionAllDefined]
  exact blocks r.blocks
termination_by sizeOf r

private theorem blocks (bs : List IRBlock) :
    collectUsedValsBlocks (remapBlocksHygienic m p bs) = (collectUsedValsBlocks bs).map (mapHygienicVal m p) ∧
    blocksAllDefined (remapBlocksHygienic m p bs) = (blocksAllDefined bs).map (mapHygienicVal m p) := by
  cases bs with
  | nil => simp [remapBlocksHygienic, collectUsedValsBlocks, blocksAllDefined]
  | cons b bs =>
    cases b with | mk id args ns =>
      simp [remapBlocksHygienic, collectUsedValsBlocks, blocksAllDefined, (nodes ns).1, (nodes ns).2,
        (blocks bs).1, (blocks bs).2]
termination_by sizeOf bs

private theorem nodes (ns : List IRNode) :
    collectUsedValsNodes (remapNodesHygienic m p ns) = (collectUsedValsNodes ns).map (mapHygienicVal m p) ∧
    nodesAllDefined (remapNodesHygienic m p ns) = (nodesAllDefined ns).map (mapHygienicVal m p) := by
  cases ns with
  | nil => simp [remapNodesHygienic, collectUsedValsNodes, nodesAllDefined]
  | cons n ns =>
    have := n.sizeOf_regions_lt
    simp [remapNodesHygienic, collectUsedValsNodes, nodesAllDefined, nodeAllOperands, SuccessorArgs.map, nodeAllResults,
      List.map_flatten, Function.comp_def, (children n.regions).1, (children n.regions).2,
      (nodes ns).1, (nodes ns).2]
termination_by sizeOf ns

private theorem children (rs : List IRRegion) :
    collectUsedValsRegions (remapRegionsHygienic m p rs) = (collectUsedValsRegions rs).map (mapHygienicVal m p) ∧
    regionsAllDefined (remapRegionsHygienic m p rs) = (regionsAllDefined rs).map (mapHygienicVal m p) := by
  cases rs with
  | nil => simp [remapRegionsHygienic, collectUsedValsRegions, regionsAllDefined]
  | cons r rs => simp [remapRegionsHygienic, collectUsedValsRegions, regionsAllDefined, (region r).1,
      (region r).2, (children rs).1, (children rs).2]
termination_by sizeOf rs
end

/-- Every operand, successor argument and nested capture follows the same
    composed substitution. Redirection leaves the renamed definitions alone. -/
theorem splice_values (m σ : SSAMap) (p : String) (ns : List IRNode) :
    let out := substValsNodes σ (remapNodesHygienic m p ns)
    collectUsedValsNodes out = (collectUsedValsNodes ns).map (redirected σ ∘ mapHygienicVal m p) ∧
    nodesAllDefined out = (nodesAllDefined ns).map (mapHygienicVal m p) := by
  obtain ⟨uses, defs⟩ := SSA.readsNodes σ (remapNodesHygienic m p ns)
  rw [(nodes m p ns).1, List.map_map] at uses
  exact ⟨uses, defs.trans (nodes m p ns).2⟩

/-- Split the physically expanded host into the renamed nodes and the original
    frame. At a compatible witness, only the local body formula remains to relate
    to the definition. Delegation must survive redirection. -/
theorem Realizes.splice_formula {n d ρ η} (h : Realizes n d ρ η σ m τ)
    (ctx : BlockContext) (p : String) (ns : List IRNode) (o : ExtOracle)
    (frame : ctx.frame [n] = ctx.frame (remapNodesHygienic m p ns))
    (links : let c := ctx.plug (remapNodesHygienic m p ns)
             c.delegation.formula = (redirectResults c τ).delegation.formula) :
    let ys := remapNodesHygienic m p ns
    let out := compositeInlinedFormula (redirectResults (ctx.plug ys) τ)
    (out.Accepts o ρ ↔ (nodesFormula ys).Accepts o ρ ∧ (ctx.frame [n]).Accepts o ρ) ∧
    (out.Rejects o ρ ↔ (nodesFormula ys).Rejects o ρ ∨ (ctx.frame [n]).Rejects o ρ) := by
  intro ys out
  have split := ctx.split_formula ys o ρ
  dsimp only at split
  rw [← frame, Formula.append_accepts_iff, Formula.append_rejects_iff] at split
  have redir := SSA.formula h.equations (ctx.plug ys) links o
  exact ⟨redir.1.trans split.1, redir.2.trans split.2⟩

end Essence.Inline
