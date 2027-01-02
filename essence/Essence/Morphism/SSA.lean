module

public import Essence.IR.Structure

/-! Simultaneous SSA use redirection and local dominance obligations. -/

@[expose] public section

namespace Essence

/-- One simultaneous lookup for all SSA reads, including exported results. -/
abbrev SSAMap := List (ValueId × ValueId)

def redirected (σ : SSAMap) (v : ValueId) : ValueId := (σ.lookup v).getD v

mutual
def substValsRegion (σ : SSAMap) (r : IRRegion) : IRRegion :=
  { r with blocks := substValsBlocks σ r.blocks }
termination_by sizeOf r

def substValsBlocks (σ : SSAMap) : List IRBlock → List IRBlock
  | [] => []
  | ⟨id, args, ns⟩ :: bs => ⟨id, args, substValsNodes σ ns⟩ :: substValsBlocks σ bs
termination_by bs => sizeOf bs

def substValsNodes (σ : SSAMap) : List IRNode → List IRNode
  | [] => []
  | n :: ns =>
      have := n.sizeOf_regions_lt
      { n with operandVals := n.operandVals.map (·.map (redirected σ))
               successors := n.successors.map (fun (b, vs) => (b, vs.map (redirected σ)))
               regions := substValsRegions σ n.regions } :: substValsNodes σ ns
termination_by ns => sizeOf ns

def substValsRegions (σ : SSAMap) : List IRRegion → List IRRegion
  | [] => []
  | r :: rs => substValsRegion σ r :: substValsRegions σ rs
termination_by rs => sizeOf rs
end

mutual
/-- Collect all SSA `ValueId`s referenced as operands or successor args in a region. -/
def collectUsedValsRegion (r : IRRegion) : List ValueId :=
  collectUsedValsBlocks r.blocks
termination_by sizeOf r

def collectUsedValsBlocks : List IRBlock → List ValueId
  | [] => []
  | ⟨_, _, nodes⟩ :: bs => collectUsedValsNodes nodes ++ collectUsedValsBlocks bs
termination_by bs => sizeOf bs

def collectUsedValsNodes : List IRNode → List ValueId
  | [] => []
  | n :: ns =>
      have := n.sizeOf_regions_lt
      nodeAllOperands n ++ collectUsedValsRegions n.regions ++ collectUsedValsNodes ns
termination_by ns => sizeOf ns

def collectUsedValsRegions : List IRRegion → List ValueId
  | [] => []
  | r :: rs => collectUsedValsRegion r ++ collectUsedValsRegions rs
termination_by rs => sizeOf rs
end

abbrev collectAllDefsRegion := regionAllDefined
abbrev collectAllDefsBlocks := blocksAllDefined
abbrev collectAllDefsNodes := nodesAllDefined
abbrev collectAllDefsRegions := regionsAllDefined

/-- Apply SSA redirects only to uses, including CFG edges and exported results.
    Checking the entire candidate afterwards also checks dominance in nested regions. -/
def redirectResults (c : CompositeDef) (subst : List (ValueId × ValueId)) : CompositeDef :=
  if subst.isEmpty then c else
    let results := c.boundary.results.map fun (p, vs) =>
      (p, vs.map (redirected subst))
    { c with body := substValsRegion subst c.body, boundary := { c.boundary with results } }

theorem redirectResults_boundary (c : CompositeDef) (subst : List (ValueId × ValueId)) :
    (redirectResults c subst).boundary.operands = c.boundary.operands ∧
    ((redirectResults c subst).boundary.results.flatMap Prod.snd) =
      (c.boundary.results.flatMap Prod.snd).map (fun v => (subst.lookup v).getD v) := by
  cases subst <;> simp [redirectResults, List.flatMap_map, List.map_flatMap] <;> rfl

/-- Direct top-level SSA results defined by a node list (excluding nested regions). -/
def nodesDirectResults : List IRNode → List ValueId
  | [] => []
  | n :: ns => nodeAllResults n ++ nodesDirectResults ns

theorem foldl_nodeAllResults_eq_append (acc : List ValueId) (ns : List IRNode) :
    ns.foldl (fun a m => a ++ nodeAllResults m) acc = acc ++ nodesDirectResults ns := by
  induction ns generalizing acc with
  | nil => simp [nodesDirectResults]
  | cons n rest ih =>
      simp only [List.foldl_cons, nodesDirectResults, ih, List.append_assoc]

theorem findDefInBlockNodes_map_fst (bid : BlockId) (v : ValueId) :
    ∀ (idx : Nat) (ns : List IRNode),
      (findDefInBlockNodes bid v idx ns).map Prod.fst =
      if (nodesDirectResults ns).contains v then some bid else none
  | _, [] => by simp [findDefInBlockNodes, nodesDirectResults]
  | idx, n :: rest => by
      simp only [findDefInBlockNodes, nodesDirectResults]
      cases h : (nodeAllResults n).contains v with
      | true =>
          have hv : (nodeAllResults n ++ nodesDirectResults rest).contains v = true := by
            rw [List.contains_iff_mem, List.mem_append]
            exact Or.inl (List.contains_iff_mem.mp h)
          simp only [↓reduceIte, hv, Option.map_some]
      | false =>
          have hv : (nodeAllResults n ++ nodesDirectResults rest).contains v =
                    (nodesDirectResults rest).contains v := by
            rw [Bool.eq_iff_iff]
            simp only [List.contains_iff_mem, List.mem_append]
            have hnot : v ∉ nodeAllResults n := by
              intro hm
              have hc : (nodeAllResults n).contains v = true := List.contains_iff_mem.mpr hm
              rw [h] at hc; cases hc
            simp [hnot]
          simp only [Bool.false_eq_true, ↓reduceIte, hv]
          exact findDefInBlockNodes_map_fst bid v (idx + 1) rest

namespace SSA

variable (σ : SSAMap)

/-- A redirect identifies the two SSA types, including many-to-one uses. -/
def equalities : List Constraint :=
  σ.map fun (x, y) => Constraint.termEq (valTVar x) (valTVar y)

/-- The local target must witness the redirect equations before lifting. -/
def linked (f : Formula) : Formula :=
  match σ with
  | [] => f
  | _ => f.append ⟨equalities σ, []⟩

def node (n : IRNode) : IRNode :=
  { n with operandVals := n.operandVals.map (·.map (redirected σ))
           successors := n.successors.map (fun (b, vs) => (b, vs.map (redirected σ)))
           regions := substValsRegions σ n.regions }

def block (b : IRBlock) : IRBlock := { b with nodes := substValsNodes σ b.nodes }

theorem nodes (ns : List IRNode) : substValsNodes σ ns = ns.map (node σ) := by
  induction ns <;> simp [substValsNodes, node, *]

theorem blocks (bs : List IRBlock) : substValsBlocks σ bs = bs.map (block σ) := by
  induction bs with
  | nil => simp [substValsBlocks]
  | cons b bs ih => cases b; simp [substValsBlocks, block, ih]

@[simp] theorem operands (n : IRNode) : nodeAllOperands (node σ n) = (nodeAllOperands n).map (redirected σ) := by
  simp [nodeAllOperands, node, List.map_flatten, Function.comp_def, SuccessorArgs.map]

@[simp] theorem direct (ns : List IRNode) : nodesDirectResults (substValsNodes σ ns) = nodesDirectResults ns := by
  induction ns <;> simp [substValsNodes, nodesDirectResults, nodeAllResults, *]

mutual
theorem reads (r : IRRegion) (d : Definitions := .values) : collectUsedValsRegion (substValsRegion σ r) =
    (collectUsedValsRegion r).map (redirected σ) ∧ regionAllDefined (substValsRegion σ r) d = regionAllDefined r d := by
  simp only [substValsRegion, collectUsedValsRegion, regionAllDefined]
  exact readsBlocks r.blocks d
termination_by sizeOf r

theorem readsBlocks (bs : List IRBlock) (d : Definitions := .values) : collectUsedValsBlocks (substValsBlocks σ bs) =
    (collectUsedValsBlocks bs).map (redirected σ) ∧ blocksAllDefined (substValsBlocks σ bs) d = blocksAllDefined bs d := by
  cases bs with
  | nil => simp [substValsBlocks, collectUsedValsBlocks, blocksAllDefined]
  | cons b bs =>
    cases b with | mk id args ns =>
      simp [substValsBlocks, collectUsedValsBlocks, blocksAllDefined, (readsNodes ns d).1,
        (readsNodes ns d).2, (readsBlocks bs d).1, (readsBlocks bs d).2]
termination_by sizeOf bs

theorem readsNodes (ns : List IRNode) (d : Definitions := .values) : collectUsedValsNodes (substValsNodes σ ns) =
    (collectUsedValsNodes ns).map (redirected σ) ∧ nodesAllDefined (substValsNodes σ ns) d = nodesAllDefined ns d := by
  cases ns with
  | nil => simp [substValsNodes, collectUsedValsNodes, nodesAllDefined]
  | cons n ns =>
    have := n.sizeOf_regions_lt
    rw [nodes, List.map_cons, ← nodes]
    simp only [collectUsedValsNodes, nodesAllDefined, operands, List.map_append, (readsNodes ns d).1,
      (readsNodes ns d).2]
    simp [node, nodeAllResults, (readsRegions n.regions d).1, (readsRegions n.regions d).2]
termination_by sizeOf ns

theorem readsRegions (rs : List IRRegion) (d : Definitions := .values) : collectUsedValsRegions (substValsRegions σ rs) =
    (collectUsedValsRegions rs).map (redirected σ) ∧ regionsAllDefined (substValsRegions σ rs) d = regionsAllDefined rs d := by
  cases rs with
  | nil => simp [substValsRegions, collectUsedValsRegions, regionsAllDefined]
  | cons r rs =>
    simp [substValsRegions, collectUsedValsRegions, regionsAllDefined, (reads r d).1, (reads r d).2,
      (readsRegions rs d).1, (readsRegions rs d).2]
termination_by sizeOf rs
end

/-- The actual driver maps all reads once and leaves every binder intact. -/
theorem redirectResults_ssa (c : CompositeDef) :
    let after := redirectResults c σ
    collectUsedValsRegion after.body = (collectUsedValsRegion c.body).map (redirected σ) ∧
    regionAllDefined after.body = regionAllDefined c.body ∧
    after.boundary.results.flatMap Prod.snd = (c.boundary.results.flatMap Prod.snd).map (redirected σ) := by
  refine ⟨?_, ?_, (redirectResults_boundary c σ).2⟩ <;> cases σ with
  | nil => simp [redirectResults, show redirected [] = id from rfl]
  | cons a as => first | exact (reads (a :: as) c.body).1 | exact (reads (a :: as) c.body).2

@[simp] theorem succ (b : IRBlock) : blockSuccIds (block σ b) = blockSuccIds b := by
  simp only [blockSuccIds, blockTerminator?, block, nodes, List.getLast?_map]
  cases b.nodes.getLast? <;> simp [node, Function.comp_def]

@[simp] theorem preds (r : IRRegion) (b : BlockId) : blockPreds (substValsRegion σ r) b = blockPreds r b := by
  simp [blockPreds, substValsRegion, blocks, List.filter_map, Function.comp_def, succ]; intros; rfl

@[simp] theorem entry (r : IRRegion) : entryBlockHasNoPreds (substValsRegion σ r) = entryBlockHasNoPreds r := by
  unfold entryBlockHasNoPreds
  have he : (substValsRegion σ r).blocks = r.blocks.map (block σ) := by rw [substValsRegion, blocks]
  rw [he]
  cases r.blocks <;> simp [preds] <;> rfl

@[simp] theorem doms (r : IRRegion) : computeDominators (substValsRegion σ r) = computeDominators r := by
  have he : (substValsRegion σ r).blocks = r.blocks.map (block σ) := by rw [substValsRegion, blocks]
  have step (e d) : domStep (substValsRegion σ r) e d = domStep r e d := by
    simp only [domStep, he, List.map_map, Function.comp_def, preds]; rfl
  have iter (e k d) : domIter (substValsRegion σ r) e k d = domIter r e k d := by
    induction k generalizing d <;> simp [domIter, *]
  unfold computeDominators
  rw [he]
  cases r.blocks <;> simp only [List.map_cons, List.length_cons, List.length_map, List.map_map,
    Function.comp_def, iter] <;> rfl

/-- Ordered defining blocks preserve both first lookup and all possible
    dominating captures, even before imposing global SSA uniqueness. -/
def origins (bs : List IRBlock) (v : ValueId) : List BlockId :=
  (bs.filter fun b => (b.args ++ nodesDirectResults b.nodes).contains v).map (·.id)

@[simp] theorem origins_subst (bs : List IRBlock) (v : ValueId) :
    origins (substValsBlocks σ bs) v = origins bs v := by
  simp [origins, blocks, List.filter_map, Function.comp_def, block]; rfl

theorem first (r : IRRegion) (v : ValueId) : (findDefInRegion r v).map Prod.fst = (origins r.blocks v).head? := by
  unfold findDefInRegion origins
  induction r.blocks with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.findSome?_cons, List.filter_cons, List.contains_append]
    cases ha : b.args.contains v
    · have h := findDefInBlockNodes_map_fst b.id v 0 b.nodes
      cases hb : (nodesDirectResults b.nodes).contains v <;>
        cases hc : findDefInBlockNodes b.id v 0 b.nodes <;> simp_all
    · simp

def domDefs (r : IRRegion) (d : List (BlockId × List BlockId)) (bid : BlockId) :=
  r.blocks.foldl (fun acc b => if b.id != bid && blockDominates d b.id bid then
    acc ++ b.args ++ b.nodes.foldl (fun a m => a ++ nodeAllResults m) [] else acc) []

theorem mem_domDefs (r : IRRegion) (d : List (BlockId × List BlockId)) (bid : BlockId) (v : ValueId) :
    v ∈ domDefs r d bid ↔ ∃ b ∈ origins r.blocks v, b ≠ bid ∧ blockDominates d b bid = true := by
  suffices aux : ∀ (bs : List IRBlock) (acc : List ValueId),
      v ∈ bs.foldl (fun acc b => if b.id != bid && blockDominates d b.id bid then
        acc ++ b.args ++ b.nodes.foldl (fun a m => a ++ nodeAllResults m) [] else acc) acc ↔
      v ∈ acc ∨ ∃ b ∈ origins bs v, b ≠ bid ∧ blockDominates d b bid = true by
    simpa [domDefs] using aux r.blocks []
  intro bs
  induction bs with
  | nil => simp [origins]
  | cons b bs ih =>
    intro acc
    rw [List.foldl_cons, ih]
    simp only [origins, List.filter_cons, foldl_nodeAllResults_eq_append, List.nil_append]
    split <;> split <;> simp_all only [Bool.and_eq_true, bne_iff_ne, List.contains_iff_mem,
      List.mem_append, List.map_cons, List.mem_cons, exists_eq_or_imp] <;> grind

theorem mem_top (r : IRRegion) (v : ValueId) :
    v ∈ regionTopLevelDefined r ↔ origins r.blocks v ≠ [] := by
  unfold regionTopLevelDefined
  generalize r.blocks = bs
  suffices aux : ∀ (acc : List ValueId),
      v ∈ bs.foldl (fun a b => a ++ b.args ++ b.nodes.foldl (fun a m => a ++ nodeAllResults m) []) acc ↔
      v ∈ acc ∨ origins bs v ≠ [] by simpa using aux []
  induction bs with
  | nil => simp [origins]
  | cons b bs ih =>
    intro acc
    rw [List.foldl_cons, ih]
    simp only [origins, List.filter_cons, foldl_nodeAllResults_eq_append, List.nil_append]
    split <;> simp_all only [List.contains_iff_mem, List.mem_append, List.map_cons, ne_eq] <;> grind

/-- Retained definitions are never sources of a use redirect. -/
def Fixed (defs : List ValueId) : Prop := ∀ v ∈ defs, redirected σ v = v

/-- A read supplied by the old scope has a provider in the new one. -/
def Supplies (uses s t : List ValueId) : Prop := ∀ v ∈ uses, v ∈ s → redirected σ v ∈ t

/-- The provider of a cross-block use stays in the same block or becomes
    available on entry. No obligation is imposed for unread definitions. -/
def Routes (uses : List ValueId) (a b : IRRegion) (t : List ValueId) : Prop :=
  ∀ v ∈ uses, origins a.blocks v ≠ [] →
    redirected σ v ∈ t ∨ origins a.blocks v = origins b.blocks (redirected σ v)

instance (defs) : Decidable (Fixed σ defs) := by unfold Fixed; infer_instance
instance (uses s t) : Decidable (Supplies σ uses s t) := by unfold Supplies; infer_instance
instance (uses a b t) : Decidable (Routes σ uses a b t) := by unfold Routes; infer_instance

variable {σ : SSAMap} {s t u w x y : List ValueId} {a b : IRRegion}

theorem Fixed.split (h : Fixed σ (x ++ y)) : Fixed σ x ∧ Fixed σ y :=
  ⟨fun v hv => h v (List.mem_append_left _ hv), fun v hv => h v (List.mem_append_right _ hv)⟩

theorem Supplies.split (h : Supplies σ (u ++ w) s t) : Supplies σ u s t ∧ Supplies σ w s t :=
  ⟨fun v hv => h v (List.mem_append_left _ hv), fun v hv => h v (List.mem_append_right _ hv)⟩

theorem Supplies.extend (h : Supplies σ u s t) (fixed : Fixed σ x) : Supplies σ u (s ++ x) (t ++ x) := by
  intro v hv hmem
  rw [List.mem_append] at hmem ⊢
  exact hmem.imp (h v hv) (fun hm => (fixed v hm).symm ▸ hm)

theorem Routes.split (h : Routes σ (u ++ w) a b t) : Routes σ u a b t ∧ Routes σ w a b t :=
  ⟨fun v hv => h v (List.mem_append_left _ hv), fun v hv => h v (List.mem_append_right _ hv)⟩

theorem Routes.weaken (h : Routes σ u a b t) (x : List ValueId) : Routes σ u a b (t ++ x) :=
  fun v hv hm => (h v hv hm).imp_left (List.mem_append_left _)

theorem Routes.top (h : Routes σ u a b t) (outer : Supplies σ u s t) :
    Supplies σ u (s ++ regionTopLevelDefined a) (t ++ regionTopLevelDefined b) := by
  intro v hv hm
  rw [List.mem_append, mem_top] at hm ⊢
  rcases hm with h₁ | h₂
  · exact .inl (outer _ hv h₁)
  · rcases h v hv h₂ with ht | eq
    · exact .inl ht
    · exact .inr (eq ▸ h₂)

theorem Routes.child (h : Routes σ u a b t) (outer : Supplies σ u s t) (d bid) :
    Supplies σ u (s ++ domDefs a d bid) (t ++ domDefs b d bid) := by
  intro v hv hm
  rw [List.mem_append, mem_domDefs] at hm ⊢
  rcases hm with h₁ | ⟨k, hk, e⟩
  · exact .inl (outer _ hv h₁)
  · rcases h v hv (List.ne_nil_of_mem hk) with ht | eq
    · exact .inl ht
    · exact .inr ⟨k, eq ▸ hk, e⟩

def visible (s : List ValueId) (r : IRRegion) (d : List (BlockId × List BlockId))
    (bid : BlockId) (v : ValueId) : Bool :=
  if s.contains v then true else match findDefInRegion r v with
    | none => false
    | some (k, _) => k != bid && blockDominates d k bid

theorem visible_iff (d bid v) : visible s a d bid v = true ↔
    v ∈ s ∨ ∃ k, (origins a.blocks v).head? = some k ∧ k ≠ bid ∧ blockDominates d k bid = true := by
  rw [← first]
  unfold visible
  split
  · simp_all
  · cases findDefInRegion a v <;> simp_all

private theorem Routes.direct (h : Routes σ u a b t) (outer : Supplies σ u s t) (d bid) :
    u.all (visible s a d bid) = true → (u.map (redirected σ)).all (visible t b d bid) = true := by
  simp only [List.all_eq_true, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, visible_iff]
  intro ok v hv
  rcases ok v hv with hv' | ⟨k, hk, e⟩
  · exact .inl (outer v hv hv')
  · rcases h v hv (by intro he; simp [he] at hk) with ht | eq
    · exact .inl ht
    · exact .inr ⟨k, eq ▸ hk, e⟩

theorem mem_direct {ns : List IRNode} {v : ValueId} (h : v ∈ nodesDirectResults ns) :
    v ∈ nodesAllDefined ns := by
  induction ns with
  | nil => simp [nodesDirectResults] at h
  | cons n ns ih =>
    rw [nodesDirectResults, List.mem_append] at h
    rw [nodesAllDefined, List.mem_append]
    exact h.imp (List.mem_append_left _) ih

private theorem internal (r : IRRegion) (t : List ValueId) (fixed : Fixed σ (regionAllDefined r)) :
    Routes σ (collectUsedValsRegion r) r (substValsRegion σ r) t := by
  intro v _ hv
  have mem : v ∈ regionAllDefined r := by
    unfold origins at hv
    rw [regionAllDefined]
    generalize r.blocks = bs at hv ⊢
    induction bs with
    | nil => simp at hv
    | cons b bs ih =>
      cases b with | mk id args ns =>
        rw [blocksAllDefined, List.mem_append]
        simp only [List.filter_cons] at hv
        split at hv
        · rename_i hm
          exact .inl (List.mem_append.mpr ((List.mem_append.mp (List.contains_iff_mem.mp hm)).imp_right mem_direct))
        · exact .inr (ih hv)
  exact .inr (by rw [fixed v mem, substValsRegion, origins_subst])

private theorem Supplies.isolate (h : Supplies σ u s t) (iso : Bool) :
    Supplies σ u (if iso then [] else s) (if iso then [] else t) := by
  cases iso
  · exact h
  · simp [Supplies]

mutual
theorem region {s t : List ValueId} (r : IRRegion) (fixed : Fixed σ (regionAllDefined r))
    (outer : Supplies σ (collectUsedValsRegion r) s t) :
    checkRegionWF_L1 s r = true → checkRegionWF_L1 t (substValsRegion σ r) = true := by
  have route := internal r t fixed
  rw [regionAllDefined] at fixed
  rw [checkRegionWF_L1, checkRegionWF_L1]
  have hk : (substValsRegion σ r).kind = r.kind := by rw [substValsRegion]
  have hb : (substValsRegion σ r).blocks = substValsBlocks σ r.blocks := by rw [substValsRegion]
  rw [hk, hb]
  cases r.kind with
  | graphRegion =>
    have h := route.top outer
    rw [collectUsedValsRegion] at h
    exact graphBlocks r.blocks fixed h
  | ssaCFG =>
    rw [Bool.and_eq_true, Bool.and_eq_true, entry, doms]
    rw [collectUsedValsRegion] at outer route
    exact And.imp_right (cfgBlocks r.blocks fixed outer route (computeDominators r))
termination_by sizeOf r
decreasing_by all_goals subst_vars <;> simp_wf <;> omega

theorem graphBlocks {s t : List ValueId} (bs : List IRBlock) (fixed : Fixed σ (blocksAllDefined bs))
    (outer : Supplies σ (collectUsedValsBlocks bs) s t) :
    checkBlocksChildrenL1 s bs = true → checkBlocksChildrenL1 t (substValsBlocks σ bs) = true := by
  cases bs with
  | nil => simp [substValsBlocks, checkBlocksChildrenL1]
  | cons b bs =>
    cases b with | mk id args ns =>
      rw [blocksAllDefined] at fixed
      rw [collectUsedValsBlocks] at outer
      simp only [substValsBlocks, checkBlocksChildrenL1, Bool.and_eq_true]
      exact And.imp (graphNodes ns fixed.split.1.split.2 outer.split.1)
        (graphBlocks bs fixed.split.2 outer.split.2)
termination_by sizeOf bs
decreasing_by all_goals subst_vars <;> simp_wf <;> omega

theorem graphNodes {s t : List ValueId} (ns : List IRNode) (fixed : Fixed σ (nodesAllDefined ns))
    (outer : Supplies σ (collectUsedValsNodes ns) s t) :
    checkNodesChildrenL1 s ns = true → checkNodesChildrenL1 t (substValsNodes σ ns) = true := by
  cases ns with
  | nil => simp [substValsNodes, checkNodesChildrenL1]
  | cons n ns =>
    have := n.sizeOf_regions_lt
    rw [nodesAllDefined] at fixed
    rw [collectUsedValsNodes] at outer
    rw [nodes, List.map_cons, ← nodes]
    simp only [checkNodesChildrenL1, Bool.and_eq_true, operands, List.all_eq_true, List.contains_iff_mem]
    rintro ⟨⟨ops, child⟩, tail⟩
    refine ⟨⟨?_, regions n.regions fixed.split.1.split.2 (outer.split.1.split.2.isolate n.schema.mechanisms.placement.isolatedFromAbove) child⟩,
      graphNodes ns fixed.split.2 outer.split.2 tail⟩
    intro v hv
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
    exact outer.split.1.split.1 w hw (ops _ hw)
termination_by sizeOf ns
decreasing_by all_goals subst_vars <;> simp_wf <;> omega

theorem cfgBlocks {s t : List ValueId} {a b : IRRegion} (bs : List IRBlock) (fixed : Fixed σ (blocksAllDefined bs))
    (outer : Supplies σ (collectUsedValsBlocks bs) s t) (route : Routes σ (collectUsedValsBlocks bs) a b t) (d) :
    checkBlocksDominanceL1 s a d bs = true → checkBlocksDominanceL1 t b d (substValsBlocks σ bs) = true := by
  cases bs with
  | nil => simp [substValsBlocks, checkBlocksDominanceL1]
  | cons u bs =>
    cases u with | mk bid args ns =>
      rw [blocksAllDefined] at fixed
      rw [collectUsedValsBlocks] at outer route
      simp only [substValsBlocks, checkBlocksDominanceL1, Bool.and_eq_true]
      exact And.imp (cfgNodes ns fixed.split.1.split.2 (outer.split.1.extend fixed.split.1.split.1)
        (route.split.1.weaken args) s t d bid 0 0) (cfgBlocks bs fixed.split.2 outer.split.2 route.split.2 d)
termination_by sizeOf bs
decreasing_by all_goals subst_vars <;> simp_wf <;> omega

theorem cfgNodes {s t : List ValueId} {a b : IRRegion} (ns : List IRNode) (fixed : Fixed σ (nodesAllDefined ns))
    (outer : Supplies σ (collectUsedValsNodes ns) s t) (route : Routes σ (collectUsedValsNodes ns) a b t)
    (o₁ o₂ d bid i j) :
    checkNodesDominanceL1 o₁ a d bid i s ns = true →
      checkNodesDominanceL1 o₂ b d bid j t (substValsNodes σ ns) = true := by
  cases ns with
  | nil => simp [substValsNodes, checkNodesDominanceL1]
  | cons n ns =>
    have := n.sizeOf_regions_lt
    rw [nodesAllDefined] at fixed
    rw [collectUsedValsNodes] at outer route
    rw [nodes, List.map_cons, ← nodes]
    simp only [checkNodesDominanceL1, operands]
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true]
    rintro ⟨⟨ops, child⟩, tail⟩
    exact ⟨⟨route.split.1.split.1.direct outer.split.1.split.1 d bid ops,
      regions n.regions fixed.split.1.split.2
        ((route.split.1.split.2.child outer.split.1.split.2 d bid).isolate n.schema.mechanisms.placement.isolatedFromAbove) child⟩,
      cfgNodes ns fixed.split.2 (outer.split.2.extend fixed.split.1.split.1)
        (route.split.2.weaken _) o₁ o₂ d bid (i+1) (j+1) tail⟩
termination_by sizeOf ns
decreasing_by all_goals subst_vars <;> simp_wf <;> omega

theorem regions {s t : List ValueId} (rs : List IRRegion) (fixed : Fixed σ (regionsAllDefined rs))
    (outer : Supplies σ (collectUsedValsRegions rs) s t) :
    checkRegionsWF_L1 s rs = true → checkRegionsWF_L1 t (substValsRegions σ rs) = true := by
  cases rs with
  | nil => simp [substValsRegions, checkRegionsWF_L1]
  | cons r rs =>
    rw [regionsAllDefined] at fixed
    rw [collectUsedValsRegions] at outer
    simp only [substValsRegions, checkRegionsWF_L1, Bool.and_eq_true]
    exact And.imp (region r fixed.split.1 outer.split.1) (regions rs fixed.split.2 outer.split.2)
termination_by sizeOf rs
decreasing_by all_goals subst_vars <;> simp_wf <;> omega
end

variable (σ : SSAMap)

private theorem zip_map {α β γ : Type} (f : β → γ) (xs : List α) (ys : List β) :
    xs.zip (ys.map f) = (xs.zip ys).map (fun z => (z.1, f z.2)) := by
  induction xs generalizing ys <;> cases ys <;> simp [*]

theorem segments (n : IRNode) : checkNodeSegments_L3 (node σ n) = checkNodeSegments_L3 n := by
  simp [checkNodeSegments_L3, node, Function.comp_def]

theorem slots (n : IRNode) : checkNodeRegionSlots_L3 (node σ n) = checkNodeRegionSlots_L3 n := by
  have he (rs : List IRRegion) : substValsRegions σ rs = rs.map (substValsRegion σ) := by
    induction rs <;> simp [substValsRegions, *]
  have kind (r : Option IRRegion) :
      (r.map (substValsRegion σ)).any (·.kind == .ssaCFG) = r.any (·.kind == .ssaCFG) := by
    cases r <;> simp [substValsRegion]
  have binding : (node σ n).bodySignature? = n.bodySignature? := rfl
  simp only [checkNodeRegionSlots_L3, IRNode.validBodyBinding, binding]
  simp [node, he, zip_map, substValsRegion, blocks, Function.comp_def, List.getElem?_map, kind]

private theorem mid (ns : List IRNode) :
    checkNoMidBlockTerminators_L4 (substValsNodes σ ns) = checkNoMidBlockTerminators_L4 ns := by
  induction ns with
  | nil => simp [substValsNodes]
  | cons n ns ih =>
    cases ns <;> simp only [substValsNodes, checkNoMidBlockTerminators_L4] at ih ⊢ <;> simp [ih]

private theorem targets (r : IRRegion) (n : IRNode) :
    checkBlockSuccessors_L4 (substValsRegion σ r) (node σ n) = checkBlockSuccessors_L4 r n := by
  simp only [checkBlockSuccessors_L4, checkSuccessors, substValsRegion, node, blocks, List.all_map, Function.comp_def]
  congr 1
  funext p
  rcases p with ⟨id, vs⟩
  simp only [List.find?_map, Function.comp_def, SuccessorArgs.fits, SuccessorArgs.map, List.length_map]
  simp only [block]
  cases r.blocks.find? (fun b => b.id == id) <;> rfl

theorem terminators (noTerm : Bool) (r : IRRegion) :
    checkRegionTerminators_L4 noTerm (substValsRegion σ r) = checkRegionTerminators_L4 noTerm r := by
  have he : (substValsRegion σ r).blocks = r.blocks.map (block σ) := by rw [substValsRegion, blocks]
  have hk : (substValsRegion σ r).kind = r.kind := by rw [substValsRegion]
  simp only [checkRegionTerminators_L4, he, hk, List.all_map, Function.comp_def]
  congr 1
  funext b
  simp only [block, mid, IRBlock.transfers, IRBlock.endValid, blockTerminator?]
  rw [nodes, List.getLast?_map]
  cases b.nodes.getLast? with
  | none => simp [checkSuccessors]
  | some n =>
    have same := targets σ r n
    unfold checkBlockSuccessors_L4 at same
    simp only [Option.map_some, Option.getD_some, same]
    simp [checkRegionBranchTerminator_L4, node]

theorem entries (r : IRRegion) :
    collectSymbolTableEntries (substValsRegion σ r) = collectSymbolTableEntries r := by
  have he (ns : List IRNode) : (substValsNodes σ ns).filterMap extractNodeSymbolDef? =
      ns.filterMap extractNodeSymbolDef? := by
    rw [nodes, List.filterMap_map]; rfl
  simp only [collectSymbolTableEntries, substValsRegion, blocks, List.foldl_map, block, he]

mutual
/-- SSA use substitution is invisible to all four non-dominance components of structural WF. -/
theorem shape (r : IRRegion) (p : Option OpName) (anc : List OpName) (nt sym : Bool) :
    let r' := substValsRegion σ r
    checkRegionSegments_L3_deep r' = checkRegionSegments_L3_deep r ∧
    checkRegionPlacement_deep p anc r' = checkRegionPlacement_deep p anc r ∧
    checkRegionTerminators_L4_deep nt r' = checkRegionTerminators_L4_deep nt r ∧
    checkRegionSymbols_L5_deep sym r' = checkRegionSymbols_L5_deep sym r := by
  have ⟨h₁, h₂, h₃, h₄⟩ := shapeBlocks r.blocks p anc
  simp only [checkRegionSegments_L3_deep, checkRegionPlacement_deep, checkRegionTerminators_L4_deep,
    checkRegionSymbols_L5_deep, checkSymbolTableUnique_L5, entries, terminators]
  simp only [substValsRegion, h₁, h₂, h₃, h₄, and_self]
termination_by sizeOf r

private theorem shapeBlocks (bs : List IRBlock) (p : Option OpName) (anc : List OpName) :
    let bs' := substValsBlocks σ bs
    checkBlocksSegments_L3_deep bs' = checkBlocksSegments_L3_deep bs ∧
    checkBlocksPlacement_deep p anc bs' = checkBlocksPlacement_deep p anc bs ∧
    checkBlocksTermChildren_L4 bs' = checkBlocksTermChildren_L4 bs ∧
    checkBlocksSymbols_L5_deep bs' = checkBlocksSymbols_L5_deep bs := by
  cases bs with
  | nil => simp [substValsBlocks]
  | cons b bs =>
    cases b with | mk id args ns =>
      have ⟨h₁, h₂, h₃, h₄⟩ := shapeNodes ns p anc
      have ⟨t₁, t₂, t₃, t₄⟩ := shapeBlocks bs p anc
      simp [substValsBlocks, checkBlocksSegments_L3_deep, checkBlocksPlacement_deep, checkBlocksTermChildren_L4,
        checkBlocksSymbols_L5_deep, h₁, h₂, h₃, h₄, t₁, t₂, t₃, t₄]
termination_by sizeOf bs

private theorem shapeNodes (ns : List IRNode) (p : Option OpName) (anc : List OpName) :
    let ns' := substValsNodes σ ns
    checkNodesSegments_L3_deep ns' = checkNodesSegments_L3_deep ns ∧
    checkNodesPlacement_deep p anc ns' = checkNodesPlacement_deep p anc ns ∧
    checkNodesTermChildren_L4 ns' = checkNodesTermChildren_L4 ns ∧
    checkNodesSymbols_L5_deep ns' = checkNodesSymbols_L5_deep ns := by
  cases ns with
  | nil => simp [substValsNodes]
  | cons n ns =>
    have := n.sizeOf_regions_lt
    have ⟨h₁, h₂, h₃, h₄⟩ := shapeRegions n.regions (some n.schema.fullName) (n.schema.fullName :: anc)
      n.schema.mechanisms.placement.noTerminator n.schema.mechanisms.symbol.isSymbolTable
    have ⟨t₁, t₂, t₃, t₄⟩ := shapeNodes ns p anc
    simp only [nodes σ (n :: ns), List.map_cons, ← nodes σ ns, checkNodesSegments_L3_deep,
      checkNodesPlacement_deep, checkNodesTermChildren_L4, checkNodesSymbols_L5_deep, segments, slots]
    simp [node, checkNodePlacement, h₁, h₂, h₃, h₄, t₁, t₂, t₃, t₄]
termination_by sizeOf ns
decreasing_by all_goals subst_vars <;> simp_wf <;> omega

private theorem shapeRegions (rs : List IRRegion) (p : Option OpName) (anc : List OpName) (nt sym : Bool) :
    let rs' := substValsRegions σ rs
    checkRegionsSegments_L3_deep rs' = checkRegionsSegments_L3_deep rs ∧
    checkRegionsPlacement_deep p anc rs' = checkRegionsPlacement_deep p anc rs ∧
    checkRegionsTermChildren_L4 nt rs' = checkRegionsTermChildren_L4 nt rs ∧
    checkRegionsSymbols_L5_deep sym rs' = checkRegionsSymbols_L5_deep sym rs := by
  cases rs with
  | nil => simp [substValsRegions]
  | cons r rs =>
    have ⟨h₁, h₂, h₃, h₄⟩ := shape r p anc (nt || r.kind == .graphRegion) sym
    have ⟨t₁, t₂, t₃, t₄⟩ := shapeRegions rs p anc nt sym
    have hk : (substValsRegion σ r).kind = r.kind := by rw [substValsRegion]
    simp [substValsRegions, checkRegionsSegments_L3_deep, checkRegionsPlacement_deep, checkRegionsTermChildren_L4,
      checkRegionsSymbols_L5_deep, hk, h₁, h₂, h₃, h₄, t₁, t₂, t₃, t₄]
termination_by sizeOf rs
end

mutual
theorem captures (s : List ValueId) (r : IRRegion) :
    collectFreeCapturesRegion s r ⊆ collectUsedValsRegion r := by
  rw [collectFreeCapturesRegion, collectUsedValsRegion]
  exact capturesBlocks _ _
termination_by sizeOf r

theorem capturesBlocks (s : List ValueId) (bs : List IRBlock) :
    collectFreeCapturesBlocks s bs ⊆ collectUsedValsBlocks bs := by
  cases bs with
  | nil => simp [collectFreeCapturesBlocks]
  | cons b bs =>
    cases b with | mk bid args ns =>
      rw [collectFreeCapturesBlocks, collectUsedValsBlocks]
      intro v hv
      exact List.mem_append.mpr ((List.mem_append.mp hv).imp (fun h => capturesNodes s ns h)
        (fun h => capturesBlocks s bs h))
termination_by sizeOf bs

theorem capturesNodes (s : List ValueId) (ns : List IRNode) :
    collectFreeCapturesNodes s ns ⊆ collectUsedValsNodes ns := by
  cases ns with
  | nil => simp [collectFreeCapturesNodes]
  | cons n ns =>
    have := n.sizeOf_regions_lt
    intro v hv
    simp only [collectFreeCapturesNodes, collectUsedValsNodes, List.mem_union_iff, List.mem_append,
      List.mem_filter] at hv ⊢
    exact hv.imp (Or.imp And.left (fun h => capturesRegions _ n.regions h)) (fun h => capturesNodes _ ns h)
termination_by sizeOf ns

theorem capturesRegions (s : List ValueId) (rs : List IRRegion) :
    collectFreeCapturesRegions s rs ⊆ collectUsedValsRegions rs := by
  cases rs with
  | nil => simp [collectFreeCapturesRegions]
  | cons r rs =>
    intro v hv
    simp only [collectFreeCapturesRegions, collectUsedValsRegions, List.mem_union_iff, List.mem_append] at hv ⊢
    exact hv.imp (fun h => captures _ r h) (fun h => capturesRegions _ rs h)
termination_by sizeOf rs
end

mutual
@[simp] theorem nilRegion (r : IRRegion) : substValsRegion [] r = r := by
  rw [substValsRegion, nilBlocks]; cases r; rfl
termination_by sizeOf r

@[simp] theorem nilBlocks (bs : List IRBlock) : substValsBlocks [] bs = bs := by
  cases bs with
  | nil => simp [substValsBlocks]
  | cons b bs => cases b; rw [substValsBlocks, nilNodes, nilBlocks]
termination_by sizeOf bs

@[simp] theorem nilNodes (ns : List IRNode) : substValsNodes [] ns = ns := by
  cases ns with
  | nil => simp [substValsNodes]
  | cons n ns =>
    have := n.sizeOf_regions_lt
    rw [substValsNodes, nilRegions, nilNodes]
    simp [show redirected [] = id from rfl, SuccessorArgs.map]
    cases n; rfl
termination_by sizeOf ns

@[simp] theorem nilRegions (rs : List IRRegion) : substValsRegions [] rs = rs := by
  cases rs with
  | nil => simp [substValsRegions]
  | cons r rs => rw [substValsRegions, nilRegion, nilRegions]
termination_by sizeOf rs
end

theorem body (c : CompositeDef) : (redirectResults c σ).body = substValsRegion σ c.body := by
  cases σ <;> simp [redirectResults]

theorem fixedNil (defs : List ValueId) : Fixed [] defs := fun _ _ => rfl

-- CFG dominance supplies a subset of the names visible in the graph scope.
private theorem cfgScope (s : List ValueId) (r : IRRegion) d :
    checkBlocksDominanceL1 s r d r.blocks = true →
    checkBlocksChildrenL1 (s ++ regionTopLevelDefined r) r.blocks = true := by
  let all := s ++ regionTopLevelDefined r
  have nodeScope (bid idx) (vs : List ValueId) (ns : List IRNode)
      (sub : vs ++ nodesDirectResults ns ⊆ all) :
      checkNodesDominanceL1 s r d bid idx vs ns = true → checkNodesChildrenL1 all ns = true := by
    induction ns generalizing vs idx with
    | nil => simp [checkNodesChildrenL1]
    | cons n ns ih =>
      rw [nodesDirectResults, ← List.append_assoc] at sub
      have prev : vs ⊆ all := fun _ hv => sub (List.mem_append_left _ (List.mem_append_left _ hv))
      rw [checkNodesDominanceL1, checkNodesChildrenL1, Bool.and_eq_true, Bool.and_eq_true,
        Bool.and_eq_true, Bool.and_eq_true]
      rintro ⟨⟨ops, children⟩, tail⟩
      refine ⟨⟨?_, ?_⟩, ih _ _ sub tail⟩
      · rw [List.all_eq_true]
        intro v hv
        have ok : visible vs r d bid v = true := List.all_eq_true.mp ops v hv
        apply List.contains_iff_mem.mpr
        rcases visible_iff d bid v |>.mp ok with hv | ⟨k, hk, _⟩
        · exact prev hv
        · exact List.mem_append_right _ ((mem_top _ _).mpr (by intro he; simp [he] at hk))
      · have scope : vs ++ domDefs r d bid ⊆ all := by
          intro v hv
          rcases List.mem_append.mp hv with hv | hv
          · exact prev hv
          obtain ⟨k, hk, _⟩ := (mem_domDefs _ _ _ _).mp hv
          exact List.mem_append_right _ ((mem_top _ _).mpr (List.ne_nil_of_mem hk))
        have h := regions n.regions (fixedNil _) (Supplies.isolate
          (σ := []) (u := collectUsedValsRegions n.regions) (s := vs ++ domDefs r d bid) (t := all)
          (fun _ _ hv => scope hv) n.schema.mechanisms.placement.isolatedFromAbove) children
        simpa only [nilRegions] using h
  suffices aux : ∀ bs : List IRBlock, bs ⊆ r.blocks → checkBlocksDominanceL1 s r d bs = true →
      checkBlocksChildrenL1 all bs = true from aux _ (List.Subset.refl _)
  intro bs
  induction bs with
  | nil => simp [checkBlocksChildrenL1]
  | cons b bs ih =>
    cases b with | mk bid args ns =>
      simp only [checkBlocksDominanceL1, checkBlocksChildrenL1, Bool.and_eq_true]
      intro sub
      refine And.imp (nodeScope _ _ _ _ ?_) (ih (fun _ hv => sub (List.mem_cons_of_mem _ hv)))
      intro v hv
      rw [List.append_assoc, List.mem_append] at hv
      rcases hv with hv | hv
      · exact List.mem_append_left _ hv
      refine List.mem_append_right _ ((mem_top _ _).mpr (List.ne_nil_of_mem (a := bid) ?_))
      exact List.mem_map.mpr ⟨⟨bid, args, ns⟩, List.mem_filter.mpr ⟨sub (by simp), List.contains_iff_mem.mpr hv⟩, rfl⟩

mutual
/-- A well-scoped use cannot appear as a free capture in the derived contract. -/
theorem closed (s) (r : IRRegion) (h : checkRegionWF_L1 s r = true) : collectFreeCapturesRegion s r = [] := by
  rw [collectFreeCapturesRegion]
  apply closedBlocks
  rw [checkRegionWF_L1] at h
  cases hk : r.kind with
  | graphRegion => rw [hk] at h; exact h
  | ssaCFG => rw [hk] at h; exact cfgScope s r (computeDominators r) (Bool.and_eq_true_iff.mp h).2
termination_by sizeOf r

private theorem closedBlocks (s) (bs : List IRBlock) (h : checkBlocksChildrenL1 s bs = true) :
    collectFreeCapturesBlocks s bs = [] := by
  cases bs with
  | nil => simp [collectFreeCapturesBlocks]
  | cons b bs =>
    cases b with | mk bid args ns =>
      rw [checkBlocksChildrenL1, Bool.and_eq_true] at h
      rw [collectFreeCapturesBlocks, closedNodes s ns h.1, closedBlocks s bs h.2]; rfl
termination_by sizeOf bs

private theorem closedNodes (s) (ns : List IRNode) (h : checkNodesChildrenL1 s ns = true) :
    collectFreeCapturesNodes s ns = [] := by
  cases ns with
  | nil => simp [collectFreeCapturesNodes]
  | cons n ns =>
    have := n.sizeOf_regions_lt
    rw [checkNodesChildrenL1, Bool.and_eq_true, Bool.and_eq_true] at h
    have none : (nodeAllOperands n).filter (fun v => !s.contains v) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro v hv
      simpa using List.all_eq_true.mp h.1.1 v hv
    simp only [collectFreeCapturesNodes, none, closedRegions _ n.regions h.1.2, closedNodes s ns h.2]
    rfl
termination_by sizeOf ns
decreasing_by all_goals subst_vars <;> simp_wf <;> omega

private theorem closedRegions (s) (rs : List IRRegion) (h : checkRegionsWF_L1 s rs = true) :
    collectFreeCapturesRegions s rs = [] := by
  cases rs with
  | nil => simp [collectFreeCapturesRegions]
  | cons r rs =>
    rw [checkRegionsWF_L1, Bool.and_eq_true] at h
    rw [collectFreeCapturesRegions, closed s r h.1, closedRegions s rs h.2]; rfl
termination_by sizeOf rs
end

end SSA

theorem checkRegionWF_L1_scope_congr (s₁ s₂ : List ValueId) (r : IRRegion)
    (hs : ∀ v, s₁.contains v = s₂.contains v) :
    checkRegionWF_L1 s₁ r = checkRegionWF_L1 s₂ r := by
  rw [Bool.eq_iff_iff]
  have h v : v ∈ s₁ ↔ v ∈ s₂ := by simp only [← List.contains_iff_mem, hs]
  constructor
  · simpa only [SSA.nilRegion] using SSA.region (s := s₁) (t := s₂) r (SSA.fixedNil _)
      (fun v _ => (h v).mp)
  · simpa only [SSA.nilRegion] using SSA.region (s := s₂) (t := s₁) r (SSA.fixedNil _)
      (fun v _ => (h v).mpr)

end Essence
