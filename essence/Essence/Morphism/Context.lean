import Essence.Morphism.Instance
import Essence.Morphism.Port

/-! Refinement at the actual host boundary, after matching and substitution. -/

namespace Essence.CompositeDef

def captures (c : CompositeDef) :=
  collectFreeCapturesRegion (c.boundary.operands.flatMap Prod.snd) c.body

def symbolRequirements (c : CompositeDef) :=
  collectUnresolvedSymUsesRegion c.boundary.isSymbolTable c.body

/-- The host's external assignment and opaque oracle stay fixed. Internal
    witnesses can change, including when nodes disappear or get fresh names. -/
structure ContextRefines (before after : CompositeDef) : Prop where
  captures : after.captures ⊆ before.captures
  symbols : after.symbolRequirements ⊆ before.symbolRequirements
  dependencies : after.environmentUses ⊆ before.environmentUses
  accepts : ∀ o ρ, (compositeInlinedFormula before).ExistsAccepts before.extVars o ρ →
    (compositeInlinedFormula after).ExistsAccepts after.extVars o ρ
  rejects : ∀ o ρ, (compositeInlinedFormula after).AllReject after.extVars o ρ →
    (compositeInlinedFormula before).AllReject before.extVars o ρ

theorem ContextRefines.refl (c : CompositeDef) : c.ContextRefines c :=
  ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun _ _ => id, fun _ _ => id⟩

theorem ContextRefines.trans {a b c : CompositeDef} (ab : a.ContextRefines b)
    (bc : b.ContextRefines c) : a.ContextRefines c :=
  ⟨fun _ h => ab.captures (bc.captures h), fun _ h => ab.symbols (bc.symbols h),
   fun _ h => ab.dependencies (bc.dependencies h),
   fun o ρ => bc.accepts o ρ ∘ ab.accepts o ρ, fun o ρ => ab.rejects o ρ ∘ bc.rejects o ρ⟩

private def observed (c : CompositeDef) (uses : List SymbolUseSpec)
    (types : List (ValueId × Term)) : BoundaryContract :=
  ⟨c.boundary.extVars.tVars ++ uses.filterMap (·.sigVar?), c.extVars.rVars,
    (canonicalize c.extVars (c.instanceFormula types)).formula⟩

/-- The names in a schema contract are exactly those retained by derivation. -/
theorem derived_contractOn (c : CompositeDef) (rounds : Nat) (uses : List SymbolUseSpec) :
    (deriveComposite c rounds).schema.contractOn uses =
      ⟨c.boundary.extVars.tVars ++ uses.filterMap (·.sigVar?), c.extVars.rVars,
        (deriveComposite c rounds).schema.formula⟩ := by
  have regions (rs : List (RegionSlot × Option RegionId)) (acc : List VarId) :
      rs.foldl (fun xs r => xs ++ [r.1.entryArgRange, r.1.yieldedRange]) acc =
        acc ++ rs.flatMap (fun r => [r.1.entryArgRange, r.1.yieldedRange]) := by
    induction rs generalizing acc with
    | nil => simp
    | cons r rs ih => simp [ih]
  simp only [OpSchema.contractOn, deriveComposite, extVars,
    CompositeBoundary.extVars, regions, List.nil_append, List.filterMap_append,
    List.filterMap_map, List.map_append, List.map_map, List.flatMap_map, Function.comp_def]
  <;> rfl

private theorem observed_eq (c : CompositeDef) (uses : List SymbolUseSpec) :
    c.observed uses [] = (deriveComposite c).schema.contractOn uses := by
  rw [derived_contractOn]; rfl

/-- Dependency coverage is separate from positional equality of port values. -/
def contextFrame (before after : CompositeDef) : Verdict :=
  if !(after.captures.all before.captures.contains &&
       after.symbolRequirements.all before.symbolRequirements.contains &&
       after.environmentUses.all before.environmentUses.contains) then .reject
  else if before.boundary.extVars.tVars != after.boundary.extVars.tVars ||
      before.extVars.rVars != after.extVars.rVars then .unknown
  else .accept

/-- A concrete invocation may discharge a failed general check only for its
    supplied types. This never certifies the reusable graph transformation. -/
def contextVerdict (before after : CompositeDef) (src dst : List (ValueId × Term)) : Verdict :=
  match before.contextFrame after with
  | .reject => .reject
  | .unknown => .unknown
  | .accept =>
    let us := after.symbolRequirements
    let v := (before.observed us []).check (after.observed us [])
    if v == .reject && !src.isEmpty && (before.observed us src).coversCore (after.observed us dst) then .unknown
    else v

private theorem agree_mapped {α : Type} {f g : VarId → α} {xs ys : List VarId}
    (same : xs = ys) (h : xs.map f = ys.map g) : ∀ v ∈ ys, f v = g v := by
  subst ys
  exact List.map_inj_left.mp h

/-- Transport a checked existential witness to an assignment in the original
    inlined graph. Named external variables cannot be silently permuted. -/
theorem contextRefines_of_entails (a b : CompositeDef) (h : a.contextFrame b = .accept)
    (imp : ((deriveComposite a).schema.contractOn b.symbolRequirements).Entails
      (deriveComposite b).schema.contract) : a.ContextRefines b := by
  change ((deriveComposite a).schema.contractOn b.symbolRequirements).Entails
    ((deriveComposite b).schema.contractOn b.symbolRequirements) at imp
  rw [← observed_eq, ← observed_eq] at imp
  unfold contextFrame at h
  split at h
  · contradiction
  rename_i deps
  split at h
  · contradiction
  rename_i same
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, List.all_eq_true,
    List.contains_iff_mem] at deps
  simp only [Bool.or_eq_true, bne_iff_ne, not_or, Classical.not_not] at same
  have sub : b.extVars.tVars ⊆ a.extVars.tVars := by
    simp only [extVars, same.1]
    intro v hv
    rcases List.mem_append.mp hv with port | sym
    · exact List.mem_append_left _ port
    · exact List.mem_append_right _ (List.filterMap_subset _ (fun _ h => deps.1.2 _ h) sym)
  have lift (ρ τ σ : Env) (ha : Env.agreeOnExt a.extVars ρ τ)
      (he : (a.observed b.symbolRequirements []).observe τ = (b.observed b.symbolRequirements []).observe σ) :
      Env.agreeOnExt b.extVars ρ σ := by
    have names : (a.observed b.symbolRequirements []).terms = b.extVars.tVars :=
      congrArg (· ++ b.symbolRequirements.filterMap (·.sigVar?)) same.1
    have ht := agree_mapped (f := τ.tVal) (g := σ.tVal) names (congrArg Prod.fst he)
    have hr := agree_mapped same.2 (congrArg Prod.snd he : a.extVars.rVars.map τ.rVal = b.extVars.rVars.map σ.rVal)
    exact ⟨fun v hv => (ha.1 v (sub hv)).trans (ht v hv),
      fun _ hv => False.elim (List.not_mem_nil hv),
      fun v hv => (ha.2.2 v (same.2.symm ▸ hv)).trans (hr v hv)⟩
  refine ⟨fun _ hv => deps.1.1 _ hv, fun _ hv => deps.1.2 _ hv, fun _ hv => deps.2 _ hv, ?_, ?_⟩
  · intro o ρ h₁
    obtain ⟨τ, ha, hs⟩ := (composite_inline_accepts_equiv a 8 o ρ).mpr h₁
    obtain ⟨σ, he, step⟩ := imp τ
    exact (composite_inline_accepts_equiv b 8 o ρ).mp ⟨σ, lift ρ τ σ ha he, (step o).1 hs⟩
  · intro o ρ h₂
    apply (composite_inline_rejects_equiv a 8 o ρ).mp
    intro τ ha
    obtain ⟨σ, he, step⟩ := imp τ
    exact (step o).2 ((composite_inline_rejects_equiv b 8 o ρ).mpr h₂ σ (lift ρ τ σ ha he))

theorem contextVerdict_sound (a b : CompositeDef) (src dst : List (ValueId × Term))
    (h : a.contextVerdict b src dst = .accept) : a.ContextRefines b := by
  unfold contextVerdict at h
  split at h <;> try contradiction
  rename_i frame
  dsimp only at h
  split at h
  · contradiction
  have imp := BoundaryContract.check_accept _ _ h
  rw [observed_eq, observed_eq] at imp
  exact contextRefines_of_entails a b frame imp

/-- Preserve both decided directions under any common symbol resolver and
    registration/layout environment. Formula obligations remain independent. -/
def dependenciesVerdict (c : CompositeDef) (resolve : SymbolUseSpec → Verdict) (e : UseEnvironment) :=
  Verdict.and (Verdict.all (c.symbolRequirements.map resolve)) (e.check c.environmentUses)

theorem ContextRefines.environment {a b : CompositeDef} (h : a.ContextRefines b)
    (resolve : SymbolUseSpec → Verdict) :
    Verdict.Refines3 (b.dependenciesVerdict resolve) (a.dependenciesVerdict resolve) := by
  apply Verdict.Refines3.and_mono _ (UseEnvironment.check_mono h.dependencies)
  constructor
  · intro _ ha
    rw [Verdict.all_accept_iff] at ha ⊢
    exact fun _ hv => ha _ (List.map_subset _ h.symbols hv)
  · intro _ hb
    rw [Verdict.all_reject_iff] at hb ⊢
    obtain ⟨_, hv, rfl⟩ := hb
    exact ⟨_, List.map_subset _ h.symbols hv, rfl⟩

end Essence.CompositeDef

namespace Essence

/-- Derivation preserves every static dependency, including its lexical scope. -/
theorem environment_abstraction (c : CompositeDef) (rounds : Nat) (n : IRNode)
    (decl : n.schema = (deriveComposite c rounds).schema) (closed : n.regions = []) :
    n.environmentUses = c.environmentUses := by
  rw [IRNode.environmentUses, decl, closed]
  simp [OpSchema.requirements, PlacementMech.tests, deriveComposite]

/-- The frame can contain arbitrary blocks and siblings. No check on the
    resulting host or assumption about its registrations is needed. -/
theorem BlockContext.body_requirements_mono (ctx : BlockContext) (lhs rhs : List IRNode)
    (localUses : rhs.flatMap IRNode.environmentUses ⊆ lhs.flatMap IRNode.environmentUses) :
    (ctx.plug rhs).body.environmentUses ⊆ (ctx.plug lhs).body.environmentUses := by
  simp only [IRRegion.environmentUses, BlockContext.plug, List.flatMap_append,
    List.flatMap_cons, List.flatMap_nil, List.append_nil]
  intro u hu
  simp only [List.mem_append] at hu ⊢
  grind

theorem BlockContext.environment_mono (ctx : BlockContext) (lhs rhs : List IRNode)
    (localUses : rhs.flatMap IRNode.environmentUses ⊆ lhs.flatMap IRNode.environmentUses) :
    (ctx.plug rhs).environmentUses ⊆ (ctx.plug lhs).environmentUses := by
  have h := ctx.body_requirements_mono lhs rhs localUses
  change ctx.host.boundary.requirements _ ⊆ ctx.host.boundary.requirements _
  unfold CompositeBoundary.requirements
  split
  · exact List.filterMap_subset _ h
  · exact h

/-- An accepted schema comparison suffices at every closed use site. -/
theorem BlockContext.environment_refines (ctx : BlockContext) (p q : IRNode)
    (hp : p.regions = []) (hq : q.regions = [])
    (h : (checkSchemaRefinement p.schema q.schema).refines = true) :
    Verdict.Refines3 (fun e : UseEnvironment => e.check (ctx.plug [q]).environmentUses)
      (fun e => e.check (ctx.plug [p]).environmentUses) := by
  apply UseEnvironment.check_mono
  apply ctx.environment_mono
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [IRNode.environmentUses.eq_1 q, IRNode.environmentUses.eq_1 p, hp, hq]
  simp
  exact checkSchemaRefinement_dependencies _ _ h

namespace SSA
variable (σ : SSAMap)

private theorem findTable (r : IRRegion) (name : String) (loc : Bool) :
    findNestedSymbolTableNode? (substValsRegion σ r) name loc =
    (findNestedSymbolTableNode? r name loc).map (node σ) := by
  simp only [findNestedSymbolTableNode?, substValsRegion, blocks, List.findSome?_map,
    Function.comp_def, block, nodes, List.find?_map]
  induction r.blocks with
  | nil => rfl
  | cons b bs ih =>
    rw [List.findSome?_cons, List.findSome?_cons, ih]
    rw [show (fun x => IRNode.definesTable name loc (node σ x)) = IRNode.definesTable name loc from rfl]
    cases b.nodes.find? (IRNode.definesTable name loc) <;> rfl

theorem lookup (r : IRRegion) (path : List String) (loc : Bool) :
    lookupSymbolPath (substValsRegion σ r) path loc = lookupSymbolPath r path loc := by
  match path with
  | [] => simp [lookupSymbolPath]
  | [_] => simp [lookupSymbolPath, entries]
  | name :: t :: ts =>
    rw [lookupSymbolPath, lookupSymbolPath, findTable] <;> try simp
    cases findNestedSymbolTableNode? r name loc with
    | none => rfl
    | some n =>
      simp only [Option.map_some, node, listRegions, List.head?_map]
      cases n.regions.head? with
      | none => rfl
      | some reg => exact lookup reg (t :: ts) false
termination_by path.length

mutual
theorem symbols (r : IRRegion) (table : Bool) (s : List String) :
    collectUnresolvedSymUsesRegion table (substValsRegion σ r) s = collectUnresolvedSymUsesRegion table r s := by
  have he : (substValsRegion σ r).blocks = substValsBlocks σ r.blocks := by rw [substValsRegion]
  simp only [collectUnresolvedSymUsesRegion, he, symbolsBlocks r.blocks s]
  have eq (u : SymbolUseSpec) : u.atTable? (substValsRegion σ r) s = u.atTable? r s := by
    simp only [SymbolUseSpec.atTable?, lookup]
  simp only [eq]
termination_by sizeOf r

private theorem symbolsBlocks (bs : List IRBlock) (s : List String) :
    collectUnresolvedSymUsesBlocks s (substValsBlocks σ bs) = collectUnresolvedSymUsesBlocks s bs := by
  cases bs with
  | nil => simp [substValsBlocks]
  | cons b bs =>
    cases b with | mk id args ns =>
      simp [substValsBlocks, collectUnresolvedSymUsesBlocks, symbolsNodes ns s, symbolsBlocks bs s]
termination_by sizeOf bs

private theorem symbolsNodes (ns : List IRNode) (s : List String) :
    collectUnresolvedSymUsesNodes s (substValsNodes σ ns) = collectUnresolvedSymUsesNodes s ns := by
  cases ns with
  | nil => simp [substValsNodes]
  | cons n ns =>
    have := n.sizeOf_regions_lt
    simp only [substValsNodes, collectUnresolvedSymUsesNodes, symbolsRegions n.regions s, symbolsNodes ns s]
    rfl
termination_by sizeOf ns
decreasing_by all_goals subst_vars <;> simp_wf <;> omega

private theorem symbolsRegions (rs : List IRRegion) (s : List String) (table : Option NodeId) :
    collectUnresolvedSymUsesRegions s table (substValsRegions σ rs) = collectUnresolvedSymUsesRegions s table rs := by
  cases rs with
  | nil => simp [substValsRegions]
  | cons r rs =>
    have scope : childScope s table (substValsRegion σ r) = childScope s table r := by
      cases table <;> simp [childScope, substValsRegion]
    simp [substValsRegions, collectUnresolvedSymUsesRegions, scope, symbols r, symbolsRegions rs]
termination_by sizeOf rs
end

private theorem flat_congr {α β : Type} {l : List α} {f g : α → List β} (h : ∀ x ∈ l, f x = g x) :
    l.flatMap f = l.flatMap g := by
  rw [List.flatMap_def, List.flatMap_def, List.map_congr_left h]

private theorem nodeEnvironment (n : IRNode) : (node σ n).environmentUses = n.environmentUses := by
  rw [IRNode.environmentUses.eq_1 (node σ n), IRNode.environmentUses.eq_1 n]
  have children : ((node σ n).regions.flatMap fun r => r.blocks.flatMap fun b => b.nodes.flatMap IRNode.environmentUses) =
      n.regions.flatMap fun r => r.blocks.flatMap fun b => b.nodes.flatMap IRNode.environmentUses := by
    simp only [node, listRegions, substValsRegion, blocks, block, nodes, List.flatMap_map]
    apply flat_congr; intro r hr
    apply flat_congr; intro b hb
    apply flat_congr; intro x hx
    simpa only [node, listRegions] using nodeEnvironment x
  rw [children]; rfl
termination_by sizeOf n
decreasing_by
  have := n.sizeOf_regions_lt
  have := r.sizeOf_blocks_lt
  have := b.sizeOf_nodes_lt
  grind [→ List.sizeOf_lt_of_mem]

theorem dependencies (c : CompositeDef) :
    (redirectResults c σ).environmentUses = c.environmentUses ∧
    (redirectResults c σ).symbolRequirements = c.symbolRequirements := by
  have st : (redirectResults c σ).boundary.isSymbolTable = c.boundary.isSymbolTable := by cases σ <;> rfl
  constructor
  · simp only [CompositeDef.environmentUses, IRRegion.environmentUses, body, substValsRegion, blocks, block, nodes,
      List.flatMap_map, nodeEnvironment]
    cases σ <;> rfl
  · simp only [CompositeDef.symbolRequirements, st, body, symbols]

end SSA

namespace BlockContext

/-- Keep defining nodes in order, including any nested tables they own. -/
def definitions (ns : List IRNode) := ns.filter fun n => (extractNodeSymbolDef? n).isSome

theorem entries (ns : List IRNode) :
    (definitions ns).filterMap extractNodeSymbolDef? = ns.filterMap extractNodeSymbolDef? := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    unfold definitions at *
    cases he : extractNodeSymbolDef? n <;> simp [he, ih]

/-- Keep a failed lookup inside the first matching nested table distinct
    from the absence of a matching table. Only the latter permits a later match. -/
def nestedLookup (ns : List IRNode) (name : String) (loc : Bool) (path : List String) :=
  (ns.find? (IRNode.definesTable name loc)).map fun n =>
    n.regions.head?.bind fun r => lookupSymbolPath r path false

/-- Bodies may change. Ordered entries, qualified signatures and all nested
    lookups are the observations made by an enclosing symbol table. -/
structure SameDefinitions (xs ys : List IRNode) : Prop where
  entries : xs.filterMap extractNodeSymbolDef? = ys.filterMap extractNodeSymbolDef?
  nested : ∀ name loc path, nestedLookup xs name loc path = nestedLookup ys name loc path
  qualified : ∀ p loc, collectQualifiedSymDefsNodes p loc xs = collectQualifiedSymDefsNodes p loc ys

theorem SameDefinitions.of_eq {xs ys : List IRNode} (h : definitions xs = definitions ys) :
    SameDefinitions xs ys := by
  constructor
  · rw [← BlockContext.entries xs, h, BlockContext.entries ys]
  · intro name loc path
    unfold nestedLookup
    have keep (ns) : (definitions ns).find? (IRNode.definesTable name loc) = ns.find? (IRNode.definesTable name loc) := by
      induction ns with
      | nil => rfl
      | cons n ns ih =>
        unfold definitions at *
        cases he : extractNodeSymbolDef? n with
        | none =>
          have hn : IRNode.definesTable name loc n = false := by simp [IRNode.definesTable, he]
          simp [he, hn, ih]
        | some e => simp [he, List.find?_cons, ih]
    rw [← keep xs, h, keep ys]
  · intro p loc
    have keep (ns) : collectQualifiedSymDefsNodes p loc (definitions ns) = collectQualifiedSymDefsNodes p loc ns := by
      induction ns with
      | nil => rfl
      | cons n ns ih =>
        unfold definitions at *
        cases he : extractNodeSymbolDef? n <;> simp [collectQualifiedSymDefsNodes, he, ih]
    rw [← keep xs, h, keep ys]

private theorem table_entries (ctx : BlockContext) {xs ys : List IRNode}
    (h : SameDefinitions xs ys) :
    collectSymbolTableEntries (ctx.plug xs).body = collectSymbolTableEntries (ctx.plug ys).body := by
  simp only [collectSymbolTableEntries, plug, List.foldl_append, List.foldl_cons, List.foldl_nil,
    List.filterMap_append, h.entries]

theorem lookup_eq (ctx : BlockContext) {xs ys : List IRNode} (h : SameDefinitions xs ys)
    (path : List String) (isLocal : Bool) :
    lookupSymbolPath (ctx.plug xs).body path isLocal = lookupSymbolPath (ctx.plug ys).body path isLocal := by
  match path with
  | [] => simp [lookupSymbolPath]
  | [_] => simp only [lookupSymbolPath, ctx.table_entries h]
  | name :: t :: ts =>
    let read := fun n : IRNode => n.regions.head?.bind fun r => lookupSymbolPath r (t :: ts) false
    have nest : (findNestedSymbolTableNode? (ctx.plug xs).body name isLocal).map read =
        (findNestedSymbolTableNode? (ctx.plug ys).body name isLocal).map read := by
      have eq := h.nested name isLocal (t :: ts)
      unfold nestedLookup at eq
      simp only [findNestedSymbolTableNode?, plug, List.findSome?_append, List.findSome?_singleton,
        List.find?_append, Option.map_or, read, eq]
    have lookup (r : IRRegion) : lookupSymbolPath r (name :: t :: ts) isLocal =
        ((findNestedSymbolTableNode? r name isLocal).map read).join := by
      simp only [lookupSymbolPath]
      cases findNestedSymbolTableNode? r name isLocal with
      | none => rfl
      | some n => simp only [read, Option.map_some, Option.join_some]; cases n.regions.head? <;> rfl
    rw [lookup, lookup, nest]

theorem qualified_eq (ctx : BlockContext) {xs ys : List IRNode} (h : SameDefinitions xs ys)
    (p : List String) (loc : Bool) :
    collectQualifiedSymDefsRegion p loc (ctx.plug xs).body = collectQualifiedSymDefsRegion p loc (ctx.plug ys).body := by
  have nodes (a b : List IRNode) : collectQualifiedSymDefsNodes p loc (a ++ b) =
      collectQualifiedSymDefsNodes p loc a ++ collectQualifiedSymDefsNodes p loc b := by
    induction a <;> simp [collectQualifiedSymDefsNodes, *, List.append_assoc]
  have blocks (a b : List IRBlock) : collectQualifiedSymDefsBlocks p loc (a ++ b) =
      collectQualifiedSymDefsBlocks p loc a ++ collectQualifiedSymDefsBlocks p loc b := by
    induction a with
    | nil => simp [collectQualifiedSymDefsBlocks]
    | cons v _ ih => cases v; simp [collectQualifiedSymDefsBlocks, ih, List.append_assoc]
  simp only [collectQualifiedSymDefsRegion, ctx.table_entries h]
  simp only [plug, blocks, collectQualifiedSymDefsBlocks, nodes, h.qualified]

theorem bindings_eq (ctx : BlockContext) {xs ys : List IRNode} (h : SameDefinitions xs ys)
    (table : Bool) (s : List String) :
    bindSymbolTableDefs table (ctx.plug xs).body s = bindSymbolTableDefs table (ctx.plug ys).body s := by
  simp only [bindSymbolTableDefs, ctx.qualified_eq h]

theorem regionUses_mono (ctx : BlockContext) {xs ys : List IRNode} (h : SameDefinitions xs ys)
    (table : Bool) {s : List String}
    (sub : collectUnresolvedSymUsesNodes s ys ⊆ collectUnresolvedSymUsesNodes s xs) :
    collectUnresolvedSymUsesRegion table (ctx.plug ys).body s ⊆ collectUnresolvedSymUsesRegion table (ctx.plug xs).body s := by
  have nodes (a b : List IRNode) : collectUnresolvedSymUsesNodes s (a ++ b) =
      collectUnresolvedSymUsesNodes s a ++ collectUnresolvedSymUsesNodes s b := by
    induction a <;> simp [collectUnresolvedSymUsesNodes, *, List.append_assoc]
  have blocks (a b : List IRBlock) : collectUnresolvedSymUsesBlocks s (a ++ b) =
      collectUnresolvedSymUsesBlocks s a ++ collectUnresolvedSymUsesBlocks s b := by
    induction a with
    | nil => simp [collectUnresolvedSymUsesBlocks]
    | cons v _ ih => cases v; simp [collectUnresolvedSymUsesBlocks, ih, List.append_assoc]
  have raw : collectUnresolvedSymUsesBlocks s (ctx.plug ys).body.blocks ⊆
      collectUnresolvedSymUsesBlocks s (ctx.plug xs).body.blocks := by
    intro u hu
    simp only [plug, blocks, collectUnresolvedSymUsesBlocks, nodes, List.mem_append] at hu ⊢
    grind
  have resolve (u : SymbolUseSpec) : u.atTable? (ctx.plug xs).body s = u.atTable? (ctx.plug ys).body s := by
    simp only [SymbolUseSpec.atTable?, ctx.lookup_eq h]
  simp only [collectUnresolvedSymUsesRegion, resolve]
  split
  · exact List.filterMap_subset _ raw
  · exact raw

theorem symbols_mono (ctx : BlockContext) {xs ys : List IRNode} (h : SameDefinitions xs ys)
    (sub : collectUnresolvedSymUsesNodes [] ys ⊆ collectUnresolvedSymUsesNodes [] xs) :
    (ctx.plug ys).symbolRequirements ⊆ (ctx.plug xs).symbolRequirements :=
  ctx.regionUses_mono h ctx.host.boundary.isSymbolTable sub

/-- The local comparison uses the instantiated constraints, including SSA
    bindings, nested regions and opaque arguments. No host verdict is assumed. -/
structure LocalRefines (xs ys : List IRNode) (ts rs : List VarId) (s : List String := [])
    (σ : SSAMap := []) : Prop where
  formula : BoundaryContract.Entails ⟨ts, rs, nodesFormula xs s⟩ ⟨ts, rs, SSA.linked σ (nodesFormula ys s)⟩
  defs : SameDefinitions xs ys
  uses : collectUnresolvedSymUsesNodes s ys ⊆ collectUnresolvedSymUsesNodes s xs
  dependencies : ys.flatMap IRNode.environmentUses ⊆ xs.flatMap IRNode.environmentUses

/-- Obligations at the splice site. Delegated bindings remain explicit for
    open property, region and successor slots. Structural WF is independent. -/
structure Admissible (ctx : BlockContext) (xs ys : List IRNode) (ts rs : List VarId) : Prop where
  forwarding : (ctx.focus xs).forwarded = (ctx.focus ys).forwarded
  returns : (ctx.plug xs).body.returnRows = (ctx.plug ys).body.returnRows
  links : (ctx.plug xs).delegation = (ctx.plug ys).delegation
  fresh : BoundaryContract.Hygienic ⟨ts, rs, nodesFormula ys⟩ (ctx.frame ys)
    (ctx.plug ys).extVars.tVars (ctx.plug ys).extVars.rVars
  retain : let inputs := ctx.host.boundary.operands.flatMap Prod.snd
           ∀ v ∈ collectFreeCapturesBlocks [] (ctx.plug []).body.blocks,
             v ∈ ctx.scope inputs xs → v ∈ ctx.scope inputs ys
  captures : let inputs := ctx.host.boundary.operands.flatMap Prod.snd
             collectFreeCapturesNodes (ctx.scope inputs ys) ys ⊆ collectFreeCapturesNodes (ctx.scope inputs xs) xs

/-- A connector is part of the local contract. It may identify several source
    names with one target, but all their types must agree in the same witness. -/
theorem LocalRefines.redirect {ctx : BlockContext} {xs ys : List IRNode} {ts rs : List VarId} {σ : SSAMap}
    (rule : LocalRefines xs ys ts rs [] σ)
    (edges : (ctx.focus xs).forwarded = (ctx.focus ys).forwarded)
    (rows : (ctx.plug xs).body.returnRows = (ctx.plug ys).body.returnRows)
    (links : (ctx.plug xs).delegation = (ctx.plug ys).delegation)
    (stable : (ctx.plug ys).delegation.formula = (redirectResults (ctx.plug ys) σ).delegation.formula)
    (fresh : BoundaryContract.Hygienic ⟨ts, rs, SSA.linked σ (nodesFormula ys)⟩ (ctx.frame ys)
      (ctx.plug ys).extVars.tVars (ctx.plug ys).extVars.rVars)
    (caps : (redirectResults (ctx.plug ys) σ).captures ⊆ (ctx.plug xs).captures) :
    (ctx.plug xs).ContextRefines (redirectResults (ctx.plug ys) σ) := by
  let out := redirectResults (ctx.plug ys) σ
  obtain ⟨deps, symbols⟩ := SSA.dependencies σ (ctx.plug ys)
  have ext : out.extVars = (ctx.plug ys).extVars := by
    change out.symbolRequirements = (ctx.plug ys).symbolRequirements at symbols
    simp only [CompositeDef.extVars, ← show ∀ c : CompositeDef,
      c.symbolRequirements = collectUnresolvedSymUsesRegion c.boundary.isSymbolTable c.body from fun _ => rfl, symbols]
    simp only [out, SSA.boundary, CompositeBoundary.extVars, List.filterMap_map, List.map_map]
    rfl
  have syms := ctx.symbols_mono rule.defs rule.uses
  have sub : (ctx.plug ys).extVars.tVars ⊆ (ctx.plug xs).extVars.tVars := by
    intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · exact List.mem_append_left _ hv
    · exact List.mem_append_right _ (List.filterMap_subset _ syms hv)
  have frame := ctx.frame_eq _ _ edges rows (ctx.bindings_eq rule.defs _ []) (congrArg (·.formula) links)
  have imp := rule.formula.frame fresh
  have lift (ρ δ : Env) (agree : Env.agreeOnExt (ctx.plug xs).extVars ρ δ) :
      ∃ τ, Env.agreeOnExt out.extVars ρ τ ∧ ∀ o,
        ((compositeInlinedFormula (ctx.plug xs)).Accepts o δ → (compositeInlinedFormula out).Accepts o τ) ∧
        ((compositeInlinedFormula out).Rejects o τ → (compositeInlinedFormula (ctx.plug xs)).Rejects o δ) := by
    obtain ⟨τ, eq, step⟩ := imp δ
    simp only [BoundaryContract.observe, Prod.mk.injEq, List.map_inj_left] at eq
    rw [ext]
    refine ⟨τ, ⟨fun v hv => (agree.1 v (sub hv)).trans (eq.1 v hv), fun _ hv => False.elim (List.not_mem_nil hv),
      fun v hv => (agree.2.2 v hv).trans (eq.2 v hv)⟩, fun o => ?_⟩
    have left := ctx.split_formula xs o δ
    rw [frame] at left
    obtain ⟨acc, rej⟩ := step o
    have link := SSA.linked_append σ (nodesFormula ys) (ctx.frame ys) o τ
    have right := ctx.split_formula ys o τ
    constructor
    · intro ha
      obtain ⟨hb, he⟩ := link.1.mp (acc (left.1.mp ha))
      exact (SSA.formula he _ stable o).1.mpr (right.1.mpr hb)
    · intro hr
      apply left.2.mpr
      apply rej
      apply link.2.mpr
      by_cases he : satCore τ (SSA.equalities σ)
      · exact .inl (right.2.mp ((SSA.formula he _ stable o).2.mp hr))
      · exact .inr he
  refine ⟨caps, by rw [symbols]; exact syms, by rw [deps]; exact ctx.environment_mono _ _ rule.dependencies, ?_, ?_⟩
  · rintro o ρ ⟨δ, agree, ha⟩
    obtain ⟨τ, he, step⟩ := lift ρ δ agree
    exact ⟨τ, he, (step o).1 ha⟩
  · intro o ρ hr δ agree
    obtain ⟨τ, he, step⟩ := lift ρ δ agree
    exact (step o).2 (hr τ he)

/-- The empty redirect only needs retention of the providers read by siblings. -/
theorem context_refines (ctx : BlockContext) {xs ys : List IRNode} {ts rs : List VarId}
    (rule : LocalRefines xs ys ts rs) (site : ctx.Admissible xs ys ts rs) :
    (ctx.plug xs).ContextRefines (ctx.plug ys) :=
  rule.redirect site.forwarding site.returns site.links rfl site.fresh (ctx.captures_mono _ _ _ site.retain site.captures)

end BlockContext

end Essence
