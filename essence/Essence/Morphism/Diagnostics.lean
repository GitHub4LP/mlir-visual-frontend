import Essence.Morphism.Visibility
import Essence.Morphism.Substitution

/-! Transfer the executable diagnostics across the untouched frame. -/

namespace Essence
namespace SSA

variable (σ : SSAMap)

private theorem interfaces (n : IRNode) (bid : BlockId) :
    checkNodeInterfacesWF bid (node σ n) = checkNodeInterfacesWF bid n := by
  have lens (i : Nat) : (((node σ n).operandVals[i]?).getD []).length =
      (n.operandVals[i]?.getD []).length := by
    simp only [node, List.getElem?_map]
    cases n.operandVals[i]? <;> simp
  simp only [checkNodeInterfacesWF, lens]
  simp only [node, List.foldl_map, List.length_map, List.isEmpty_map, listRegions,
    List.any_map, Function.comp_def, substValsRegion, blocks]

private def Tables (a b : Option IRRegion) :=
  ∀ path, a.map (fun r => lookupSymbolPath r path true) = b.map (fun r => lookupSymbolPath r path true)

variable {a b : Option IRRegion}

private theorem callSite (same : Tables a b) (n : IRNode) :
    checkCallSiteInSymTable b (node σ n) = checkCallSiteInSymTable a n := by
  cases a <;> cases b <;> try solve | rfl | have := same []; contradiction
  rename_i r s
  have look (path) : lookupSymbolPath s path true = lookupSymbolPath r path true :=
    (Option.some.inj (same path)).symm
  have len : (node σ n).operandVals.flatten.length = n.operandVals.flatten.length := by
    simp [node, List.length_flatten, Function.comp_def]
  simp only [checkCallSiteInSymTable, look, len]
  simp only [node, resolveNodeSymUsePath?, List.foldl_map, List.length_map]

mutual
private theorem diagRegion {a b : Option IRRegion} (same : Tables a b) (r : IRRegion) (p anc nt sym) :
    diagRegionStruct p anc nt sym b (substValsRegion σ r) = [] ↔ diagRegionStruct p anc nt sym a r = [] := by
  rw [diagRegionStruct_iff, diagRegionStruct_iff, terminators]
  have eq : Tables (if sym then some r else a) (if sym then some (substValsRegion σ r) else b) := by
    cases sym
    · exact same
    · intro path; simp [lookup]
  have h : (substValsRegion σ r).blocks = substValsBlocks σ r.blocks := by rw [substValsRegion]
  simp only [checkSymbolTableUnique_L5, entries, h, diagBlocks eq r.blocks p anc]
termination_by sizeOf r

private theorem diagBlocks {a b : Option IRRegion} (same : Tables a b) (bs : List IRBlock) (p anc) :
    diagBlocksStruct p anc b (substValsBlocks σ bs) = [] ↔ diagBlocksStruct p anc a bs = [] := by
  cases bs with
  | nil => simp [substValsBlocks, diagBlocksStruct]
  | cons u bs =>
    cases u with | mk bid args ns =>
      simp only [substValsBlocks, diagBlocksStruct, List.append_eq_nil_iff,
        diagNodes same ns p anc bid, diagBlocks same bs p anc]
termination_by sizeOf bs

private theorem diagNodes {a b : Option IRRegion} (same : Tables a b) (ns : List IRNode) (p anc bid) :
    diagNodesStruct p anc b bid (substValsNodes σ ns) = [] ↔ diagNodesStruct p anc a bid ns = [] := by
  cases ns with
  | nil => simp [substValsNodes, diagNodesStruct]
  | cons n ns =>
    have := n.sizeOf_regions_lt
    rw [nodes, List.map_cons, ← nodes, diagNodesStruct, diagNodesStruct]
    simp only [List.append_eq_nil_iff, diagNodes same ns p anc bid, callSite σ same, interfaces, slots, segments]
    simp only [node, checkNodePlacement, fixedSuccessors, checkIndexingMapsDimConsistent, aliasSlotsValid,
      show (substValsRegions σ n.regions).length = n.regions.length by simp [listRegions],
      List.length_map, diagRegions same n.regions (some n.schema.fullName) (n.schema.fullName :: anc)
        n.schema.mechanisms.placement.noTerminator n.schema.mechanisms.symbol.isSymbolTable]
    rfl
termination_by sizeOf ns
decreasing_by all_goals subst_vars <;> simp_wf <;> omega

private theorem diagRegions {a b : Option IRRegion} (same : Tables a b) (rs : List IRRegion) (p anc nt sym) :
    diagRegionsStruct p anc nt sym b (substValsRegions σ rs) = [] ↔ diagRegionsStruct p anc nt sym a rs = [] := by
  cases rs with
  | nil => simp [substValsRegions, diagRegionsStruct]
  | cons r rs =>
    have hk : (substValsRegion σ r).kind = r.kind := by rw [substValsRegion]
    simp only [substValsRegions, diagRegionsStruct, List.append_eq_nil_iff, hk,
      diagRegion same r p anc (nt || r.kind == .graphRegion) sym, diagRegions same rs p anc nt sym]
termination_by sizeOf rs
end

private theorem nodes_append (p anc tab bid) (xs ys : List IRNode) :
    diagNodesStruct p anc tab bid (xs ++ ys) = diagNodesStruct p anc tab bid xs ++ diagNodesStruct p anc tab bid ys := by
  induction xs <;> simp only [List.nil_append, List.cons_append, diagNodesStruct, *, List.append_assoc]

private theorem blocks_append (p anc tab) (xs ys : List IRBlock) :
    diagBlocksStruct p anc tab (xs ++ ys) = diagBlocksStruct p anc tab xs ++ diagBlocksStruct p anc tab ys := by
  induction xs with
  | nil => simp [diagBlocksStruct]
  | cons u xs ih => cases u; simp [diagBlocksStruct, ih, List.append_assoc]

end SSA

namespace BlockContext
open SSA

def activeTable (c : CompositeDef) := if c.boundary.isSymbolTable then some c.body else none

def nodeChecks (ctx : BlockContext) (ns : List IRNode) : Prop :=
  let p := ctx.host.boundary.enclosingOp?
  diagNodesStruct p (match p with | some op => [op] | none => []) (activeTable (ctx.plug ns)) ctx.blockId ns = [] ∧
    ∀ v ∈ ctx.host.boundary.operands.flatMap Prod.snd, v ∉ nodesAllDefined ns

private def allNodes (c : CompositeDef) : Prop :=
  let p := c.boundary.enclosingOp?
  diagBlocksStruct p (match p with | some op => [op] | none => []) (activeTable c) c.body.blocks = []

variable {ctx : BlockContext} {xs ys : List IRNode} {σ : SSAMap}

private theorem inputs (site : ctx.nodeChecks ys) (src : (ctx.plug xs).unambiguousInputs = true) :
    (redirectResults (ctx.plug ys) σ).unambiguousInputs = true := by
  have ns (a b) : nodesAllDefined (a ++ b) = nodesAllDefined a ++ nodesAllDefined b := by
    induction a <;> simp [nodesAllDefined, *, List.append_assoc]
  have bs (a b) : blocksAllDefined (a ++ b) = blocksAllDefined a ++ blocksAllDefined b := by
    induction a with
    | nil => simp [blocksAllDefined]
    | cons x => cases x; simp [blocksAllDefined, *, List.append_assoc]
  have fresh := site.2
  rw [CompositeDef.unambiguousInputs, body, (redirectResults_boundary ..).1, substValsRegion]
  cases pre : ctx.preBlocks with
  | nil =>
    simp only [CompositeDef.unambiguousInputs, plug, pre, List.nil_append, List.cons_append,
      substValsBlocks, (readsNodes σ _).2, (readsBlocks σ _).2, ns, List.all_eq_true,
      Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff] at src ⊢
    grind
  | cons b rest =>
    cases b
    simp only [CompositeDef.unambiguousInputs, plug, pre, List.cons_append, substValsBlocks,
      (readsNodes σ _).2, (readsBlocks σ _).2, bs, blocksAllDefined, ns, List.all_eq_true,
      Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff] at src ⊢
    grind

private theorem frameChecks (defs : SameDefinitions xs ys) (site : ctx.nodeChecks ys)
    (src : allNodes (ctx.plug xs)) : allNodes (redirectResults (ctx.plug ys) σ) := by
  have he (c : CompositeDef) : Tables (activeTable c) (activeTable (redirectResults c σ)) := by
    intro path
    have st : (redirectResults c σ).boundary.isSymbolTable = c.boundary.isSymbolTable := by cases σ <;> rfl
    simp only [activeTable, st, body]
    split <;> simp [lookup]
  have par (c : CompositeDef) : (redirectResults c σ).boundary.enclosingOp? = c.boundary.enclosingOp? := by
    cases σ <;> rfl
  unfold allNodes
  simp only [par, body]
  rw [show (substValsRegion σ (ctx.plug ys).body).blocks = substValsBlocks σ (ctx.plug ys).body.blocks by
    rw [substValsRegion], diagBlocks σ (he _)]
  have tables : Tables (activeTable (ctx.plug xs)) (activeTable (ctx.plug ys)) := by
    intro path
    unfold activeTable
    change (if ctx.host.boundary.isSymbolTable then some (ctx.plug xs).body else none).map _ =
      (if ctx.host.boundary.isSymbolTable then some (ctx.plug ys).body else none).map _
    split <;> simp [ctx.lookup_eq defs]
  let p := ctx.host.boundary.enclosingOp?
  let anc := match p with | some op => [op] | none => []
  have hb (bs) := diagBlocks [] tables bs p anc
  have hn (ns) := diagNodes [] tables ns p anc ctx.blockId
  simp only [nilNodes, nilBlocks] at hb hn
  have splitAt (ns : List IRNode) (tab : Option IRRegion) :
      diagBlocksStruct p anc tab (ctx.plug ns).body.blocks = [] ↔
      ((diagBlocksStruct p anc tab ctx.preBlocks = [] ∧
        ((diagNodesStruct p anc tab ctx.blockId ctx.preNodes = [] ∧ diagNodesStruct p anc tab ctx.blockId ns = []) ∧
         diagNodesStruct p anc tab ctx.blockId ctx.postNodes = [])) ∧ diagBlocksStruct p anc tab ctx.postBlocks = []) := by
    simp only [plug, SSA.blocks_append, diagBlocksStruct, SSA.nodes_append, List.append_nil, List.append_eq_nil_iff]
  obtain ⟨⟨pre, ⟨head, _⟩, tail⟩, post⟩ := (splitAt xs (activeTable (ctx.plug xs))).mp src
  exact (splitAt ys (activeTable (ctx.plug ys))).mpr
    ⟨⟨(hb _).mpr pre, ⟨(hn _).mpr head, site.1⟩, (hn _).mpr tail⟩, (hb _).mpr post⟩

/-- Obligations independent of structural WF and output visibility. -/
private def sideConditions (c : CompositeDef) (strict : Bool) : Prop :=
  c.unambiguousInputs = true ∧ c.environmentVerdict ≠ .reject ∧ c.delegation.errors = [] ∧ (strict = true →
    regionHasOpaques c.body = false ∧ c.hasPendingSymbols = false ∧ c.environmentVerdict = .accept ∧
    c.delegation.formula.opaques.isEmpty = true)

private theorem checked (c : CompositeDef) (strict : Bool) :
    ((diagnoseCompositeWF c).wellFormed = true ∧ (strict = true → (diagnoseCompositeWF c).verdict = .accept)) ↔
      checkCompositeWF c = true ∧ allNodes c ∧ (checkBoundaryOutputs c).Valid strict ∧ sideConditions c strict := by
  by_cases h : checkCompositeWF c = true
  · obtain ⟨dom, _, _, term, symbols⟩ := wellformedness_implies_L1_L3_L4_L5 c h
    rw [boundary_inputs] at dom
    rw [checkRegionTerminators_L4_deep, Bool.and_eq_true] at term
    rw [checkRegionSymbols_L5_deep, Bool.and_eq_true] at symbols
    have diags : (diagnoseCompositeWF c).diagnostics = [] ↔
        c.unambiguousInputs = true ∧ c.environmentVerdict ≠ .reject ∧ (checkBoundaryOutputs c).diagnostics = [] ∧
          c.delegation.errors = [] ∧ allNodes c := by
      simp only [diagnoseCompositeWF, diagnoseDefinitionWF, diagRegionL1_empty _ _ dom, diagRegionStruct_iff,
        List.append_eq_nil_iff, List.map_eq_nil_iff, List.map_map, Function.comp_def, term.1, symbols.1,
        allNodes, activeTable, CompositeDef.environmentVerdict, UseEnvironment.check, wfGuard_empty,
        bne_iff_ne]
      grind
    have wf : (diagnoseCompositeWF c).wellFormed = true ↔ (diagnoseCompositeWF c).diagnostics = [] := by
      simp only [diagnoseCompositeWF, diagnoseDefinitionWF, h, Bool.true_and, List.isEmpty_iff]
    rw [wf, diagnoseCompositeWF_verdict_accept_iff, diags]
    unfold BoundaryOutputReport.Valid sideConditions
    grind
  · exact iff_of_false (fun bad => h (diagnoseCompositeWF_sound _ bad.1).1) (fun bad => h bad.1)

private theorem pending_subst (σ : SSAMap) (r : IRRegion) : regionHasOpaques (substValsRegion σ r) = regionHasOpaques r := by
  rw [regionHasOpaques, regionHasOpaques, substValsRegion, blocks, List.any_map]
  have eq (n : IRNode) : (node σ n).hasPendingChecks = n.hasPendingChecks :=
    IRNode.hasPendingChecks_congr rfl rfl rfl (by simp [node, listRegions]) (by simp [node, SuccessorArgs.map, Function.comp_def, List.map_map])
  rw [Bool.eq_iff_iff]
  simp only [Function.comp_def, block, nodes, List.any_map, eq, List.any_eq_true, Bool.or_eq_true]
  apply exists_congr; intro b
  apply and_congr_right; intro hb
  apply exists_congr; intro n
  apply and_congr_right; intro hn
  apply or_congr_right
  rw [← List.any_eq_true, ← List.any_eq_true]
  simp only [node, listRegions, List.any_map, Function.comp_def, List.any_eq_true]
  apply exists_congr; intro reg
  apply and_congr_right; intro hr
  rw [pending_subst σ reg]
termination_by sizeOf r
decreasing_by
  have := r.sizeOf_blocks_lt
  have := b.sizeOf_nodes_lt
  have := n.sizeOf_regions_lt
  grind [→ List.sizeOf_lt_of_mem]

/-- An accepted host may only gain replacement nodes without pending native checks. -/
def resolved (ns : List IRNode) : Prop := ∀ n ∈ ns, n.hasPendingChecks = false ∧
    ∀ r ∈ n.regions, regionHasOpaques r = false

private theorem resolved_plug (ctx : BlockContext) (xs ys : List IRNode) (site : resolved ys)
    (old : regionHasOpaques (ctx.plug xs).body = false) : regionHasOpaques (ctx.plug ys).body = false := by
  rw [regionHasOpaques] at old ⊢
  unfold resolved at site
  simp only [plug, List.any_append, List.any_cons, List.any_nil, Bool.or_eq_false_iff,
    List.any_eq_false] at old ⊢
  grind

/-- The same proof handles non-rejection and acceptance. Pending checks in
    the inserted nodes only need discharge for the latter. -/
theorem WellPlaced.diagnose (wf : ctx.WellPlaced xs ys σ) (defs : SameDefinitions xs ys)
    (site : ctx.nodeChecks ys) (strict : Bool) (hooks : strict = true → resolved ys)
    (deps : ys.flatMap IRNode.environmentUses ⊆ xs.flatMap IRNode.environmentUses)
    (uses : collectUnresolvedSymUsesNodes [] ys ⊆ collectUnresolvedSymUsesNodes [] xs)
    (links : (ctx.plug xs).delegation = (redirectResults (ctx.plug ys) σ).delegation)
    (src : (diagnoseCompositeWF (ctx.plug xs)).wellFormed = true)
    (decided : strict = true → (diagnoseCompositeWF (ctx.plug xs)).verdict = .accept) :
    let report := diagnoseCompositeWF (redirectResults (ctx.plug ys) σ)
    report.wellFormed = true ∧ (strict = true → report.verdict = .accept) := by
  obtain ⟨structural, nodes, out, safe, env, errors, pending⟩ := (checked _ strict).mp ⟨src, decided⟩
  have he : (redirectResults (ctx.plug ys) σ).boundary.environment = (ctx.plug xs).boundary.environment := by
    cases σ <;> rfl
  have deps' := ctx.environment_mono xs ys deps
  have uses' := ctx.symbols_mono defs uses
  rw [← (SSA.dependencies σ (ctx.plug ys)).1] at deps'
  rw [← (SSA.dependencies σ (ctx.plug ys)).2] at uses'
  have registry := UseEnvironment.check_mono deps'
  apply (checked _ strict).mpr
  refine ⟨wf.redirect structural (by rw [defs.entries]), frameChecks defs site nodes, wf.outputs strict out,
    inputs site safe, ?_, by rw [← links]; exact errors, ?_⟩
  · unfold CompositeDef.environmentVerdict
    rw [he]
    exact mt (registry.2 _) env
  · intro hs
    obtain ⟨hr, hp, hen, hl⟩ := pending hs
    rw [body, pending_subst, ← links]
    refine ⟨resolved_plug _ _ _ (hooks hs) hr, ?_, ?_, hl⟩
    · rw [CompositeDef.hasPendingSymbols, List.any_eq_false] at hp ⊢
      exact fun u hu => hp u (uses' hu)
    · unfold CompositeDef.environmentVerdict
      rw [he]
      exact registry.1 _ hen

/-- Both directions of WF evidence follow from local checks, including when
    the replacement redirects results to another provider. -/
theorem diagnosed_substitution {ts rs : List VarId} {δ : SSAMap} (rule : LocalRefines xs ys ts rs [] δ)
    (wf : ctx.WellPlaced xs ys σ) (site : ctx.nodeChecks ys)
    (links : (ctx.plug xs).delegation = (redirectResults (ctx.plug ys) σ).delegation)
    (hooks : (diagnoseCompositeWF (ctx.plug xs)).verdict = .accept → resolved ys) :
    let out := diagnoseCompositeWF (redirectResults (ctx.plug ys) σ)
    ((diagnoseCompositeWF (ctx.plug xs)).verdict = .accept → out.verdict = .accept) ∧
    (out.verdict = .reject → (diagnoseCompositeWF (ctx.plug xs)).verdict = .reject) := by
  dsimp only
  have lift (strict : Bool) (h : strict = true → resolved ys) :=
    wf.diagnose rule.defs site strict h rule.dependencies rule.uses links
  constructor
  · intro h
    have valid : (diagnoseCompositeWF (ctx.plug xs)).wellFormed = true := by
      cases hv : (diagnoseCompositeWF (ctx.plug xs)).wellFormed with
      | true => rfl
      | false => rw [((diagnoseCompositeWF_verdict_reject_iff _).mpr hv)] at h; contradiction
    exact (lift true (fun _ => hooks h) valid (fun _ => h)).2 rfl
  · rw [diagnoseCompositeWF_verdict_reject_iff, diagnoseCompositeWF_verdict_reject_iff]
    intro h
    cases hv : (diagnoseCompositeWF (ctx.plug xs)).wellFormed with
    | false => rfl
    | true => exact Bool.noConfusion ((lift false (by simp) hv (by simp)).1.symm.trans h)

/-- One correspondence for the actual splice, the type witness, alias paths
    and published effects. No WF or contract check on the output is assumed. -/
theorem redirected_substitution {ts rs : List VarId} (rule : LocalRefines xs ys ts rs [] σ)
    (effects : EffectRefines xs ys) (wf : ctx.WellPlaced xs ys σ) (site : ctx.nodeChecks ys)
    (links : (ctx.plug xs).delegation = (ctx.plug ys).delegation)
    (stable : (ctx.plug ys).delegation = (redirectResults (ctx.plug ys) σ).delegation)
    (fresh : BoundaryContract.Hygienic ⟨ts, rs, SSA.linked σ (nodesFormula ys)⟩ (ctx.frame ys)
      (ctx.plug ys).extVars.tVars (ctx.plug ys).extVars.rVars)
    (paths : SSA.Paths σ xs) (ports : SSA.Ports σ (ctx.plug xs) (ctx.plug ys))
    (hooks : (diagnoseCompositeWF (ctx.plug xs)).verdict = .accept → resolved ys)
    (src : (diagnoseCompositeWF (ctx.plug xs)).wellFormed = true) :
    let out := redirectResults (ctx.plug ys) σ
    (diagnoseCompositeWF out).wellFormed = true ∧
    ((diagnoseCompositeWF (ctx.plug xs)).verdict = .accept → (diagnoseCompositeWF out).verdict = .accept) ∧
    (ctx.plug xs).ContextRefines out ∧ hostEffectsOK (ctx.plug xs) out false = true := by
  have ok := (wf.diagnose rule.defs site false (by simp) rule.dependencies rule.uses
    (links.trans stable) src (by simp)).1
  have l1 := (wellformedness_implies_L1_L3_L4_L5 _ (diagnoseCompositeWF_sound _ ok).1).1
  rw [boundary_inputs] at l1
  refine ⟨ok, (diagnosed_substitution rule wf site (links.trans stable) hooks).1,
    rule.redirect wf.forwarding (ctx.returnRows_eq wf.last) links (congrArg (·.formula) stable) fresh ?_,
    effects.redirect wf.forwarding (ctx.returnRows_eq wf.last) paths ports⟩
  rw [CompositeDef.captures, SSA.closed _ _ l1]
  exact List.nil_subset _

/-- The driver tests exactly the frame reads when considering a block deletion. -/
theorem Wiring.of_dead {n : IRNode} (dead : isDeadPureEligible n ctx.frameReads = true)
    (inputs : List ValueId) : ctx.Wiring [n] [] [] inputs := by
  apply of_reads
  intro v hv
  have unused := (Bool.and_eq_true_iff.mp dead).2
  have absent : v ∉ nodeAllResults n := by
    intro h
    simpa [hv] using List.all_eq_true.mp unused v h
  simp [nodesDirectResults, absent]

private theorem eraseMiddle (xs : List IRNode) (n t : IRNode) (ys : List IRNode)
    (h : checkNoMidBlockTerminators_L4 (xs ++ n :: t :: ys) = true) :
    checkNoMidBlockTerminators_L4 (xs ++ t :: ys) = true := by
  induction xs with
  | nil => exact (Bool.and_eq_true_iff.mp h).2
  | cons x xs ih =>
    cases xs <;> simp only [List.cons_append, List.nil_append, checkNoMidBlockTerminators_L4,
      Bool.and_eq_true] at h ⊢ <;> grind

/-- Evidence for bypassing a pure node, including the empty map for DCE.
    The same equations cover every reader, even repeated exports. -/
def canBypass (ctx : BlockContext) (n : IRNode) (σ : SSAMap) : Bool :=
  isPureRemovable n &&
    σ.all (fun (x,y) => coreForcesEq (nodesFormula [n]).core (valTVar x) (valTVar y)) &&
    decide (ctx.Wiring [n] [] σ (ctx.host.boundary.operands.flatMap Prod.snd)) &&
    decide (SSA.Paths σ [n]) && decide (SSA.Ports σ (ctx.plug [n]) (ctx.plug []))

/-- Bypassing a node with live results needs agreement on all their types
    and routes. Open boundaries must retain the same delegated bindings. -/
theorem bypass {n : IRNode} (ok : ctx.canBypass n σ = true)
    (kind : ctx.host.boundary.regionKind = ctx.host.body.kind)
    (edges : ctx.host.body.kind = .graphRegion → (ctx.focus [n]).forwarded = (ctx.focus []).forwarded)
    (links : (ctx.plug [n]).delegation = (ctx.plug []).delegation)
    (stable : (ctx.plug []).delegation = (redirectResults (ctx.plug []) σ).delegation)
    (src : (diagnoseCompositeWF (ctx.plug [n])).wellFormed = true) :
    let out := redirectResults (ctx.plug []) σ
    (diagnoseCompositeWF out).wellFormed = true ∧
    ((diagnoseCompositeWF (ctx.plug [n])).verdict = .accept → (diagnoseCompositeWF out).verdict = .accept) ∧
    (ctx.plug [n]).ContextRefines out ∧ hostEffectsOK (ctx.plug [n]) out false = true := by
  simp only [canBypass, isPureRemovable, Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none,
    List.all_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨pureNode, nt⟩, sym⟩, _⟩, typed⟩, wire⟩, paths⟩, ports⟩ := ok
  let f := SSA.linked σ (nodesFormula [])
  have formula : f = ⟨SSA.equalities σ, []⟩ := by
    cases σ <;> simp [f, SSA.linked, nodesFormula, Formula.empty, Formula.append, SSA.equalities]
  have rule : LocalRefines [n] [] f.support.tVars f.support.rVars [] σ := by
    refine ⟨?_, SameDefinitions.of_eq ?_, ?_, by simp⟩
    · intro ρ
      have eqs (hs : satCore ρ (nodesFormula [n]).core) : satCore ρ (SSA.equalities σ) := by
        intro c hc
        obtain ⟨⟨x,y⟩, hm, rfl⟩ := List.mem_map.mp hc
        exact coreForcesEq_sound ρ _ _ _ (typed (x,y) hm) hs
      refine ⟨ρ, rfl, fun o => ?_⟩
      change (_ → f.Accepts o ρ) ∧ (f.Rejects o ρ → _)
      rw [formula]
      exact ⟨fun h => ⟨eqs h.1, rfl⟩, fun h => .inl (fun hs =>
        Formula.accepts_not_rejects (Φ := ⟨SSA.equalities σ, []⟩) ⟨eqs hs, rfl⟩ h)⟩
    · simp [definitions, extractNodeSymbolDef?, sym]
    · simp [collectUnresolvedSymUsesNodes]
  obtain ⟨eff, spec⟩ := (isNodeEffectivelyPure_iff _).mp pureNode
  have effects : EffectRefines [n] [] := by
    constructor
    · simp only [effectiveEffectsNodes, eff]
      exact EffectSet.Refines.refl _
    · simp only [effectiveSpecNodes, spec]
      rfl
    · simp [NoNewAliases, collectEscapeEdgesNodes]
  have source := (diagnoseCompositeWF_sound _ src).1
  have cfg (hk : ctx.host.body.kind = .ssaCFG) :
      blockTerminator? (ctx.focus [n]) = blockTerminator? (ctx.focus []) ∧
      checkNoMidBlockTerminators_L4 (ctx.focus []).nodes = true := by
    obtain ⟨_, _, _, l4, _⟩ := wellformedness_implies_L1_L3_L4_L5 _ source
    rw [checkRegionTerminators_L4_deep, Bool.and_eq_true] at l4
    have top := l4.1
    rw [checkRegionTerminators_L4, show (ctx.plug [n]).boundary.regionKind = .ssaCFG from kind.trans hk,
      show (ctx.plug [n]).body.kind = .ssaCFG from hk] at top
    have h := List.all_eq_true.mp top (ctx.focus [n]) (by simp [plug, focus])
    cases hs : ctx.postNodes with
    | nil => simp [focus, hs, nt] at h
    | cons t ts =>
      constructor
      · simp [blockTerminator?, focus, hs, List.getLast?_append]
      · simpa [focus, hs] using eraseMiddle ctx.preNodes n t ts (by simpa [focus, hs] using (Bool.and_eq_true_iff.mp h).1)
  have wf : ctx.WellPlaced [n] [] σ := by
    refine ⟨?_, by rw [checkNodesSegments_L3_deep], by simp [checkNodesPlacement_deep],
      by rw [checkNodesTermChildren_L4], by rw [checkNodesSymbols_L5_deep], wire, ?_,
      fun hk => (cfg hk).1, fun hk => (cfg hk).2⟩
    · cases ctx.host.body.kind <;> simp [substValsNodes, checkNodesDominanceL1, checkNodesChildrenL1]
    · cases hk : ctx.host.body.kind with
      | graphRegion => exact edges hk
      | ssaCFG => rw [IRBlock.forwarded, IRBlock.forwarded, (cfg hk).1]
  apply redirected_substitution rule effects wf (by simp [nodeChecks, diagNodesStruct, nodesAllDefined]) links stable
    _ paths ports (by simp [resolved]) src
  change BoundaryContract.Hygienic ⟨f.support.tVars, f.support.rVars, f⟩ _ _ _
  rw [formula]
  have ints : (Formula.mk (SSA.equalities σ) []).support.iVars = [] := by
    simp [Formula.support, SSA.equalities, List.flatMap_map, Constraint.iVars]
  exact ⟨fun _ h _ => h, by simp [ints], fun _ h _ => h⟩

/-- DCE is substitution by the empty fragment. A graph region may have no
    terminator, so account for any change in its last node's forwarding. -/
theorem erase_dead {n : IRNode} (dead : isDeadPureEligible n ctx.frameReads = true)
    (kind : ctx.host.boundary.regionKind = ctx.host.body.kind)
    (edges : ctx.host.body.kind = .graphRegion → (ctx.focus [n]).forwarded = (ctx.focus []).forwarded)
    (ports : SSA.Ports [] (ctx.plug [n]) (ctx.plug []))
    (links : (ctx.plug [n]).delegation = (ctx.plug []).delegation)
    (src : (diagnoseCompositeWF (ctx.plug [n])).wellFormed = true) :
    (diagnoseCompositeWF (ctx.plug [])).wellFormed = true ∧
    ((diagnoseCompositeWF (ctx.plug [n])).verdict = .accept →
      (diagnoseCompositeWF (ctx.plug [])).verdict = .accept) ∧
    (ctx.plug [n]).ContextRefines (ctx.plug []) ∧ hostEffectsOK (ctx.plug [n]) (ctx.plug []) false = true := by
  have ok : ctx.canBypass n [] = true := by
    have wire := Wiring.of_dead dead (ctx.host.boundary.operands.flatMap Prod.snd)
    have removable := (Bool.and_eq_true_iff.mp dead).1
    simp [canBypass, removable, wire, SSA.Paths, ports]
  have done := bypass (ctx := ctx) (σ := []) (n := n) ok kind edges links rfl src
  simpa only [redirectResults, List.isEmpty_nil, ↓reduceIte] using done

end BlockContext
end Essence
