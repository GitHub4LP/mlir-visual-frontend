module

public import Essence.Morphism.Renaming
public import Essence.Morphism.Exit
import all Essence.Morphism.Rewrite
import all Essence.Morphism.Exit
import Essence.MetaTheory.Flow

/-! A multi-block splice keeps the old edges and routes every return to the
    same continuation. Its arguments are the original call results. -/

public section

namespace Essence.Inline

private def branchNode (schema : OpSchema) (id dst : String) (vs : List ValueId) : IRNode :=
  { id, schema, operandVals := [vs], successors := [(dst, { values := vs })] }

private def branchTo (schema : OpSchema) (id dst : String) (vs : List ValueId) : Except Failure IRNode := do
  let t := branchNode schema id dst vs
  if schema.mechanisms.placement.returnLike then
    throw (.reject, s!"return-like branch to {dst}")
  checkTransfer t
  return t

private def route (br : OpSchema) (join : BlockId) (arity : Nat) (b : IRBlock) : Except Failure IRBlock := do
  let some t := b.nodes.getLast? | throw (.reject, s!"empty block {b.id}")
  if !t.successors.isEmpty then return b
  else if !t.schema.mechanisms.placement.returnLike then
    throw (.unknown, s!"unsupported exit in {b.id}")
  else if (nodeAllOperands t).length != arity || !(nodeAllResults t).isEmpty then
    throw (.reject, s!"invalid return in {b.id}")
  else
    checkTransfer t
    let exit ← branchTo br t.id join (nodeAllOperands t)
    return { b with nodes := b.nodes.dropLast ++ [exit] }

/-- Entry arguments were substituted at the call site. -/
def splitCFG (br : OpSchema) (tag : String) (body : IRRegion)
    (results : List ValueId) : Except Failure IRRegion := do
  let entry :: rest := body.blocks | throw (.reject, "empty CFG")
  let join := tag ++ "_join"
  let start : IRBlock := { id := tag, nodes := [← branchTo br (tag ++ "_enter") entry.id []] }
  let blocks ← ({ entry with args := [] } :: rest).mapM (route br join results.length)
  return { body with blocks := start :: blocks ++ [{ id := join, args := results }] }

variable {br : OpSchema} {join : BlockId} {arity : Nat} {b c : IRBlock}

private theorem branch_ok {id dst vs t} (h : branchTo br id dst vs = .ok t) :
    t = branchNode br id dst vs ∧
    t.schema.mechanisms.placement.returnLike = false := by
  unfold branchTo at h
  dsimp only at h
  split at h <;> try contradiction
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h <;> try contradiction
  cases h
  exact ⟨rfl, by simpa [branchNode] using ‹¬br.mechanisms.placement.returnLike = true›⟩

private def toJoin (br : OpSchema) (join : BlockId) (t : IRNode) :=
  branchNode br t.id join (nodeAllOperands t)

private theorem noEdges (t : IRNode) (localNode : t.regions = []) (empty : nodeAllResults t = []) :
    collectEscapeEdgesNodes [t] = [] := by
  have none : instantiateAliases t = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    rintro ⟨x, y⟩ h
    have mem := instantiateAliases_result h
    simp [empty] at mem
  have noTargets : t.regionOrigins = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    rintro ⟨x, y⟩ h
    have mem := t.schema.mechanisms.flow.routing.destination t.transferTable h
    change t.resultVals.flatten = [] at empty
    simp [IRNode.transferTable, TransferTable.ofBindings, empty, localNode] at mem
  simp [collectEscapeEdgesNodes, localNode, none, noTargets, collectEscapeEdgesRegions]

private theorem route_ok (h : route br join arity b = .ok c) :
    c.nodes = (partitionBlock b.nodes).1 ++ (partitionBlock b.nodes).2.map (toJoin br join) ∧
    collectEscapeEdgesNodes c.nodes = collectEscapeEdgesNodes b.nodes ∧
    c.id = b.id ∧ c.args = b.args ∧
    c.forwarded = b.forwarded ++ b.returned?.toList.map (fun vs => (join, { values := vs })) ∧
    (∀ vs ∈ b.returned?, vs.length = arity) ∧ c.returned? = none := by
  unfold route at h
  split at h <;> try contradiction
  rename_i t last
  split at h
  · rename_i succ
    cases h
    simp [partitionBlock, IRBlock.returned?, blockTerminator?, last, guard, show t.successors ≠ [] by simpa using succ]
    intro vs eq; contradiction
  rename_i succ
  have nil : t.successors = [] := by simpa using succ
  split at h <;> try contradiction
  rename_i ret
  split at h <;> try contradiction
  rename_i shape
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h <;> try contradiction
  rename_i u transfer
  split at h <;> try contradiction
  rename_i exit hx
  cases h
  have yes : t.schema.mechanisms.placement.returnLike = true := by simpa using ret
  have empty : nodeAllResults t = [] := by simp at shape; exact shape.2
  cases u
  have gone := noEdges t (checkTransfer_sound transfer).2.2.1 empty
  have added : collectEscapeEdgesNodes [exit] = [] := by
    rw [(branch_ok hx).1]; exact noEdges _ rfl rfl
  have same : collectEscapeEdgesNodes (b.nodes.dropLast ++ [exit]) = collectEscapeEdgesNodes b.nodes := by
    obtain ⟨ns, eq⟩ := List.getLast?_eq_some_iff.mp last
    simp [eq, BlockContext.escapeNodes_append, gone, added]
  refine ⟨?_, same, ?_⟩ <;>
    simp [IRBlock.forwarded, IRBlock.returned?, blockTerminator?, last, (branch_ok hx).1, nil,
      partitionBlock, toJoin, branchNode, yes, nodeAllOperands, guard] at shape ⊢
  exact shape.1

def CFG.ports (bs : List IRBlock) := bs.map fun b => (b.id, b.args)
def CFG.wires (bs : List IRBlock) := bs.flatMap IRBlock.forwarded

open CFG

private theorem routes {bs cs} (h : List.mapM (route br join arity) bs = .ok cs) :
    collectEscapeEdgesBlocks cs = collectEscapeEdgesBlocks bs ∧
    cs.filterMap IRBlock.returned? = [] ∧ ports cs = ports bs ∧
    (∀ row ∈ bs.filterMap IRBlock.returned?, row.length = arity) ∧
    ∀ e, e ∈ wires cs ↔ e ∈ wires bs ∨ ∃ row ∈ bs.filterMap IRBlock.returned?, e = (join, { values := row }) := by
  induction bs generalizing cs with
  | nil => cases h; simp [ports, wires]
  | cons b bs ih =>
    rw [List.mapM_cons] at h
    simp only [bind, Except.bind, pure, Except.pure] at h
    split at h <;> try contradiction
    rename_i c hc
    split at h <;> try contradiction
    rename_i tail ht
    cases h
    obtain ⟨_, same, id, args, fwd, len, closed⟩ := route_ok hc
    obtain ⟨tailEq, empty, ps, lens, edges⟩ := ih ht
    constructor
    · cases b; cases c; simp only [collectEscapeEdgesBlocks, same, tailEq]
    simp only [ports, List.map_cons, id, args] at ps ⊢
    simp only [wires, List.flatMap_cons, List.mem_append, fwd] at edges ⊢
    cases ret : b.returned? <;> simp [ret, ps, edges, closed, empty] at len ⊢ <;> grind

variable {tag : String} {r out : IRRegion} {results : List ValueId}

private theorem shape {entry rest} (bs : r.blocks = entry :: rest)
    (ok : splitCFG br tag r results = .ok out) :
    (∃ enter mid, out.blocks = ⟨tag, [], [enter]⟩ :: mid ++ [⟨tag ++ "_join", results, []⟩] ∧
      enter.schema.mechanisms.placement.returnLike = false ∧ mid.filterMap IRBlock.returned? = []) ∧
    collectEscapeEdgesBlocks out.blocks = collectEscapeEdgesBlocks r.blocks ∧
    ports out.blocks = (tag, []) :: (entry.id, []) :: ports rest ++ [(tag ++ "_join", results)] ∧
    (∀ row ∈ r.blocks.filterMap IRBlock.returned?, row.length = results.length) ∧
    ∀ e, e ∈ wires out.blocks ↔ e = (entry.id, {}) ∨ e ∈ wires r.blocks ∨
      ∃ row ∈ r.blocks.filterMap IRBlock.returned?, e = (tag ++ "_join", { values := row }) := by
  simp only [splitCFG, bs, bind, Except.bind, pure, Except.pure] at ok
  split at ok <;> try contradiction
  rename_i enter he
  split at ok <;> try contradiction
  rename_i cs hcs
  cases ok
  obtain ⟨same, closed, p, len, edges⟩ := routes hcs
  have args : ports cs = (entry.id, []) :: ports rest := p
  have start : (IRBlock.mk tag [] [enter]).forwarded = [(entry.id, {})] := by
    simp [IRBlock.forwarded, blockTerminator?, (branch_ok he).1, branchNode]
  have last : (IRBlock.mk (tag ++ "_join") results []).forwarded = [] := rfl
  refine ⟨⟨enter, cs, rfl, (branch_ok he).2, closed⟩, ?_, ?_, by rw [bs]; exact len, ?_⟩
  · have startEq : collectEscapeEdgesNodes [enter] = [] := by
      rw [(branch_ok he).1]; exact noEdges _ rfl rfl
    rw [bs]
    cases entry
    simp only [List.cons_append, collectEscapeEdgesBlocks, startEq, BlockContext.escapeBlocks_append,
      same, List.nil_append, collectEscapeEdgesNodes, List.append_nil]
  · simp only [ports, List.map_append, List.map_cons, List.map_nil] at args ⊢
    rw [args]
  · intro edge
    have e : edge ∈ wires cs ↔ edge ∈ wires r.blocks ∨
        ∃ row ∈ r.blocks.filterMap IRBlock.returned?, edge = (tag ++ "_join", { values := row }) := by
      rw [bs]; exact edges edge
    simp [wires, start, last] at e ⊢
    rw [e]

/-- Replacing resultless, regionless returns with branches preserves every
    node edge. Only the CFG contributes additional edges. -/
theorem splitCFG_blocks (ok : splitCFG br tag r results = .ok out) :
    collectEscapeEdgesBlocks out.blocks = collectEscapeEdgesBlocks r.blocks := by
  cases bs : r.blocks with
  | nil => simp [splitCFG, bs] at ok
  | cons _ _ => rw [← bs]; exact (shape bs ok).2.1

theorem CFG.edges {project : SuccessorFlow → List ValueId → List α} (r : IRRegion) (e : α) :
    e ∈ successorFacts r project ↔ ∃ dst vs, (dst, vs) ∈ wires r.blocks ∧
      e ∈ project vs (((ports r.blocks).lookup dst).getD []) := by
  have eq (bs : List IRBlock) (dst : String) : (ports bs).lookup dst =
      (bs.find? (·.id == dst)).map (·.args) := by
    induction bs with
    | nil => rfl
    | cons b bs ih =>
      simp only [ports, List.map_cons, List.lookup_cons, List.find?_cons] at ih ⊢
      split <;> split <;> simp_all <;> grind
  simp only [eq, successorFacts, wires, List.mem_flatMap, Prod.exists]
  grind

/-- Splitting contributes precisely the positional edges of the continuation.
    The new entry has no arguments. No original branch may reenter it. -/
private theorem splitCFG_edges (project : SuccessorFlow → List ValueId → List α)
    (empty : ∀ args, project {} args = []) {entry rest} (bs : r.blocks = entry :: rest)
    (fresh : ∀ b ∈ r.blocks, b.id ≠ tag ++ "_join")
    (targets : ∀ dst vs, (dst, vs) ∈ wires r.blocks →
      dst ≠ tag ∧ dst ≠ tag ++ "_join" ∧ dst ≠ entry.id)
    (ok : splitCFG br tag r results = .ok out) :
    (∀ row ∈ r.blocks.filterMap IRBlock.returned?, row.length = results.length) ∧
    ∀ e, e ∈ successorFacts out project ↔ e ∈ successorFacts r project ∨
      ∃ row ∈ r.blocks.filterMap IRBlock.returned?, e ∈ project { values := row } results := by
  obtain ⟨_, _, layout, len, routes⟩ := shape bs ok
  have absent : (ports r.blocks).lookup (tag ++ "_join") = none := by
    simp [List.lookup_eq_none_iff, ports]
    exact fun b h => (fresh b h).symm
  have join : (ports out.blocks).lookup (tag ++ "_join") = some results := by
    rw [bs] at absent
    change ((entry.id, entry.args) :: ports rest).lookup _ = none at absent
    rw [List.lookup_cons] at absent
    split at absent <;> try contradiction
    rename_i ne
    rw [layout]
    have new : ((tag ++ "_join") == tag) = false := by simp
    simp [List.lookup_cons, new, ne, List.lookup_append, absent]
  have old (dst vs) (he : (dst, vs) ∈ wires r.blocks) :
      (ports out.blocks).lookup dst = (ports r.blocks).lookup dst := by
    obtain ⟨a, b, c⟩ := targets _ _ he
    rw [layout, bs]
    change _ = ((entry.id, entry.args) :: ports rest).lookup dst
    simp [List.lookup_cons, List.lookup_append, beq_eq_false_iff_ne.mpr a,
      beq_eq_false_iff_ne.mpr b, beq_eq_false_iff_ne.mpr c]
  refine ⟨len, fun e => ?_⟩
  rw [edges, edges]
  constructor
  · rintro ⟨dst, vs, he, mem⟩
    rcases (routes _).mp he with eq | h | ⟨row, hr, eq⟩
    · cases eq; simp [empty] at mem
    · rw [old _ _ h] at mem; exact .inl ⟨_, _, h, mem⟩
    · cases eq; rw [join] at mem; exact .inr ⟨_, hr, mem⟩
  · rintro (⟨dst, vs, h, mem⟩ | ⟨row, hr, mem⟩)
    · exact ⟨dst, vs, (routes _).mpr (.inr (.inl h)), by rwa [old _ _ h]⟩
    · exact ⟨_, _, (routes _).mpr (.inr (.inr ⟨row, hr, rfl⟩)), by rw [join]; exact mem⟩

variable (m : SSAMap) (p : String)

private def renamedBlock (b : IRBlock) : IRBlock :=
  ⟨p ++ "_" ++ b.id, b.args.map (mapHygienicVal m p), remapNodesHygienic m p b.nodes⟩

private theorem renamedBlocks (r : IRRegion) : (remapRegionHygienic m p r).blocks =
    r.blocks.map (renamedBlock m p) := by
  rw [remapRegionHygienic]
  dsimp only
  induction r.blocks with
  | nil => simp [remapBlocksHygienic]
  | cons b bs ih => cases b; simp [remapBlocksHygienic, renamedBlock, ih]

private theorem renamedTransfers (b : IRBlock) :
    (renamedBlock m p b).forwarded = b.forwarded.map (Prod.map (p ++ "_" ++ ·) (·.map (mapHygienicVal m p))) ∧
    (renamedBlock m p b).returned? = b.returned?.map (List.map (mapHygienicVal m p)) := by
  simp only [IRBlock.forwarded, IRBlock.returned?, blockTerminator?, renamedBlock, renamedNodes, List.getLast?_map]
  cases b.nodes.getLast? with
  | none => exact ⟨rfl, rfl⟩
  | some t =>
    constructor
    · simp only [Option.map_some, rename, List.zipIdx_map, List.map_map, Function.comp_def]
      apply List.map_congr_left
      intro e _
      simp [Prod.map, SuccessorFlow.map, SuccessorArgs.map] <;> split <;> simp
    cases a : t.schema.mechanisms.placement.returnLike <;> cases b : t.successors <;>
      simp [rename, guard, a, b, List.map_flatten] <;> rfl

private theorem renamedRetained (r : IRRegion) :
    retainedNodes (remapRegionHygienic m p r).blocks = remapNodesHygienic m p (retainedNodes r.blocks) := by
  simp only [retainedNodes, renamedBlocks, List.flatMap_map, renamedBlock, renamedNodes,
    List.map_flatMap]
  congr 1
  funext b
  simp only [partitionBlock, List.getLast?_map]
  cases b.nodes.getLast? <;> simp [rename, List.isEmpty_map] <;> split <;> simp

private theorem renamedRows (r : IRRegion) :
    (remapRegionHygienic m p r).blocks.filterMap IRBlock.returned? =
      (r.blocks.filterMap IRBlock.returned?).map (List.map (mapHygienicVal m p)) := by
  simp [renamedBlocks, List.filterMap_map, List.map_filterMap, Function.comp_def, (renamedTransfers m p _).2]

theorem renamedYields (r : IRRegion) :
    (remapRegionHygienic m p r).yields = r.yields.map (List.map (mapHygienicVal m p)) := by
  simp only [IRRegion.yields, renamedBlocks, List.filterMap_map, List.map_filterMap]
  congr 1
  funext b
  simp only [Function.comp_apply, blockTerminator?, renamedBlock, renamedNodes, List.getLast?_map]
  cases b.nodes.getLast? with
  | none => rfl
  | some t =>
    cases h : t.schema.mechanisms.flow.isRegionBranchTerminator <;>
      simp [rename, guard, h, List.map_flatten] <;> rfl

theorem renamedFlowBindings (r : IRRegion) :
    (remapRegionHygienic m p r).flowBindings =
      (r.flowBindings.1.map (List.map (mapHygienicVal m p)),
        r.flowBindings.2.map (List.map (mapHygienicVal m p))) := by
  simp only [IRRegion.flowBindings, renamedBlocks, renamedYields, List.head?_map,
    Option.map_map, Function.comp_def, renamedBlock]

private theorem renamedFacts (r : IRRegion) (project : SuccessorFlow → List ValueId → List α)
    (push : α → α) (law : ∀ (s : SuccessorFlow) (args : List ValueId),
      project (s.map (mapHygienicVal m p)) (args.map (mapHygienicVal m p)) = (project s args).map push) :
    successorFacts (remapRegionHygienic m p r) project = (successorFacts r project).map push := by
  simp only [successorFacts, renamedBlocks, List.flatMap_map, List.map_flatMap,
    (renamedTransfers m p _).1, List.find?_map, Option.map_map, Function.comp_def, Prod.map]
  congr 1
  funext b
  congr 1
  funext e
  have eq (x : IRBlock) : ((renamedBlock m p x).id == p ++ "_" ++ e.1) = (x.id == e.1) := by
    apply Bool.eq_iff_iff.mpr; simp [renamedBlock]
  simp only [eq]
  cases r.blocks.find? (·.id == e.1) with
  | none => simpa using law e.2 []
  | some t => exact law e.2 t.args

theorem renamedEdges {use : EdgeUse} (r : IRRegion) :
    successorEdges (remapRegionHygienic m p r) use = (successorEdges r use).map
      (Prod.map (mapHygienicVal m p) (mapHygienicVal m p)) :=
  renamedFacts m p r (·.pairs use) _ fun s args => s.pairs_map use args _ _

private theorem distinct (tag b : String) :
    (tag ++ "_body" ++ "_" ++ b) ≠ tag ∧ (tag ++ "_body" ++ "_" ++ b) ≠ tag ++ "_join" := by
  simp only [String.append_assoc, ne_eq, String.append_right_inj]
  constructor
  · intro h
    have len := congrArg String.length h
    simp only [String.length_append] at len
    have k : "_body".length = 5 := by decide
    omega
  · intro h
    have eq := congrArg String.toList h
    simp only [String.toList_append] at eq
    change ('_' :: 'b' :: _) = ('_' :: 'j' :: _) at eq
    simp at eq

variable {m} {n : IRNode} {d : CompositeDef} {ρ η : Env}

theorem entry_not_target {first rest} (bs : r.blocks = first :: rest)
    (entry : entryBlockHasNoPreds r = true) (hb : b ∈ r.blocks) : first.id ∉ blockSuccIds b := by
  have nil : blockPreds r first.id = [] := by simpa [entryBlockHasNoPreds, bs] using entry
  intro bad
  have : b.id ∈ blockPreds r first.id := List.mem_map.mpr ⟨b, List.mem_filter.mpr ⟨hb, by simpa using bad⟩, rfl⟩
  simp [nil] at this

private theorem splitFacts (project : SuccessorFlow → List ValueId → List α)
    (empty : ∀ args, project {} args = []) (push : α → α)
    (law : ∀ (s : SuccessorFlow) (args : List ValueId),
      let f := mapHygienicVal m (tag ++ "_body")
      project (s.map f) (args.map f) = (project s args).map push)
    (kind : r.kind = .ssaCFG) (many : r.blocks.length > 1) (entry : entryBlockHasNoPreds r = true)
    (ok : splitCFG br tag (remapRegionHygienic m (tag ++ "_body") r) results = .ok out) :
    let f := mapHygienicVal m (tag ++ "_body")
    (∀ row ∈ r.returnRows, row.length = results.length) ∧
    ∀ e, e ∈ successorFacts out project ↔ e ∈ (successorFacts r project).map push ∨
      ∃ row ∈ r.returnRows, e ∈ project { values := row.map f } results := by
  let p := tag ++ "_body"
  let body := remapRegionHygienic m p r
  obtain ⟨first, rest, bs⟩ := List.exists_cons_of_ne_nil (show r.blocks ≠ [] by
    intro h; simp [h] at many)
  have start : body.blocks = renamedBlock m p first :: rest.map (renamedBlock m p) := by
    unfold body; rw [renamedBlocks, bs, List.map_cons]
  have fresh : ∀ b ∈ body.blocks, b.id ≠ tag ++ "_join" := by
    unfold body
    rw [renamedBlocks, List.forall_mem_map]
    exact fun b _ => (distinct tag b.id).2
  have targets : ∀ dst vs, (dst, vs) ∈ wires body.blocks →
      dst ≠ tag ∧ dst ≠ tag ++ "_join" ∧ dst ≠ (renamedBlock m p first).id := by
    intro dst vs h
    simp only [wires, body, renamedBlocks, List.flatMap_map, List.mem_flatMap, (renamedTransfers m p _).1,
      List.mem_map] at h
    obtain ⟨b, hb, ⟨id, args⟩, he, eq⟩ := h
    cases eq
    refine ⟨(distinct tag id).1, (distinct tag id).2, ?_⟩
    have no := entry_not_target bs entry hb
    have succ : blockSuccIds b = b.forwarded.map Prod.fst := blockSuccIds_forwarded b
    intro h
    have eq : id = first.id := (String.append_right_inj _).mp h
    exact no (by rw [succ]; exact List.mem_map.mpr ⟨_, he, eq⟩)
  obtain ⟨lengths, eq⟩ := splitCFG_edges project empty start fresh targets ok
  simp only [body, renamedRows, List.forall_mem_map, List.length_map] at lengths
  simp only [body, renamedFacts m p r project push law, renamedRows] at eq
  have rows : r.returnRows = r.blocks.filterMap IRBlock.returned? := by simp [IRRegion.returnRows, kind]
  rw [rows]
  refine ⟨lengths, fun e => ?_⟩
  rw [eq]
  simp only [List.mem_map]
  grind

/-- Only the new continuation links are added to either edge relation. -/
theorem splitCFG_connections (use : EdgeUse) (kind : r.kind = .ssaCFG) (many : r.blocks.length > 1)
    (entry : entryBlockHasNoPreds r = true)
    (ok : splitCFG br tag (remapRegionHygienic m (tag ++ "_body") r) results = .ok out) :
    let f := mapHygienicVal m (tag ++ "_body")
    (∀ row ∈ r.returnRows, row.length = results.length) ∧
    ∀ e, e ∈ successorEdges out use ↔ e ∈ (successorEdges r use).map (Prod.map f f) ∨
      ∃ row ∈ r.returnRows, e ∈ results.zip (row.map f) := by
  let f := mapHygienicVal m (tag ++ "_body")
  have explicit (vs args) : (SuccessorFlow.mk { values := vs } [] "").pairs use args = args.zip vs := by
    cases use <;> simp [SuccessorFlow.pairs, List.product]
  simpa only [successorEdges, explicit] using splitFacts (fun s => s.pairs use)
    (fun args => by simp [explicit]) (Prod.map f f) (fun s args => s.pairs_map use args f f) kind many entry ok

def checksHold (strict : Bool) (o : ExtOracle) (ρ : Env) (r : IRRegion) :=
  ∀ c ∈ successorFacts r SuccessorFlow.checks, Holds strict o ρ ⟨[], [c.pred]⟩

theorem holdsForwarding (strict : Bool) (o : ExtOracle) (ρ : Env) (r : IRRegion) :
    Holds strict o ρ r.forwardingFormula ↔ satCore ρ r.forwardingFormula.core ∧ checksHold strict o ρ r := by
  have hooks (cs : List SuccessorCheck) : Holds strict o ρ ⟨[], cs.map SuccessorCheck.pred⟩ ↔
      ∀ c ∈ cs, Holds strict o ρ ⟨[], [c.pred]⟩ := by
    induction cs with
    | nil => cases strict <;> simp [Holds, Formula.Accepts, Formula.Rejects, satCore, evalOpaques]
    | cons c cs ih =>
      change Holds strict o ρ ((Formula.mk [] [c.pred]).append ⟨[], cs.map SuccessorCheck.pred⟩) ↔ _
      simp [Holds.append, ih]
  unfold checksHold
  rw [← hooks]
  cases strict <;> simp [Holds, Formula.Accepts, Formula.Rejects, IRRegion.forwardingFormula, satCore]

theorem splitCFG_checks (kind : r.kind = .ssaCFG) (many : r.blocks.length > 1)
    (entry : entryBlockHasNoPreds r = true)
    (ok : splitCFG br tag (remapRegionHygienic m (tag ++ "_body") r) results = .ok out)
    (vals : ∀ v, ρ.tVal (valTVar (mapHygienicVal m (tag ++ "_body") v)) = η.tVal (valTVar v))
    (strict : Bool) (o : ExtOracle) : checksHold strict o ρ out ↔ checksHold strict o η r := by
  let f := mapHygienicVal m (tag ++ "_body")
  have mem := (splitFacts SuccessorFlow.checks (fun _ => rfl) (·.map f f)
    (fun s args => s.checks_map args f f) kind many entry ok).2
  have none (vs) : (SuccessorFlow.mk { values := vs } [] "").checks results = [] := rfl
  have same (c : SuccessorCheck) :
      Holds strict o ρ ⟨[], [(c.map f f).pred]⟩ ↔ Holds strict o η ⟨[], [c.pred]⟩ := by
    cases strict <;> simp [Holds, Formula.Accepts, Formula.Rejects, evalOpaques,
      SuccessorCheck.pred, SuccessorCheck.map, OpaquePred.eval, Function.comp_def, f, vals, satCore]
  simp only [checksHold, mem, none, List.not_mem_nil, and_false, exists_false, or_false,
    List.forall_mem_map, same]

theorem splitCFG_arguments (ok : splitCFG br tag (remapRegionHygienic m (tag ++ "_body") r)
    results = .ok out) :
    out.continuationArgs =
      r.continuationArgs.map (mapHygienicVal m (tag ++ "_body")) ++ results := by
  have args (a : IRRegion) : a.continuationArgs = (ports a.blocks).tail.flatMap Prod.snd := by
    simp [IRRegion.continuationArgs, ports, ← List.map_tail, List.flatMap_map]
  cases h : r.blocks with
  | nil => simp [splitCFG, renamedBlocks, h] at ok
  | cons x xs =>
    let f := renamedBlock m (tag ++ "_body")
    have has : (remapRegionHygienic m (tag ++ "_body") r).blocks = f x :: xs.map f := by
      rw [renamedBlocks, h]; rfl
    rw [args, (shape has ok).2.2.1]
    simp [IRRegion.continuationArgs, ports, h, f, renamedBlock, List.flatMap_map,
      List.map_flatMap, Function.comp_def]

/-- Keep the continuation types independent of the source result bindings.
    In reverse, the representative exit recovers those bindings. -/
theorem splitCFG_types (kind : d.body.kind = .ssaCFG) (many : d.body.blocks.length > 1)
    (entry : entryBlockHasNoPreds d.body = true)
    (ok : splitCFG br tag (remapRegionHygienic m (tag ++ "_body") d.body) (nodeAllResults n) = .ok out)
    (vals : ∀ v, ρ.tVal (valTVar (mapHygienicVal m (tag ++ "_body") v)) = η.tVal (valTVar v)) :
    satCore ρ out.forwardingFormula.core ↔ satCore η d.body.forwardingFormula.core ∧
      Transferable ((nodeAllResults n).map (ρ.tVal ∘ valTVar)) ∧
      ∀ row ∈ d.body.returnRows, row.map (η.tVal ∘ valTVar) = (nodeAllResults n).map (ρ.tVal ∘ valTVar) := by
  let f := mapHygienicVal m (tag ++ "_body")
  obtain ⟨sizes, eq⟩ := splitCFG_connections .equality kind many entry ok
  have original (e : ValueId × ValueId) :
      satConstraint ρ (forwardingEq (Prod.map f f e)) ↔ satConstraint η (forwardingEq e) := by
    simp only [satConstraint, forwardingEq, Prod.map, f, vals]
  have exits (row) (h : row ∈ d.body.returnRows) :
      satCore ρ (((nodeAllResults n).zip (row.map f)).map forwardingEq) ↔
        row.map (η.tVal ∘ valTVar) = (nodeAllResults n).map (ρ.tVal ∘ valTVar) := by
    have len : (nodeAllResults n).length = (row.map f).length := by rw [List.length_map, sizes _ h]
    simpa only [len, true_and, List.map_map, Function.comp_def, vals, f] using
      forwardingEq_iff ρ (nodeAllResults n) (row.map f)
  have equations :
      satCore ρ ((successorEdges out .equality).map forwardingEq) ↔
        satCore η ((successorEdges d.body .equality).map forwardingEq) ∧
        ∀ row ∈ d.body.returnRows, row.map (η.tVal ∘ valTVar) = (nodeAllResults n).map (ρ.tVal ∘ valTVar) := by
    simp only [satCore, List.forall_mem_map]
    constructor
    · intro h
      refine ⟨fun e he => (original e).mp (h _ ((eq _).mpr (.inl (List.mem_map.mpr ⟨e, he, rfl⟩)))), ?_⟩
      intro row hr
      apply (exits row hr).mp
      rw [satCore, List.forall_mem_map]
      exact fun e he => h e ((eq _).mpr (.inr ⟨row, hr, he⟩))
    · rintro ⟨old, ret⟩ e he
      rcases (eq e).mp he with prev | ⟨row, hr, edge⟩
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp prev
        exact (original u).mpr (old _ hu)
      · exact (exits row hr).mpr (ret row hr) _ (List.mem_map.mpr ⟨_, edge, rfl⟩)
  have transport : (out.continuationArgs.map (ρ.tVal ∘ valTVar)) =
      d.body.continuationArgs.map (η.tVal ∘ valTVar) ++ (nodeAllResults n).map (ρ.tVal ∘ valTVar) := by
    simp only [splitCFG_arguments ok, List.map_append, List.map_map, Function.comp_def, vals]
  have append (xs ys) : Transferable (xs ++ ys) ↔ Transferable xs ∧ Transferable ys := by
    simp only [Transferable, List.forall_mem_append]
  simp only [IRRegion.forwardingFormula, satCore_append, permitsTransfer_iff, equations, transport, append]
  grind

#print axioms splitCFG_arguments

/-- At a bound call, the forwarding core of the physical splice is
    equivalent to the definition's CFG and return equations together.
    Other constraints of the inserted branches are separate obligations. -/
theorem splitCFG_forwarding (kind : d.body.kind = .ssaCFG) (many : d.body.blocks.length > 1)
    (entry : entryBlockHasNoPreds d.body = true)
    (ok : splitCFG br tag (remapRegionHygienic m (tag ++ "_body") d.body) (nodeAllResults n) = .ok out)
    (bound : n.BoundTo d ρ η)
    (vals : ∀ v, ρ.tVal (valTVar (mapHygienicVal m (tag ++ "_body") v)) = η.tVal (valTVar v)) :
    satCore ρ out.forwardingFormula.core ↔ satCore η d.body.forwardingFormula.core ∧
      Transferable ((d.boundary.results.flatMap Prod.snd).map (η.tVal ∘ valTVar)) ∧
      satCore η (returnBindings (d.boundary.results.flatMap Prod.snd) d.body.returnRows) := by
  have types : (nodeAllResults n).map (ρ.tVal ∘ valTVar) =
      (d.boundary.results.flatMap Prod.snd).map (η.tVal ∘ valTVar) := by
    rw [nodeAllResults, List.flatMap_def, List.map_flatten, List.map_flatten, List.map_map]
    exact congrArg List.flatten bound.2.2
  rw [splitCFG_types kind many entry ok vals, returnBindings_iff, types]

/-- The new obligations include the empty entry jump and one branch for
    each removed return, with its actual renamed operands. -/
def insertedBranches (br : OpSchema) (tag : String) (r : IRRegion) : List IRNode :=
  match r.blocks with
  | [] => []
  | entry :: _ => branchNode br (tag ++ "_enter") entry.id [] ::
      (partitionExits r.blocks).2.map (toJoin br (tag ++ "_join"))

private theorem routes_nodes {bs cs} (ok : List.mapM (route br join arity) bs = .ok cs)
    (strict : Bool) (o : ExtOracle) (ρ : Env) :
    Holds strict o ρ (blocksFormula cs) ↔ Holds strict o ρ (nodesFormula (retainedNodes bs)) ∧
      Holds strict o ρ (nodesFormula ((partitionExits bs).2.map (toJoin br join))) := by
  induction bs generalizing cs with
  | nil => cases ok; simp [partitionExits, retainedNodes, blocksFormula, nodesFormula]
  | cons b bs ih =>
    rw [List.mapM_cons] at ok
    simp only [bind, Except.bind, pure, Except.pure] at ok
    split at ok <;> try contradiction
    rename_i c hc
    split at ok <;> try contradiction
    rename_i tail ht
    cases ok
    have front := (route_ok hc).1
    have rest := ih ht
    cases c
    simp only [blocksFormula, partitionExits, retainedNodes, List.flatMap_cons, List.map_append,
      BlockContext.nodes_append, Holds.append] at rest ⊢
    dsimp only at front
    rw [front, BlockContext.nodes_append, Holds.append]
    exact (and_congr Iff.rfl rest).trans and_and_and_comm

theorem splitCFG_nodes {p : String} (ok : splitCFG br tag (remapRegionHygienic m p r) results = .ok out)
    (strict : Bool) (o : ExtOracle) (ρ : Env) :
    Holds strict o ρ (blocksFormula out.blocks) ↔
      Holds strict o ρ (nodesFormula (remapNodesHygienic m p (retainedNodes r.blocks))) ∧
      Holds strict o ρ (nodesFormula (insertedBranches br tag (remapRegionHygienic m p r))) := by
  rw [← renamedRetained]
  generalize remapRegionHygienic m p r = body at ok ⊢
  unfold splitCFG at ok
  split at ok <;> try contradiction
  rename_i entry rest bs
  simp only [bind, Except.bind, pure, Except.pure] at ok
  split at ok <;> try contradiction
  rename_i enter he
  split at ok <;> try contradiction
  rename_i cs hcs
  cases ok
  have routed := routes_nodes hcs strict o ρ
  have empty : Holds strict o ρ Formula.empty := by
    cases strict <;> simp [Holds, Formula.Accepts, Formula.Rejects, Formula.empty, satCore, evalOpaques]
  simp only [insertedBranches, bs, List.cons_append, blocksFormula, BlockContext.blocks_append,
    show nodesFormula [] = Formula.empty by rw [nodesFormula], Holds.append, empty, and_true, routed, (branch_ok he).1]
  have cons (x : IRNode) (xs : List IRNode) : nodesFormula (x :: xs) =
      (nodesFormula [x]).append (nodesFormula xs) := BlockContext.nodes_append [x] xs []
  rw [cons _ (List.map _ _), Holds.append]
  exact and_left_comm

/-- Append a nonempty expansion at the current cursor. Only completed blocks
    are emitted. Remaining caller nodes go into the last block of the piece. -/
def insertPiece (done : Array IRBlock) (cur : IRBlock) (piece : IRRegion) :
    Except Failure (Array IRBlock × IRBlock) :=
  match piece.blocks with
  | [] => .error (.reject, "empty inline body")
  | first :: rest => .ok (rest.foldl (fun s b => (s.1.push s.2, b))
      (done, {cur with nodes := cur.nodes ++ first.nodes}))

/-- A renamed split has a branch at its start, no surviving returns and no
    edges back to the placeholder that will merge into the caller. -/
theorem splitCFG_layout (cut : splitCFG br tag (remapRegionHygienic m (tag ++ "_body") r)
    results = .ok out) :
    ∃ enter mid, out.blocks = ⟨tag, [], [enter]⟩ :: mid ++ [⟨tag ++ "_join", results, []⟩] ∧
      enter.schema.mechanisms.placement.returnLike = false ∧ mid.filterMap IRBlock.returned? = [] ∧
      ∀ vs, (tag, vs) ∉ wires out.blocks := by
  cases bs : r.blocks with
  | nil => simp [splitCFG, renamedBlocks, bs] at cut
  | cons b bs' =>
    have body : (remapRegionHygienic m (tag ++ "_body") r).blocks =
        renamedBlock m (tag ++ "_body") b :: bs'.map (renamedBlock m (tag ++ "_body")) := by
      rw [renamedBlocks, bs, List.map_cons]
    obtain ⟨⟨enter, mid, blocks, no, closed⟩, _, _, _, edges⟩ := shape body cut
    refine ⟨enter, mid, blocks, no, closed, ?_⟩
    intro vs bad
    rcases (edges _).mp bad with first | old | ⟨_, _, last⟩
    · exact (distinct tag b.id).1 (congrArg Prod.fst first.symm)
    · simp only [wires, renamedBlocks, List.flatMap_map, List.mem_flatMap,
        (renamedTransfers _ _ _).1, List.mem_map] at old
      obtain ⟨_, _, ⟨dst, _⟩, _, eq⟩ := old
      exact (distinct tag dst).1 (congrArg Prod.fst eq)
    · have eq : tag = tag ++ "_join" := congrArg Prod.fst last
      simpa using eq.symm

end Essence.Inline
