import Essence.Morphism.Exit

/-! A multi-block splice keeps the old edges and routes every return to the
    same continuation. Its arguments are the original call results. -/

namespace Essence.Inline

private def branchTo (schema : OpSchema) (id dst : String) (vs : List ValueId) : Except Failure IRNode := do
  let t : IRNode := { id, schema, operandVals := [vs], successors := [(dst, vs)] }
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
    t.successors = [(dst, vs)] ∧ t.operandVals = [vs] ∧ checkTransfer t = .ok () ∧
    t.schema.mechanisms.placement.returnLike = false := by
  unfold branchTo at h
  dsimp only at h
  split at h <;> try contradiction
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h <;> try contradiction
  cases h
  exact ⟨rfl, rfl, by assumption, by simpa using ‹¬br.mechanisms.placement.returnLike = true›⟩

private theorem route_ok (h : route br join arity b = .ok c) :
    c.id = b.id ∧ c.args = b.args ∧
    c.forwarded = b.forwarded ++ b.returned?.toList.map (join, ·) ∧
    (∀ vs ∈ b.returned?, vs.length = arity) ∧ c.returned? = none := by
  unfold route at h
  split at h <;> try contradiction
  rename_i t last
  split at h
  · rename_i succ
    cases h
    simp [IRBlock.returned?, blockTerminator?, last, guard, show t.successors ≠ [] by simpa using succ]
    intro vs eq; contradiction
  rename_i succ
  have nil : t.successors = [] := by simpa using succ
  split at h <;> try contradiction
  rename_i ret
  split at h <;> try contradiction
  rename_i shape
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i exit hx
  cases h
  have yes : t.schema.mechanisms.placement.returnLike = true := by simpa using ret
  simp [IRBlock.forwarded, IRBlock.returned?, blockTerminator?, last, (branch_ok hx).1, nil,
    yes, nodeAllOperands, guard] at shape ⊢
  exact shape.1

def CFG.ports (bs : List IRBlock) := bs.map fun b => (b.id, b.args)
def CFG.wires (bs : List IRBlock) := bs.flatMap IRBlock.forwarded

open CFG

private theorem routes {bs cs} (h : List.mapM (route br join arity) bs = .ok cs) :
    cs.filterMap IRBlock.returned? = [] ∧ ports cs = ports bs ∧
    (∀ row ∈ bs.filterMap IRBlock.returned?, row.length = arity) ∧
    ∀ e, e ∈ wires cs ↔ e ∈ wires bs ∨ ∃ row ∈ bs.filterMap IRBlock.returned?, e = (join, row) := by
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
    obtain ⟨id, args, fwd, len, closed⟩ := route_ok hc
    obtain ⟨empty, ps, lens, edges⟩ := ih ht
    simp only [ports, List.map_cons, id, args] at ps ⊢
    simp only [wires, List.flatMap_cons, List.mem_append, fwd] at edges ⊢
    cases ret : b.returned? <;> simp [ret, ps, edges, closed, empty] at len ⊢ <;> grind

variable {tag : String} {r out : IRRegion} {results : List ValueId}

private theorem shape {entry rest} (bs : r.blocks = entry :: rest)
    (ok : splitCFG br tag r results = .ok out) :
    (∃ enter mid, out.blocks = ⟨tag, [], [enter]⟩ :: mid ++ [⟨tag ++ "_join", results, []⟩] ∧
      enter.schema.mechanisms.placement.returnLike = false ∧ mid.filterMap IRBlock.returned? = []) ∧
    ports out.blocks = (tag, []) :: (entry.id, []) :: ports rest ++ [(tag ++ "_join", results)] ∧
    (∀ row ∈ r.blocks.filterMap IRBlock.returned?, row.length = results.length) ∧
    ∀ e, e ∈ wires out.blocks ↔ e = (entry.id, []) ∨ e ∈ wires r.blocks ∨
      ∃ row ∈ r.blocks.filterMap IRBlock.returned?, e = (tag ++ "_join", row) := by
  simp only [splitCFG, bs, bind, Except.bind, pure, Except.pure] at ok
  split at ok <;> try contradiction
  rename_i enter he
  split at ok <;> try contradiction
  rename_i cs hcs
  cases ok
  obtain ⟨closed, p, len, edges⟩ := routes hcs
  have args : ports cs = (entry.id, []) :: ports rest := p
  have start : (IRBlock.mk tag [] [enter]).forwarded = [(entry.id, [])] := by
    simp [IRBlock.forwarded, blockTerminator?, (branch_ok he).1]
  have last : (IRBlock.mk (tag ++ "_join") results []).forwarded = [] := rfl
  refine ⟨⟨enter, cs, rfl, (branch_ok he).2.2.2, closed⟩, ?_, by rw [bs]; exact len, ?_⟩
  · simp only [ports, List.map_append, List.map_cons, List.map_nil] at args ⊢
    rw [args]
  · intro edge
    have e : edge ∈ wires cs ↔ edge ∈ wires r.blocks ∨
        ∃ row ∈ r.blocks.filterMap IRBlock.returned?, edge = (tag ++ "_join", row) := by
      rw [bs]; exact edges edge
    simp [wires, start, last] at e ⊢
    rw [e]

theorem CFG.edges (r : IRRegion) (e : ValueId × ValueId) :
    e ∈ successorEscapeEdges r ↔ ∃ dst vs, (dst, vs) ∈ wires r.blocks ∧
      e ∈ (((ports r.blocks).lookup dst).getD []).zip vs := by
  have eq (bs : List IRBlock) (dst : String) : (ports bs).lookup dst =
      (bs.find? (·.id == dst)).map (·.args) := by
    induction bs with
    | nil => rfl
    | cons b bs ih =>
      simp only [ports, List.map_cons, List.lookup_cons, List.find?_cons] at ih ⊢
      split <;> split <;> simp_all <;> grind
  simp only [eq, successorEscapeEdges, wires, List.mem_flatMap, Prod.exists]
  grind

/-- Splitting contributes precisely the positional edges of the continuation.
    The new entry has no arguments. No original branch may reenter it. -/
private theorem splitCFG_edges {entry rest} (bs : r.blocks = entry :: rest)
    (fresh : ∀ b ∈ r.blocks, b.id ≠ tag ++ "_join")
    (targets : ∀ dst vs, (dst, vs) ∈ wires r.blocks →
      dst ≠ tag ∧ dst ≠ tag ++ "_join" ∧ dst ≠ entry.id)
    (ok : splitCFG br tag r results = .ok out) :
    (∀ row ∈ r.blocks.filterMap IRBlock.returned?, row.length = results.length) ∧
    ∀ e, e ∈ successorEscapeEdges out ↔ e ∈ successorEscapeEdges r ∨
      ∃ row ∈ r.blocks.filterMap IRBlock.returned?, e ∈ results.zip row := by
  obtain ⟨_, layout, len, routes⟩ := shape bs ok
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
    · cases eq; simp at mem
    · rw [old _ _ h] at mem; exact .inl ⟨_, _, h, mem⟩
    · cases eq; rw [join] at mem; exact .inr ⟨_, hr, mem⟩
  · rintro (⟨dst, vs, h, mem⟩ | ⟨row, hr, mem⟩)
    · exact ⟨dst, vs, (routes _).mpr (.inr (.inl h)), by rwa [old _ _ h]⟩
    · exact ⟨_, _, (routes _).mpr (.inr (.inr ⟨row, hr, rfl⟩)), by rwa [join]⟩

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
    (renamedBlock m p b).forwarded = b.forwarded.map (Prod.map (p ++ "_" ++ ·) (List.map (mapHygienicVal m p))) ∧
    (renamedBlock m p b).returned? = b.returned?.map (List.map (mapHygienicVal m p)) := by
  have aux (ns : List IRNode) : remapNodesHygienic m p ns = ns.map fun n =>
      { n with id := p ++ "_" ++ n.id
               operandVals := n.operandVals.map (List.map (mapHygienicVal m p))
               resultVals := n.resultVals.map (List.map (mapHygienicVal m p))
               successors := n.successors.map (Prod.map (p ++ "_" ++ ·) (List.map (mapHygienicVal m p)))
               regions := remapRegionsHygienic m p n.regions } := by
    induction ns with
    | nil => simp [remapNodesHygienic]
    | cons n ns ih => rw [remapNodesHygienic, ih]; rfl
  simp only [IRBlock.forwarded, IRBlock.returned?, blockTerminator?, renamedBlock, aux, List.getLast?_map]
  cases b.nodes.getLast? with
  | none => exact ⟨rfl, rfl⟩
  | some t =>
    refine ⟨rfl, ?_⟩
    cases a : t.schema.mechanisms.placement.returnLike <;> cases b : t.successors <;>
      simp [guard, a, b, List.map_flatten] <;> rfl

private theorem renamedRows (r : IRRegion) :
    (remapRegionHygienic m p r).blocks.filterMap IRBlock.returned? =
      (r.blocks.filterMap IRBlock.returned?).map (List.map (mapHygienicVal m p)) := by
  simp [renamedBlocks, List.filterMap_map, List.map_filterMap, Function.comp_def, (renamedTransfers m p _).2]

private theorem renamedEdges (r : IRRegion) :
    successorEscapeEdges (remapRegionHygienic m p r) = (successorEscapeEdges r).map
      (Prod.map (mapHygienicVal m p) (mapHygienicVal m p)) := by
  simp only [successorEscapeEdges, renamedBlocks, List.flatMap_map, List.map_flatMap,
    (renamedTransfers m p _).1, List.find?_map, Option.map_map, Function.comp_def, Prod.map]
  congr 1
  funext b
  congr 1
  funext e
  have eq (x : IRBlock) : ((renamedBlock m p x).id == p ++ "_" ++ e.1) = (x.id == e.1) := by
    apply Bool.eq_iff_iff.mpr; simp [renamedBlock]
  simp only [eq]
  cases r.blocks.find? (·.id == e.1) <;> simp [renamedBlock, List.zip_map]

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

/-- The actual SSA-renamed split has exactly the original CFG connections
    and the new continuation inputs. This also characterizes the backward
    escape edges from the fresh continuation to every returned value. -/
theorem splitCFG_connections (kind : r.kind = .ssaCFG) (many : r.blocks.length > 1)
    (entry : entryBlockHasNoPreds r = true)
    (ok : splitCFG br tag (remapRegionHygienic m (tag ++ "_body") r) results = .ok out) :
    let f := mapHygienicVal m (tag ++ "_body")
    (∀ row ∈ r.returnRows, row.length = results.length) ∧
    ∀ e, e ∈ successorEscapeEdges out ↔
      e ∈ (successorEscapeEdges r).map (Prod.map f f) ∨
      ∃ row ∈ r.returnRows, e ∈ results.zip (row.map f) := by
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
    have no : first.id ∉ blockSuccIds b := by
      have nil : blockPreds r first.id = [] := by
        simpa [entryBlockHasNoPreds, bs] using entry
      intro bad
      have : b.id ∈ blockPreds r first.id := List.mem_map.mpr ⟨b, List.mem_filter.mpr ⟨hb, by simpa using bad⟩, rfl⟩
      simp [nil] at this
    have succ : blockSuccIds b = b.forwarded.map Prod.fst := by
      unfold blockSuccIds IRBlock.forwarded; cases blockTerminator? b <;> rfl
    intro h
    have eq : id = first.id := (String.append_right_inj _).mp h
    exact no (by rw [succ]; exact List.mem_map.mpr ⟨_, he, eq⟩)
  obtain ⟨lengths, eq⟩ := splitCFG_edges start fresh targets ok
  simp only [body, renamedRows, List.forall_mem_map, List.length_map] at lengths
  simp only [body, renamedEdges, renamedRows] at eq
  have rows : r.returnRows = r.blocks.filterMap IRBlock.returned? := by simp [IRRegion.returnRows, kind]
  rw [rows]
  refine ⟨lengths, fun e => ?_⟩
  rw [eq]
  simp only [List.mem_map]
  grind

/-- At a bound call, the forwarding core of the physical splice is
    equivalent to the definition's CFG and return equations together.
    Other constraints of the inserted branches are separate obligations. -/
theorem splitCFG_forwarding (kind : d.body.kind = .ssaCFG) (many : d.body.blocks.length > 1)
    (entry : entryBlockHasNoPreds d.body = true)
    (ok : splitCFG br tag (remapRegionHygienic m (tag ++ "_body") d.body) (nodeAllResults n) = .ok out)
    (bound : n.BoundTo d ρ η)
    (vals : ∀ v, ρ.tVal (valTVar (mapHygienicVal m (tag ++ "_body") v)) = η.tVal (valTVar v)) :
    satCore ρ out.forwardingFormula.core ↔ satCore η d.body.forwardingFormula.core ∧
      satCore η (returnBindings (d.boundary.results.flatMap Prod.snd) d.body.returnRows) := by
  let f := mapHygienicVal m (tag ++ "_body")
  obtain ⟨sizes, eq⟩ := splitCFG_connections kind many entry ok
  have types : (nodeAllResults n).map (ρ.tVal ∘ valTVar) =
      (d.boundary.results.flatMap Prod.snd).map (η.tVal ∘ valTVar) := by
    rw [nodeAllResults, List.flatMap_def, List.map_flatten, List.map_flatten, List.map_map]
    exact congrArg List.flatten bound.2.2
  have original (e : ValueId × ValueId) :
      satConstraint ρ (forwardingEq (Prod.map f f e)) ↔ satConstraint η (forwardingEq e) := by
    simp only [satConstraint, forwardingEq, Prod.map, f, vals]
  have exits (row) (h : row ∈ d.body.returnRows) :
      satCore ρ (((nodeAllResults n).zip (row.map f)).map forwardingEq) ↔
        row.map (η.tVal ∘ valTVar) = (d.boundary.results.flatMap Prod.snd).map (η.tVal ∘ valTVar) := by
    have len : (nodeAllResults n).length = (row.map f).length := by rw [List.length_map, sizes _ h]
    rw [← types]
    simpa only [len, true_and, List.map_map, Function.comp_def, vals, f] using
      forwardingEq_iff ρ (nodeAllResults n) (row.map f)
  rw [returnBindings_iff]
  simp only [IRRegion.forwardingFormula, satCore, List.forall_mem_map]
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
    obtain ⟨⟨enter, mid, blocks, no, closed⟩, _, _, edges⟩ := shape body cut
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
