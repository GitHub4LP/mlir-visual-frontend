module

public import Essence.Composition.Assembly
public import Essence.Composition.Entry

/-! Re-read assignments, membership and yields from the actual tree.
    Block parameters and external inputs partition one incidence relation. -/

public section

namespace Essence.Wiring

def Body.contents (b : Body) (blk : IRBlock) :=
  if b.returns.isSome then blk.nodes.dropLast else blk.nodes

def Body.matches (b : Body) (ns : List IRNode) (inputs : List ValueId) (blk : IRBlock) (extra := 0) :=
  let operands := ((blockTerminator? blk).map (·.operandVals)).getD []
  b.label == blk.id && b.arguments.length + extra == blk.args.length &&
    b.jumps.mapM (fun j => j.forward operands) == some blk.transfers &&
    b.nodes.isPerm ((b.contents blk).map (·.id)) &&
    b.returns.all fun row =>
      blk.returned?.any fun vs => row.mapM (Provider.read ns inputs blk.args) == some vs

theorem Body.matches_iff (b : Body) (ns inputs blk extra) : b.matches ns inputs blk extra ↔
    let operands := ((blockTerminator? blk).map (·.operandVals)).getD []
    b.label = blk.id ∧ b.arguments.length + extra = blk.args.length ∧
    List.Forall₂ (fun j edge => Jump.forward j operands = some edge) b.jumps blk.transfers ∧
    b.nodes.Perm ((b.contents blk).map (·.id)) ∧
    ∀ row ∈ b.returns, ∃ vs, blk.returned? = some vs ∧
      List.Forall₂ (fun e v => Provider.read ns inputs blk.args e = some v) row vs := by
  simp [Body.matches, List.isPerm_iff, Option.all_eq_true, Option.any_eq_true,
    List.mapM_eq_some_iff_forall₂, and_assoc]

def matchesBlocks (ns : List IRNode) (inputs : List ValueId) (bs : List Body) (blocks : List IRBlock) (outer := 0) :=
  bs.length == blocks.length && (bs.zip blocks).zipIdx.all fun ((b, blk), i) =>
    b.matches ns inputs blk (if i == 0 then outer else 0)

def Owner.arguments? (o : Owner) (ns : List IRNode) (inputs : List ValueId) : Option (List ValueId) := do
  let n ← ns.find? (·.id == o.node)
  guard (o.bodies.length == n.regions.length)
  guard ((o.bodies.zip n.regions).all fun (bs, r) => matchesBlocks ns inputs bs r.blocks)
  return n.regions.flatMap fun r => r.blocks.flatMap IRBlock.args

def members (g : CompositeDef) := (g.body.symbolSites false).map (·.node)

def realized (os : List Owner) (root : List Body) (p : Incidence) (g : CompositeDef) :=
  let ns := members g
  let args := g.body.blocks.flatMap IRBlock.args
  let n := g.boundary.entryValues.length
  let implicit := !root.isEmpty && p.outputs.isEmpty
  (root.isEmpty || matchesBlocks ns g.boundary.entryValues root g.body.blocks n) &&
    g.body.blocks.head?.map IRBlock.args == some g.boundary.entryValues &&
    (!implicit || g.boundary.resultValues == g.body.returnRows.headD []) &&
    (os.mapM (fun o => Owner.arguments? o ns g.boundary.entryValues)).any fun localArgs =>
      p.checkAt ns g.boundary.entryValues (args ++ localArgs.flatten) (if implicit then [] else g.boundary.resultValues)

theorem realized_iff (os root p g) : realized os root p g ↔
    (root = [] ∨ matchesBlocks (members g) g.boundary.entryValues root g.body.blocks g.boundary.entryValues.length) ∧
    g.body.blocks.head?.map IRBlock.args = some g.boundary.entryValues ∧
    (root ≠ [] ∧ p.outputs = [] → g.boundary.resultValues = g.body.returnRows.headD []) ∧
    ∃ vs, List.Forall₂ (fun o row => Owner.arguments? o (members g) g.boundary.entryValues = some row) os vs ∧
      p.checkAt (members g) g.boundary.entryValues (g.body.blocks.flatMap IRBlock.args ++ vs.flatten)
        (if !root.isEmpty && p.outputs.isEmpty then [] else g.boundary.resultValues) := by
  simp [realized, Option.any_eq_true, List.mapM_eq_some_iff_forall₂, and_assoc]
  grind

def arrange (bs : List Body) (g : CompositeDef) : BuildResult CompositeDef := do
  let first :: _ := bs | return g
  unless first.arguments.isEmpty && bs.all (·.argumentTypes.isEmpty) do
    throw (.unknown, "use public inputs at the entry and predecessor evidence at other blocks")
  let [entry] := g.body.blocks | throw (.reject, "expected a single wiring block")
  unless (bs.flatMap Body.nodes).isPerm (entry.nodes.map (·.id)) do
    throw (.reject, "block membership must partition the top-level occurrences")
  let n := entry.args.length - (bs.flatMap Body.arguments).length
  let blocks ← fillBlocks bs entry.nodes (entry.args.take n) .ssaCFG none (freshPrefix g "exit") (entry.args.drop n)
    (fun child => pure child) (entry.args.take n)
  let body := { g.body with blocks, kind := .ssaCFG }
  if !g.boundary.results.isEmpty && g.boundary.resultValues != body.returnRows.headD [] then
    throw (.reject, "select CFG results on each return")
  let results := expose "b" (body.returnRows.headD [])
  let boundary := { g.boundary with
    regionKind := .ssaCFG, operands := g.boundary.operands.take n, results }
  return { g with body, boundary }

private def layout (ps : List Part) (os : List Owner) (root : List Body) :=
    (do
      let groups ← (root :: os.flatMap Owner.bodies).mapM jumpWidths
      ps.mapM fun p => do
        let q ← p.locate os
        return { q with groupWidths := ((groups.flatten.lookup p.node.id).getD []) } :
      BuildResult (List Part))

def assembleNested (dialect name : String) (ps : List Part) (ls : List Link)
    (inputs : Option (List (List Endpoint))) (outputs : List Provider) (site : UseEnvironment)
    (os : List Owner) (root : List Body) (budget : Nat) : BuildResult Assembly := do
  let located ← layout ps os root
  let flat ← assembleGraph dialect name located ls inputs outputs budget site
    (root.flatMap Body.arguments ++ os.flatMap Owner.locals)
    (root.flatMap (·.returns.getD []) ++ os.flatMap Owner.yields)
  let g ← nest os flat.graph (root.flatMap Body.arguments).length
  let out ← arrange root g
  unless realized os root flat.incidence out do throw (.reject, "placement changed the requested wiring")
  return { flat with graph := out }

theorem assembleNested_sound {d name ps ls ins outs site os root budget a}
    (ok : assembleNested d name ps ls ins outs site os root budget = .ok a) :
    realized os root a.incidence a.graph ∧
    ∃ sized, a.incidence.valid sized ∧ a.incidence.outputs = outs ∧
      a.incidence.links = ls.eraseDups := by
  simp only [assembleNested, bind, pure, Except.bind] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i flat made
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  cases ok
  obtain ⟨_, _, sized, _, _, _, eq, valid, _⟩ := assembleGraph_sound made
  exact ⟨by assumption, sized, valid, by simp [eq, Incidence.make], by simp [eq, Incidence.make]⟩

#print axioms Body.matches_iff
#print axioms realized_iff
#print axioms assembleNested_sound

end Essence.Wiring
