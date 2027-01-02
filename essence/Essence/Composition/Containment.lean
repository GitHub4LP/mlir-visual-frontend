import Essence.Composition.Assembly
import Essence.Composition.Entry

/-! Re-read assignments, membership and yields from the actual tree.
    Block parameters and external inputs partition one incidence relation. -/

namespace Essence.Wiring

def Body.contents (b : Body) (blk : IRBlock) :=
  if b.returns.isSome then blk.nodes.dropLast else blk.nodes

def Body.matches (b : Body) (ns : List IRNode) (blk : IRBlock) :=
  b.arguments.length == blk.args.length &&
    b.nodes.isPerm ((b.contents blk).map (·.id)) &&
    b.returns.all fun row =>
      blk.returned?.any fun vs => row.mapM (·.read ns IRNode.resultVals) == some vs

theorem Body.matches_iff (b : Body) (ns blk) : b.matches ns blk ↔
    b.arguments.length = blk.args.length ∧ b.nodes.Perm ((b.contents blk).map (·.id)) ∧
    ∀ row ∈ b.returns, ∃ vs, blk.returned? = some vs ∧
      List.Forall₂ (fun e v => e.read ns IRNode.resultVals = some v) row vs := by
  simp [Body.matches, List.isPerm_iff, Option.all_eq_true, Option.any_eq_true,
    List.mapM_eq_some_iff_forall₂, and_assoc]

def Owner.arguments? (o : Owner) (ns : List IRNode) : Option (List ValueId) := do
  let n ← ns.find? (·.id == o.node)
  guard (o.bodies.length == n.regions.length)
  let rows ← (o.bodies.zip n.regions).mapM fun (body, r) =>
    match body, r.blocks with
    | none, [] => some []
    | some b, [blk] => if b.matches ns blk then some blk.args else none
    | _, _ => none
  return rows.flatten

def members (g : CompositeDef) := (g.body.symbolSites false).map (·.node)

def realized (os : List Owner) (p : Incidence) (g : CompositeDef) :=
  let ns := members g
  (os.mapM (fun o => Owner.arguments? o ns)).any fun args =>
    p.checkAt ns (g.boundary.entryValues ++ args.flatten) g.boundary.resultValues

theorem realized_iff (os p g) : realized os p g ↔
    ∃ vs, List.Forall₂ (fun o row => Owner.arguments? o (members g) = some row) os vs ∧
      p.checkAt (members g) (g.boundary.entryValues ++ vs.flatten) g.boundary.resultValues := by
  simp only [realized, Option.any_eq_true, List.mapM_eq_some_iff_forall₂]

def assembleNested (dialect name : String) (ps : List Part) (ls : List Link)
    (inputs : Option (List (List Endpoint))) (outputs : List Endpoint) (site : UseEnvironment)
    (os : List Owner) : BuildResult Assembly := do
  let located ← ps.mapM (Part.locate os)
  let flat ← assembleGraph dialect name located ls inputs outputs site
    (os.flatMap Owner.locals) (os.flatMap Owner.yields)
  let g ← nest os flat.graph
  unless realized os flat.incidence g do throw (.reject, "region placement changed the requested wiring")
  return { flat with graph := g }

theorem assembleNested_sound {d name ps ls ins outs site os a}
    (ok : assembleNested d name ps ls ins outs site os = .ok a) :
    realized os a.incidence a.graph ∧
    ∃ sized, a.incidence.valid sized ∧ a.incidence.outputs = outs ∧
      a.incidence.links = ls.eraseDups := by
  simp only [assembleNested, bind, pure, Except.bind] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i flat made
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  cases ok
  obtain ⟨_, _, sized, _, _, _, eq, valid, _⟩ := assembleGraph_sound made
  exact ⟨by assumption, sized, valid, by simp [eq, Incidence.make], by simp [eq, Incidence.make]⟩

#print axioms Body.matches_iff
#print axioms realized_iff
#print axioms assembleNested_sound

end Essence.Wiring
