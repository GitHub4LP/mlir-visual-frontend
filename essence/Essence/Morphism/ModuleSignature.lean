module

public import Essence.Morphism.Transfer
public import Essence.Morphism.Invocation

/-! A callable declaration, its definition and all references visible in
    its scope share a positional conversion by resolved definition. -/

@[expose] public section

namespace Essence

namespace ModuleSignature

def domains? (n : IRNode) : Option SignatureDomains :=
  (extractNodeSymbolDef? n).bind SymbolEntry.domains?

def exact (ds : SignatureDomains) : Option FunctionSig := do
  let term := fun d : TermConstraint => match d with
    | .eqConst t => some t
    | _ => none
  return ⟨← ds.1.mapM term, ← ds.2.mapM term⟩

structure Change where
  name : String
  parents : List NodeId
  opName : OpName
  vis : Visibility
  owner : NodeId
  region : Nat
  tag : String
  plan : SignaturePlan
  source : IRRegion
  target : SignatureDomains
  original : IRNode

def Change.apply (change : Change) (dom : ValueId → TermConstraint) (cast : OpSchema) (n : IRNode) :=
  let (body, changes) := change.plan.rewrite dom cast change.tag ((n.regions[change.region]?).getD change.source)
  let node := { n with regions := n.regions.set change.region body }
  let out := match exact change.target with
    | some sig => setNodeProp { node with signatureDomains? := none } n.signatureKey (encodeFunctionSig sig)
    | none =>
      { node with
        signatureDomains? := some change.target
        propTerms := (n.signatureKey, none) :: n.propTerms.filter (·.1 != n.signatureKey) }
  (IndexedField.update change.plan.widths out, changes)

def change? (tc : TypeConverterSpec) (dom : ValueId → TermConstraint) (base : String)
    (site : SymbolSite) : Option Change := do
  guard site.member
  let n := site.node
  let cal ← n.schema.mechanisms.symbol.callable?
  let sym ← extractNodeSymbolDef? n
  let source ← n.regions[cal.regionIdx]?
  let args := (source.blocks.head?.map IRBlock.args).getD []
  let (ins, outs) ← domains? n
  let plan := SignaturePlan.make tc dom ins outs args source.returnRows
  guard plan.changed
  let expand (ds : List TermConstraint) (xs : TypePlan) :=
    (ds.zip xs).flatMap fun (d, x) => x.replacement.getD [d]
  let target := (expand ins plan.inputs, expand outs plan.outputs)
  return ⟨sym.name, site.parents, sym.opName, sym.vis, n.id, cal.regionIdx, base ++ "_fn_" ++ n.id, plan, source, target, n⟩

def changes (c : CompositeDef) (tc : TypeConverterSpec) (dom : ValueId → TermConstraint) (base : String) :=
  (c.body.symbolSites c.boundary.isSymbolTable).filterMap (change? tc dom base)

def action? (plans : List Change) (s : SymbolSite) (u : SymbolUseSpec) : Option Change := do
  let entry ← s.node.resolveUse? s.table u
  plans.find? (·.owner == entry.owner)

def lookup (plans : List Change) (s : SymbolSite) : Option Change := do
  let (u, _) ← s.node.schema.mechanisms.symbol.direct?
  action? plans s u

theorem action_owner {plans s u x} (h : action? plans s u = some x) :
    ∃ e, s.node.resolveUse? s.table u = some e ∧ x.owner = e.owner := by
  unfold action? at h
  obtain ⟨e, he, found⟩ := Option.bind_eq_some_iff.mp h
  have eq := List.find?_some found
  exact ⟨e, he, beq_iff_eq.mp eq⟩

#print axioms action_owner

def tag (base : String) (n : IRNode) := base ++ "_call_" ++ n.id

def call (change : Option Change) (dom : ValueId → TermConstraint) (cast : OpSchema)
    (base : String) (n : IRNode) : List IRNode × ValueTransfers :=
  match change, n.directCall? with
  | some a, some (_, key, f) =>
    let name := tag base n
    let plan := a.plan.atCall f n
    match Subdivision.operands? n plan.inputs dom cast (name ++ "_arg") with
    | none => ([n], [])
    | some (adapted, before, inputs) =>
      let (resultVals, after, outputs) := plan.outputs.materialize dom cast (name ++ "_res") false n.resultVals
      let schema := { n.schema with mechanisms.symbol.invocation? := some (.direct key (a.plan.transport f)) }
      let call := IndexedField.update a.plan.widths { adapted with schema, resultVals }
      (before ++ [call] ++ after, inputs ++ outputs)
  | _, _ => ([n], [])

/-- A reference or SSA callee supplies no direct signature action. -/
theorem call_unbound (change dom cast base) (n : IRNode) (h : n.directCall? = none) :
    call change dom cast base n = ([n], []) := by cases change <;> simp [call, h]

#print axioms call_unbound

def calls (c : CompositeDef) (plans : List Change) : List (NodeId × Change) :=
  (c.body.symbolSites c.boundary.isSymbolTable).filterMap fun s =>
    (lookup plans s).map (s.node.id, ·)

/-- Resolve against the source table. Rewrite children before adapting the
    enclosing boundary so nested changes are retained. -/
def rewrite (plans : List Change) (actions : List (NodeId × Change))
    (dom : ValueId → TermConstraint) (cast : OpSchema) (base : String) (r : IRRegion) : IRRegion × ValueTransfers :=
  let blocks := r.blocks.attach.map fun ⟨b, _⟩ =>
    let entries := b.nodes.attach.map fun ⟨n, _⟩ =>
      let children := n.regions.attach.map fun child => rewrite plans actions dom cast base child.val
      let node := { n with regions := children.map Prod.fst }
      let (node, changes) := match plans.find? (·.owner == n.id) with
        | none => (node, [])
        | some x => x.apply dom cast node
      let (ns, cv) := call (actions.lookup n.id) dom cast base node
      (ns, changes ++ children.flatMap Prod.snd ++ cv)
    ({ b with nodes := entries.flatMap Prod.fst }, entries.flatMap Prod.snd)
  ({ r with blocks := blocks.map Prod.fst }, blocks.flatMap Prod.snd)
termination_by sizeOf r
decreasing_by
  have := r.sizeOf_blocks_lt
  have := b.sizeOf_nodes_lt
  have := n.sizeOf_regions_lt
  have := List.sizeOf_lt_of_mem child.property
  grind [→ List.sizeOf_lt_of_mem]

end ModuleSignature

open ModuleSignature in
def convertModuleCallables (rules : List TypeConversionRule) (dom : ValueId → TermConstraint)
    (cast : OpSchema) (c : CompositeDef) : CompositeDef × ValueTransfers × Bool := Id.run do
  if rules.isEmpty || !c.boundary.isSymbolTable then return (c, [], false)
  let base := freshPrefix c "mod" true
  let plans := changes c ⟨rules⟩ dom base
  if plans.isEmpty then return (c, [], false)
  let (body, cv) := rewrite plans (calls c plans) dom cast base c.body
  return ({ c with body }, cv, true)

end Essence
