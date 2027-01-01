import Essence.Morphism.Transfer

/-! A callable declaration, its definition and all references visible in
    the same symbol table share a positional conversion. -/

namespace Essence

namespace ModuleSignature

def domains? (n : IRNode) : Option SignatureDomains :=
  match extractFnSigTypes? (getNodeProp n "function_type") with
  | some (ins, outs) => some (ins.map .eqConst, outs.map .eqConst)
  | none => n.signatureDomains?

def exact (ds : SignatureDomains) : Option FunctionSig := do
  let term := fun d : TermConstraint => match d with
    | .eqConst t => some t
    | _ => none
  return ⟨← ds.1.mapM term, ← ds.2.mapM term⟩

structure Change where
  name : String
  owner : NodeId
  region : Nat
  tag : String
  plan : SignaturePlan
  source : IRRegion
  target : SignatureDomains

def Change.apply (change : Change) (dom : ValueId → TermConstraint) (cast : OpSchema) (n : IRNode) :=
  let (body, changes) := change.plan.rewrite dom cast change.tag change.source
  let node := { n with regions := n.regions.set change.region body }
  let out := match exact change.target with
    | some sig => setNodeProp { node with signatureDomains? := none } "function_type" (encodeFunctionSig sig)
    | none =>
      { node with
        signatureDomains? := some change.target
        propTerms := ("function_type", none) :: n.propTerms.filter (·.1 != "function_type") }
  (out, changes)

def change? (tc : TypeConverterSpec) (dom : ValueId → TermConstraint) (base : String)
    (n : IRNode) : Option Change := do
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
  return ⟨sym.name, n.id, cal.regionIdx, base ++ "_fn_" ++ n.id, plan, source, target⟩

def changes (c : CompositeDef) (tc : TypeConverterSpec) (dom : ValueId → TermConstraint) (base : String) :=
  (c.body.blocks.flatMap IRBlock.nodes).filterMap (change? tc dom base)

def lookup (plans : List Change) (n : IRNode) : Option Change :=
  n.schema.mechanisms.symbol.symbolUses.findSome? fun u =>
    match getNodeProp n u.propVar, resolveNodeSymUsePath? n u with
    | some (.atom (.symRef [name])), some [callee] =>
        if name == callee then plans.find? (·.name == callee) else none
    | _, _ => none

def tag (base : String) (n : IRNode) := base ++ "_call_" ++ n.id

def call (plans : List Change) (dom : ValueId → TermConstraint) (cast : OpSchema)
    (base : String) (n : IRNode) : List IRNode × ValueTransfers :=
  match lookup plans n with
  | none => ([n], [])
  | some a =>
    let name := tag base n
    let (operandVals, before, inputs) := a.plan.inputs.materialize dom cast (name ++ "_arg") true n.operandVals
    let (resultVals, after, outputs) := a.plan.outputs.materialize dom cast (name ++ "_res") false n.resultVals
    (before ++ [{ n with operandVals, resultVals }] ++ after, inputs ++ outputs)

/-- Visit references up to the next symbol table. -/
def rewrite (step : IRNode → List IRNode × ValueTransfers) (r : IRRegion) : IRRegion × ValueTransfers :=
  let blocks := r.blocks.attach.map fun ⟨b, _⟩ =>
    let entries := b.nodes.attach.map fun ⟨n, _⟩ =>
      let children := if n.schema.mechanisms.symbol.isSymbolTable then n.regions.map (·, [])
        else n.regions.attach.map fun child => rewrite step child.val
      let (ns, cv) := step { n with regions := children.map Prod.fst }
      (ns, children.flatMap Prod.snd ++ cv)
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
  let blocks := c.body.blocks.map fun b =>
    let entries := b.nodes.map fun n =>
      match plans.find? (·.owner == n.id) with
      | none => (n, [])
      | some change => change.apply dom cast n
    ({ b with nodes := entries.map Prod.fst }, entries.flatMap Prod.snd)
  let (body, cv) := rewrite (call plans dom cast base) { c.body with blocks := blocks.map Prod.fst }
  return ({ c with body }, blocks.flatMap Prod.snd ++ cv, true)

end Essence
