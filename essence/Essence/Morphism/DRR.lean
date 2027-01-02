module

public import Essence.Morphism.RewriteContract

/-! TableGen patterns are trusted declarations. Lower only fully represented match and
    construction instructions. The resulting graphs still go through checkGraphRewrite. -/

public section

namespace Essence

structure DRRArg where
  slotKind : String
  slot : String
  bind : String
  kind : String
  optional : Bool
  index : Option Nat
  value : Option Term
  text : String

/-- Postorder within each DAG. A nested argument points to an earlier node. -/
structure DRRNode where
  kind : String
  op : String
  arity : Option Nat
  bind : String
  args : List DRRArg
  guardKind : String := ""
  choices : List Term := []

structure DRRPattern where
  file : String
  name : String
  sourcePattern : List DRRNode
  resultPatterns : List (List DRRNode)
  constraints : List (List DRRNode)
  supplementalPatterns : List (List DRRNode)
  benefitDelta : Int

def DRRPattern.benefit (p : DRRPattern) : Int :=
  (p.sourcePattern.countP (·.kind == "op") : Nat) + p.benefitDelta

private def modeledGuard : List DRRNode → Bool
  | [n] => n.kind == "constraint" && n.bind.isEmpty &&
      n.args.all (fun a => a.kind == "symbol" && !a.bind.isEmpty && a.bind != "_") &&
      match n.guardKind with
      | "sameType" | "wider" => n.args.length == 2
      | "staticShape" | "absent" => n.args.length == 1
      | "attrIn" => n.args.length == 1 && !n.choices.isEmpty
      | _ => false
  | _ => false

/-- Fidelity of the pattern declaration itself. ODS schemas have their own audit. -/
def DRRPattern.importStatus (p : DRRPattern) : TwoAxisStatus :=
  let nodes := p.sourcePattern ++ p.resultPatterns.flatten ++ p.supplementalPatterns.flatten
  let events := nodes.flatMap fun n =>
    let op := match n.kind with
      | "op" => []
      | "native" => [DowngradeEvent.mk "opaque_canonicalizer_body" n.op]
      | _ => if n.op == "replaceWithValue" then [] else [DowngradeEvent.mk "drr.directive" n.op]
    op ++ n.args.filterMap fun a =>
      if a.kind == "opaque" then some ⟨"drr.argument", s!"{n.op}.{a.slot}: {a.text}"⟩ else none
  let guards := p.constraints.filterMap fun dag =>
    if modeledGuard dag then none else some (DowngradeEvent.mk "opaque_cpred" (dag.map (·.op)).toString)
  let supplemental := p.supplementalPatterns.flatten.map fun n => DowngradeEvent.mk "drr.supplemental" n.op
  { events := events ++ guards ++ supplemental }

namespace DRR

private structure Bindings where
  inputs : List ValueId := []
  values : List (String × ValueId) := []
  attrs : List (String × Nat × String × Bool) := []
  nodes : List IRNode := []

private def checkLayout (schemas : List OpSchema) (d : DRRNode) : Except String OpSchema := do
  if d.kind != "op" then throw s!"{d.kind}: {d.op}"
  let some sc := schemas.find? (·.fullName == d.op) | throw s!"missing schema: {d.op}"
  if !sc.regions.isEmpty || !sc.successors.isEmpty || sc.mechanisms.placement.isTerminator ||
      sc.results.length != 1 || !(sc.operands ++ sc.results).all (·.variadicity == .single) then
    throw s!"unsupported signature: {d.op}"
  let ops := d.args.filter (·.slotKind == "operand")
  let props := d.args.filter (fun a => a.slotKind == "attribute" || a.slotKind == "property")
  if d.arity != some d.args.length || ops.length + props.length != d.args.length ||
      ops.map (·.slot) != sc.operands.map (·.name) ||
      (props.map (·.slot)).mergeSort != (sc.properties.map (·.name)).mergeSort then
    throw s!"ODS layout mismatch: {d.op}"
  return sc

private def bindSource (schemas : List OpSchema) (s : Bindings) (d : DRRNode) : Except String Bindings := do
  let sc ← checkLayout schemas d
  let i := s.nodes.length
  let mut b := s
  let mut operands := []
  let mut props := []
  for arg in d.args do
    let a := if arg.bind == "_" then { arg with bind := "" } else arg
    if a.slotKind == "operand" then
      let v ← match a.kind with
        | "node" => do
          let some j := a.index | throw "missing DAG reference"
          if j >= i || !a.bind.isEmpty then throw "invalid or aliased DAG reference"
          pure s!"%r{j}"
        | "symbol" => do
          if (b.attrs.lookup a.bind).isSome then throw s!"ambiguous symbol: {a.bind}"
          pure ((b.values.lookup a.bind).getD s!"%a{b.inputs.length}")
        | _ => throw s!"operand constraint: {a.text}"
      if a.kind == "symbol" && (b.values.lookup a.bind).isNone then
        let values := if a.bind.isEmpty then b.values else (a.bind, v) :: b.values
        b := { b with inputs := b.inputs ++ [v], values }
      operands := operands ++ [[v]]
    else
      match a.kind, a.value with
      | "literal", some t => props := (a.slot, some t) :: props
      | "symbol", none => pure ()
      | _, _ => throw s!"attribute constraint: {a.text}"
      unless a.bind.isEmpty do
        if (b.attrs.lookup a.bind).isSome || (b.values.lookup a.bind).isSome then
          throw s!"ambiguous attribute: {a.bind}"
        b := { b with attrs := (a.bind, i, a.slot, a.optional) :: b.attrs }
  let result := s!"%r{i}"
  unless d.bind.isEmpty || d.bind == "_" do
    if (b.values.lookup d.bind).isSome || (b.attrs.lookup d.bind).isSome then
      throw s!"ambiguous result: {d.bind}"
    b := { b with values := (d.bind, result) :: b.values }
  let node : IRNode := { id := s!"n{i}", schema := sc, operandVals := operands,
                         resultVals := [[result]], propTerms := props }
  return { b with nodes := b.nodes ++ [node] }

/-- Resolve the declaration against the same source bindings used for construction.
    An attribute reference retains the index of its actual defining pattern node. -/
private def resolveGuard (b : Bindings) (dag : List DRRNode) : Option RewriteGuard := do
  let [n] := dag | none
  match n.guardKind, n.args with
  | "sameType", [x, y] => return .sameType (← b.values.lookup x.bind) (← b.values.lookup y.bind)
  | "wider", [x, y] => return .wider (← b.values.lookup x.bind) (← b.values.lookup y.bind)
  | "staticShape", [x] => return .staticShape (← b.values.lookup x.bind)
  | "absent", [x] =>
      let (i, field, optional) ← b.attrs.lookup x.bind
      guard optional
      return .absent i field
  | "attrIn", [x] =>
      let (i, field, _) ← b.attrs.lookup x.bind
      return .attrIn i field n.choices
  | _, _ => none

private def ports (stem : String) (vs : List ValueId) : List (PortSlot × List ValueId) :=
  vs.zipIdx.map fun (v, i) =>
    let name := s!"{stem}{i}"
    ({ name, rangeVar := "range:" ++ name, elemVar? := some ("ext:" ++ name) }, [v])

/-- An open fragment has no terminator requirement. Its block still obeys SSA dominance. -/
private def graph (inputs : List ValueId) (nodes : List IRNode) (out : ValueId) : CompositeDef :=
  { dialect := "", name := "pattern"
    boundary := { operands := ports "arg" inputs, results := ports "res" [out], regionKind := .graphRegion }
    body := { id := "body", blocks := [{ id := "entry", args := inputs, nodes }] } }

private def lower (schemas : List OpSchema) (p : DRRPattern) (b : Bindings) : Except String GraphRewrite := do
  let [dag] := p.resultPatterns | throw "expected one result DAG"
  let some dst := dag.getLast? | throw "empty result DAG"
  let some root := b.nodes.getLast? | throw "empty source"
  let [out] := nodeAllResults root | throw "expected one root result"
  let context := b.nodes.dropLast
  let lhs := graph b.inputs b.nodes out
  let lookup (values : List (String × ValueId)) (a : DRRArg) : Except String ValueId := do
    if a.kind != "symbol" then throw s!"unsupported result argument: {a.text}"
    let some v := values.lookup a.bind | throw s!"unbound value: {a.bind}"
    if v == out then throw "self-reference to replaced root"
    return v
  if dst.kind == "directive" && dst.op == "replaceWithValue" then
    let [_] := dag | throw "nested replacement directive"
    let [a] := dst.args | throw "expected one replacement value"
    let v ← lookup b.values a
    return { name := p.name, lhs, rhs := graph b.inputs context v }

  -- Use the postorder indices as local identities. A nested result may also
  -- have a name, so later operands can share it without rebuilding its node.
  let mut values := b.values
  let mut built := []
  let mut copies := []
  for (d, i) in dag.zipIdx do
    let sc ← checkLayout schemas d
    let mut operands := []
    let mut optionalProps := []
    for a in d.args do
      if a.slotKind == "operand" then
        let v ← if a.kind == "node" then do
          let some j := a.index | throw "missing result DAG reference"
          if j >= i || !a.bind.isEmpty then throw "invalid or aliased result DAG reference"
          pure s!"%t{j}"
        else lookup values a
        operands := operands ++ [[v]]
      else
        if a.kind != "symbol" then throw s!"unsupported result attribute: {a.text}"
        let some (src, field, optional) := b.attrs.lookup a.bind | throw s!"unbound attribute: {a.bind}"
        if optional && a.optional then optionalProps := (a.slot, none) :: optionalProps
        copies := PropTransform.copy src field (context.length + i) a.slot :: copies
    let last := i + 1 == dag.length
    let v := if last then out else s!"%t{i}"
    unless d.bind.isEmpty || d.bind == "_" do
      if (values.lookup d.bind).isSome || (b.attrs.lookup d.bind).isSome then
        throw s!"ambiguous result: {d.bind}"
      values := (d.bind, v) :: values
    let node : IRNode :=
      { id := if last then root.id else s!"t{i}", schema := sc,
        operandVals := operands, resultVals := [[v]], propTerms := optionalProps }
    if !last && node.singleResultSource?.isNone then throw s!"unknown nested result type: {d.op}"
    built := built ++ [node]
  let used := built.flatMap nodeAllOperands
  unless built.dropLast.all (fun n => (nodeAllResults n).all used.contains) do
    throw "disconnected result DAG"
  return { name := p.name, lhs, rhs := graph b.inputs (context ++ built) out, propTransforms := copies }

/-- Fail closed before scheduling. Native code is never interpreted by the bridge. -/
def compile (schemas : List OpSchema) (p : DRRPattern) : Except String GraphRewrite :=
  if !p.constraints.all modeledGuard then .error "unmodeled constraints"
  else if !p.supplementalPatterns.isEmpty then .error "supplemental patterns"
  else if (p.sourcePattern ++ p.resultPatterns.flatten).any (·.kind == "native") then .error "native call"
  else if p.benefit < 0 || p.benefit >= 65535 then .error "benefit out of range"
  else match p.sourcePattern.foldlM (bindSource schemas) {} with
    | .error e => .error e
    | .ok b =>
      match p.constraints.mapM (resolveGuard b) with
      | none => .error "unbound or incompatible constraint argument"
      | some guards => (lower schemas p b).map fun rw =>
          { rw with name := p.file ++ "#" ++ p.name, rootOnly := true, guards, benefit := p.benefit.toNat }

/-- Every declared predicate is modeled and resolves in source order under
    the very same SSA and property bindings as the source pattern. -/
def GuardsResolved (schemas : List OpSchema) (p : DRRPattern) (gs : List RewriteGuard) : Prop :=
  p.constraints.all modeledGuard = true ∧ ∃ b,
    p.sourcePattern.foldlM (bindSource schemas) {} = .ok b ∧
    p.constraints.mapM (resolveGuard b) = some gs

theorem compile_sound (schemas : List OpSchema) (p : DRRPattern) (rw : GraphRewrite)
    (h : compile schemas p = .ok rw) :
    GuardsResolved schemas p rw.guards ∧ p.supplementalPatterns = [] ∧
    (∀ n ∈ p.sourcePattern ++ p.resultPatterns.flatten, n.kind ≠ "native") ∧
    rw.rootOnly = true ∧ (rw.benefit : Int) = p.benefit := by
  unfold compile at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i b hb
  split at h <;> try contradiction
  rename_i guards hg
  cases hl : lower schemas p b <;> simp [hl, Except.map] at h
  subst rw
  refine ⟨⟨?_, b, hb, hg⟩, ?_⟩
  · simp_all
  · simp_all
    grind

end DRR
end Essence
