module

public import Essence.Composition.Extent
public import Essence.IR.Subdivision

/-! Fix an incidence structure without committing the graph to the types
    of a search witness. Only a group's length is needed to list its uses. -/

@[expose] public section

namespace Essence.Wiring

abbrev BuildResult := Except (Verdict × String)

abbrev Shape := List Nat × List Nat

structure Part where
  node : IRNode
  sizes : Option Shape := none
  outputSizes : Option (List Nat) := none
  groupWidths : List (Nat × Nat) := []
  minimum : Nat × Nat := (0, 0)

def Part.occurrence (p : Part) : Occurrence :=
  let n := p.node
  let terms := n.schema.properties.flatMap fun field => field.bindings n.propTerms n.propTypes
  ⟨n.id, n.schema, { terms }⟩

def Part.fixed (p : Part) :=
  p.sizes.orElse fun _ => p.node.schema.mechanisms.segment.observed?

def Part.ranges (p : Part) (side : OpSchema → List PortSlot) :=
  (side p.node.schema).map (fun slot => nsVar p.node.id (Assignment.original slot.rangeVar))

def Part.sizeFacts (p : Part) : List Constraint :=
  let facts (rs : List VarId) (ns : List Nat) :=
    rs.zipWith (fun r n => Constraint.rangeLenEq r (.const (Int.ofNat n))) ns
  let lower := if p.minimum == (0, 0) then [] else
    let s := p.node.schema.withPortLaws.withWidths
    PortLayout.requireExtent s s.operands p.minimum.1 ++ PortLayout.requireExtent s s.results p.minimum.2
  let ins := p.ranges OpSchema.operands
  let routed := p.groupWidths.filterMap fun (i, width) =>
    ins[i]?.map fun r => Constraint.rangeLenEq r (.const width)
  routed ++ facts ins ((p.fixed.map Prod.fst).getD []) ++
    facts (p.ranges OpSchema.results) ((p.fixed.map Prod.snd).getD (p.outputSizes.getD [])) ++
    lower.map (Constraint.mapVars (nsVar p.node.id ∘ Assignment.original))

def Part.valid (p : Part) (ns : Shape) : Bool :=
  let s := p.node.schema
  s.inputLayout.accepts ns.1 && s.outputLayout.accepts ns.2 &&
    s.mechanisms.segment.observed?.all (· == ns) && p.outputSizes.all (· == ns.2) &&
    p.minimum.1 ≤ ns.1.sum && p.minimum.2 ≤ ns.2.sum &&
    p.groupWidths.all fun (i, width) => ns.1[i]? == some width

structure Sized where
  node : IRNode
  shape : Shape
  chosen : Bool

def Part.check (p : Part) : Except String Unit := do
  let n := p.node
  unless n.operandVals.isEmpty && n.resultVals.isEmpty && n.regions.isEmpty && n.successors.isEmpty do
    throw s!"Expected a declaration without attached IR for '{n.id}'"
  let fields := n.schema.properties
  for d in n.schema.mechanisms.segment.subdivisions do
    let some field := fields.find? (·.name == d.field) | throw s!"Missing length field {d.field}"
    if let some t := field.payload n.propTerms then
      unless (Subdivision.decode t).isSome do
        throw s!"Invalid length in {n.id}.{d.field}"
  let supplied := n.propTerms.map Prod.fst
  unless supplied.Nodup && (n.propTypes.map Prod.fst).Nodup &&
      supplied.all (fun k => fields.any (·.name == k)) &&
      n.propTypes.all (fun t => (n.propTerms.lookup t.1).join.isSome) do
    throw s!"Invalid property bindings on '{n.id}'"

def Part.fromModel (p : Part) (ρ : Env) : Shape :=
  let η := localEnv ρ p.node.id
  (PortLayout.sizes p.node.schema.operands η, PortLayout.sizes p.node.schema.results η)

def Part.known? (p : Part) (cs : List Constraint) : Option Shape := do
  if let some sizes := p.fixed then return sizes
  let sizes (rs : List VarId) := rs.mapM fun r => do
    let some (.const n) := rangeLength? cs r | none
    guard (0 ≤ n)
    return n.toNat
  return (← sizes (p.ranges OpSchema.operands), ← sizes (p.ranges OpSchema.results))

/-- Explicit and entailed widths take precedence. A model-selected
    topology is one admissible choice, never a universal arity law. -/
def Part.choose (p : Part) (cs : List Constraint) (model? : Option Env) : BuildResult Sized := do
  let fixed := p.known? cs
  let some ns := fixed.orElse (fun _ => model?.map p.fromModel) |
    throw (.unknown, s!"Undetermined group sizes for '{p.node.id}'")
  unless p.valid ns do throw (.reject, s!"Inconsistent group sizes for '{p.node.id}'")
  return ⟨p.node, ns, fixed.isNone⟩

theorem Part.choose_valid {p : Part} {cs model? s} (ok : p.choose cs model? = .ok s) :
    s.node = p.node ∧ p.valid s.shape ∧
      (s.chosen → ∃ ρ, model? = some ρ ∧ s.shape = p.fromModel ρ) := by
  unfold choose at ok
  dsimp only at ok
  split at ok <;> try contradiction
  rename_i ns found
  split at ok <;> try contradiction
  cases ok
  refine ⟨rfl, by assumption, ?_⟩
  intro h
  simp only [Option.isNone_iff_eq_none] at h
  simp [h, Option.map_eq_some_iff] at found
  obtain ⟨ρ, model, rfl⟩ := found
  exact ⟨_, model, rfl⟩

/-- Include read demands from the public boundary in the same query.
    Sharing an input gives its uses one common type. -/
def demands (ns : List Occurrence) (inputs : List (List Endpoint)) (outputs : List Endpoint) :
    Except String (List Edge) := do
  let args ← inputs.mapM fun group => do
    let some first := group.head? | return []
    let port ← first.resolve ns OpSchema.operands
    group.mapM fun e => do return (port, ← e.resolve ns OpSchema.operands)
  let results ← outputs.mapM fun e => do
    let port ← e.resolve ns OpSchema.results
    return (port, port)
  return args.flatten ++ results

def shapeProblem (ps : List Part) (edges : List Edge) (rounds : Nat) :=
  let rs := ps.flatMap fun p => p.ranges OpSchema.operands ++ p.ranges OpSchema.results
  let f := formula (ps.map Part.occurrence) edges
  canonicalize ⟨[], [], rs⟩ (f.append ⟨ps.flatMap Part.sizeFacts, []⟩) rounds

def chooseShapes (ps : List Part) (edges : List Edge) (rounds : Nat := 8) : BuildResult (List Sized) := do
  let c := shapeProblem ps edges rounds
  if c.unsat then throw (.reject, "Inconsistent wiring constraints")
  let model? := if ps.all (fun p => (p.known? c.formula.core).isSome) then none else
    Concrete.findModel? [] c.formula.core
  ps.mapM (fun p => p.choose c.formula.core model?)

/-- If any layout needs search, all its free widths come from the same
    checked assignment. No instance may choose its own independent model. -/
theorem chooseShapes_sound {ps edges k result} (ok : chooseShapes ps edges k = .ok result) :
    let cs := (shapeProblem ps edges k).formula.core
    ∃ sample : Option Env, (∀ ρ, sample = some ρ → satCore ρ cs) ∧
      List.Forall₂ (fun p s => p.choose cs sample = .ok s) ps result := by
  intro cs
  unfold chooseShapes at ok
  dsimp only at ok
  split at ok <;> try contradiction
  refine ⟨_, ?_, List.mapM_eq_ok_iff_forall₂.mp ok⟩
  intro ρ found
  split at found <;> try contradiction
  exact (Concrete.findModel_sound found).2

#print axioms chooseShapes_sound
#print axioms Part.choose_valid

end Essence.Wiring
