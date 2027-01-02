module

public import Essence.Composition.Shape
public import Essence.IR.Partition
public import Essence.IR.BoundaryTypes
public import Essence.IR.Symbols

/-! A retained use names a definition and forwards an ordered tuple.
    Selecting this convention is an explicit premise on the invocation,
    independent of native interface registration. -/

public section

namespace Essence.Wiring

structure Reference where
  name : String
  boundary : CompositeBoundary

def Reference.ports (r : Reference) : Forwarded :=
  ⟨⟨0, r.boundary.entryValues.length⟩, ⟨0, r.boundary.resultValues.length⟩⟩

def Reference.realized (r : Reference) (p : Part) : Bool :=
  let s := p.node.schema.mechanisms.symbol
  s.sameCallTypes && s.direct?.any (fun (u, f) =>
    resolveNodeSymUsePath? p.node u == some [r.name] && f == r.ports) &&
    p.fixed.any (fun shape => p.valid shape && (shape.1.sum, shape.2.sum) == r.ports.arity)

theorem Reference.realized_iff (r p) : realized r p ↔
    let m := p.node.schema.mechanisms.symbol
    m.sameCallTypes ∧ (∃ u, m.direct? = some (u, r.ports) ∧
      resolveNodeSymUsePath? p.node u = some [r.name]) ∧
    ∃ shape, p.fixed = some shape ∧ p.valid shape ∧
      (shape.1.sum, shape.2.sum) = r.ports.arity := by
  simp [realized, Option.any_eq_true, and_assoc]

private def partition (layout : PortLayout) (count : Nat) (sizes : Option (List Nat))
    (id : String) : BuildResult (List Nat) := do
  let some ns := layout.partition? count sizes
    | throw (if layout.sufficient sizes then .reject else .unknown,
             s!"cannot group the invocation tuple on {id}")
  return ns

def Reference.bind (r : Reference) (p : Part) : BuildResult Part := do
  let n := p.node
  let s := n.schema
  let m := s.mechanisms.symbol
  let [u] := m.symbolUses.filter (fun u => m.invocation? == some .pending || (m.forwarded? u).isSome)
    | throw (.unknown, s!"expected one direct invocation field on {n.id}")
  let key := u.propVar
  let call := Invocation.direct key r.ports
  unless (m.invocation? == some .pending || m.invocation? == some call) &&
      u.source == .localKey && u.scope?.isNone do
    throw (.reject, s!"conflicting invocation roles on {n.id}")
  let ref := Term.atom (.symRef [r.name])
  if n.propTerms.any (fun (k, v) => k == key && v.any (· != ref)) then
    throw (.reject, s!"conflicting reference on {n.id}.{key}")
  let symbol := { m with invocation? := some call, sameCallTypes := true }
  let node := { n with
    schema.mechanisms.symbol := symbol
    propTerms := (key, some ref) :: n.propTerms.filter (·.1 != key) }
  let xs ← partition s.inputLayout r.ports.args.count (p.fixed.map Prod.fst) n.id
  let ys ← partition s.outputLayout r.ports.results.count (p.fixed.map Prod.snd) n.id
  let bound : Part := { p with node, sizes := some (xs, ys) }
  unless r.realized bound do throw (.reject, s!"invalid reference to {r.name} on {n.id}")
  return bound

structure Request extends Part where
  callee : Option Reference := none

def Request.prepare (r : Request) : BuildResult Part :=
  match r.callee with
  | none => .ok r.toPart
  | some ref => ref.bind r.toPart

#print axioms Reference.realized_iff

end Essence.Wiring
