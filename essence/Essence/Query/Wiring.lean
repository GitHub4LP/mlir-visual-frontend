import Essence.Composition.Wiring

/-! Resolve declarations before comparing types. Fan-out preserves the
    source identity. Two equal types do not give an operand two sources. -/

namespace Essence
open Wiring

namespace Wiring

structure Endpoint where
  node : NodeId
  slot : Nat
  member : Nat := 0
  deriving DecidableEq, Repr

abbrev Link := Endpoint × Endpoint

def Endpoint.resolve (e : Endpoint) (ns : List Occurrence) (side : OpSchema → List PortSlot) :
    Except String Position := do
  let some n := ns.find? (·.id == e.node) | throw s!"Unknown instance '{e.node}'"
  let some slot := (side n.schema)[e.slot]? | throw s!"Unknown slot {e.slot} of '{e.node}'"
  return ⟨e.node, slot.rangeVar, e.member⟩

def resolve (ns : List Occurrence) (l : Link) : Except String Edge := do
  return (← l.1.resolve ns OpSchema.results, ← l.2.resolve ns OpSchema.operands)

def functional (ls : List Link) :=
  ls.all fun l => ls.all fun r => l.2 != r.2 || l.1 == r.1

theorem functional_iff (ls : List Link) :
    functional ls ↔ ∀ l ∈ ls, ∀ r ∈ ls, l.2 = r.2 → l.1 = r.1 := by
  simp only [functional, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq]
  grind

end Wiring

structure Connection where
  nodes : List Occurrence
  edges : List Edge

namespace Connection

def prepare (ns : List Occurrence) (ls : List Link) : Except String Connection := do
  unless (ns.map (·.id)).Nodup do throw "Repeated instance ID"
  unless ns.all (fun n => n.bindings.publicFor n.schema.contract) do
    throw "Only public term and range variables can be fixed"
  unless functional ls do throw "One operand position has different SSA sources"
  return ⟨ns, ← ls.mapM (resolve ns)⟩

private theorem resolved {ns ls es} (h : List.mapM (resolve ns) ls = .ok es) :
    List.Forall₂ (fun l e => resolve ns l = .ok e) ls es := by
  induction ls generalizing es with
  | nil => simp [List.mapM_nil, pure, Except.pure] at h; subst es; exact .nil
  | cons l ls ih =>
    rw [List.mapM_cons] at h
    cases hl : resolve ns l <;> cases hs : ls.mapM (resolve ns) <;>
      simp [hl, hs, bind, pure, Except.bind, Except.pure] at h
    subst es
    exact .cons hl (ih hs)

theorem prepared {ns ls p} (ok : prepare ns ls = .ok p) :
    p.nodes = ns ∧ (ns.map (·.id)).Nodup ∧ functional ls ∧
      List.Forall₂ (fun l e => resolve ns l = .ok e) ls p.edges := by
  unfold prepare at ok
  simp only [bind, pure] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  cases h : ls.mapM (resolve ns) with
  | error err => simp [h, Except.bind] at ok
  | ok es =>
    simp [h, Except.bind, Except.pure] at ok
    subst p
    exact ⟨rfl, by assumption, by assumption, resolved h⟩

def formula (p : Connection) := Wiring.formula p.nodes p.edges
def ext (p : Connection) := Wiring.ports p.edges
def requirements (p : Connection) := p.nodes.flatMap (·.schema.requirements)
def pending (p : Connection) := p.nodes.any (·.schema.pendingSymbols)

#print axioms Wiring.functional_iff
#print axioms prepared

end Connection
end Essence
