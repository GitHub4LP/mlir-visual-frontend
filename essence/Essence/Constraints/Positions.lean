module

public import Essence.Constraints.Shared
public import Essence.Term.Partition
import all Essence.Term
import all Essence.IR

/-! Specialize a family of comparisons to positions supplied by a method.
    Every comparison reads the same private tuple of position variables. -/

public section
namespace Essence.PositionBinding

def bindGroup (r : VarId) (xs : List VarId) : List Constraint :=
  .rangeLenEq r (.const xs.length) ::
    xs.zipIdx.map fun (v, i) => .rangeAt r (.const i) v

theorem bindGroup_iff (ρ : Env) (r : VarId) (xs : List VarId) :
    satCore ρ (bindGroup r xs) ↔ ρ.rVal r = xs.map ρ.tVal := by
  simp only [satCore, bindGroup, List.mem_cons, forall_eq_or_imp, satConstraint, IntExpr.eval,
    List.forall_mem_map]
  constructor
  · rintro ⟨len, ok⟩
    apply List.ext_getElem (by simp; omega)
    intro i hi hj
    have hx : i < xs.length := by simpa using hj
    have he := ok (xs[i], i) (List.mem_zipIdx_iff_getElem?.mpr (by simp [hx]))
    simpa [satConstraint, IntExpr.eval, List.getElem?_eq_getElem hi] using he.2
  · intro eq
    refine ⟨by simp [eq], ?_⟩
    rintro ⟨x,i⟩ hi
    have hx : xs[i]? = some x := List.mem_zipIdx_iff_getElem?.mp hi
    simp [eq, hx]

abbrev Groups := List (VarId × List VarId)

def facts (gs : Groups) (tests : List GroupRelation) : List Constraint :=
  let refs := (gs.flatMap Prod.snd).map BindingRef.term
  gs.flatMap (fun (r, xs) => bindGroup r xs) ++ tests.map (.relate · refs)

theorem facts_iff (ρ : Env) (gs : Groups) (tests : List GroupRelation) :
    satCore ρ (facts gs tests) ↔
      (∀ g ∈ gs, ρ.rVal g.1 = g.2.map ρ.tVal) ∧
        ∀ p ∈ tests, p.checkGroups ((gs.flatMap fun g => ρ.rVal g.1).map (fun t => [t])) := by
  have same (h : ∀ g ∈ gs, ρ.rVal g.1 = g.2.map ρ.tVal) :
      ((gs.flatMap Prod.snd).map BindingRef.term).map (BindingRef.values ρ.tVal ρ.rVal) =
      (gs.flatMap fun g => ρ.rVal g.1).map (fun t => [t]) := by
    have eq := List.map_congr_left (f := fun g : VarId × List VarId => ρ.rVal g.1)
      (g := fun g => g.2.map ρ.tVal) h
    simp [List.flatMap_def, eq, Function.comp_def, BindingRef.values]
  have bindings : satCore ρ (gs.flatMap fun g => bindGroup g.1 g.2) ↔
      ∀ g ∈ gs, ρ.rVal g.1 = g.2.map ρ.tVal := by
    simp only [satCore, List.forall_mem_flatMap, ← bindGroup_iff]
  have both (a b : List Constraint) : satCore ρ (a ++ b) ↔ satCore ρ a ∧ satCore ρ b := by
    simp [satCore, or_imp, forall_and]
  rw [facts, both, bindings]
  apply and_congr_right
  intro h
  simp only [satCore, List.forall_mem_map, satConstraint, same h]

structure Claim where
  provider : String
  methods : List String
  test : GroupRelation
  storage : Bool := false

def reserve (s : OpSchema) := s.reservedTerms ++ s.formula.support.tVars

def member (s : OpSchema) (i : Nat) : VarId :=
  VarId.freshPrefix (reserve s) ++ toString i

theorem member_fresh (s : OpSchema) (i : Nat) :
    member s i ∉ s.reservedTerms ++ s.formula.support.tVars :=
  VarId.freshPrefix_not_mem _ _

/-- A positional answer may factor through whole groups. Verify the proposed
    factorization by replaying it, including order and multiplicity. -/
def lift? (sizes : List Nat) (columns : List (List Nat)) : Option (List (List Nat)) :=
  let groups := columns.map fun col => (col.map (slotOf sizes)).eraseDups
  if columns.all (!·.isEmpty) && groups.flatten.all (· < sizes.length) &&
      groups.map (Rows.column (Rows.positions sizes)) == columns then some groups
  else none

theorem lift_exact {ns cols plan} (ok : lift? ns cols = some plan)
    {α : Type} (read : Nat → α) :
    plan.map (Rows.column ((Rows.positions ns).map (List.map read))) =
      cols.map (List.map read) := by
  simp only [lift?] at ok
  split at ok <;> try contradiction
  rename_i eq
  have same := eq_of_beq (Bool.and_eq_true_iff.mp eq).2
  rw [← Option.some.inj ok, Rows.column_map, ← List.map_map, same]

private def emitted (s : OpSchema) (ins outs : List Nat) (claims : List Claim) :
    List Constraint × SegmentMech × List (List (List Nat)) :=
  let ports := s.operands ++ s.results
  let sizes := ins ++ outs
  match claims.mapM (fun c => lift? sizes c.test.columns) with
  | some plans =>
    let refs := ports.map fun (p : PortSlot) => BindingRef.range p.rangeVar
    let core := claims.zipWith (fun (c : Claim) cols => Constraint.relate { c.test with columns := cols } refs) plans
    (core, { s.mechanisms.segment with alignments := plans }, plans)
  | none =>
    let gs := (ports.map PortSlot.rangeVar).zip ((Rows.positions sizes).map (List.map (member s)))
    (facts gs (claims.map Claim.test),
      { s.mechanisms.segment with observed? := some (ins, outs) }, claims.map fun (c : Claim) => c.test.columns)

#print axioms lift_exact

/-- A storage bound is a separate premise. It covers every result position.
    A type relation alone supplies no information about storage. -/
def sources (ins outs : List Nat) (claims : List Claim) :
    Except String (Option (List AliasingEdge)) := do
  let bounds := claims.filter (·.storage)
  if bounds.isEmpty then return none
  let mut edges := []
  for b in bounds do
    let [os, rs] := b.test.columns | throw "Expected input and result positions for a storage bound"
    unless os.length == rs.length && os.all (· < ins.sum) &&
        rs.all (fun r => ins.sum ≤ r && r < ins.sum + outs.sum) do
      throw "Invalid storage positions"
    edges := edges ++ os.zipWith (fun o r => AliasingEdge.mk (r - ins.sum) o) rs
  unless (List.range outs.sum).all (edges.map AliasingEdge.resultSlot).contains do
    throw "Incomplete storage bound"
  return some edges

def projected (sizes : List Nat × List Nat) (es : List AliasingEdge) :=
  (es.map (AliasingEdge.project sizes)).eraseDups

theorem projected_iff (sizes : List Nat × List Nat) (es : List AliasingEdge) (a : AliasingEdge) :
    a ∈ projected sizes es ↔ ∃ x ∈ es, x.project sizes = a := by
  simp [projected]

#print axioms projected_iff

/-- Preserve the mapping as an explicit requirement on every subsequent use. -/
def apply (s : OpSchema) (ins outs : List Nat) (claims : List Claim) : Except String OpSchema := do
  if claims.isEmpty then return s
  if s.mechanisms.segment.observed?.isSome || !s.mechanisms.segment.alignments.isEmpty then
    throw "Duplicate position evidence"
  let widths := ins ++ outs
  unless s.operands.length == ins.length && s.results.length == outs.length do
    throw "Position evidence requires the declared slot layout"
  for c in claims do
    let cols := c.test.columns
    unless !c.provider.isEmpty && !c.methods.isEmpty && c.methods.all (!·.isEmpty) && !cols.isEmpty &&
        cols.flatten.all (· < widths.sum) && (Rows.align cols).isSome do
      throw "Invalid alignment in position evidence"
  let checks := claims.flatMap fun c => c.methods.map fun method =>
    EnvironmentUse.interface s.dialect s.name c.provider (some method)
  let mut effect := s.mechanisms.effect
  if let some edges ← sources ins outs claims then
    unless effect.forwarding.isEmpty && effect.elements.isNone do
      throw "Storage bound would replace independent element or forwarding evidence"
    effect := { effect with aliasing := projected (ins, outs) edges }
  let (core, segment, plans) := emitted s ins outs claims
  let hooks := claims.zipWith (fun c cols =>
    OpaquePred.mk s!"role:{reprStr (s.dialect, s.name, c.provider, c.methods, c.storage, segment.observed?, cols, c.test.scope, c.test.aspects)}"
      s.contract.terms [] s.contract.ranges) plans
  let extra : Formula := ⟨core, hooks⟩
  return { s with formula := s.formula.append extra, dependencies := (s.dependencies ++ checks).eraseDups,
                  mechanisms.segment := segment, mechanisms.effect := effect }

#print axioms bindGroup_iff
#print axioms facts_iff
#print axioms member_fresh

end Essence.PositionBinding
