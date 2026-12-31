module

public import Essence.Flow.Routing
public import Essence.Term.Rows
public import Essence.Term.Partition
import Mathlib.Data.List.SplitLengths
import all Essence.Term.Partition

/-! Transport positional selections through arbitrary ordered expansions.
    Equal totals do not suffice. Every linked pair must have the same width. -/

public section
namespace Essence.Rows

def expand (widths indices : List Nat) := column (positions widths) indices

private theorem partition_map {α β : Type} (ns : List Nat) (xs : List α) (f : α → β) :
    (ns.splitLengths xs).map (List.map f) = ns.splitLengths (xs.map f) := by
  induction ns generalizing xs <;> simp [List.splitLengths, ← List.map_take, ← List.map_drop, *]

private theorem split_all {α : Type} (groups : List (List α)) :
    (groups.map List.length).splitLengths groups.flatten = groups := by
  induction groups <;> simp [*]

/-- Reading a selection after splitting each position recovers exactly the
    concatenation of the selected images, including repetitions and erasures. -/
theorem expand_read {α : Type} (groups : List (List α)) (indices : List Nat) :
    (expand (groups.map List.length) indices).filterMap (groups.flatten[·]?) =
      column groups indices := by
  let lookup := fun i : Nat => groups.flatten[i]?
  have mapped (xs : List α) :
      (List.range xs.length).map (fun i => xs[i]?) = xs.map some := by
    apply List.ext_getElem <;> simp
  have full : (positions (groups.map List.length)).map (List.map lookup) =
      groups.map (List.map some) := by
    unfold positions lookup
    rw [partition_map, ← List.length_flatten, mapped, ← partition_map, split_all]
  have eq := congrFun (column_map lookup (positions (groups.map List.length))) indices
  rw [full, column_map] at eq
  change (column groups indices).map some =
    (expand (groups.map List.length) indices).map lookup at eq
  have cleaned := congrArg (List.filterMap id) eq
  simpa [List.filterMap_map, Function.comp_def, lookup] using cleaned.symm

#print axioms expand_read

end Essence.Rows

namespace Essence

def Endpoint.expand (e : Endpoint) (sizes : List (List Nat)) : Endpoint :=
  { e with indices := Rows.expand (sizes[e.point]?.getD []) e.indices }

def RegionTransfer.expand (r : RegionTransfer) (sizes : TransferTable Nat Nat) : RegionTransfer :=
  ⟨r.source.expand sizes.inputs, r.target.expand sizes.outputs⟩

def RegionTransfer.aligned (r : RegionTransfer) (sizes : TransferTable Nat Nat) :=
  r.source.read sizes.inputs == r.target.read sizes.outputs

def RoutingPlan.expand? (p : RoutingPlan) (sizes : TransferTable Nat Nat) : Option RoutingPlan :=
  let result := { p with inputs := sizes.inputs.map List.sum, outputs := sizes.outputs.map List.sum
                         edges := p.edges.map (·.expand sizes) }
  if p.fits sizes && p.edges.all (·.aligned sizes) && result.valid then some result else none

theorem RoutingPlan.expand_sound {p q : RoutingPlan} {sizes : TransferTable Nat Nat}
    (h : p.expand? sizes = some q) :
    p.fits sizes ∧ q.valid ∧ q.edges = p.edges.map (·.expand sizes) ∧
      ∀ e ∈ p.edges, e.source.read sizes.inputs = e.target.read sizes.outputs := by
  simp only [expand?] at h
  split at h <;> try contradiction
  rename_i ok
  simp only [Bool.and_eq_true, List.all_eq_true, RegionTransfer.aligned, beq_iff_eq] at ok
  exact Option.some.inj h ▸ ⟨ok.1.1, ok.2, rfl, ok.1.2⟩

#print axioms RoutingPlan.expand_sound

end Essence
