import Essence.Observation.Library
import Essence.Observation.Export

/-! A standard observation language with symbols determined by declaration,
    grouping and result position. Local laws act on whole tuples. -/

namespace Essence.Observation

structure Symbol where
  dialect : DialectName
  name : OpName
  inputs : List Nat
  outputs : List Nat
  position : Nat
  deriving DecidableEq, Repr

def signature : FirstOrder.Language where
  Functions _ := Symbol
  Relations _ := String

instance (n : Nat) : DecidableEq (signature.Functions n) := inferInstanceAs (DecidableEq Symbol)

def Symbol.ofSchema (s : OpSchema) (inputs outputs : List Nat) (i : Fin outputs.sum) :
    signature.Functions inputs.sum :=
  ⟨s.dialect, s.name, inputs, outputs, i.val⟩

/-- A declaration relates two whole tuples. Compile the promised relation
    once at its arity, independent of the operation or dialect. -/
def Laws.transport {L : FirstOrder.Language} [∀ n, DecidableEq (L.Functions n)]
    {n m : Nat} (base : Laws L) (symbols : Fin m → L.Functions n)
    (σ : Fin n → Fin n) (ρ : Fin m → Fin m) (guards : List (Premise L (Fin n))) : Laws L :=
  (List.finRange m).foldl (fun theory i =>
    theory.add (symbols (ρ i)) (.func (symbols i) (fun k => .var (σ k))) guards) base

theorem Laws.transport_sound {L : FirstOrder.Language} [∀ n, DecidableEq (L.Functions n)]
    {M : Type} [L.Structure M] {n m : Nat} {base : Laws L} (valid : base.Holds M)
    (symbols : Fin m → L.Functions n) (σ : Fin n → Fin n) (ρ : Fin m → Fin m)
    (guards : List (Premise L (Fin n)))
    (promise : ∀ x : Fin n → M, (∀ p ∈ guards, p.claim.Realize x) →
      ∀ i, FirstOrder.Language.Structure.funMap (symbols i) (x ∘ σ) =
        FirstOrder.Language.Structure.funMap (symbols (ρ i)) x) :
    (base.transport symbols σ ρ guards).Holds M := by
  unfold transport
  generalize List.finRange m = indices
  induction indices generalizing base with
  | nil => exact valid
  | cons i rest ih =>
    apply ih
    exact holds_add_guarded valid fun x h => (promise x h i).symm

/-- A public input substitution and its promised result correspondence.
    Indices refer to the flattened tuples at the given group sizes. -/
structure Action where
  inputs : List Nat
  outputs : List Nat
  arguments : List Nat
  results : List Nat
  conditions : List (String × List Nat) := []

/-- A checked, total selection. Reordering and repetitions are allowed. -/
def selection (n m : Nat) (positions : List Nat) : Option (Fin n → Fin m) :=
  if h : positions.length = n ∧ ∀ i ∈ positions, i < m then
    some fun i => ⟨positions[i.val]'(h.1.symm ▸ i.isLt), h.2 _ (List.getElem_mem _)⟩
  else none

def fitsGroups (slots : List PortSlot) (sizes : List Nat) : Bool :=
  slots.length == sizes.length &&
    (slots.zip sizes).all fun (p, n) => p.variadicity.validCount n

namespace Action

/-- Build equations outⱼ(x) = outᵢ(σ x) for the declared specialization.
    Invalid references never create partial laws. -/
def register (a : Action) (s : OpSchema) (laws : Laws signature) : Option (Laws signature) := do
  guard (fitsGroups s.operands a.inputs && fitsGroups s.results a.outputs)
  let n := a.inputs.sum
  let m := a.outputs.sum
  let some σ := selection n n a.arguments | none
  let some ρ := selection m m a.results | none
  let guards ← a.conditions.mapM fun (label, args) => do
    let some select := selection args.length n args | none
    let pred : signature.Relations args.length := label
    return (⟨s.fullName ++ "." ++ label,
      FirstOrder.Language.Relations.formula pred fun i => .var (select i)⟩ : Premise signature (Fin n))
  let symbols := Symbol.ofSchema s a.inputs a.outputs
  return laws.transport symbols σ ρ guards

end Action

end Essence.Observation
