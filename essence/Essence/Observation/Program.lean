module

public import Essence.Observation.Library
public import Essence.Observation.Export

/-! A standard observation language with symbols determined by declaration,
    grouping and result position. Local laws act on whole tuples. -/

@[expose] public section

namespace Essence.Observation

def signature : FirstOrder.Language where
  Functions _ := Symbol
  Relations _ := String

instance (n : Nat) : DecidableEq (signature.Functions n) := inferInstanceAs (DecidableEq Symbol)

def Symbol.ofSchema (s : OpSchema) (inputs outputs : List Nat) (i : Fin outputs.sum) :
    signature.Functions (inputs.sum + (fields s).length) :=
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

def premises (s : OpSchema) (arity : Nat) (conditions : List (String × List Nat)) :
    Option (List (Premise signature (Fin arity))) :=
  conditions.mapM fun (label, args) => do
    let some select := selection args.length arity args | none
    let pred : signature.Relations args.length := label
    return (⟨s.fullName ++ "." ++ label,
      FirstOrder.Language.Relations.formula pred fun i => .var (select i)⟩ : Premise signature (Fin arity))

namespace Action

/-- Extend a positional substitution by identity on the declared parameters. -/
def withFields {n} (σ : Fin n → Fin n) (k : Nat) : Fin (n + k) → Fin (n + k) :=
  Fin.append (fun i => Fin.castAdd k (σ i)) (Fin.natAdd n)

theorem withFields_data {n} (σ : Fin n → Fin n) (k : Nat) (i : Fin n) :
    withFields σ k (Fin.castAdd k i) = Fin.castAdd k (σ i) := by simp [withFields]

theorem withFields_fixed {n k} (σ : Fin n → Fin n) (i : Fin k) :
    withFields σ k (Fin.natAdd n i) = Fin.natAdd n i := by simp [withFields]

#print axioms withFields_data
#print axioms withFields_fixed

/-- Build equations outⱼ(x) = outᵢ(σ x) for the declared specialization.
    Invalid references never create partial laws. -/
def register (a : Action) (s : OpSchema) (laws : Laws signature) : Option (Laws signature) := do
  guard (fitsGroups s.operands a.inputs && fitsGroups s.results a.outputs)
  let n := a.inputs.sum
  let m := a.outputs.sum
  let some σ := selection n n a.arguments | none
  let some ρ := selection m m a.results | none
  let k := (fields s).length
  let guards ← premises s (n + k) a.conditions
  let symbols := Symbol.ofSchema s a.inputs a.outputs
  return laws.transport symbols (withFields σ k) ρ guards

end Action

end Essence.Observation
