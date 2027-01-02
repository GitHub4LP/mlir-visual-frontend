module

public import Essence.IR.SignatureRows
public import Essence.Morphism.ModuleSignature

/-! A converted declaration can supply domains before its caller supplies
    the types of the new SSA definitions. Resolve only such open fields. -/

@[expose] public section

namespace Essence.ModuleSignature

/-- With no provider, only a type forced by the domain can be used.
    A present empty row instead forces the empty tuple. -/
def realize (typeOf : ValueId → Option Term) (rows : List (List ValueId))
    (ds : List TermConstraint) : Option (List Term) :=
  (FunctionSig.common? typeOf rows (TermConstraint.fixedParams? ds)).filter
    fun ts => termSatParamsConst ts ds

theorem realize_sound {typeOf rows ds ts} (ok : realize typeOf rows ds = some ts) :
    (∀ vs ∈ rows, List.Forall₂ (fun v t => typeOf v = some t) vs ts) ∧
    (∀ ρ, satTermCParams ρ ts ds) ∧
    (∀ ρ us, rows = [] → satTermCParams ρ us ds → us = ts) := by
  obtain ⟨read, check⟩ := Option.filter_eq_some_iff.mp ok
  obtain ⟨fixed, all⟩ := (FunctionSig.common_iff ..).mp read
  exact ⟨all, fun ρ => termSatParamsConst_sound ρ _ _ check,
    fun ρ us h sat => TermConstraint.fixedParams_sound ρ ds us ts sat (fixed h)⟩

def complete (typeOf : ValueId → Option Term) (n : IRNode) : Except String IRNode := do
  let some (ins, outs) := n.signatureDomains? | return n
  let err := s!"unresolved callable signature on {n.id}"
  let some cal := n.schema.mechanisms.symbol.callable? | throw err
  let some body := n.regions[cal.regionIdx]? | throw err
  let some inputs := realize typeOf (body.blocks.head?.map IRBlock.args).toList ins
    | throw (err ++ " at the entry")
  let some outputs := realize typeOf body.returnRows outs
    | throw (err ++ " at the returns")
  let t := encodeFunctionSig ⟨inputs, outputs⟩
  if n.propTerms.any (fun (k, v) => k == n.signatureKey && v.any (· != t)) then
    throw s!"conflicting signature on {n.id}"
  return setNodeProp { n with signatureDomains? := none } n.signatureKey t

def completeRegion (typeOf : ValueId → Option Term) (r : IRRegion) : Except String IRRegion := do
  let blocks ← r.blocks.attach.mapM fun b => do
    let nodes ← b.val.nodes.attach.mapM fun n => do
      let regions ← n.val.regions.attach.mapM fun child => completeRegion typeOf child.val
      complete typeOf { n.val with regions }
    return { b.val with nodes }
  return { r with blocks }
termination_by sizeOf r
decreasing_by
  have := r.sizeOf_blocks_lt
  have := b.val.sizeOf_nodes_lt
  have := n.val.sizeOf_regions_lt
  have := List.sizeOf_lt_of_mem b.property
  have := List.sizeOf_lt_of_mem n.property
  have := List.sizeOf_lt_of_mem child.property
  omega

#print axioms realize_sound

end Essence.ModuleSignature
