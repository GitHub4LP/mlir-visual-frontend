module

public import Essence.IR.Formula
public import Essence.Unify.Normalize
public import Essence.Unify.Projection
import Essence.Unify.MeetSpec

/-! Project the host constraints onto SSA values and intersect domains for shared positions. -/

@[expose] public section

namespace Essence

mutual
/-- Collect every SSA `ValueId` occurring anywhere in a region (block args, operands,
    results, successor args, and nested regions). -/
def collectAllValsInRegion (r : IRRegion) : List ValueId :=
  collectAllValsInBlocks r.blocks
termination_by sizeOf r

def collectAllValsInBlocks : List IRBlock → List ValueId
  | [] => []
  | ⟨_, args, nodes⟩ :: bs => args ++ collectAllValsInNodes nodes ++ collectAllValsInBlocks bs
termination_by bs => sizeOf bs

def collectAllValsInNodes : List IRNode → List ValueId
  | [] => []
  | n :: ns =>
      have := n.sizeOf_regions_lt
      nodeAllOperands n ++ nodeAllResults n ++
      collectAllValsInRegions n.regions ++ collectAllValsInNodes ns
termination_by ns => sizeOf ns

def collectAllValsInRegions : List IRRegion → List ValueId
  | [] => []
  | r :: rs => collectAllValsInRegion r ++ collectAllValsInRegions rs
termination_by rs => sizeOf rs
end

/-- Collect every SSA `ValueId` occurring in a host `CompositeDef` (boundary + body). -/
def collectAllValsInHost (c : CompositeDef) : List ValueId :=
  let bOps := c.boundary.operands.foldl (fun acc (_, vs) => acc ++ vs) []
  let bRes := c.boundary.results.foldl (fun acc (_, vs) => acc ++ vs) []
  bOps ++ bRes ++ collectAllValsInRegion c.body

/-- External variables preserving EVERY SSA value's `valTVar` in `c`, so `canonicalize`
    computes principal inferred type domains for every internal & boundary SSA value
    across arbitrary nested `RegionBranch` (`scf.if`/`scf.for`) and CFG edges. -/
def hostAllValExtVars (c : CompositeDef) : ExtVars :=
  let base := c.extVars
  { base with tVars := (collectAllValsInHost c).map valTVar ++ base.tVars }

/-- Run `canonicalize` once on `c` preserving all SSA value variables. -/
def inferHostValueDomainCore (c : CompositeDef) (rounds : Nat := 8) : List Constraint :=
  (canonicalize (hostAllValExtVars c) (compositeInlinedFormula c) rounds).formula.core

/-- Pure Lean 4 principal SSA value-domain inference over an entire nested-region host IR. -/
def inferHostValueDomains (c : CompositeDef) (rounds : Nat := 8) : ValueId → TermConstraint :=
  let core := inferHostValueDomainCore c rounds
  fun v => lookupPortDomain core (valTVar v)

/-- **Theorem 13 (`inferHostValueDomains` Soundness)**:
    For EVERY model `ρ` of `(compositeInlinedFormula c).core` and EVERY SSA value `v`
    occurring in `c`, there exists an environment `ρ'` agreeing with `ρ` on `valTVar v`
    such that `ρ.tVal (valTVar v)` satisfies `inferHostValueDomains c rounds v`! -/
theorem inferHostValueDomains_sound (c : CompositeDef) (rounds : Nat)
    (ρ : Env) (hsat : satCore ρ (compositeInlinedFormula c).core)
    (v : ValueId) (hv : v ∈ collectAllValsInHost c) :
    ∃ ρ', ρ'.tVal (valTVar v) = ρ.tVal (valTVar v) ∧
      satTermC ρ' (ρ.tVal (valTVar v)) (inferHostValueDomains c rounds v) := by
  let ext := hostAllValExtVars c
  let Φ := compositeInlinedFormula c
  obtain ⟨ρ', hagree, hsat'⟩ := canonicalize_model ext Φ rounds hsat
  have hmem : valTVar v ∈ ext.tVars :=
    List.mem_append_left _ (List.mem_map_of_mem (f := valTVar) hv)
  have htv : ρ'.tVal (valTVar v) = ρ.tVal (valTVar v) := (hagree.1 (valTVar v) hmem).symm
  refine ⟨ρ', htv, ?_⟩
  simp only [inferHostValueDomains, inferHostValueDomainCore]
  rw [← htv]
  exact lookupPortDomain_sound ρ' (canonicalize ext Φ rounds).formula.core (valTVar v) hsat'

/-- A signature and its SSA use constrain the same value. Even a broad
    nontrivial requirement can coexist with a more precise type. -/
def pickDom (a b : TermConstraint) : TermConstraint :=
  (meetTermC a b).getD (.anyOf [])

theorem pickDom_iff (a b : TermConstraint) (ρ : Env) (t : Term) :
    satTermC ρ t (pickDom a b) ↔ satTermC ρ t a ∧ satTermC ρ t b := by
  rw [pickDom, meetTermC_spec]
  cases meetTermC a b <;> simp [satTermC, satTermCAny]

#print axioms pickDom_iff

end Essence
