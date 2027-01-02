module

public import Essence.IR.ControlFlow
public import Essence.Morphism.Call

/-! Check call, region and successor obligations against a common assignment of value domains. -/

public section

namespace Essence

/-- Check precisely the pairs selected by the routing contract. A custom
    compatibility method does not justify either type equality or rejection. -/
@[expose] def regionOpCoConvVerdictNode (valDom : ValueId → TermConstraint) (n : IRNode) : Verdict :=
  if n.regions.isEmpty then .accept else
  let pairs := n.regionOrigins
  let agreement := Verdict.all (pairs.map fun (dst, src) =>
    domainAgreementVerdict (valDom src) (valDom dst))
  match n.schema.mechanisms.flow.routing with
  | .pending => .unknown
  | .observed plan | .declared plan =>
    if !plan.fits n.transferTable then .reject
    else if plan.exact || pairs.isEmpty then agreement else .unknown
  | .positional =>
    let edges := n.schema.mechanisms.flow.regionBranches
    if edges.isEmpty && !n.schema.mechanisms.interfaces.isLoopLike then .accept
    else if edges.any (·.compatMode != .exact) then .unknown
    else if n.transferTable.inputs.tail.any (·.length != (nodeAllResults n).length) then .reject
    else agreement

/-- Resolve the destination even when forwarding is unknown. A known
    produced prefix contributes to arity but has no source operand. -/
def successorCoConvVerdictBlock (r : IRRegion) (valDom : ValueId → TermConstraint)
    (b : IRBlock) : Verdict :=
  match r.kind with
  | .graphRegion => .accept
  | .ssaCFG =>
      match blockTerminator? b with
      | none => .accept
      | some term =>
          Verdict.all (term.successors.map fun (targetBid, fwdVals) =>
            match r.blocks.find? (fun tb => tb.id == targetBid) with
            | none => .reject
            | some tb =>
                if !fwdVals.fits tb.args.length then .reject
                else if fwdVals.mode != .exact then .unknown
                else
                  Verdict.all ((fwdVals.values.zip (tb.args.drop fwdVals.produced)).map fun (fv, ba) =>
                    domainAgreementVerdict (valDom fv) (valDom ba)))

/-- Acceptance entails a resolved mapping with the right total arity and
    semantic domain inclusion for each explicitly forwarded argument. -/
theorem successorCoConvVerdictBlock_accept_sound (r : IRRegion)
    (valDom : ValueId → TermConstraint) (b : IRBlock) (term : IRNode)
    (hcfg : r.kind = .ssaCFG)
    (hterm : blockTerminator? b = some term)
    (hacc : successorCoConvVerdictBlock r valDom b = .accept) :
    ∀ edge ∈ term.successors,
      ∃ tb, r.blocks.find? (fun x => x.id == edge.1) = some tb ∧
        edge.2.mode = .exact ∧ edge.2.produced + edge.2.values.length = tb.args.length ∧
        ∀ p ∈ edge.2.values.zip (tb.args.drop edge.2.produced),
          ∀ ρ t, satTermC ρ t (valDom p.1) → satTermC ρ t (valDom p.2) := by
  intro edge hedge
  unfold successorCoConvVerdictBlock at hacc
  rw [hcfg, hterm] at hacc
  rw [Verdict.all_accept_iff] at hacc
  have h1 := hacc _ (List.mem_map.mpr ⟨edge, hedge, rfl⟩)
  dsimp only at h1
  cases hfind : r.blocks.find? (fun tb => tb.id == edge.1) with
  | none => rw [hfind] at h1; cases h1
  | some tb =>
      rw [hfind] at h1
      dsimp only at h1
      split at h1
      · cases h1
      · rename_i hlen
        split at h1
        · cases h1
        rename_i mode
        simp only [bne_iff_ne, Decidable.not_not] at mode
        simp [SuccessorArgs.fits, mode] at hlen
        rw [Verdict.all_accept_iff] at h1
        refine ⟨tb, rfl, mode, hlen, ?_⟩
        intro p hp ρ t hsat
        have hpV := h1 _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
        exact (domainAgreementVerdict_sound (valDom p.1) (valDom p.2)).1 hpV ρ t hsat

def callSiteCoConvVerdictRegion (isSymTab : Bool) (symTab? : Option IRRegion)
    (valDom : ValueId → TermConstraint) (r : IRRegion) : Verdict :=
  Verdict.all ((r.symbolSites isSymTab symTab?).map fun s =>
    callSiteCoConvVerdictNode s.table valDom s.node)

mutual
def regionOpCoConvVerdictRegion (valDom : ValueId → TermConstraint) (r : IRRegion) : Verdict :=
  regionOpCoConvVerdictBlocks valDom r.blocks
termination_by sizeOf r

def regionOpCoConvVerdictBlocks (valDom : ValueId → TermConstraint) : List IRBlock → Verdict
  | [] => .accept
  | ⟨_, _, nodes⟩ :: bs =>
      Verdict.and (regionOpCoConvVerdictNodes valDom nodes)
                  (regionOpCoConvVerdictBlocks valDom bs)
termination_by bs => sizeOf bs

def regionOpCoConvVerdictNodes (valDom : ValueId → TermConstraint) : List IRNode → Verdict
  | [] => .accept
  | n :: ns =>
      have := n.sizeOf_regions_lt
      Verdict.and (regionOpCoConvVerdictNode valDom n)
        (Verdict.and (regionOpCoConvVerdictRegions valDom n.regions)
                     (regionOpCoConvVerdictNodes valDom ns))
termination_by ns => sizeOf ns

def regionOpCoConvVerdictRegions (valDom : ValueId → TermConstraint) : List IRRegion → Verdict
  | [] => .accept
  | r :: rs =>
      Verdict.and (regionOpCoConvVerdictRegion valDom r)
                  (regionOpCoConvVerdictRegions valDom rs)
termination_by rs => sizeOf rs
end

mutual
def successorCoConvVerdictRegion (valDom : ValueId → TermConstraint) (r : IRRegion) : Verdict :=
  let here := Verdict.all (r.blocks.map (successorCoConvVerdictBlock r valDom))
  Verdict.and here (successorCoConvVerdictBlocks valDom r.blocks)
termination_by sizeOf r

def successorCoConvVerdictBlocks (valDom : ValueId → TermConstraint) : List IRBlock → Verdict
  | [] => .accept
  | ⟨_, _, nodes⟩ :: bs =>
      Verdict.and (successorCoConvVerdictNodes valDom nodes)
                  (successorCoConvVerdictBlocks valDom bs)
termination_by bs => sizeOf bs

def successorCoConvVerdictNodes (valDom : ValueId → TermConstraint) : List IRNode → Verdict
  | [] => .accept
  | n :: ns =>
      have := n.sizeOf_regions_lt
      Verdict.and (successorCoConvVerdictRegions valDom n.regions)
                  (successorCoConvVerdictNodes valDom ns)
termination_by ns => sizeOf ns

def successorCoConvVerdictRegions (valDom : ValueId → TermConstraint) : List IRRegion → Verdict
  | [] => .accept
  | r :: rs =>
      Verdict.and (successorCoConvVerdictRegion valDom r)
                  (successorCoConvVerdictRegions valDom rs)
termination_by rs => sizeOf rs
end

/-- Unified three-valued Co-Conversion Obligation report across all three cross-boundary
    synchronization dimensions (call-site ↔ callee, region parent ↔ yield, CFG branch ↔ successor). -/
structure CoConversionReport where
  verdict          : Verdict := .accept
  callSiteVerdict  : Verdict := .accept
  regionVerdict    : Verdict := .accept
  successorVerdict : Verdict := .accept
  deriving DecidableEq, Repr

/-- Evaluate all three unified co-conversion obligations on composite `c` under `valDom`. -/
def checkCoConversionObligations (c : CompositeDef) (valDom : ValueId → TermConstraint) :
    CoConversionReport :=
  let csV := callSiteCoConvVerdictRegion c.boundary.isSymbolTable none valDom c.body
  let rgV := regionOpCoConvVerdictRegion valDom c.body
  let scV := successorCoConvVerdictRegion valDom c.body
  { verdict          := Verdict.and csV (Verdict.and rgV scV)
    callSiteVerdict  := csV
    regionVerdict    := rgV
    successorVerdict := scV }

theorem checkCoConversionObligations_accept_iff (c : CompositeDef)
    (valDom : ValueId → TermConstraint) :
    (checkCoConversionObligations c valDom).verdict = .accept ↔
    (checkCoConversionObligations c valDom).callSiteVerdict = .accept ∧
    (checkCoConversionObligations c valDom).regionVerdict = .accept ∧
    (checkCoConversionObligations c valDom).successorVerdict = .accept := by
  unfold checkCoConversionObligations
  dsimp only
  rw [Verdict.and_accept_iff, Verdict.and_accept_iff]

theorem checkCoConversionObligations_reject_iff (c : CompositeDef)
    (valDom : ValueId → TermConstraint) :
    (checkCoConversionObligations c valDom).verdict = .reject ↔
    (checkCoConversionObligations c valDom).callSiteVerdict = .reject ∨
    (checkCoConversionObligations c valDom).regionVerdict = .reject ∨
    (checkCoConversionObligations c valDom).successorVerdict = .reject := by
  unfold checkCoConversionObligations
  dsimp only
  rw [Verdict.and_reject_iff, Verdict.and_reject_iff]

end Essence
