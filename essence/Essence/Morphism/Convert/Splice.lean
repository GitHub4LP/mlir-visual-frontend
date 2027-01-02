module

public import Essence.Morphism.Casts
public import Essence.Morphism.Check
public import Essence.Morphism.Instance
public import Essence.Morphism.Hygiene
public import Essence.Morphism.Execution
public import Essence.Morphism.Match
public import Essence.Morphism.Domains

/-! Splice one certified conversion using the same ordered position map as the checker. -/

public section

namespace Essence

/-- Extract flat per-port domains from a derived `OpSchema`'s slots. -/
def flatSlotDomains (core : List Constraint) (slots : List PortSlot) : List TermConstraint :=
  slots.map fun s =>
    match s.elemVar? with
    | some ev => lookupPortDomain core ev
    | none    => .any

/-- A pre-certified `GraphMorphism` paired with its resolved `effBoundary` (induced by `τ` when
    `typeConverter?` is attached) and its derived LHS/RHS port domains. -/
structure CertifiedMorphism where
  verdict     : Verdict
  requireModel : Bool := false
  instanceTypes : List (ValueId × Term) := []
  gm          : GraphMorphism
  effBoundary : BoundaryMorphism
  lhsOpDom    : List TermConstraint
  lhsResDom   : List TermConstraint
  rhsOpDom    : List TermConstraint
  rhsResDom   : List TermConstraint

/-- The checked correspondence supplies RHS positions for values, fresh
    names and domains alike. A created port never consumes a matched value. -/
private def spliceSide {src tgt : CompositeBoundary} (τ : Tau src tgt) (side : PortSide)
    (castSchema : OpSchema) (pfx : String) (valDom : ValueId → TermConstraint)
    (gm : GraphMorphism) (host rhs : List ValueId) (lhsDom rhsDom declared : List TermConstraint)
    (mask : List Bool) (changesTypes : Bool) : Option (List IRNode × SSAMap) := do
  let input := side == .input
  let tag := if input then "src" else "tgt"
  let fresh := fun i => if input then s!"%{pfx}_sc_{i}" else s!"%{pfx}_tc_{i}"
  let domain := fun i => pickDom (rhsDom[i]?.getD .any) (declared[i]?.getD .any)
  let mut casts := []
  let mut bindings := []
  for (v, i) in host.zipIdx do
    let (positions, direct) := τ.route side i mask changesTypes
    if positions.isEmpty then continue
    let values ← positions.mapM (fun j => rhs[j]?)
    if direct then
      bindings := bindings ++ values.zip [v]
    else
      let temps := positions.map fresh
      let source := lhsDom[i]?.getD .any
      let dom := pickDom source (valDom v)
      let mut targets := positions.map domain
      if let some expected := gm.typeConverter?.bind (fun tc => matchTypeConversionMany tc.rules source) then
        targets ← (targets.zip expected).mapM fun (d, e) => meetTermC d e
      casts := casts ++ [materializeBoundaryCast castSchema s!"{pfx}_{tag}_cast_{i}"
        input v temps dom targets]
      bindings := bindings ++ values.zip temps
  for q in τ.created do
    if q.side != side then continue
    let i := q.index
    let value ← rhs[i]?
    -- Created results are supplied by the RHS itself and remain private.
    -- Only inputs need an external provider. A nullary cast is provisional.
    if input then
      let cast := mkCastNode castSchema s!"{pfx}_create_{i}" [] [fresh i] [] [domain i]
      let slot ← castSchema.results.head?
      let pending := OpaquePred.mk s!"tau.create.input:{gm.name}:{i}" [] [] [slot.rangeVar]
      let φ := cast.schema.formula
      casts := casts ++ [{ cast with schema := { cast.schema with
        formula := { φ with opaques := φ.opaques ++ [pending] } } }]
    bindings := bindings ++ [(value, fresh i)]
  return (casts, bindings)

/-- Splice one matched DAG. The non-identity path needs singleton SSA
    bindings per port. Never split a flattened group at a port index. -/
private def spliceMatchedMorphism (cm : CertifiedMorphism) (valDom : ValueId → TermConstraint)
    (castSchema : OpSchema) (pfx : String) (blkNodes : List IRNode) (matchedIdxs : List Nat)
    (hOps hRes : List ValueId) : Option (CheckedStep × List IRNode) := do
  let gm := cm.gm
  let b := cm.effBoundary
  let [rhsBlk] := gm.rhs.body.blocks | none
  let lhs := gm.lhs.boundary
  let rhs := gm.rhs.boundary
  let ops := rhs.operands.flatMap Prod.snd
  let res := rhs.results.flatMap Prod.snd
  let body := rhsBlk.patternNodes
  let (before, vmap, after) ←
    if b.isIdentity lhs.operands.length lhs.results.length then do
      guard (ops.length == hOps.length && res.length == hRes.length)
      pure ([], ops.zip hOps ++ res.zip hRes, [])
    else do
      guard ((lhs.operands ++ lhs.results ++ rhs.operands ++ rhs.results).all (·.2.length == 1))
      let τ := b.toTau lhs rhs
      if !τ.created.isEmpty then
        guard (decide (ops ++ res).Nodup && res.all (nodesDirectResults body).contains)
      let (pre, ins) ← spliceSide τ .input castSchema pfx valDom gm hOps ops
        cm.lhsOpDom cm.rhsOpDom b.targetOpDomains b.operandCastMask b.changesTypes
      let (post, outs) ← spliceSide τ .output castSchema pfx valDom gm hRes res
        cm.lhsResDom cm.rhsResDom b.targetResDomains b.resultCastMask b.changesTypes
      pure (pre, ins ++ outs, post)
  let matched := matchedIdxs.filterMap (fun i => blkNodes[i]?)
  let privatePrefix := if b.createdOperands.isEmpty && b.createdResults.isEmpty then pfx else pfx ++ "_body"
  let spliced ← applyPropTransforms matched gm.propTransforms (remapNodesHygienic vmap privatePrefix body)
  -- Reuse the actual hygienic substitution, including private names and
  -- interleaved target positions. Never specialize a retained host binding.
  let fresh := nodesAllDefined (before ++ spliced)
  let supplied := (gm.rhsTypes ++ rhs.typeEvidence).eraseDups
  let types := supplied.filterMap fun (v, ty) =>
    let w := mapHygienicVal vmap privatePrefix v
    if fresh.contains w && !hOps.contains w && !hRes.contains w then some (w, ty) else none
  let typeOf := fun v => (cm.instanceTypes.lookup v).orElse fun _ =>
    match valDom v with
    | .eqConst t => some t
    | _ => none
  guard (lhs.pinsMatch hOps hRes typeOf)
  let actual := mapHygienicVal vmap privatePrefix
  guard (rhs.pinsMatch (ops.map actual) (res.map actual) fun v =>
    (types.lookup v).orElse fun _ => typeOf v)
  let replacement := before ++ spliced ++ after
  if cm.requireModel then
    -- The host fixes the matched boundary. Only private definitions can
    -- take their types from the replacement or an existential witness.
    let ports := (hOps ++ hRes).eraseDups
    let pins ← ports.mapM fun v => return (v, ← typeOf v)
    guard (Concrete.checkAt (ports ++ types.map Prod.fst) (pins ++ types) matched replacement [])
  return (⟨gm.name, cm.verdict, types⟩, replaceMatchedIndices blkNodes matchedIdxs replacement)

/-- Collect all illegal DAG subgraph matches in a block across all certified `GraphMorphism`s. -/
private def collectMorphismMatchesInBlock (tgt : ConversionTarget) (valDom : ValueId → TermConstraint)
    (morphisms : List CertifiedMorphism) (castSchema : OpSchema) (stepTag : String)
    (blkNodes : List IRNode) (outerUsed : List ValueId) :
    List (CheckedStep × List IRNode) :=
  let rec tryMorphs : List CertifiedMorphism → List (CheckedStep × List IRNode)
    | [] => []
    | cm :: rest =>
        let gm := cm.gm
        let rec tryPos (idx : Nat) : Nat → List (CheckedStep × List IRNode)
          | 0 => []
          | fuel + 1 =>
              let here :=
                match matchPatternAt gm.lhs blkNodes idx outerUsed gm.propTransforms with
                | some (hOps, hRes, matchedIdxs) =>
                    let matchedNodes := (blkNodes.zipIdx.filter (fun (_, i) => matchedIdxs.contains i)).map Prod.fst
                    if matchedNodes.any (fun n => !tgt.isNodeLegal n) then
                      match spliceMatchedMorphism cm valDom castSchema (stepTag ++ "_" ++ gm.name) blkNodes matchedIdxs hOps hRes with
                      | some hit => [hit]
                      | none => []
                    else []
                | none => []
              here ++ tryPos (idx + 1) fuel
        tryPos 0 blkNodes.length ++ tryMorphs rest
  tryMorphs morphisms

mutual
/-- Recursively collect all candidate applications of certified `GraphMorphism`s to illegal
    subgraphs in a region so the driver can backtrack past WF-failing candidates. -/
def collectConversionsInRegion (tgt : ConversionTarget) (valDom : ValueId → TermConstraint)
    (morphisms : List CertifiedMorphism) (castSchema : OpSchema) (stepTag : String)
    (outerUsed : List ValueId) (r : IRRegion) : List (CheckedStep × IRRegion) :=
  (collectConversionsInBlocks tgt valDom morphisms castSchema stepTag outerUsed r.blocks []).map
    fun (mname, newBlocks) => (mname, { r with blocks := newBlocks })
termination_by sizeOf r

def collectConversionsInBlocks (tgt : ConversionTarget) (valDom : ValueId → TermConstraint)
    (morphisms : List CertifiedMorphism) (castSchema : OpSchema) (stepTag : String)
    (outerUsed : List ValueId) :
    List IRBlock → List IRBlock → List (CheckedStep × List IRBlock)
  | [], _ => []
  | b :: bs, prev =>
      have := b.sizeOf_nodes_lt
      let otherUses := collectUsedValsBlocks prev ++ collectUsedValsBlocks bs ++ outerUsed
      let here :=
        (collectMorphismMatchesInBlock tgt valDom morphisms castSchema stepTag b.nodes otherUses).map
          fun (mname, newNodes) => (mname, prev ++ ({ b with nodes := newNodes } :: bs))
      let nested :=
        (collectConversionsInNodes tgt valDom morphisms castSchema stepTag otherUses b.nodes []).map
          fun (mname, newNodes) => (mname, prev ++ ({ b with nodes := newNodes } :: bs))
      here ++ nested ++ collectConversionsInBlocks tgt valDom morphisms castSchema stepTag outerUsed bs (prev ++ [b])
termination_by bs => sizeOf bs

def collectConversionsInNodes (tgt : ConversionTarget) (valDom : ValueId → TermConstraint)
    (morphisms : List CertifiedMorphism) (castSchema : OpSchema) (stepTag : String)
    (outerUsed : List ValueId) :
    List IRNode → List IRNode → List (CheckedStep × List IRNode)
  | [], _ => []
  | n :: ns, prev =>
      have := n.sizeOf_regions_lt
      let sibUses := collectUsedValsNodes prev ++ collectUsedValsNodes ns ++ outerUsed
      let nested :=
        (collectConversionsInRegions tgt valDom morphisms castSchema stepTag sibUses n.regions []).map
          fun (mname, newRegs) => (mname, prev ++ ({ n with regions := newRegs } :: ns))
      nested ++ collectConversionsInNodes tgt valDom morphisms castSchema stepTag outerUsed ns (prev ++ [n])
termination_by ns => sizeOf ns

def collectConversionsInRegions (tgt : ConversionTarget) (valDom : ValueId → TermConstraint)
    (morphisms : List CertifiedMorphism) (castSchema : OpSchema) (stepTag : String)
    (outerUsed : List ValueId) :
    List IRRegion → List IRRegion → List (CheckedStep × List IRRegion)
  | [], _ => []
  | r :: rs, prev =>
      let here :=
        (collectConversionsInRegion tgt valDom morphisms castSchema stepTag outerUsed r).map
          fun (mname, newR) => (mname, prev ++ (newR :: rs))
      here ++ collectConversionsInRegions tgt valDom morphisms castSchema stepTag outerUsed rs (prev ++ [r])
termination_by rs => sizeOf rs
end

/-- Backwards-compatible single-step conversion (first candidate). -/
def convertOnceInRegion (tgt : ConversionTarget) (valDom : ValueId → TermConstraint)
    (morphisms : List CertifiedMorphism) (castSchema : OpSchema) (stepTag : String)
    (outerUsed : List ValueId) (r : IRRegion) : Option (String × IRRegion) :=
  (collectConversionsInRegion tgt valDom morphisms castSchema stepTag outerUsed r).head?.map
    fun (step, region) => (step.name, region)

end Essence
