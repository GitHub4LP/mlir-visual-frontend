import Essence.Morphism.SignatureCheck
import Essence.Morphism.SignatureEvidence
import Essence.Flow.Expansion

/-! Structural candidates and the transactional conversion driver. -/

namespace Essence

/-- Transport the same incidence relation as the type and origin analyses.
    Each occurrence is split in order, including repeated source values. -/
private def resizedRouting (n : IRNode) (rules : List TypeConversionRule)
    (valDom : ValueId → TermConstraint) : Option RegionRouting := do
  match n.schema.mechanisms.flow.routing with
  | .observed plan | .declared plan =>
    let width := fun v => ((matchTypeConversionMany rules (valDom v)).map List.length).getD 1
    return .observed (← plan.expand? (n.transferTable.map width width))
  | .pending => none
  | .positional =>
    guard (!n.schema.mechanisms.flow.regionBranches.isEmpty)
    return .positional

/-- Convert the operation, block arguments and terminators together. -/
def convertRegionOpSignature (typeRules : List TypeConversionRule)
    (valDom : ValueId → TermConstraint) (castSchema : OpSchema) (pfx : String) (n : IRNode) :
    Option (List IRNode × ValueTransfers) :=
  if n.regions.isEmpty then none else do
    let routing ← resizedRouting n typeRules valDom
    let (newOpVals, preCasts, inConv) :=
      convertValGroupsManyByRules typeRules valDom castSchema pfx "rin" true n.operandVals
    let (newResVals, postCasts, outConv) :=
      convertValGroupsManyByRules typeRules valDom castSchema pfx "rout" false n.resultVals
    let (newRegs, regConv) :=
      (n.regions.zipIdx).foldl (fun (accR, accCv) (reg, ri) =>
        let (newBlks, blksCv) :=
          (reg.blocks.zipIdx).foldl (fun (accB, accBCv) (blk, bi) =>
            let args := TypeConverterSpec.plan ⟨typeRules⟩ (blk.args.map valDom)
            let tag := s!"{pfx}_rba_{ri}_{bi}"
            let newArgs := (args.images tag blk.args).flatten
            let baCasts := args.casts tag blk.args valDom castSchema false
            let baCv := args.changedAt tag blk.args
            let (bodyNodes, yCv) :=
              match blk.nodes.reverse with
              | [] => (baCasts, [])
              | last :: revInit =>
                  if last.schema.mechanisms.flow.isRegionBranchTerminator then
                    let (newYOps, yCasts, yConv) :=
                      convertValGroupsManyByRules typeRules valDom castSchema s!"{pfx}_r{ri}_b{bi}" "ry" true last.operandVals
                    let newLast := { last with operandVals := newYOps }
                    (baCasts ++ revInit.reverse ++ yCasts ++ [newLast], yConv)
                  else
                    (baCasts ++ blk.nodes, [])
            (accB ++ [{ blk with args := newArgs, nodes := bodyNodes }], accBCv ++ baCv ++ yCv)) ([], [])
        (accR ++ [{ reg with blocks := newBlks }], accCv ++ blksCv)) ([], [])
    let allConv := inConv ++ outConv ++ regConv
    if allConv.isEmpty then none
    else
      let schema := { n.schema with mechanisms.flow.routing := routing }
      let newN := { n with schema, operandVals := newOpVals, resultVals := newResVals, regions := newRegs }
      guard (routing.valid newN.transferTable)
      return (preCasts ++ [newN] ++ postCasts, allConv)

mutual
/-- Collect all top-down structural conversions of dynamically illegal region-bearing ops
    (`scf.for`, `scf.if`, ...) in a region so the driver can backtrack past WF-failing candidates. -/
private def collectRegionOpConversionsInRegion (tgt : ConversionTarget) (typeRules : List TypeConversionRule)
    (valDom : ValueId → TermConstraint) (castSchema : OpSchema) (stepTag : String) (r : IRRegion) :
    List (IRRegion × ValueTransfers) :=
  (collectRegionOpConversionsInBlocks tgt typeRules valDom castSchema stepTag r.blocks []).map
    fun (newBlks, cv) => ({ r with blocks := newBlks }, cv)
termination_by sizeOf r

private def collectRegionOpConversionsInBlocks (tgt : ConversionTarget) (typeRules : List TypeConversionRule)
    (valDom : ValueId → TermConstraint) (castSchema : OpSchema) (stepTag : String) :
    List IRBlock → List IRBlock → List (List IRBlock × ValueTransfers)
  | [], _ => []
  | b :: bs, prev =>
      have := b.sizeOf_nodes_lt
      let here :=
        (collectRegionOpConversionsInNodes tgt typeRules valDom castSchema stepTag b.nodes []).map
          fun (newNodes, cv) => (prev ++ ({ b with nodes := newNodes } :: bs), cv)
      here ++ collectRegionOpConversionsInBlocks tgt typeRules valDom castSchema stepTag bs (prev ++ [b])
termination_by bs => sizeOf bs

private def collectRegionOpConversionsInNodes (tgt : ConversionTarget) (typeRules : List TypeConversionRule)
    (valDom : ValueId → TermConstraint) (castSchema : OpSchema) (stepTag : String) :
    List IRNode → List IRNode → List (List IRNode × ValueTransfers)
  | [], _ => []
  | n :: ns, prev =>
      have := n.sizeOf_regions_lt
      let selfCands :=
        if !tgt.isNodeLegal n then
          match convertRegionOpSignature typeRules valDom castSchema (stepTag ++ "_rsig") n with
          | some (replNodes, cv) => [(prev ++ replNodes ++ ns, cv)]
          | none => []
        else []
      let nestedCands :=
        (collectRegionOpConversionsInRegions tgt typeRules valDom castSchema stepTag n.regions []).map
          fun (newRegs, cv) => (prev ++ ({ n with regions := newRegs } :: ns), cv)
      selfCands ++ nestedCands ++ collectRegionOpConversionsInNodes tgt typeRules valDom castSchema stepTag ns (prev ++ [n])
termination_by ns => sizeOf ns

private def collectRegionOpConversionsInRegions (tgt : ConversionTarget) (typeRules : List TypeConversionRule)
    (valDom : ValueId → TermConstraint) (castSchema : OpSchema) (stepTag : String) :
    List IRRegion → List IRRegion → List (List IRRegion × ValueTransfers)
  | [], _ => []
  | r :: rs, prev =>
      let here :=
        (collectRegionOpConversionsInRegion tgt typeRules valDom castSchema stepTag r).map
          fun (newR, cv) => (prev ++ (newR :: rs), cv)
      here ++ collectRegionOpConversionsInRegions tgt typeRules valDom castSchema stepTag rs (prev ++ [r])
termination_by rs => sizeOf rs
end

/-- An edit needs the physical operand positions on every predecessor.
    Repeated SSA values are fine, overlapping ranges are not independent.
    Resizing a nested group would also need a new segment property. -/
private def canRewriteEdges (blocks : List IRBlock) (target : IRBlock)
    (changes : List (Nat × List TermConstraint)) : Bool :=
  blocks.all fun b =>
    match blockTerminator? b with
    | none => true
    | some t =>
      if !t.successors.any (·.1 == target.id) then true else
      let ops := t.operandVals.flatten
      let positions := t.successors.flatMap fun (_, s) =>
        s.operandStart?.toList.flatMap fun i => List.range' i s.values.length
      positions.Nodup && t.successors.all fun (dst, s) =>
        s.mode != .unresolved &&
        (s.values.isEmpty || s.operandStart?.any fun i => (ops.drop i).take s.values.length == s.values) &&
        (dst != target.id || (s.mode == .exact && s.fits target.args.length &&
          changes.all fun (i, ts) => i >= s.produced && (ts.length == 1 || !t.schema.mechanisms.segment.nestedOperandSegments)))

/-- Helper: convert one block (if it is the target block `tbi`) and rewrite its terminator
    if it branches to `tgtBid`, supporting both `1:1` and `1:N` unpacking. -/
private def convertOneCfgBlockStep (valDom : ValueId → TermConstraint) (castSchema : OpSchema)
    (pfx : String) (tbi : Nat) (tgtBid : BlockId) (convArgs : List (Nat × List TermConstraint))
    (blk : IRBlock) (bi : Nat) : IRBlock × ValueTransfers :=
  -- 1. If this is the target block, convert its block args (1:1 or 1:N) and prepend casts
  let (blk1, baCv) :=
    if bi == tbi then
      let (newArgs, baCasts, cv) :=
        (blk.args.zipIdx).foldl (fun (aA, aC, aCv) (a, ai) =>
          match convArgs.find? (fun p => p.1 == ai) with
          | some (_, tgtDoms) =>
              let vsNew :=
                if tgtDoms.length == 1 then [s!"%{pfx}_cba_{bi}_{ai}"]
                else (List.range tgtDoms.length).map (fun j => s!"%{pfx}_cba_{bi}_{ai}_{j}")
              let cNode := materializeBoundaryCast castSchema s!"{pfx}_cba_cast_{bi}_{ai}" false a vsNew (valDom a) tgtDoms
              (aA ++ vsNew, aC ++ [cNode], aCv ++ [(a, vsNew)])
          | none => (aA ++ [a], aC, aCv)) ([], [], [])
      ({ blk with args := newArgs, nodes := baCasts ++ blk.nodes }, cv)
    else (blk, [])
  -- 2. Rewrite predecessor terminator successors targeting `tgtBid` (1:1 or 1:N)
  let (blk2, predCv) :=
    match blk1.nodes.reverse with
    | [] => (blk1, [])
    | termOp :: revInit =>
        if termOp.successors.any (fun s => s.1 == tgtBid) then
          let (edits, preCasts, sCv) := termOp.successors.zipIdx.foldl
            (fun acc ((dst, s), si) =>
              if dst != tgtBid then acc else
              s.values.zipIdx.foldl (fun (es, cs, cv) (sv, j) =>
                let ai := s.produced + j
                match s.operandStart?, convArgs.lookup ai with
                | some start, some doms =>
                  let name := s!"%{pfx}_csu_{bi}_{si}_{ai}"
                  let vs := if doms.length == 1 then [name] else
                    (List.range doms.length).map fun k => s!"{name}_{k}"
                  let cast := materializeBoundaryCast castSchema s!"{pfx}_csu_cast_{bi}_{si}_{ai}"
                    true sv vs (valDom sv) doms
                  ((start + j, vs) :: es, cs ++ [cast], cv ++ [(sv, vs)])
                | _, _ => (es, cs, cv)) acc) ([], [], [])
          let update := fun (i : Nat) (vs : List ValueId) =>
            (vs.zipIdx i).flatMap fun (v, j) => (edits.lookup j).getD [v]
          let (_, newOpVals) := termOp.operandVals.foldl (fun (i, groups) vs =>
            (i + vs.length, groups ++ [update i vs])) (0, [])
          let newSuccs := termOp.successors.map fun (dst, s) =>
            match s.operandStart? with
            | none => (dst, s)
            | some i =>
              let start := (update 0 (termOp.operandVals.flatten.take i)).length
              (dst, { s with values := update i s.values, operandStart? := some start })
          let newTerm := { termOp with operandVals := newOpVals, successors := newSuccs }
          ({ blk1 with nodes := revInit.reverse ++ preCasts ++ [newTerm] }, sCv)
        else (blk1, [])
  (blk2, baCv ++ predCv)

/-- Convert one non-entry CFG block's arguments matching `typeRules` in `r.blocks`
    — supporting both `1:1` and `1:N` type unpacking — and insert matching `src -> tgt₁, …, tgtₙ`
    casts on every predecessor `BranchOpInterface` terminator (`cf.br`, `cf.cond_br`, etc.)
    targeting that block. -/
def convertOneCfgBlockInList (typeRules : List TypeConversionRule)
    (valDom : ValueId → TermConstraint) (castSchema : OpSchema) (pfx : String)
    (blks : List IRBlock) : Option (List IRBlock × ValueTransfers) :=
  match blks with
  | [] | [_] => none
  | _entry :: rest =>
      let targetBlk? : Option (Nat × IRBlock × List (Nat × List TermConstraint)) :=
        (rest.zipIdx).findSome? fun (b, idx0) =>
          let bi := idx0 + 1
          let convArgs :=
            (b.args.zipIdx).filterMap fun (a, ai) =>
              (matchTypeConversionMany typeRules (valDom a)).map (fun tds => (ai, tds))
          if convArgs.isEmpty || !canRewriteEdges blks b convArgs then none else some (bi, b, convArgs)
      match targetBlk? with
      | none => none
      | some (tbi, tblk, convArgs) =>
          let tgtBid := tblk.id
          let (newBlks, allConv) :=
            (blks.zipIdx).foldl (fun (accB, accCv) (blk, bi) =>
              let (blk2, cv) := convertOneCfgBlockStep valDom castSchema pfx tbi tgtBid convArgs blk bi
              (accB ++ [blk2], accCv ++ cv)) ([], [])
          some (newBlks, allConv)

mutual
/-- Recursively collect candidate non-entry CFG block-arg conversions (`cf.br`/`cf.cond_br`)
    in a region so the driver can backtrack past WF-failing candidates. -/
private def collectCfgConversionsInRegion (typeRules : List TypeConversionRule)
    (valDom : ValueId → TermConstraint) (castSchema : OpSchema) (stepTag : String) (r : IRRegion) :
    List (IRRegion × ValueTransfers) :=
  let here :=
    match convertOneCfgBlockInList typeRules valDom castSchema (stepTag ++ "_cfg") r.blocks with
    | some (newBlks, cv) => [({ r with blocks := newBlks }, cv)]
    | none => []
  let nested :=
    (collectCfgConversionsInBlocks typeRules valDom castSchema stepTag r.blocks []).map
      fun (newBlks, cv) => ({ r with blocks := newBlks }, cv)
  here ++ nested
termination_by sizeOf r

private def collectCfgConversionsInBlocks (typeRules : List TypeConversionRule)
    (valDom : ValueId → TermConstraint) (castSchema : OpSchema) (stepTag : String) :
    List IRBlock → List IRBlock → List (List IRBlock × ValueTransfers)
  | [], _ => []
  | b :: bs, prev =>
      have := b.sizeOf_nodes_lt
      let here :=
        (collectCfgConversionsInNodes typeRules valDom castSchema stepTag b.nodes []).map
          fun (newNodes, cv) => (prev ++ ({ b with nodes := newNodes } :: bs), cv)
      here ++ collectCfgConversionsInBlocks typeRules valDom castSchema stepTag bs (prev ++ [b])
termination_by bs => sizeOf bs

private def collectCfgConversionsInNodes (typeRules : List TypeConversionRule)
    (valDom : ValueId → TermConstraint) (castSchema : OpSchema) (stepTag : String) :
    List IRNode → List IRNode → List (List IRNode × ValueTransfers)
  | [], _ => []
  | n :: ns, prev =>
      have := n.sizeOf_regions_lt
      let here :=
        (collectCfgConversionsInRegions typeRules valDom castSchema stepTag n.regions []).map
          fun (newRegs, cv) => (prev ++ ({ n with regions := newRegs } :: ns), cv)
      here ++ collectCfgConversionsInNodes typeRules valDom castSchema stepTag ns (prev ++ [n])
termination_by ns => sizeOf ns

private def collectCfgConversionsInRegions (typeRules : List TypeConversionRule)
    (valDom : ValueId → TermConstraint) (castSchema : OpSchema) (stepTag : String) :
    List IRRegion → List IRRegion → List (List IRRegion × ValueTransfers)
  | [], _ => []
  | r :: rs, prev =>
      let here :=
        (collectCfgConversionsInRegion typeRules valDom castSchema stepTag r).map
          fun (newR, cv) => (prev ++ (newR :: rs), cv)
      here ++ collectCfgConversionsInRegions typeRules valDom castSchema stepTag rs (prev ++ [r])
termination_by rs => sizeOf rs
end

/-- Structured report returned by the Lean 4 Executable Dialect Conversion Driver. -/
structure DialectConversionReport where
  pathVerdict         : Verdict
  status              : EngineStatus            := .blocked
  /-- Evidence for the attempted output, retained on rollback. -/
  constraintVerdict   : Verdict
  contractVerdict     : Verdict
  signatureVerdict    : Option Verdict          := none
  pendingSignatureUses : List ModuleSignature.Pending := []
  legalityVerdict     : Verdict                 := .unknown
  coConversion        : CoConversionReport      := {}
  converted           : Bool
  fullyLegal          : Bool
  castFree            : Bool
  rolledBack          : Bool                    := false
  stepsApplied        : Nat
  castsCancelled      : Nat
  castRedirects       : CastRedirects := []
  generatedTypes      : List (ValueId × Term) := []
  appliedMorphisms    : List String
  rejectedMorphisms   : List String
  remainingIllegalOps : List OpName
  convertedValues     : ValueTransfers := []
  host                : CompositeDef
  wfReport            : WFReport
  deriving Repr

/-- Co-conversion needs the actual SSA domains even for a static target. -/
def targetForHost (targetSpec : ConversionTargetSpec) (cur : CompositeDef) :
    ConversionTarget × (ValueId → TermConstraint) :=
  let valDom := inferHostValueDomains cur 8
  (targetSpec.toConversionTargetWithDoms valDom, valDom)

private def collectDialectConvSteps (targetSpec : ConversionTargetSpec)
    (certified : List CertifiedMorphism) (castSchema : OpSchema) (step : Nat)
    (cur : CompositeDef) : List (CheckedStep × IRRegion × ValueTransfers) :=
  let (tgt, valDom) := targetForHost targetSpec cur
  let boundaryRes := cur.boundary.results.foldl (fun acc (_, vs) => acc ++ vs) []
  let stepTag := freshPrefix cur s!"c{step}" (preferBase := true)
  let morphCands :=
    (collectConversionsInRegion tgt valDom certified castSchema stepTag boundaryRes cur.body).map
      fun (mname, newBody) => (mname, newBody, [])
  let structCands :=
    if targetSpec.typeConversions.isEmpty then []
    else
      let regCands :=
        (collectRegionOpConversionsInRegion tgt targetSpec.typeConversions valDom castSchema stepTag cur.body).map
          fun (newBody, cv) => (CheckedStep.mk "structural:region_sig" .accept [], newBody, cv)
      let cfgCands :=
        (collectCfgConversionsInRegion targetSpec.typeConversions valDom castSchema stepTag cur.body).map
          fun (newBody, cv) => (CheckedStep.mk "structural:cfg_block_args" .accept [], newBody, cv)
      regCands ++ cfgCands
  morphCands ++ structCands

/-- Pick the first conversion candidate whose resulting `CompositeDef` passes `diagnoseCompositeWF`,
    skipping malformed or contradictory candidates. -/
private def pickFirstWFConvCandidate (cur : CompositeDef) :
    List (CheckedStep × IRRegion × ValueTransfers) →
    Option (CheckedStep × CompositeDef × WFReport × ValueTransfers)
  | [] => none
  | (mname, newBody, newCv) :: rest =>
      let cand : CompositeDef := { cur with body := newBody }
      let candWF := diagnoseCompositeWF cand
      if candWF.wellFormed && cand.passesConstraints mname.generatedTypes then
        some (mname, cand, candWF, newCv)
      else
        pickFirstWFConvCandidate cur rest

private theorem pickFirstWFConvCandidate_wf (cur : CompositeDef)
    (cands : List (CheckedStep × IRRegion × ValueTransfers))
    (mname : CheckedStep) (cand : CompositeDef) (candWF : WFReport) (newCv : ValueTransfers)
    (h : pickFirstWFConvCandidate cur cands = some (mname, cand, candWF, newCv)) :
    candWF = diagnoseCompositeWF cand ∧ candWF.wellFormed = true := by
  induction cands with
  | nil => simp [pickFirstWFConvCandidate] at h
  | cons hd tl ih =>
      rcases hd with ⟨mn, nb, ncv⟩
      simp only [pickFirstWFConvCandidate] at h
      split at h
      · rename_i hwf
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨_, rfl, rfl, _⟩
        exact ⟨rfl, (Bool.and_eq_true_iff.mp hwf).1⟩
      · exact ih h

private def dialectConvLoop (targetSpec : ConversionTargetSpec) (certified : List CertifiedMorphism)
    (castSchema : OpSchema) :
    Nat → Nat → CompositeDef → WFReport → ExecutionTrace → ValueTransfers →
    CompositeDef × WFReport × Nat × ExecutionTrace × ValueTransfers
  | 0, step, cur, curWF, applied, convVals => (cur, curWF, step, applied, convVals)
  | fuel' + 1, step, cur, curWF, applied, convVals =>
      let cands := collectDialectConvSteps targetSpec certified castSchema step cur
      match pickFirstWFConvCandidate cur cands with
      | none => (cur, curWF, step, applied, convVals)
      | some (mname, cand, candWF, newCv) =>
          dialectConvLoop targetSpec certified castSchema fuel' (step + 1) cand candWF
            (applied.record mname candWF) (convVals ++ newCv)

private abbrev CastTrace := CastRedirects × Verdict

private def CastTrace.record (t : CastTrace) (σ : SSAMap) (v : Verdict) (wf : WFReport) : CastTrace :=
  (t.1 ++ [(σ, v)], Verdict.and t.2 (Verdict.and v wf.verdict))

private def pickFirstWFCastCandidate (cur : CompositeDef) (ctx : CastContext)
    (core : List Constraint) :
    List (IRRegion × SSAMap) → Option (CompositeDef × WFReport × SSAMap × Verdict)
  | [] => none
  | (newBody, subst) :: rest =>
      let verdict := Verdict.and (ctx.check subst) (castRedirectVerdict core subst)
      let cand := { cur with boundary := substBoundaryResults subst cur.boundary, body := newBody }
      let candWF := diagnoseCompositeWF cand
      if verdict != .reject && candWF.wellFormed && cand.passesConstraints ctx.types then
        some (cand, candWF, subst, verdict)
      else
        pickFirstWFCastCandidate cur ctx core rest

private theorem pickFirstWFCastCandidate_wf (cur : CompositeDef) (ctx core cands)
    (cand : CompositeDef) (candWF : WFReport) (σ v)
    (h : pickFirstWFCastCandidate cur ctx core cands = some (cand, candWF, σ, v)) :
    candWF = diagnoseCompositeWF cand ∧ candWF.wellFormed = true ∧
      (v = .accept → CastContext.check ctx σ = .accept) := by
  induction cands with
  | nil => simp [pickFirstWFCastCandidate] at h
  | cons hd tl ih =>
      rcases hd with ⟨nb, subst⟩
      simp only [pickFirstWFCastCandidate] at h
      split at h
      · rename_i hwf
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl, rfl⟩
        exact ⟨rfl, (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hwf).1).2,
          fun he => (Verdict.and_accept_iff.mp he).1⟩
      · exact ih h

private def castStep (ctx : CastContext) (first : Bool) (cur : CompositeDef) := do
  guard (countUnrealizedCastsRegion cur.body ≥ 2)
  let model := if first then ctx.model.get else (cur.castContext ctx.types).model.get
  guard (!model.unsat)
  let cands := collectCastCancelsInRegion (cur.boundary.results.flatMap Prod.snd) cur.body model.formula.core
  pickFirstWFCastCandidate cur ctx model.formula.core cands

private theorem castStep_wf (ctx first cur cand wf σ v)
    (h : castStep ctx first cur = some (cand, wf, σ, v)) :
    wf = diagnoseCompositeWF cand ∧ wf.wellFormed = true ∧
      (v = .accept → CastContext.check ctx σ = .accept) := by
  simp only [castStep, guard, bind, Option.bind] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  exact pickFirstWFCastCandidate_wf cur ctx _ _ cand wf σ v h

private def castCancelLoop (ctx : CastContext) :
    Nat → CastTrace → CompositeDef → WFReport → CompositeDef × WFReport × CastTrace
  | 0, cancelled, cur, curWF => (cur, curWF, cancelled)
  | fuel' + 1, cancelled, cur, curWF =>
      match castStep ctx cancelled.1.isEmpty cur with
      | none => (cur, curWF, cancelled)
      | some (cand, candWF, σ, v) =>
          castCancelLoop ctx fuel' (CastTrace.record cancelled σ v candWF) cand candWF

private theorem dialectConvLoop_wf_eq (targetSpec : ConversionTargetSpec)
    (certified : List CertifiedMorphism) (castSchema : OpSchema)
    (fuel step : Nat) (cur : CompositeDef) (curWF : WFReport)
    (applied : ExecutionTrace) (convVals : ValueTransfers)
    (heq : curWF = diagnoseCompositeWF cur) :
    let r := dialectConvLoop targetSpec certified castSchema fuel step cur curWF applied convVals
    r.2.1 = diagnoseCompositeWF r.1 := by
  induction fuel generalizing step cur curWF applied convVals with
  | zero => exact heq
  | succ f' ih =>
      unfold dialectConvLoop
      dsimp only
      cases hpick : pickFirstWFConvCandidate cur (collectDialectConvSteps targetSpec certified castSchema step cur) with
      | none => exact heq
      | some hit =>
          rcases hit with ⟨mname, cand, candWF, newCv⟩
          have ⟨hceq, _⟩ := pickFirstWFConvCandidate_wf cur _ mname cand candWF newCv hpick
          exact ih (step + 1) cand candWF (applied.record mname candWF) (convVals ++ newCv) hceq

private theorem dialectConvLoop_wf_preserved (targetSpec : ConversionTargetSpec)
    (certified : List CertifiedMorphism) (castSchema : OpSchema)
    (fuel step : Nat) (cur : CompositeDef) (curWF : WFReport)
    (applied : ExecutionTrace) (convVals : ValueTransfers)
    (hwf : checkCompositeWF cur = true) :
    checkCompositeWF (dialectConvLoop targetSpec certified castSchema fuel step cur curWF applied convVals).1 = true := by
  induction fuel generalizing step cur curWF applied convVals with
  | zero => exact hwf
  | succ f' ih =>
      unfold dialectConvLoop
      dsimp only
      cases hpick : pickFirstWFConvCandidate cur (collectDialectConvSteps targetSpec certified castSchema step cur) with
      | none => exact hwf
      | some hit =>
          rcases hit with ⟨mname, cand, candWF, newCv⟩
          have ⟨hceq, hcand⟩ := pickFirstWFConvCandidate_wf cur _ mname cand candWF newCv hpick
          rw [hceq] at hcand
          exact ih (step + 1) cand candWF (applied.record mname candWF) (convVals ++ newCv)
            (diagnoseCompositeWF_sound cand hcand).1

private theorem castCancelLoop_typed (ctx : CastContext) (fuel : Nat) (trace : CastTrace)
    (cur : CompositeDef) (wf : WFReport) (ρ : Env)
    (sound : ∀ σ, ctx.check σ = .accept → satCore ρ (SSA.equalities σ))
    (inv : trace.2 = .accept ∨ (∀ e ∈ trace.1, e.2 = .accept) →
      ∀ v, ρ.tVal (valTVar (trace.1.resolve v)) = ρ.tVal (valTVar v)) :
    let out := (castCancelLoop ctx fuel trace cur wf).2.2
    out.2 = .accept ∨ (∀ e ∈ out.1, e.2 = .accept) →
      ∀ v, ρ.tVal (valTVar (out.1.resolve v)) = ρ.tVal (valTVar v) := by
  induction fuel generalizing trace cur wf with
  | zero => exact inv
  | succ fuel ih =>
    unfold castCancelLoop
    cases hit : castStep ctx trace.1.isEmpty cur with
    | none => exact inv
    | some step =>
      rcases step with ⟨cand, report, σ, v⟩
      apply ih (CastTrace.record trace σ v report) cand report
      simp only [CastTrace.record, Verdict.and_accept_iff, List.forall_mem_append,
        List.forall_mem_singleton, CastRedirects.resolve_append]
      intro ok x
      have hv : v = .accept := ok.elim (·.2.1) (·.2)
      have prev := inv (ok.imp (·.1) (·.1)) x
      exact (SSA.typed (sound σ ((castStep_wf _ _ _ _ _ _ _ hit).2.2 hv)) _).trans prev

private theorem castCancelLoop_wf_eq
    (ctx : CastContext) (fuel : Nat) (cancelled : CastTrace) (cur : CompositeDef) (curWF : WFReport)
    (heq : curWF = diagnoseCompositeWF cur) :
    let r := castCancelLoop ctx fuel cancelled cur curWF
    r.2.1 = diagnoseCompositeWF r.1 := by
  induction fuel generalizing cancelled cur curWF with
  | zero => exact heq
  | succ f' ih =>
      unfold castCancelLoop
      dsimp only
      cases hpick : castStep ctx cancelled.1.isEmpty cur with
      | none => exact heq
      | some hit =>
          rcases hit with ⟨cand, candWF, σ, v⟩
          have ⟨hceq, _⟩ := castStep_wf ctx _ cur cand candWF σ v hpick
          exact ih (CastTrace.record cancelled σ v candWF) cand candWF hceq

private theorem castCancelLoop_wf_preserved
    (ctx : CastContext) (fuel : Nat) (cancelled : CastTrace) (cur : CompositeDef) (curWF : WFReport)
    (hwf : checkCompositeWF cur = true) :
    checkCompositeWF (castCancelLoop ctx fuel cancelled cur curWF).1 = true := by
  induction fuel generalizing cancelled cur curWF with
  | zero => exact hwf
  | succ f' ih =>
      unfold castCancelLoop
      cases hpick : castStep ctx cancelled.1.isEmpty cur with
      | none => exact hwf
      | some hit =>
          rcases hit with ⟨cand, candWF, σ, v⟩
          have ⟨hceq, hcand, _⟩ := castStep_wf ctx _ cur cand candWF σ v hpick
          rw [hceq] at hcand
          exact ih (CastTrace.record cancelled σ v candWF) cand candWF (diagnoseCompositeWF_sound cand hcand).1

/-- Bind the target's first-class `TypeConverterSpec` (`τ`) onto any `GraphMorphism`
    that did not override its own `typeConverter?`, so checker, driver, and materializer
    share the exact same `τ`. -/
private def bindTargetTypeConverter (targetSpec : ConversionTargetSpec) (gm : GraphMorphism) :
    GraphMorphism :=
  match gm.typeConverter? with
  | some _ => gm
  | none =>
      if targetSpec.typeConversions.isEmpty then gm
      else { gm with typeConverter? := some targetSpec.typeConverter }

private def certifyMorphisms (targetSpec : ConversionTargetSpec) (morphisms : List GraphMorphism)
    (types : List (ValueId × Term)) :
    List CertifiedMorphism :=
  morphisms.filterMap fun rawGm =>
    let gm := bindTargetTypeConverter targetSpec rawGm
    let report := checkGraphMorphism gm
    if report.schedulable then
      let dL := deriveComposite gm.lhs gm.rounds
      let dR := deriveComposite gm.rhs gm.rounds
      some { verdict     := if report.valid then report.verdict else .unknown
             requireModel := report.canSpecialize
             instanceTypes := types
             gm          := gm
             effBoundary := gm.effectiveBoundary dL
             lhsOpDom    := flatSlotDomains dL.schema.formula.core dL.schema.operands
             lhsResDom   := flatSlotDomains dL.schema.formula.core dL.schema.results
             rhsOpDom    := flatSlotDomains dR.schema.formula.core dR.schema.operands
             rhsResDom   := flatSlotDomains dR.schema.formula.core dR.schema.results }
    else none

private def runBoundaryOrModuleSig (host : CompositeDef) (targetSpec : ConversionTargetSpec)
    (initValDom : ValueId → TermConstraint) (castSchema : OpSchema) :
    CompositeDef × ValueTransfers × String :=
  if host.boundary.isSymbolTable then
    let r := convertModuleCallables targetSpec.typeConversions initValDom castSchema host
    (r.1, r.2.1, if r.2.2 then "structural:module_sig" else "")
  else
    let r := convertCompositeBoundary targetSpec.typeConversions initValDom castSchema host
    (r.1, r.2, if r.2.isEmpty then "" else "structural:func_sig")

private def initConversionState (host : CompositeDef) (targetSpec : ConversionTargetSpec)
    (castSchema : OpSchema) (initWF : WFReport) :
    CompositeDef × WFReport × ExecutionTrace × ValueTransfers :=
  if targetSpec.convertSignature && !targetSpec.typeConversions.isEmpty then
    let initValDom := (targetForHost targetSpec host).2
    let sigRes := runBoundaryOrModuleSig host targetSpec initValDom castSchema
    if sigRes.2.2.isEmpty then (host, initWF, { verdict := initWF.verdict }, [])
    else
      let sigWF := diagnoseCompositeWF sigRes.1
      if sigWF.wellFormed && sigRes.1.passesConstraints [] then
        (sigRes.1, sigWF, { names := [sigRes.2.2], verdict := Verdict.and initWF.verdict sigWF.verdict }, sigRes.2.1)
      else (host, initWF, { verdict := initWF.verdict }, [])
  else (host, initWF, { verdict := initWF.verdict }, [])

private theorem initConversionState_wf_eq (host : CompositeDef) (targetSpec : ConversionTargetSpec)
    (castSchema : OpSchema) (initWF : WFReport) (heq : initWF = diagnoseCompositeWF host) :
    let s := initConversionState host targetSpec castSchema initWF
    s.2.1 = diagnoseCompositeWF s.1 := by
  unfold initConversionState
  split
  · dsimp only; split
    · exact heq
    · split
      · rfl
      · exact heq
  · exact heq

private theorem initConversionState_wf_preserved (host : CompositeDef) (targetSpec : ConversionTargetSpec)
    (castSchema : OpSchema) (initWF : WFReport) (hwf : checkCompositeWF host = true) :
    checkCompositeWF (initConversionState host targetSpec castSchema initWF).1 = true := by
  unfold initConversionState
  split
  · dsimp only; split
    · exact hwf
    · split
      · rename_i hsig; exact (diagnoseCompositeWF_sound _ (Bool.and_eq_true_iff.mp hsig).1).1
      · exact hwf
  · exact hwf

private def materializeConversion (host : CompositeDef) (spec : ConversionTargetSpec)
    (rules : List GraphMorphism) (cast : OpSchema) (fuel : Nat) (types : List (ValueId × Term)) :=
  let start := initConversionState host spec cast (diagnoseCompositeWF host)
  dialectConvLoop spec (certifyMorphisms spec rules (types ++ host.boundary.typeEvidence)) cast fuel 0
    start.1 start.2.1 start.2.2.1 start.2.2.2

/-- The actual graph and concrete evidence just before cancellation. -/
def materializedInstance (host : CompositeDef) (spec : ConversionTargetSpec)
    (rules : List GraphMorphism) (cast : OpSchema) (fuel : Nat) (types : List (ValueId × Term)) :=
  let c := materializeConversion host spec rules cast fuel types
  c.1.instanceFormula (c.2.2.2.1.generatedTypes ++ types)

private def conversionEngineStatus (ok cfree legal atomic : Bool) (steps : Nat) : EngineStatus :=
  if ok && cfree then .converged
  else if ok && !cfree then .castResidue
  else if !cfree && legal then .castResidue
  else if steps > 0 && !atomic then .partialProgress
  else .blocked

private theorem conversionEngineStatus_converged (ok cfree legal atomic : Bool) (steps : Nat)
    (h : conversionEngineStatus ok cfree legal atomic steps = .converged) :
    ok = true ∧ cfree = true := by
  unfold conversionEngineStatus at h
  cases ok <;> cases cfree <;> cases legal <;> cases atomic <;> simp at h ⊢
  all_goals (split at h <;> cases h)

/-- Keep concrete transfer types before cancellation erases cast constraints. -/
private def transferTypes (c : CompositeDef) (groups : ValueTransfers) : List (ValueId × Term) :=
  if groups.isEmpty then [] else
  let dom := inferHostValueDomains c
  groups.flatMap fun (_, vs) => vs.filterMap fun v =>
    match dom v with
    | .eqConst t => some (v, t)
    | _ => none

private def conversionInstanceVerdict (c : CompositeDef) (types : List (ValueId × Term)) : Verdict :=
  if types.isEmpty then .accept else
    (canonicalize c.retainedVars (c.instanceFormula types)).modelVerdict

/-- **Pure Lean 4 Executable Dialect & Type Conversion Driver (`runDialectConversion`)**:
    1. Pre-certifies all `GraphMorphism` patterns via `checkGraphMorphism`;
    2. Optionally performs universal function/composite boundary signature conversion
       (`convertSignature = true` + `typeConversions`);
    3. Iteratively infers SSA value domains (for `DynamicallyLegal` rules & `typeConversions`)
       and converts illegal ops via certified `GraphMorphism`s, universal structural region-op
       signature conversion (`scf.for`/`scf.if`/`scf.while`), and multi-block CFG block-arg
       conversion (`cf.br`/`cf.cond_br`), materializing domain-specialized casts;
    4. Iteratively cancels inverse `builtin.unrealized_conversion_cast` pairs (same-block,
       fan-out, and cross-region) while synchronizing `boundary.results`;
    5. Rejects contradictions and failed final correspondences. `converted` reports
       execution success. Unresolved obligations remain visible in `contractVerdict`.
       Atomic failure returns the original host with the attempted output's verdicts. -/
def runDialectConversion (host : CompositeDef) (targetSpec : ConversionTargetSpec)
    (morphisms : List GraphMorphism) (castSchema : OpSchema)
    (maxSteps : Nat := 16) (types : List (ValueId × Term) := []) : DialectConversionReport :=
  let rejected := (morphisms.filter (fun gm =>
    let r := checkGraphMorphism (bindTargetTypeConverter targetSpec gm)
    !r.schedulable)).map (·.name)
  let initWF    := diagnoseCompositeWF host
  let invalid := !initWF.wellFormed || !host.passesConstraints types
  let pending := ModuleSignature.pending targetSpec host
  if invalid || !pending.isEmpty then
    let initPair := targetForHost targetSpec host
    let initTgt  := initPair.1
    let initDom  := initPair.2
    { status := .blocked,
      pathVerdict := if invalid then .reject else .unknown,
      constraintVerdict := (canonicalize host.retainedVars (compositeInlinedFormula host)).modelVerdict,
      contractVerdict := if invalid then .reject else .unknown,
      signatureVerdict := if pending.isEmpty then none else some .unknown,
      pendingSignatureUses := pending,
      legalityVerdict := targetSpec.regionLegalityVerdict initDom host.body,
      coConversion := checkCoConversionObligations host initDom,
      converted := false, fullyLegal := initTgt.isRegionFullyLegal host.body,
      castFree := countUnrealizedCastsRegion host.body == 0,
      rolledBack := targetSpec.atomic,
      stepsApplied := 0, castsCancelled := 0, appliedMorphisms := [],
      rejectedMorphisms := rejected,
      remainingIllegalOps := collectIllegalOpsRegion initTgt host.body,
      convertedValues := [],
      host := host, wfReport := initWF }
  else
    let convRes := materializeConversion host targetSpec morphisms castSchema maxSteps types
    let evidence := convRes.2.2.2.1.generatedTypes ++ types
    let cancelRes := castCancelLoop (convRes.1.castContext evidence) maxSteps ([], convRes.2.2.2.1.verdict) convRes.1 convRes.2.1
    let finalHost := cancelRes.1
    let finalWF   := cancelRes.2.1
    let finalPair := targetForHost targetSpec finalHost
    let finalTgt  := finalPair.1
    let finalDom  := finalPair.2
    let finalVerd := targetSpec.regionLegalityVerdict finalDom finalHost.body
    let finalCoConv := checkCoConversionObligations finalHost finalDom
    let legal := finalTgt.isRegionFullyLegal finalHost.body
    let cfree := countUnrealizedCastsRegion finalHost.body == 0
    let rem   := collectIllegalOpsRegion finalTgt finalHost.body
    let instanceCheck := conversionInstanceVerdict finalHost evidence
    let constraints := Verdict.and
      (canonicalize finalHost.retainedVars (compositeInlinedFormula finalHost)).modelVerdict instanceCheck
    let signature := signatureVerdict targetSpec host finalHost convRes.2.2.2.2 cancelRes.2.2.1
    let contract := Verdict.all
      [finalWF.verdict, constraints, finalVerd, finalCoConv.verdict, signature.getD .accept]
    let ok := finalWF.wellFormed && legal && contract != .reject
    let finalStatus : EngineStatus :=
      conversionEngineStatus ok cfree legal targetSpec.atomic convRes.2.2.1
    if targetSpec.atomic && !ok then
      { status              := .blocked
        constraintVerdict   := constraints
        contractVerdict     := contract
        signatureVerdict    := signature
        legalityVerdict     := finalVerd
        coConversion        := finalCoConv
        converted           := false
        fullyLegal          := legal
        castFree            := cfree
        rolledBack          := true
        stepsApplied        := convRes.2.2.1
        castsCancelled      := cancelRes.2.2.1.length
        castRedirects       := cancelRes.2.2.1
        pathVerdict         := cancelRes.2.2.2
        appliedMorphisms    := convRes.2.2.2.1.names
        rejectedMorphisms   := rejected
        remainingIllegalOps := rem
        convertedValues     := []
        host                := host
        wfReport            := initWF }
    else
      { status              := finalStatus
        constraintVerdict   := constraints
        contractVerdict     := contract
        signatureVerdict    := signature
        legalityVerdict     := finalVerd
        coConversion        := finalCoConv
        converted           := ok
        fullyLegal          := legal
        castFree            := cfree
        rolledBack          := false
        stepsApplied        := convRes.2.2.1
        castsCancelled      := cancelRes.2.2.1.length
        castRedirects       := cancelRes.2.2.1
        pathVerdict         := cancelRes.2.2.2
        appliedMorphisms    := convRes.2.2.2.1.names
        rejectedMorphisms   := rejected
        remainingIllegalOps := rem
        generatedTypes      := convRes.2.2.2.1.generatedTypes ++ transferTypes convRes.1 convRes.2.2.2.2
        convertedValues     := convRes.2.2.2.2
        host                := finalHost
        wfReport            := finalWF }

/-- **Theorem 11 (`runDialectConversion` Global Soundness — Static, Dynamic, Structural, Partial & Full)**:
    Whenever `runDialectConversion` reports `converted = true`, the resulting IR:
    1. Satisfies ALL deep recursive structural laws (`checkCompositeWF rep.host = true`);
    2. Passes the target's Boolean legality policy. See `contractVerdict` for evidence. -/
theorem runDialectConversion_sound (host : CompositeDef) (targetSpec : ConversionTargetSpec)
    (morphisms : List GraphMorphism) (castSchema : OpSchema) (maxSteps : Nat) (types : List (ValueId × Term))
    (hok : (runDialectConversion host targetSpec morphisms castSchema maxSteps types).converted = true) :
    let rep := runDialectConversion host targetSpec morphisms castSchema maxSteps types
    checkCompositeWF rep.host = true ∧
    (targetForHost targetSpec rep.host).1.isRegionFullyLegal rep.host.body = true := by
  dsimp only
  unfold runDialectConversion at hok ⊢
  dsimp only at hok ⊢
  split at hok
  · simp at hok
  · rename_i hinit
    split
    · exact absurd ‹_› hinit
    · let s := initConversionState host targetSpec castSchema (diagnoseCompositeWF host)
      have h0 : s.2.1 = diagnoseCompositeWF s.1 :=
        initConversionState_wf_eq host targetSpec castSchema (diagnoseCompositeWF host) rfl
      let certified := certifyMorphisms targetSpec morphisms (types ++ host.boundary.typeEvidence)
      let c := dialectConvLoop targetSpec certified castSchema
        maxSteps 0 s.1 s.2.1 s.2.2.1 s.2.2.2
      have h1 : c.2.1 = diagnoseCompositeWF c.1 :=
        dialectConvLoop_wf_eq targetSpec certified castSchema
          maxSteps 0 s.1 s.2.1 s.2.2.1 s.2.2.2 h0
      have h2 := castCancelLoop_wf_eq (c.1.castContext (c.2.2.2.1.generatedTypes ++ types)) maxSteps ([], c.2.2.2.1.verdict) c.1 c.2.1 h1
      split at hok
      · simp at hok
      · rename_i hnoRb
        split
        · exact absurd ‹_› hnoRb
        · simp only [Bool.and_eq_true] at hok
          rcases hok with ⟨⟨hwfB, hleg⟩, _⟩
          change (castCancelLoop (c.1.castContext (c.2.2.2.1.generatedTypes ++ types)) maxSteps ([], c.2.2.2.1.verdict) c.1 c.2.1).2.1.wellFormed = true at hwfB
          rw [h2] at hwfB
          exact ⟨(diagnoseCompositeWF_sound _ hwfB).1, hleg⟩

/-- Execution success never masks a refuted obligation. A certified output
    also has a model of its original constraints for every opaque oracle. -/
theorem runDialectConversion_contract (host : CompositeDef) (targetSpec : ConversionTargetSpec)
    (morphisms : List GraphMorphism) (castSchema : OpSchema) (maxSteps : Nat) (types : List (ValueId × Term)) :
    let r := runDialectConversion host targetSpec morphisms castSchema maxSteps types
    (r.converted = true → r.contractVerdict ≠ .reject ∧
      (deriveComposite r.host).unsat = false ∧ r.legalityVerdict ≠ .reject ∧
      r.coConversion.verdict ≠ .reject) ∧
    (r.converted = true → r.contractVerdict = .accept →
      r.wfReport.verdict = .accept ∧ r.legalityVerdict = .accept ∧
      r.coConversion.verdict = .accept ∧ ∀ 𝒪, ∃ ρ, (compositeInlinedFormula r.host).Accepts 𝒪 ρ) := by
  unfold runDialectConversion
  dsimp only
  split
  · simp
  · split
    · simp
    · constructor
      · intro h
        simp only [Bool.and_eq_true, bne_iff_ne] at h
        have ok := h.2
        refine ⟨ok, ?_⟩
        simp only [Ne, Verdict.all, Verdict.and_reject_iff, reduceCtorEq, or_false, not_or] at ok
        refine ⟨?_, ok.2.2.1, ok.2.2.2.1⟩
        have hc := ok.2.1.1
        unfold CanonicalResult.modelVerdict Formula.feasibility at hc
        split at hc
        · contradiction
        · rename_i hn
          exact Bool.eq_false_iff.mpr hn
      · intro _ h
        simp only [Verdict.all, Verdict.and_accept_iff, and_true] at h
        exact ⟨h.1, h.2.2.1, h.2.2.2.1, canonicalize_modelVerdict_accept _ _ _ h.2.1.1⟩

/-- Replay the actual attempted redirects in order. An accepted path or an
    independently accepted cast sequence preserves every SSA type in every
    model of the materialized instance. Rollback publishes no transfers. -/
theorem runDialectConversion_redirects (host : CompositeDef) (spec : ConversionTargetSpec)
    (rules : List GraphMorphism) (cast : OpSchema) (fuel : Nat) (types : List (ValueId × Term)) :
    let r := runDialectConversion host spec rules cast fuel types
    (r.rolledBack = true → r.host = host ∧ r.convertedValues = [] ∧ r.generatedTypes = []) ∧
    (r.pathVerdict = .accept ∨ (∀ e ∈ r.castRedirects, e.2 = .accept) →
      ∀ ρ, satCore ρ (materializedInstance host spec rules cast fuel types).core →
        ∀ v, ρ.tVal (valTVar (r.castRedirects.resolve v)) = ρ.tVal (valTVar v)) := by
  let c := materializeConversion host spec rules cast fuel types
  let pins := c.2.2.2.1.generatedTypes ++ types
  have typed := fun ρ (hs : satCore ρ (c.1.instanceFormula pins).core) =>
    castCancelLoop_typed (c.1.castContext pins) fuel ([], c.2.2.2.1.verdict) c.1 c.2.1 ρ
      (fun σ h => castContext_check_sound _ _ σ h ρ hs) (fun _ _ => rfl)
  unfold runDialectConversion
  dsimp only
  split
  · exact ⟨fun _ => ⟨rfl, rfl, rfl⟩, fun _ _ _ _ => rfl⟩
  · split
    · exact ⟨fun _ => ⟨rfl, rfl, rfl⟩, fun ok ρ hs => typed ρ hs ok⟩
    · exact ⟨by simp, fun ok ρ hs => typed ρ hs ok⟩

private theorem committed_signature (host : CompositeDef) (spec : ConversionTargetSpec)
    (rules : List GraphMorphism) (cast : OpSchema) (fuel : Nat) (types : List (ValueId × Term)) :
    let r := runDialectConversion host spec rules cast fuel types
    let s := (signatureVerdict spec host r.host r.convertedValues r.castRedirects).getD .accept
    r.converted = true → s ≠ .reject ∧ (r.contractVerdict = .accept → s = .accept) := by
  intro r s h
  unfold s
  unfold r runDialectConversion at h ⊢
  dsimp only at h ⊢
  split at h
  · contradiction
  · rename_i hi
    rw [ite_eq_right hi]
    split at h
    · contradiction
    · rename_i hk
      rw [ite_eq_right hk]
      simp only [Bool.and_eq_true, bne_iff_ne, Ne, Verdict.all, Verdict.and_reject_iff,
        reduceCtorEq, or_false, not_or] at h
      refine ⟨h.2.2.2.2.2, ?_⟩
      simp only [Verdict.all, Verdict.and_accept_iff, and_true]
      exact fun hc => hc.2.2.2.2

/-- Every committed signature respects the plan at the entry, every
    return, and the regrouped public boundary after cast redirects. -/
theorem runDialectConversion_signature (host : CompositeDef) (spec : ConversionTargetSpec)
    (rules : List GraphMorphism) (cast : OpSchema) (fuel : Nat) (types : List (ValueId × Term))
    (plan : SignaturePlan) (hp : spec.signaturePlan? host = some plan) :
    let r := runDialectConversion host spec rules cast fuel types
    r.converted = true →
      plan.matchesBoundary host r.host r.convertedValues r.castRedirects ∧
      (r.contractVerdict = .accept → (plan.tau host.boundary r.host.boundary).Accepted ∧
        plan.concrete host.boundary) := by
  intro r h
  have evidence := committed_signature host spec rules cast fuel types h
  simp only [signatureVerdict, hp] at evidence
  split at evidence
  · refine ⟨by assumption, fun hc => ?_⟩
    obtain ⟨tau, pins⟩ := Verdict.and_accept_iff.mp (evidence.2 hc)
    exact ⟨(Tau.verdict_accept_iff _).mp tau, by split at pins <;> first | assumption | contradiction⟩
  · exact (evidence.1 rfl).elim

theorem runDialectConversion_module (host : CompositeDef) (spec : ConversionTargetSpec)
    (rules : List GraphMorphism) (cast : OpSchema) (fuel : Nat) (types : List (ValueId × Term))
    (table : host.boundary.isSymbolTable) (requested : spec.convertSignature)
    (active : spec.typeConversions.isEmpty = false) :
    let r := runDialectConversion host spec rules cast fuel types
    let base := freshPrefix host "mod" true
    let plans := ModuleSignature.changes host spec.typeConverter (inferHostValueDomains host) base
    r.converted = true → ModuleSignature.tracks base plans host r.host r.castRedirects := by
  intro r base plans h
  apply ModuleSignature.verdict_tracks spec
  have ok := (committed_signature host spec rules cast fuel types h).1
  have skip : spec.signaturePlan? host = none := by
    simp [ConversionTargetSpec.signaturePlan?, table, guard]; rfl
  simpa only [signatureVerdict, skip, requested, active, table, Bool.not_false, Bool.and_self,
    ↓reduceIte, Option.getD_some] using ok

theorem runDialectConversion_covered (host : CompositeDef) (spec : ConversionTargetSpec)
    (rules : List GraphMorphism) (cast : OpSchema) (fuel : Nat) (types : List (ValueId × Term))
    (table : host.boundary.isSymbolTable) (requested : spec.convertSignature)
    (active : spec.typeConversions.isEmpty = false)
    (ok : (runDialectConversion host spec rules cast fuel types).converted) :
    let plans := ModuleSignature.changes host spec.typeConverter (inferHostValueDomains host)
      (freshPrefix host "mod" true)
    ∀ s ∈ ModuleSignature.sites host, ∀ u ∈ s.node.schema.mechanisms.symbol.symbolUses,
      ∀ x, ModuleSignature.action? plans s u = some x → ModuleSignature.covered s.node u := by
  apply (ModuleSignature.gaps_empty_iff ..).mp
  unfold runDialectConversion at ok
  dsimp only at ok
  split at ok
  · contradiction
  · rename_i valid
    simp only [Bool.or_eq_true, not_or] at valid
    have empty : ModuleSignature.pending spec host = [] := by simpa using valid.2
    simp only [ModuleSignature.pending, table, requested, active, Bool.not_false,
      Bool.and_self, ↓reduceIte, List.append_eq_nil_iff] at empty
    exact empty.1

#print axioms runDialectConversion_covered
#print axioms runDialectConversion_module

/-- **Theorem 17 (`runDialectConversion` Transactional Atomicity Soundness)**:
    Whenever `targetSpec.atomic = true`, `runDialectConversion` is strictly all-or-nothing:
    EITHER conversion succeeds completely (`converted = true ∧ rolledBack = false`, deeply WF
    and passes target policy), OR it rolls back cleanly (`converted = false ∧ rolledBack = true ∧
    rep.host = host`), guaranteeing zero partial mutation of `host`! -/
theorem runDialectConversion_transactional_sound (host : CompositeDef)
    (targetSpec : ConversionTargetSpec) (morphisms : List GraphMorphism)
    (castSchema : OpSchema) (maxSteps : Nat) (types : List (ValueId × Term))
    (hatomic : targetSpec.atomic = true) :
    let rep := runDialectConversion host targetSpec morphisms castSchema maxSteps types
    (rep.converted = true ∧ rep.rolledBack = false ∧
      checkCompositeWF rep.host = true ∧
      (targetForHost targetSpec rep.host).1.isRegionFullyLegal rep.host.body = true) ∨
    (rep.converted = false ∧ rep.rolledBack = true ∧ rep.host = host) := by
  dsimp only
  cases h : (runDialectConversion host targetSpec morphisms castSchema maxSteps types).converted with
  | true =>
    refine Or.inl ⟨rfl, ?_, runDialectConversion_sound _ _ _ _ _ _ h⟩
    unfold runDialectConversion at h ⊢
    dsimp only at h ⊢
    split <;> simp_all only [↓reduceIte, Bool.false_eq_true]
    split <;> simp_all only [↓reduceIte, Bool.false_eq_true]
  | false =>
    refine Or.inr ⟨rfl, ?_⟩
    unfold runDialectConversion at h ⊢
    dsimp only at h ⊢
    split
    · exact ⟨hatomic, rfl⟩
    · rename_i hstart
      rw [ite_eq_right hstart] at h
      split
      · exact ⟨rfl, rfl⟩
      · rename_i hn
        rw [ite_eq_right hn] at h
        exfalso
        apply hn
        simp only [hatomic, Bool.true_and, Bool.not_eq_true']
        exact h

/-- **Theorem 18 (`runDialectConversion` Unconditional WF Preservation)**:
    For ANY well-formed host IR (`checkCompositeWF host = true`), regardless of whether
    conversion succeeds, partially converts, or rolls back, the returned `rep.host` ALWAYS
    satisfies global deep structural well-formedness (`checkCompositeWF rep.host = true`). -/
theorem runDialectConversion_wf_preserved (host : CompositeDef)
    (targetSpec : ConversionTargetSpec) (morphisms : List GraphMorphism)
    (castSchema : OpSchema) (maxSteps : Nat) (types : List (ValueId × Term))
    (hwf : checkCompositeWF host = true) :
    checkCompositeWF (runDialectConversion host targetSpec morphisms castSchema maxSteps types).host = true := by
  unfold runDialectConversion
  dsimp only
  split
  · exact hwf
  · let s := initConversionState host targetSpec castSchema (diagnoseCompositeWF host)
    have h0 : checkCompositeWF s.1 = true :=
      initConversionState_wf_preserved host targetSpec castSchema (diagnoseCompositeWF host) hwf
    let certified := certifyMorphisms targetSpec morphisms (types ++ host.boundary.typeEvidence)
    let c := dialectConvLoop targetSpec certified castSchema
      maxSteps 0 s.1 s.2.1 s.2.2.1 s.2.2.2
    have h1 : checkCompositeWF c.1 = true :=
      dialectConvLoop_wf_preserved targetSpec certified castSchema
        maxSteps 0 s.1 s.2.1 s.2.2.1 s.2.2.2 h0
    split
    · exact hwf
    · exact castCancelLoop_wf_preserved (c.1.castContext (c.2.2.2.1.generatedTypes ++ types)) maxSteps ([], c.2.2.2.1.verdict) c.1 c.2.1 h1

private theorem foldl_cfg_step_len
    (step : IRBlock → Nat → IRBlock × ValueTransfers) :
    ∀ (xs : List (IRBlock × Nat)) (accB : List IRBlock) (accCv : ValueTransfers),
      (xs.foldl (fun (aB, aCv) (blk, bi) =>
        let (blk2, cv) := step blk bi
        (aB ++ [blk2], aCv ++ cv)) (accB, accCv)).1.length =
      accB.length + xs.length
  | [], accB, _ => by simp
  | (blk, bi) :: xs, accB, accCv => by
      simp only [List.foldl_cons]
      rw [foldl_cfg_step_len step xs]
      simp
      omega

/-- **Theorem 24 (`convertOneCfgBlockInList` `1:1`/`1:N` CFG Block-Count Preservation)**:
    Whenever `convertOneCfgBlockInList` unpacks a non-entry CFG block's arguments (`1:1` or `1:N`)
    and rewrites all predecessor `BranchOpInterface` terminators (`cf.br`/`cf.cond_br`), the
    resulting CFG block list preserves the exact block count (`newBlks.length = blks.length`). -/
theorem convertOneCfgBlockInList_preserves_blocks_len (typeRules : List TypeConversionRule)
    (valDom : ValueId → TermConstraint) (castSchema : OpSchema) (pfx : String)
    (blks newBlks : List IRBlock) (conv : ValueTransfers)
    (h : convertOneCfgBlockInList typeRules valDom castSchema pfx blks = some (newBlks, conv)) :
    newBlks.length = blks.length := by
  cases blks with
  | nil => simp [convertOneCfgBlockInList] at h
  | cons b0 rest =>
      cases rest with
      | nil => simp [convertOneCfgBlockInList] at h
      | cons b1 rest' =>
          unfold convertOneCfgBlockInList at h
          dsimp only at h
          split at h
          · simp at h
          · rename_i tbi tblk convArgs _
            injection h with hpair
            have hblks : newBlks = (Prod.mk newBlks conv).1 := rfl
            rw [← hpair] at hblks
            rw [hblks]
            have hlen := foldl_cfg_step_len
              (convertOneCfgBlockStep valDom castSchema pfx tbi tblk.id convArgs)
              ((b0 :: b1 :: rest').zipIdx) [] []
            simpa [List.length_zipIdx] using hlen

/-- Convergence requires execution success, deep WF, target policy compliance
    and no residual casts. The contract can still have unresolved obligations. -/
theorem runDialectConversion_status_converged_sound (host : CompositeDef)
    (targetSpec : ConversionTargetSpec) (morphisms : List GraphMorphism)
    (castSchema : OpSchema) (maxSteps : Nat) (types : List (ValueId × Term))
    (hconv : (runDialectConversion host targetSpec morphisms castSchema maxSteps types).status = .converged) :
    let rep := runDialectConversion host targetSpec morphisms castSchema maxSteps types
    rep.converted = true ∧ rep.castFree = true ∧
    checkCompositeWF rep.host = true ∧
    (targetForHost targetSpec rep.host).1.isRegionFullyLegal rep.host.body = true := by
  dsimp only
  have hok_cf : (runDialectConversion host targetSpec morphisms castSchema maxSteps types).converted = true ∧
      (runDialectConversion host targetSpec morphisms castSchema maxSteps types).castFree = true := by
    unfold runDialectConversion at hconv ⊢
    dsimp only at hconv ⊢
    split at hconv
    · cases hconv
    · rename_i hinit
      split
      · exact absurd ‹_› hinit
      · split at hconv
        · cases hconv
        · rename_i hnoRb
          split
          · exact absurd ‹_› hnoRb
          · exact conversionEngineStatus_converged _ _ _ _ _ hconv
  have hsound := runDialectConversion_sound host targetSpec morphisms castSchema maxSteps types hok_cf.1
  exact ⟨hok_cf.1, hok_cf.2, hsound.1, hsound.2⟩

end Essence
