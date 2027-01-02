module

public import Essence.Morphism.Subdivision
import Mathlib.Data.List.Forall2

/-! Build a candidate only when every predecessor can transport its
    ordered operand groups, successor slices and subdivision fields. -/

public section

namespace Essence

/-- An edit needs the physical operand positions on every predecessor.
    Repeated SSA values can refer to distinct forwarding positions. -/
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
          changes.all fun (i, _) => i >= s.produced))

/-- Helper: convert one block (if it is the target block `tbi`) and rewrite its terminator
    if it branches to `tgtBid`, supporting both `1:1` and `1:N` unpacking. -/
private def convertOneCfgBlockStep (valDom : ValueId → TermConstraint) (castSchema : OpSchema)
    (pfx : String) (tbi : Nat) (tgtBid : BlockId) (convArgs : List (Nat × List TermConstraint))
    (blk : IRBlock) (bi : Nat) : Option (IRBlock × ValueTransfers) := do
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
  let (blk2, predCv) ←
    match blk1.nodes.reverse with
    | [] => pure (blk1, [])
    | termOp :: revInit =>
        if termOp.successors.any (fun s => s.1 == tgtBid) then do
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
          let images := termOp.operandVals.flatten.zipIdx.map fun (v,i) => (edits.lookup i).getD [v]
          let resized ← Subdivision.resize? termOp images
          let newSuccs := termOp.successors.map fun (dst, s) =>
            match s.operandStart? with
            | none => (dst, s)
            | some i =>
              let start := (update 0 (termOp.operandVals.flatten.take i)).length
              (dst, { s with values := update i s.values, operandStart? := some start })
          let newTerm := { resized with successors := newSuccs }
          return ({ blk1 with nodes := revInit.reverse ++ preCasts ++ [newTerm] }, sCv)
        else pure (blk1, [])
  return (blk2, baCv ++ predCv)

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
      (rest.zipIdx).findSome? fun (b, idx) => do
        let changes := b.args.zipIdx.filterMap fun (v, i) =>
          (matchTypeConversionMany typeRules (valDom v)).map (i, ·)
        guard (!changes.isEmpty && canRewriteEdges blks b changes)
        let rows ← blks.zipIdx.mapM fun (blk, bi) =>
          convertOneCfgBlockStep valDom castSchema pfx (idx+1) b.id changes blk bi
        return (rows.map Prod.fst, rows.flatMap Prod.snd)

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
          rw [convertOneCfgBlockInList] at h
          case x => simp
          obtain ⟨⟨blk,i⟩, _, hit⟩ := List.exists_of_findSome?_eq_some h
          simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hit
          obtain ⟨_, _, rows, made, rfl, _⟩ := hit
          simpa using (List.mapM_eq_some_iff_forall₂.mp made).length_eq.symm

end Essence
