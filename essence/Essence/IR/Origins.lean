module

public import Essence.IR.Structure
public import Essence.IR.Positions
public import Essence.Constraints.Reachability

/-! Keep possible escape paths separate from definite forwarding. -/

@[expose] public section

namespace Essence

mutual
/-- Backward edges for declared aliases, CFG forwarding and region yields. -/
def collectEscapeEdgesRegion (r : IRRegion) : List (ValueId × ValueId) :=
  successorEscapeEdges r ++ collectEscapeEdgesBlocks r.blocks
termination_by sizeOf r

def collectEscapeEdgesBlocks : List IRBlock → List (ValueId × ValueId)
  | [] => []
  | ⟨_, _, nodes⟩ :: bs => collectEscapeEdgesNodes nodes ++ collectEscapeEdgesBlocks bs
termination_by bs => sizeOf bs

def collectEscapeEdgesNodes : List IRNode → List (ValueId × ValueId)
  | [] => []
  | n :: ns =>
      have := n.sizeOf_regions_lt
      instantiateAliases n ++ n.regionOrigins ++ collectEscapeEdgesRegions n.regions ++ collectEscapeEdgesNodes ns
termination_by ns => sizeOf ns

def collectEscapeEdgesRegions : List IRRegion → List (ValueId × ValueId)
  | [] => []
  | r :: rs => collectEscapeEdgesRegion r ++ collectEscapeEdgesRegions rs
termination_by rs => sizeOf rs
end

/-- Partition a flat return by the declared group lengths. Equal SSA names
    in two positions do not identify the sets of possible providers there. -/
def CompositeBoundary.resultSlice (b : CompositeBoundary) (i : Nat) (row : List ValueId) :=
  let sizes := b.results.map (·.2.length)
  (row.drop (sizes.take i).sum).take (sizes[i]?.getD 0)

/-- A slot edge is a may-alias relation. Without element-level evidence it
    must cover every pair of values in the two groups. -/
def boundaryAliases (b : CompositeBoundary) (edges : List (ValueId × ValueId))
    (rows : List (List ValueId)) : List AliasingEdge :=
  b.results.zipIdx.flatMap fun (result, i) =>
    let reachable := computeEscapingValues edges (result.2 ++ rows.flatMap (b.resultSlice i))
    b.operands.zipIdx.filterMap fun (operand, j) =>
      if operand.2.any reachable.contains then some ⟨i, j⟩ else none

theorem mem_boundaryAliases_iff (b : CompositeBoundary) (edges : List (ValueId × ValueId))
    (rows : List (List ValueId)) (i j : Nat) :
    ⟨i, j⟩ ∈ boundaryAliases b edges rows ↔
      ∃ r o, b.results[i]? = some r ∧ b.operands[j]? = some o ∧
        ∃ v ∈ o.2, Escapes edges (r.2 ++ rows.flatMap (b.resultSlice i)) v := by
  simp [boundaryAliases, List.mem_flatMap, List.mem_filterMap, List.mem_zipIdx_iff_getElem?,
    List.any_eq_true, mem_computeEscapingValues_iff]
  constructor
  · rintro ⟨a, r, _, hr, o, vs, _, ho, hv, rfl, rfl⟩
    exact ⟨a, r, hr, o, vs, ho, hv⟩
  · rintro ⟨a, r, hr, o, vs, ho, hv⟩
    exact ⟨a, r, i, hr, o, vs, j, ho, hv, rfl, rfl⟩

/-- Follow only exact forwarding. A cycle supplies no provider. -/
def forwardingOrigin (edges : List (ValueId × ValueId)) (v : ValueId) : ValueId :=
  ((computeEscapingValues edges [v]).find? fun w => (edges.lookup w).isNone).getD v

theorem forwardingOrigin_path (edges : List (ValueId × ValueId)) (v : ValueId) :
    Escapes edges [v] (forwardingOrigin edges v) := by
  unfold forwardingOrigin
  cases h : (computeEscapingValues edges [v]).find? _ with
  | none => exact .seed (by simp)
  | some w => exact (mem_computeEscapingValues_iff _ _ _).mp (List.mem_of_find?_eq_some h)

/-- An unresolved successor mapping blocks the entire destination, even
    when another predecessor supplies an explicit binding. -/
def IRRegion.explicitForwarding (r : IRRegion) : List (ValueId × ValueId) :=
  if r.kind != .ssaCFG || !entryBlockHasNoPreds r || !(r.blocks.map (·.id)).Nodup ||
      !(regionAllDefined r).Nodup then [] else
  let pending := r.blocks.flatMap fun b =>
    match blockTerminator? b with
    | none => []
    | some t =>
      if fixedSuccessors t && checkBlockSuccessors_L4 r t &&
          t.successors.all (fun e => e.2.mode == .exact && e.2.produced == 0) &&
          t.schema.formula.opaques.isEmpty &&
          t.schema.dependencies.isEmpty then [] else t.successors.map Prod.fst
  let blocked := (r.blocks.filter fun b => pending.contains b.id).flatMap (·.args)
  (successorEscapeEdges r).filter fun e => !blocked.contains e.1

/-- A block argument forwards an exact provider only when all incoming
    values already agree. Each productive round settles a new argument. -/
def closeForwarding (cfg known : List (ValueId × ValueId)) : Nat → List (ValueId × ValueId)
  | 0 => known
  | n + 1 =>
    let next := cfg.filter fun (p, v) => (known.lookup p).isNone &&
      cfg.all fun (q, w) => p != q || forwardingOrigin known v == forwardingOrigin known w
    if next.isEmpty then known else closeForwarding cfg (next ++ known) n

def CompositeDef.forwardingEdges (c : CompositeDef) : List (ValueId × ValueId) :=
  if !c.unambiguousInputs then [] else
  let edges := c.body.blocks.flatMap fun b => b.nodes.flatMap IRNode.instantiateForwarding
  let defs := regionAllDefined c.body
  let inputs := c.boundary.operands.flatMap Prod.snd
  let direct := edges.filter fun (r, v) => defs.count r == 1 && !inputs.contains r && defs.count v ≤ 1
  let cfg := c.body.explicitForwarding
  closeForwarding cfg direct cfg.length

end Essence
