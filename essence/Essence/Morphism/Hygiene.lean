module

public import Essence.IR.Formula
public import Essence.Morphism.SSA
public import Essence.Composition.Bindings

/-! Rename a nested fragment and choose a prefix fresh for the host. -/

public section

namespace Essence

/-- Disjoint tags keep an unsigiled ID distinct from its sigiled spelling. -/
private def localId : List Char → List Char
  | '%' :: '_' :: cs => '_' :: '_' :: cs
  | '%' :: cs => cs
  | cs => '_' :: 'n' :: cs

def mapHygienicVal (vmap : SSAMap) (pfx : String) (v : ValueId) : ValueId :=
  (vmap.lookup v).getD ("%" ++ pfx ++ "_" ++ String.ofList (localId v.toList))

theorem mapHygienicVal_bound {m : SSAMap} {x y : ValueId} (h : m.lookup x = some y) (p : String) :
    mapHygienicVal m p x = y := by
  simp [mapHygienicVal, h]

theorem mapHygienicVal_private {m : SSAMap} {x y : ValueId} (pfx : String)
    (hx : m.lookup x = none) (hy : m.lookup y = none) :
    mapHygienicVal m pfx x = mapHygienicVal m pfx y ↔ x = y := by
  have inj (a b) (h : localId a = localId b) : a = b := by
    unfold localId at h
    split at h <;> split at h <;> grind
  simp only [mapHygienicVal, hx, hy, Option.getD_none, String.append_right_inj]
  constructor
  · intro h
    exact String.toList_inj.mp (inj _ _ (by simpa using congrArg String.toList h))
  · rintro rfl; rfl

@[expose] section

mutual
/-- Recursively alpha-rename an `IRRegion` hygienically using `vmap` and prefix `pfx`. -/
def remapRegionHygienic (vmap : List (ValueId × ValueId)) (pfx : String) (r : IRRegion) : IRRegion :=
  { r with
    id     := pfx ++ "_" ++ r.id
    blocks := remapBlocksHygienic vmap pfx r.blocks }
termination_by sizeOf r

def remapBlocksHygienic (vmap : List (ValueId × ValueId)) (pfx : String) : List IRBlock → List IRBlock
  | [] => []
  | ⟨bid, args, nodes⟩ :: bs =>
      let b' : IRBlock :=
        { id    := pfx ++ "_" ++ bid
          args  := args.map (mapHygienicVal vmap pfx)
          nodes := remapNodesHygienic vmap pfx nodes }
      b' :: remapBlocksHygienic vmap pfx bs
termination_by bs => sizeOf bs

def remapNodesHygienic (vmap : List (ValueId × ValueId)) (pfx : String) : List IRNode → List IRNode
  | [] => []
  | n :: ns =>
      have := n.sizeOf_regions_lt
      let n' : IRNode :=
        { n with
          id          := pfx ++ "_" ++ n.id
          operandVals := n.operandVals.map (·.map (mapHygienicVal vmap pfx))
          resultVals  := n.resultVals.map (·.map (mapHygienicVal vmap pfx))
          successors  := n.successors.map (fun (b, vs) => (pfx ++ "_" ++ b, vs.map (mapHygienicVal vmap pfx)))
          regions     := remapRegionsHygienic vmap pfx n.regions }
      n' :: remapNodesHygienic vmap pfx ns
termination_by ns => sizeOf ns

def remapRegionsHygienic (vmap : List (ValueId × ValueId)) (pfx : String) : List IRRegion → List IRRegion
  | [] => []
  | r :: rs => remapRegionHygienic vmap pfx r :: remapRegionsHygienic vmap pfx rs
termination_by rs => sizeOf rs
end

end

/-- A public or opaque variable can use the same spelling as an internal
    node field or an SSA type. Reserve all three namespaces before cloning. -/
private def occupiedNames (r : IRRegion) : List String :=
  r.id :: r.blocks.attach.flatMap fun b =>
    b.val.id :: b.val.args ++ b.val.nodes.attach.flatMap fun n =>
      n.val.id :: nodeAllResults n.val ++ n.val.regions.attach.flatMap fun child =>
        occupiedNames child.val
termination_by sizeOf r
decreasing_by
  have h₁ := List.sizeOf_lt_of_mem b.property
  have h₂ := List.sizeOf_lt_of_mem n.property
  have h₃ := List.sizeOf_lt_of_mem child.property
  have := r.sizeOf_blocks_lt
  have := b.val.sizeOf_nodes_lt
  have := n.val.sizeOf_regions_lt
  omega

def freshPrefix (cur : CompositeDef) (base : String) (preferBase : Bool := false) : String :=
  let names := (compositeInlinedFormula cur).support.append cur.extVars
  let used := occupiedNames cur.body ++ cur.boundary.operands.flatMap Prod.snd ++
    (names.tVars ++ names.iVars ++ names.rVars).map VarId.spelling
  let taken (tag : String) :=
    let localName := tag ++ "_"
    let value := "%" ++ localName
    used.any fun n => n.startsWith localName ||
      n.startsWith value || n.startsWith (valTVar value).spelling
  let rec go : Nat → String
    | 0 => base
    | i + 1 =>
      let tag := s!"{base}{i}"
      if taken tag then go i else tag
  if preferBase && !taken base then base else go (used.length + 1)

end Essence
