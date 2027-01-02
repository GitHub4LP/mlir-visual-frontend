module

public import Essence.Morphism.Block.Context

/-! Preserve placement, terminators, group sizes and symbol tables at the hole. -/

public section

namespace Essence

private theorem checkNodesSegments_L3_deep_append (xs ys : List IRNode) :
    checkNodesSegments_L3_deep (xs ++ ys) =
      (checkNodesSegments_L3_deep xs && checkNodesSegments_L3_deep ys) := by
  induction xs with
  | nil => simp [checkNodesSegments_L3_deep]
  | cons x rest ih =>
      simp only [List.cons_append, checkNodesSegments_L3_deep, ih, Bool.and_assoc]

private theorem checkBlocksSegments_L3_deep_append (bs₁ bs₂ : List IRBlock) :
    checkBlocksSegments_L3_deep (bs₁ ++ bs₂) =
      (checkBlocksSegments_L3_deep bs₁ && checkBlocksSegments_L3_deep bs₂) := by
  induction bs₁ with
  | nil => simp [checkBlocksSegments_L3_deep]
  | cons b rest ih =>
      cases b
      simp only [List.cons_append, checkBlocksSegments_L3_deep, ih, Bool.and_assoc]

/-- **Core Metatheorem (`context_plug_preserves_L3_deep`)**:
    Plugging locally L3-valid `rhsNodes` into ANY outer `BlockContext` `C[·]` whose
    `C[lhsNodes]` satisfies deep recursive L3 (`checkRegionSegments_L3_deep`)
    constructively preserves deep recursive L3 on `C[rhsNodes]`. -/
theorem context_plug_preserves_L3_deep (ctx : BlockContext)
    (lhsNodes rhsNodes : List IRNode)
    (hlhs : checkRegionSegments_L3_deep (ctx.plug lhsNodes).body = true)
    (hrhs : checkNodesSegments_L3_deep rhsNodes = true) :
    checkRegionSegments_L3_deep (ctx.plug rhsNodes).body = true := by
  simp only [BlockContext.plug, checkRegionSegments_L3_deep,
    checkBlocksSegments_L3_deep_append, checkBlocksSegments_L3_deep,
    checkNodesSegments_L3_deep_append, Bool.and_eq_true, Bool.and_true] at hlhs ⊢
  rcases hlhs with ⟨⟨hpreB, ⟨hpreN, _⟩, hpostN⟩, hpostB⟩
  exact ⟨⟨hpreB, ⟨hpreN, hrhs⟩, hpostN⟩, hpostB⟩

private theorem checkNodesPlacement_deep_append (parent? : Option OpName) (ancs : List OpName)
    (xs ys : List IRNode) :
    checkNodesPlacement_deep parent? ancs (xs ++ ys) =
      (checkNodesPlacement_deep parent? ancs xs && checkNodesPlacement_deep parent? ancs ys) := by
  induction xs with
  | nil => simp [checkNodesPlacement_deep]
  | cons x rest ih =>
      simp only [List.cons_append, checkNodesPlacement_deep, ih, Bool.and_assoc]

private theorem checkBlocksPlacement_deep_append (parent? : Option OpName) (ancs : List OpName)
    (bs₁ bs₂ : List IRBlock) :
    checkBlocksPlacement_deep parent? ancs (bs₁ ++ bs₂) =
      (checkBlocksPlacement_deep parent? ancs bs₁ && checkBlocksPlacement_deep parent? ancs bs₂) := by
  induction bs₁ with
  | nil => simp [checkBlocksPlacement_deep]
  | cons b rest ih =>
      cases b
      simp only [List.cons_append, checkBlocksPlacement_deep, ih, Bool.and_assoc]

/-- **Core Metatheorem (`context_plug_preserves_placement_deep`)**:
    Plugging locally placement-valid `rhsNodes` (`HasParent`/`HasAncestor`) into ANY outer
    `BlockContext` `C[·]` whose `C[lhsNodes]` satisfies deep Placement constructively
    preserves deep Placement on `C[rhsNodes]`. -/
theorem context_plug_preserves_placement_deep (ctx : BlockContext)
    (parent? : Option OpName) (ancs : List OpName)
    (lhsNodes rhsNodes : List IRNode)
    (hlhs : checkRegionPlacement_deep parent? ancs (ctx.plug lhsNodes).body = true)
    (hrhs : checkNodesPlacement_deep parent? ancs rhsNodes = true) :
    checkRegionPlacement_deep parent? ancs (ctx.plug rhsNodes).body = true := by
  simp only [BlockContext.plug, checkRegionPlacement_deep,
    checkBlocksPlacement_deep_append, checkBlocksPlacement_deep,
    checkNodesPlacement_deep_append, Bool.and_eq_true, Bool.and_true] at hlhs ⊢
  rcases hlhs with ⟨⟨hpreB, ⟨hpreN, _⟩, hpostN⟩, hpostB⟩
  exact ⟨⟨hpreB, ⟨hpreN, hrhs⟩, hpostN⟩, hpostB⟩

private theorem checkNodesTermChildren_L4_append (xs ys : List IRNode) :
    checkNodesTermChildren_L4 (xs ++ ys) =
      (checkNodesTermChildren_L4 xs && checkNodesTermChildren_L4 ys) := by
  induction xs with
  | nil => simp [checkNodesTermChildren_L4]
  | cons x rest ih =>
      simp only [List.cons_append, checkNodesTermChildren_L4, ih, Bool.and_assoc]

private theorem checkBlocksTermChildren_L4_append (bs₁ bs₂ : List IRBlock) :
    checkBlocksTermChildren_L4 (bs₁ ++ bs₂) =
      (checkBlocksTermChildren_L4 bs₁ && checkBlocksTermChildren_L4 bs₂) := by
  induction bs₁ with
  | nil => simp [checkBlocksTermChildren_L4]
  | cons b rest ih =>
      cases b
      simp only [List.cons_append, checkBlocksTermChildren_L4, ih, Bool.and_assoc]

/-- All regions preserve transferred positions. SSA regions must also
    preserve the last operation. -/
theorem BlockContext.preservesEnds (ctx : BlockContext) (nt : Bool) (xs ys : List IRNode)
    (old : checkRegionTerminators_L4_deep nt (ctx.plug xs).body = true)
    (children : checkNodesTermChildren_L4 ys = true)
    (edges : (ctx.focus xs).transfers = (ctx.focus ys).transfers)
    (term : ctx.host.body.kind = .ssaCFG → blockTerminator? (ctx.focus xs) = blockTerminator? (ctx.focus ys))
    (mid : checkNoMidBlockTerminators_L4 (ctx.focus ys).nodes = true) :
    checkRegionTerminators_L4_deep nt (ctx.plug ys).body = true := by
  rw [checkRegionTerminators_L4_deep, Bool.and_eq_true] at old ⊢
  obtain ⟨top, nested⟩ := old
  constructor
  · have targets (es) : checkSuccessors (ctx.plug xs).body es = checkSuccessors (ctx.plug ys).body es := by
      unfold checkSuccessors
      congr 1
      funext pair
      rcases pair with ⟨bid, args⟩
      simp only [plug, List.find?_append, List.find?_cons]
      cases ctx.preBlocks.find? (fun b => b.id == bid) with
      | some _ => rfl
      | none => cases ctx.blockId == bid <;> rfl
    have ends : (ctx.focus xs).endValid ctx.host.body.kind nt =
        (ctx.focus ys).endValid ctx.host.body.kind nt := by
      unfold IRBlock.endValid
      cases h : ctx.host.body.kind with
      | graphRegion => simp
      | ssaCFG => rw [term h]
    have blocks (zs) : (ctx.plug zs).body.blocks =
        ctx.preBlocks ++ [ctx.focus zs] ++ ctx.postBlocks := rfl
    have kind (zs) : (ctx.plug zs).body.kind = ctx.host.body.kind := rfl
    simp only [checkRegionTerminators_L4, blocks, kind, List.all_append, List.all_cons,
      List.all_nil, Bool.and_true, Bool.and_eq_true, targets, edges, ends] at top ⊢
    exact ⟨⟨top.1.1, mid, top.1.2.2⟩, top.2⟩
  · simp only [BlockContext.plug, checkBlocksTermChildren_L4_append, checkBlocksTermChildren_L4,
      checkNodesTermChildren_L4_append, Bool.and_eq_true, Bool.and_true] at nested ⊢
    rcases nested with ⟨⟨pre, ⟨head, _⟩, tail⟩, post⟩
    exact ⟨⟨pre, ⟨head, children⟩, tail⟩, post⟩

#print axioms BlockContext.preservesEnds

theorem context_plug_preserves_L4_deep (ctx : BlockContext) (noTermAllowed : Bool)
    (lhsNodes rhsNodes : List IRNode)
    (hlhs : checkRegionTerminators_L4_deep noTermAllowed (ctx.plug lhsNodes).body = true)
    (hrhs_child : checkNodesTermChildren_L4 rhsNodes = true)
    (hterm :
      blockTerminator? ⟨ctx.blockId, ctx.blockArgs, ctx.preNodes ++ lhsNodes ++ ctx.postNodes⟩ =
      blockTerminator? ⟨ctx.blockId, ctx.blockArgs, ctx.preNodes ++ rhsNodes ++ ctx.postNodes⟩)
    (hnoMid :
      checkNoMidBlockTerminators_L4 (ctx.preNodes ++ rhsNodes ++ ctx.postNodes) = true) :
    checkRegionTerminators_L4_deep noTermAllowed (ctx.plug rhsNodes).body = true := by
  apply ctx.preservesEnds noTermAllowed lhsNodes rhsNodes hlhs hrhs_child _ (fun _ => hterm) hnoMid
  unfold IRBlock.transfers BlockContext.focus
  rw [hterm]

/-- **Combined Constructive Structural WF Theorem (`context_plug_preserves_L3_placement_L4`)**:
    In ANY outer `BlockContext` `C[·]`, substituting locally well-formed `rhsNodes` for
    `lhsNodes` constructively preserves deep L3 segments, Placement (`HasParent`/`HasAncestor`),
    and L4 terminators/CFG arities — with ZERO reliance on a runtime WF guard. -/
theorem context_plug_preserves_L3_placement_L4 (ctx : BlockContext)
    (parent? : Option OpName) (ancs : List OpName) (noTermAllowed : Bool)
    (lhsNodes rhsNodes : List IRNode)
    (hL3_lhs : checkRegionSegments_L3_deep (ctx.plug lhsNodes).body = true)
    (hPl_lhs : checkRegionPlacement_deep parent? ancs (ctx.plug lhsNodes).body = true)
    (hL4_lhs : checkRegionTerminators_L4_deep noTermAllowed (ctx.plug lhsNodes).body = true)
    (hL3_rhs : checkNodesSegments_L3_deep rhsNodes = true)
    (hPl_rhs : checkNodesPlacement_deep parent? ancs rhsNodes = true)
    (hL4_rhs : checkNodesTermChildren_L4 rhsNodes = true)
    (hterm :
      blockTerminator? ⟨ctx.blockId, ctx.blockArgs, ctx.preNodes ++ lhsNodes ++ ctx.postNodes⟩ =
      blockTerminator? ⟨ctx.blockId, ctx.blockArgs, ctx.preNodes ++ rhsNodes ++ ctx.postNodes⟩)
    (hnoMid :
      checkNoMidBlockTerminators_L4 (ctx.preNodes ++ rhsNodes ++ ctx.postNodes) = true) :
    checkRegionSegments_L3_deep (ctx.plug rhsNodes).body = true ∧
    checkRegionPlacement_deep parent? ancs (ctx.plug rhsNodes).body = true ∧
    checkRegionTerminators_L4_deep noTermAllowed (ctx.plug rhsNodes).body = true :=
  ⟨context_plug_preserves_L3_deep ctx lhsNodes rhsNodes hL3_lhs hL3_rhs,
   context_plug_preserves_placement_deep ctx parent? ancs lhsNodes rhsNodes hPl_lhs hPl_rhs,
   context_plug_preserves_L4_deep ctx noTermAllowed lhsNodes rhsNodes hL4_lhs hL4_rhs hterm hnoMid⟩

private theorem checkNodesSymbols_L5_deep_append (xs ys : List IRNode) :
    checkNodesSymbols_L5_deep (xs ++ ys) =
      (checkNodesSymbols_L5_deep xs && checkNodesSymbols_L5_deep ys) := by
  induction xs with
  | nil => simp [checkNodesSymbols_L5_deep]
  | cons x rest ih =>
      simp only [List.cons_append, checkNodesSymbols_L5_deep, ih, Bool.and_assoc]

private theorem checkBlocksSymbols_L5_deep_append (bs₁ bs₂ : List IRBlock) :
    checkBlocksSymbols_L5_deep (bs₁ ++ bs₂) =
      (checkBlocksSymbols_L5_deep bs₁ && checkBlocksSymbols_L5_deep bs₂) := by
  induction bs₁ with
  | nil => simp [checkBlocksSymbols_L5_deep]
  | cons b rest ih =>
      cases b
      simp only [List.cons_append, checkBlocksSymbols_L5_deep, ih, Bool.and_assoc]

private theorem foldl_symEntries_append (acc : List SymbolEntry) (bs : List IRBlock) :
    bs.foldl (fun a b => a ++ b.nodes.filterMap extractNodeSymbolDef?) acc =
    acc ++ bs.foldl (fun a b => a ++ b.nodes.filterMap extractNodeSymbolDef?) [] := by
  induction bs generalizing acc with
  | nil => simp
  | cons b rest ih =>
      simp only [List.foldl_cons]
      rw [ih (acc := acc ++ b.nodes.filterMap extractNodeSymbolDef?),
          ih (acc := [] ++ b.nodes.filterMap extractNodeSymbolDef?),
          List.nil_append, List.append_assoc]

/-- **Constructive Deep L5 Symbol-Table Preservation (`context_plug_preserves_L5_deep`)**:
    In ANY `BlockContext` `C[·]`, substituting `rhsNodes` with valid nested symbol tables
    and the same top-level defined symbol names constructively preserves deep L5
    (`checkRegionSymbols_L5_deep`). -/
theorem context_plug_preserves_L5_deep (ctx : BlockContext) (isSymTab : Bool)
    (lhsNodes rhsNodes : List IRNode)
    (hlhs : checkRegionSymbols_L5_deep isSymTab (ctx.plug lhsNodes).body = true)
    (hrhs : checkNodesSymbols_L5_deep rhsNodes = true)
    (hsyms :
      (lhsNodes.filterMap extractNodeSymbolDef?).map (·.name) =
      (rhsNodes.filterMap extractNodeSymbolDef?).map (·.name)) :
    checkRegionSymbols_L5_deep isSymTab (ctx.plug rhsNodes).body = true := by
  unfold checkRegionSymbols_L5_deep at hlhs ⊢
  simp only [Bool.and_eq_true] at hlhs ⊢
  rcases hlhs with ⟨huniqL, hdeepL⟩
  refine ⟨?_, ?_⟩
  · have hnames :
        ((collectSymbolTableEntries (ctx.plug lhsNodes).body).map (·.name)) =
        ((collectSymbolTableEntries (ctx.plug rhsNodes).body).map (·.name)) := by
      unfold collectSymbolTableEntries
      simp only [BlockContext.plug, List.foldl_append, List.foldl_cons, List.foldl_nil]
      let preS := ctx.preBlocks.foldl (fun acc b => acc ++ b.nodes.filterMap extractNodeSymbolDef?) []
      have hL := foldl_symEntries_append (preS ++ (ctx.preNodes ++ lhsNodes ++ ctx.postNodes).filterMap extractNodeSymbolDef?) ctx.postBlocks
      have hR := foldl_symEntries_append (preS ++ (ctx.preNodes ++ rhsNodes ++ ctx.postNodes).filterMap extractNodeSymbolDef?) ctx.postBlocks
      change (ctx.postBlocks.foldl (fun a b => a ++ b.nodes.filterMap extractNodeSymbolDef?)
                (preS ++ (ctx.preNodes ++ lhsNodes ++ ctx.postNodes).filterMap extractNodeSymbolDef?)).map (·.name) =
             (ctx.postBlocks.foldl (fun a b => a ++ b.nodes.filterMap extractNodeSymbolDef?)
                (preS ++ (ctx.preNodes ++ rhsNodes ++ ctx.postNodes).filterMap extractNodeSymbolDef?)).map (·.name)
      rw [hL, hR]
      simp only [List.filterMap_append, List.map_append, hsyms]
    have huniq_eq :
        checkSymbolTableUnique_L5 (ctx.plug lhsNodes).body =
        checkSymbolTableUnique_L5 (ctx.plug rhsNodes).body := by
      unfold checkSymbolTableUnique_L5; rw [hnames]
    rw [← huniq_eq]; exact huniqL
  · simp only [BlockContext.plug, checkBlocksSymbols_L5_deep_append, checkBlocksSymbols_L5_deep,
      checkNodesSymbols_L5_deep_append, Bool.and_eq_true, Bool.and_true] at hdeepL ⊢
    rcases hdeepL with ⟨⟨hpreB, ⟨hpreN, _⟩, hpostN⟩, hpostB⟩
    exact ⟨⟨hpreB, ⟨hpreN, hrhs⟩, hpostN⟩, hpostB⟩

end Essence
