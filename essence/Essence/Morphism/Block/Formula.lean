module

public import Essence.Morphism.Block.Context
public import Essence.Morphism.Nodes
public import Essence.Unify.Canonical
import Essence.MetaTheory.Principal
import Essence.Term.Append

/-! Separate the hole from its frame while preserving ordered control transfers. -/

public section

namespace Essence

namespace BlockContext

/-- Only the forwarding list of the edited block can change CFG bindings. -/
theorem forwarding_eq (ctx : BlockContext) (xs ys : List IRNode)
    (h : (ctx.focus xs).forwarded = (ctx.focus ys).forwarded) :
    ∀ {α : Type} (f : SuccessorFlow → List ValueId → List α),
      successorFacts (ctx.plug xs).body f = successorFacts (ctx.plug ys).body f := by
  intro α f
  have args (bid : BlockId) :
      ((ctx.plug xs).body.blocks.find? (·.id == bid)).map (·.args) =
      ((ctx.plug ys).body.blocks.find? (·.id == bid)).map (·.args) := by
    simp only [plug, List.find?_append, List.find?_cons]
    cases ctx.preBlocks.find? (·.id == bid) with
    | some _ => rfl
    | none => cases ctx.blockId == bid <;> rfl
  unfold successorFacts
  simp only [args]
  unfold focus at h
  simp only [plug, List.flatMap_append, List.flatMap_cons, h]

/-- Only the terminator of the edited SSA block can change the returned tuples. -/
theorem returnRows_eq (ctx : BlockContext) {xs ys : List IRNode}
    (last : ctx.host.body.kind = .ssaCFG → blockTerminator? (ctx.focus xs) = blockTerminator? (ctx.focus ys)) :
    (ctx.plug xs).body.returnRows = (ctx.plug ys).body.returnRows := by
  by_cases hk : ctx.host.body.kind = .ssaCFG
  · have same : (ctx.focus xs).returned? = (ctx.focus ys).returned? := by
      unfold IRBlock.returned?; rw [last hk]
    unfold focus at same
    simp only [IRRegion.returnRows, plug, List.filterMap_append,
      List.filterMap_cons, same]
  · simp [IRRegion.returnRows, plug, hk]

theorem continuation_eq (ctx : BlockContext) (xs ys : List IRNode) :
    (ctx.plug xs).body.continuationArgs = (ctx.plug ys).body.continuationArgs := by
  cases h : ctx.preBlocks <;> simp [IRRegion.continuationArgs, plug, h]

theorem frame_eq (ctx : BlockContext) (xs ys : List IRNode)
    (edges : (ctx.focus xs).forwarded = (ctx.focus ys).forwarded)
    (rows : (ctx.plug xs).body.returnRows = (ctx.plug ys).body.returnRows)
    (defs : bindSymbolTableDefs ctx.host.boundary.isSymbolTable (ctx.plug xs).body =
      bindSymbolTableDefs ctx.host.boundary.isSymbolTable (ctx.plug ys).body)
    (links : (ctx.plug xs).delegation.formula = (ctx.plug ys).delegation.formula) :
    ctx.frame xs = ctx.frame ys := by
  have bound (ns) : (ctx.plug ns).boundary = ctx.host.boundary := rfl
  simp only [frame, IRRegion.forwardingFormula, successorEdges, ctx.forwarding_eq xs ys edges,
    ctx.continuation_eq xs ys, CompositeDef.bindingFormula, bound, rows, defs, links]

theorem blocks_append (xs ys : List IRBlock) (scope : List String) :
    blocksFormula (xs ++ ys) scope = (blocksFormula xs scope).append (blocksFormula ys scope) := by
  induction xs with
  | nil => simp [blocksFormula, Formula.empty, Formula.append]
  | cons b bs ih => cases b; simp only [List.cons_append, blocksFormula, ih, Formula.append, List.append_assoc]

theorem escapeNodes_append (a b : List IRNode) : collectEscapeEdgesNodes (a ++ b) =
    collectEscapeEdgesNodes a ++ collectEscapeEdgesNodes b := by
  induction a <;> simp [collectEscapeEdgesNodes, *, List.append_assoc]

theorem escapeBlocks_append (a b : List IRBlock) : collectEscapeEdgesBlocks (a ++ b) =
    collectEscapeEdgesBlocks a ++ collectEscapeEdgesBlocks b := by
  induction a with
  | nil => simp [collectEscapeEdgesBlocks]
  | cons b _ ih => cases b; simp [collectEscapeEdgesBlocks, ih, List.append_assoc]

theorem escape_edges (ctx : BlockContext) (ns : List IRNode) (edge : ValueId × ValueId) :
    edge ∈ collectEscapeEdgesRegion (ctx.plug ns).body ↔
      edge ∈ collectEscapeEdgesNodes ns ∨ edge ∈ successorEscapeEdges (ctx.plug ns).body ∨
        edge ∈ collectEscapeEdgesBlocks (ctx.plug []).body.blocks := by
  simp only [collectEscapeEdgesRegion, plug, List.append_nil, escapeBlocks_append, collectEscapeEdgesBlocks,
    escapeNodes_append, List.mem_append]
  grind

theorem split_formula (ctx : BlockContext) (ns : List IRNode) (o : ExtOracle) (ρ : Env) :
    let whole := compositeInlinedFormula (ctx.plug ns)
    let parts := (nodesFormula ns).append (ctx.frame ns)
    (whole.Accepts o ρ ↔ parts.Accepts o ρ) ∧ (whole.Rejects o ρ ↔ parts.Rejects o ρ) := by
  simp only [compositeInlinedFormula, regionFormula, frame, plug, List.append_nil,
    blocks_append, blocksFormula, nodes_append, Formula.append_accepts_iff, Formula.append_rejects_iff]
  simp only [and_assoc, or_assoc]
  constructor
  · rw [@and_left_comm _ ((nodesFormula ns).Accepts o ρ) _, @and_left_comm _ ((nodesFormula ns).Accepts o ρ) _]
  · rw [@or_left_comm _ ((nodesFormula ns).Rejects o ρ) _, @or_left_comm _ ((nodesFormula ns).Rejects o ρ) _]

end BlockContext

/-- **Theorem 28 (Semantic Formula-Layer Outer-Context Refinement Composition)**:
    Chaining directly with Theorem 1 (`composite_inline_accepts_equiv`), for ANY outer
    `BlockContext` `C[·]`, ANY `lhsNodes ↦ rhsNodes` whose local inlined formula is
    semantically implied by `lhsNodes`'s formula under oracle `𝒪` (`hlocal`), and ANY
    splice preserving terminators, symbol definitions and delegated bindings:
    every external boundary assignment accepted by `deriveComposite C[lhsNodes]` is
    algebraically guaranteed to be accepted by `deriveComposite C[rhsNodes]` —
    purely from the compositional 3-valued semantics of `Formula` + `deriveComposite`,
    WITHOUT appealing to any runtime WF guard. -/
theorem context_plug_derive_accepts_mono (ctx : BlockContext)
    (lhsNodes rhsNodes : List IRNode) (rounds : Nat := 8)
    (𝒪 : ExtOracle) (ρ_ext : Env)
    (hlocal : ∀ ρ, (nodesFormula lhsNodes).Accepts 𝒪 ρ → (nodesFormula rhsNodes).Accepts 𝒪 ρ)
    (hterm :
      blockTerminator? ⟨ctx.blockId, ctx.blockArgs, ctx.preNodes ++ lhsNodes ++ ctx.postNodes⟩ =
      blockTerminator? ⟨ctx.blockId, ctx.blockArgs, ctx.preNodes ++ rhsNodes ++ ctx.postNodes⟩)
    (hsym_def :
      bindSymbolTableDefs ctx.host.boundary.isSymbolTable (ctx.plug lhsNodes).body =
      bindSymbolTableDefs ctx.host.boundary.isSymbolTable (ctx.plug rhsNodes).body)
    (hlinks : (ctx.plug lhsNodes).delegation.formula = (ctx.plug rhsNodes).delegation.formula)
    (hext : (ctx.plug lhsNodes).extVars = (ctx.plug rhsNodes).extVars)
    (hacc : (deriveComposite (ctx.plug lhsNodes) rounds).schema.formula.ExistsAccepts
              (ctx.plug lhsNodes).extVars 𝒪 ρ_ext) :
    (deriveComposite (ctx.plug rhsNodes) rounds).schema.formula.ExistsAccepts
      (ctx.plug rhsNodes).extVars 𝒪 ρ_ext := by
  obtain ⟨ρ, agree, ha⟩ := (composite_inline_accepts_equiv _ rounds 𝒪 ρ_ext).mp hacc
  apply (composite_inline_accepts_equiv _ rounds 𝒪 ρ_ext).mpr
  refine ⟨ρ, hext ▸ agree, (ctx.split_formula rhsNodes 𝒪 ρ).1.mpr ?_⟩
  have hs := (ctx.split_formula lhsNodes 𝒪 ρ).1.mp ha
  have edges : (ctx.focus lhsNodes).forwarded = (ctx.focus rhsNodes).forwarded := by
    simp only [IRBlock.forwarded, BlockContext.focus, hterm]
  rw [Formula.append_accepts_iff, ctx.frame_eq _ _ edges (ctx.returnRows_eq fun _ => hterm) hsym_def hlinks] at hs
  exact (Formula.append_accepts_iff ..).mpr ⟨hlocal ρ hs.1, hs.2⟩

end Essence
