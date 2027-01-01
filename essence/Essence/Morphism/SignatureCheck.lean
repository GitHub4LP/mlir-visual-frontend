import Essence.Morphism.ModuleSignature

/-! Check the ordered providers in the final module, after cancellation.
    A changed external declaration need not have SSA transfers. -/

namespace Essence
namespace ModuleSignature

/-- Stop at inner tables. The enclosing operation path identifies the
    original use even when casts or other siblings have disappeared. -/
def sites (r : IRRegion) (parents : List NodeId := []) : List (List NodeId × IRNode) :=
  r.blocks.attach.flatMap fun ⟨b, _⟩ =>
    b.nodes.attach.flatMap fun ⟨n, _⟩ =>
      (parents, n) :: if n.schema.mechanisms.symbol.isSymbolTable then [] else
        n.regions.attach.flatMap fun child => sites child.val (n.id :: parents)
termination_by sizeOf r
decreasing_by
  have := r.sizeOf_blocks_lt
  have := b.sizeOf_nodes_lt
  have := n.sizeOf_regions_lt
  have := List.sizeOf_lt_of_mem child.property
  grind [→ List.sizeOf_lt_of_mem]

def Change.realized (x : Change) (tgt : CompositeDef) (steps : CastRedirects) : Bool :=
  (tgt.body.blocks.flatMap IRBlock.nodes).any fun n =>
    n.id == x.owner && (extractNodeSymbolDef? n).map (·.name) == some x.name &&
    n.schema.mechanisms.symbol.callable?.map (·.regionIdx) == some x.region &&
    domains? n == some x.target &&
    (n.regions[x.region]?).any fun r =>
      decide (x.plan.realized x.tag x.source r steps)

def actualGroups (plan : Essence.TypePlan) (name : String) (groups : List (List ValueId))
    (steps : CastRedirects) :=
  (Essence.TypePlan.regroup groups (plan.images name groups.flatten)).map (List.map steps.resolve)

def matched (base : String) (plan : SignaturePlan) (src tgt : IRNode) (steps : CastRedirects) :=
  let name := tag base src
  src.id == tgt.id &&
  src.operandVals.flatten.length == plan.inputs.length &&
  src.resultVals.flatten.length == plan.outputs.length &&
  actualGroups plan.inputs (name ++ "_arg") src.operandVals steps == tgt.operandVals &&
  actualGroups plan.outputs (name ++ "_res") src.resultVals steps == tgt.resultVals

def tracks (base : String) (plans : List Change) (src tgt : CompositeDef) (steps : CastRedirects) : Prop :=
  (∀ x ∈ plans, x.realized tgt steps = true) ∧
  (∀ old ∈ sites src.body, ∀ x, lookup plans old.2 = some x →
    ∃ next ∈ sites tgt.body, old.1 = next.1 ∧ (lookup plans next.2).map (·.owner) = some x.owner ∧
      matched base x.plan old.2 next.2 steps)

def check (base : String) (plans : List Change) (src tgt : CompositeDef) (steps : CastRedirects) :=
  let final := sites tgt.body
  plans.all (·.realized tgt steps) && (sites src.body).all fun (parents, n) =>
    match lookup plans n with
    | none => true
    | some x => final.any fun (scope, m) =>
      parents == scope && (lookup plans m).map (·.owner) == some x.owner &&
        matched base x.plan n m steps

theorem check_iff (base plans src tgt steps) :
    check base plans src tgt steps ↔ tracks base plans src tgt steps := by
  simp only [check, tracks, Bool.and_eq_true, List.all_eq_true]
  apply and_congr_right
  intro _
  apply forall_congr' fun old => forall_congr' fun _ => ?_
  cases old with
  | mk parents n =>
    cases lookup plans n <;> simp [and_assoc]

def verdict (spec : ConversionTargetSpec) (src tgt : CompositeDef) (steps : CastRedirects) :=
  let base := freshPrefix src "mod" true
  let plans := changes src spec.typeConverter (inferHostValueDomains src) base
  if !check base plans src tgt steps then Verdict.reject
  else if plans.any (fun x => (exact x.target).isNone) ||
      (src.body.blocks.flatMap IRBlock.nodes).any (fun n =>
        n.schema.mechanisms.symbol.callable?.isSome && (domains? n).isNone) then .unknown
  else .accept

theorem verdict_tracks (spec src tgt steps) (ok : verdict spec src tgt steps ≠ .reject) :
    let base := freshPrefix src "mod" true
    tracks base (changes src spec.typeConverter (inferHostValueDomains src) base) src tgt steps := by
  apply (check_iff ..).mp
  unfold verdict at ok
  dsimp only at ok
  split at ok
  · contradiction
  · rename_i checked
    simpa using checked

#print axioms check_iff
#print axioms verdict_tracks

end ModuleSignature

def signatureVerdict (spec : ConversionTargetSpec) (src tgt : CompositeDef)
    (groups : ValueTransfers) (steps : CastRedirects) : Option Verdict :=
  match spec.signaturePlan? src with
  | some plan =>
    if plan.matchesBoundary src tgt groups steps then some (plan.tau src.boundary tgt.boundary).verdict
    else some .reject
  | none =>
    if spec.convertSignature && !spec.typeConversions.isEmpty && src.boundary.isSymbolTable then
      some (ModuleSignature.verdict spec src tgt steps)
    else none

end Essence
