module

public import Essence.Morphism.ModuleSignature

/-! Check the ordered providers in the final module, after cancellation.
    A changed external declaration need not have SSA transfers. -/

@[expose] public section

namespace Essence
namespace ModuleSignature

def sites (c : CompositeDef) := c.body.symbolSites c.boundary.isSymbolTable

structure Pending where
  user : NodeId
  field : String
  target : NodeId
  reason : Option String := none
  deriving Repr

/-- A bare reference observes no signature. An unresolved verifier may
    consult the symbol table, even when the field alone has no type law. -/
def nameOnly (n : IRNode) (u : SymbolUseSpec) :=
  let m := n.schema.mechanisms.symbol
  u.expectedArity?.isNone && u.expectedSig.isNone && u.sigVar?.isNone &&
    m.invocation? != some .pending && (m.forwarded? u).isNone && n.schema.formula.opaques.isEmpty

theorem nameOnly_stable {n u} (h : nameOnly n u) (a b : SymbolEntry)
    (same : a.opName = b.opName) : u.matchesEntry a = u.matchesEntry b := by
  simp only [nameOnly, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
  simp [SymbolUseSpec.matchesEntry, h.1.1.1.1.1, same]

def covered (n : IRNode) (u : SymbolUseSpec) :=
  nameOnly n u || n.schema.mechanisms.symbol.direct?.any (·.1 == u)

def gaps (plans : List Change) (src : CompositeDef) :=
  (sites src).flatMap fun s =>
    s.node.schema.mechanisms.symbol.symbolUses.filterMap fun u =>
      if covered s.node u then none else
        (action? plans s u).map fun x => Pending.mk s.node.id u.propVar x.owner none

theorem gaps_empty_iff (plans src) :
    gaps plans src = [] ↔
      ∀ s ∈ sites src, ∀ u ∈ s.node.schema.mechanisms.symbol.symbolUses,
        ∀ x, action? plans s u = some x → covered s.node u := by
  simp only [gaps, List.flatMap_eq_nil_iff, List.filterMap_eq_nil_iff]
  apply forall_congr' fun s => forall_congr' fun _ => forall_congr' fun u =>
    forall_congr' fun _ => ?_
  cases action? plans s u <;> cases covered s.node u <;> simp

def indexed (p : SignaturePlan) (n : IRNode) (target : NodeId) :=
  (IndexedField.issues p.widths n).map fun e => Pending.mk n.id e.field target (some e.reason)

def pending (spec : ConversionTargetSpec) (src : CompositeDef) :=
  if spec.convertSignature && src.boundary.isSymbolTable && !spec.typeConversions.isEmpty then
    let plans := changes src spec.typeConverter (inferHostValueDomains src) (freshPrefix src "mod" true)
    gaps plans src ++
      ((plans.flatMap fun x => indexed x.plan x.original x.owner) ++
        (sites src).flatMap fun s => (lookup plans s).toList.flatMap fun x => indexed x.plan s.node x.owner)
  else
    match spec.signaturePlan? src, src.boundary.owner? with
    | some p, some n => indexed p n n.id
    | _, _ => []

#print axioms nameOnly_stable
#print axioms gaps_empty_iff

def Change.realized (x : Change) (tgt : CompositeDef) (steps : CastRedirects) : Bool :=
  (sites tgt).any fun s =>
    let n := s.node
    s.member && s.parents == x.parents && n.id == x.owner &&
    (extractNodeSymbolDef? n).any (fun e => e.name == x.name && e.opName == x.opName && e.vis == x.vis) &&
    n.schema.mechanisms.symbol.callable?.map (·.regionIdx) == some x.region &&
    domains? n == some x.target && IndexedField.preserved x.plan.widths x.original n &&
    (n.regions[x.region]?).any fun r =>
      decide (x.plan.realized x.tag x.source r steps)

def actualGroups (plan : Essence.TypePlan) (name : String) (groups : List (List ValueId))
    (steps : CastRedirects) :=
  (Essence.TypePlan.regroup groups (plan.images name groups.flatten)).map (List.map steps.resolve)

def matched (base : String) (plan : SignaturePlan) (src tgt : IRNode) (steps : CastRedirects) :=
  let name := tag base src
  match src.directCall? with
  | none => false
  | some (path, key, f) =>
    let lifted := plan.atCall f src
    src.id == tgt.id && f.arity == (plan.inputs.length, plan.outputs.length) &&
    IndexedField.preserved plan.widths src tgt &&
    tgt.directCall? == some (path, key, plan.transport f) &&
    actualGroups lifted.inputs (name ++ "_arg") src.operandVals steps == tgt.operandVals &&
    actualGroups lifted.outputs (name ++ "_res") src.resultVals steps == tgt.resultVals

def tracks (base : String) (plans : List Change) (src tgt : CompositeDef) (steps : CastRedirects) : Prop :=
  (∀ x ∈ plans, x.realized tgt steps = true) ∧
  (∀ old ∈ sites src, ∀ x, lookup plans old = some x →
    ∃ next ∈ sites tgt, old.parents = next.parents ∧ (lookup plans next).map (·.owner) = some x.owner ∧
      matched base x.plan old.node next.node steps)

def check (base : String) (plans : List Change) (src tgt : CompositeDef) (steps : CastRedirects) :=
  let final := sites tgt
  plans.all (·.realized tgt steps) && (sites src).all fun old =>
    match lookup plans old with
    | none => true
    | some x => final.any fun next =>
      old.parents == next.parents && (lookup plans next).map (·.owner) == some x.owner &&
        matched base x.plan old.node next.node steps

theorem check_iff (base plans src tgt steps) :
    check base plans src tgt steps ↔ tracks base plans src tgt steps := by
  simp only [check, tracks, Bool.and_eq_true, List.all_eq_true]
  apply and_congr_right
  intro _
  apply forall_congr' fun old => forall_congr' fun _ => ?_
  cases lookup plans old <;> simp [and_assoc]

def verdict (spec : ConversionTargetSpec) (src tgt : CompositeDef) (steps : CastRedirects) :=
  let base := freshPrefix src "mod" true
  let plans := changes src spec.typeConverter (inferHostValueDomains src) base
  if !check base plans src tgt steps then Verdict.reject
  else if src.hasPendingSymbols || tgt.hasPendingSymbols ||
      plans.any (fun x => (exact x.target).isNone) ||
      (sites src).any (fun s =>
        s.node.schema.mechanisms.symbol.callable?.isSome && (!s.member || (domains? s.node).isNone)) then .unknown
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
    if plan.matchesBoundary src tgt groups steps then
      some (Verdict.and (plan.tau src.boundary tgt.boundary).verdict
        (if plan.concrete src.boundary then .accept else .unknown))
    else some .reject
  | none =>
    if spec.convertSignature && !spec.typeConversions.isEmpty && src.boundary.isSymbolTable then
      some (ModuleSignature.verdict spec src tgt steps)
    else none

end Essence
