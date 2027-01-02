module

public import Essence.Composition.Link
public import Essence.Composition.Owner
public import Essence.Unify.Feasibility
public import Essence.Morphism.SignatureInstance

/-! A closed program includes its root declaration in the final checks. -/

public section

namespace Essence.Enclose

structure Report where
  host : CompositeDef
  types : Inline.Types
  path : Verdict
  wf : WFReport
  constraints : Verdict
  pending : List OpaquePred

def specialize (g : CompositeDef) (types : Inline.Types) : Build CompositeDef := do
  let body ← (ModuleSignature.completeRegion (types.lookup ·) g.body).mapError (Verdict.unknown, ·)
  let host := { g with body }
  if host.instanceUnsat types then throw (.reject, "inconsistent program constraints")
  return host

/-- Bind the exposed fields of a retained owner when printing a body.
    The oracle also consumes intentionally malformed bodies, so this
    projection does not certify the contents of the region. -/
def present (g : CompositeDef) (types : Inline.Types) : Build CompositeDef := do
  let pending := (g.body.symbolSites g.boundary.isSymbolTable).any (·.node.signatureDomains?.isSome)
  let host ← if pending then specialize g types else pure g
  let b := host.boundary
  let some frame := b.owner? | return host
  if frame.schema.mechanisms.symbol.callable?.isNone || host.body.blocks.isEmpty then return host
  let some ins := b.entryValues.mapM (types.lookup ·)
    | throw (.unknown, "missing concrete type for a function input")
  let some outs := b.resultValues.mapM (types.lookup ·)
    | throw (.unknown, "missing concrete type for a function result")
  let outputs := if b.results.isEmpty && host.body.returnRows.isEmpty then
      ((frame.fieldPayload frame.signatureKey).bind decodeFunctionSig?).map (·.outputs) |>.getD outs
    else outs
  let owner ← callable frame host.name (some ⟨ins, outputs⟩)
  return { host with boundary.owner? := some owner }

def Report.verdict (r : Report) :=
  r.path.and (r.wf.verdict.and (r.constraints.and
    (if r.host.symbolRequirements.isEmpty then .accept else .unknown)))

def enclose (table : OpSchema) (host : CompositeDef) : CompositeDef :=
  let root := attach (retained table host) (freshPrefix host "owner" ++ "_table") host.body
  { host with
    boundary := { regionKind := .graphRegion, environment := host.boundary.environment }
    body := ⟨"program", .graphRegion, [⟨"root", [], [root]⟩]⟩ }

private def issue (types : Inline.Types) (site : SymbolSite) :=
  match checkFields site.node, link site types with
  | .error e, _ | _, .error e => some e
  | .ok _, .ok _ => none

private theorem issue_none {ts site} (h : issue ts site = none) :
    checkFields site.node = .ok () ∧ link site ts = .ok () := by
  cases fields : checkFields site.node <;> cases call : link site ts <;> simp_all [issue]

/-- Publish the ordinary module boundary, retaining the enclosing
    declaration's obligations in the report. -/
def check (table : OpSchema) (g : CompositeDef) (types : Inline.Types) (path : Verdict) : Build Report := do
  let host ← specialize g types
  let closed := enclose table host
  if let some e := (closed.body.symbolSites false).findSome? (issue types) then throw e
  let wf := diagnoseCompositeWF closed
  if !wf.wellFormed then
    throw (.reject, (wf.diagnostics.head?.map (·.message)).getD "invalid program structure")
  if closed.instanceUnsat types then throw (.reject, "inconsistent table constraints")
  let φ := closed.instanceFormula types
  return ⟨host, types, path, wf, φ.feasibility false, φ.opaques⟩

def Report.Checked (r : Report) (table : OpSchema) : Prop :=
  let c := enclose table r.host
  r.wf = diagnoseCompositeWF c ∧ r.wf.wellFormed ∧
  (∀ s ∈ c.body.symbolSites false, checkFields s.node = .ok () ∧ link s r.types = .ok ()) ∧
  r.pending = (c.instanceFormula r.types).opaques ∧
  r.constraints = (c.instanceFormula r.types).feasibility false

theorem check_sound {t c ts path r} (h : check t c ts path = .ok r) : r.Checked t := by
  simp only [check, bind, pure, Except.bind] at h
  split at h <;> try contradiction
  rename_i host found
  split at h <;> try contradiction
  rename_i clean
  have noneFound : ((enclose t host).body.symbolSites false).findSome? (issue ts) = none := by
    cases eq : ((enclose t host).body.symbolSites false).findSome? (issue ts) with
    | none => rfl
    | some e => exact False.elim (clean e eq)
  split at h <;> try contradiction
  rename_i valid
  split at h <;> try contradiction
  cases h
  exact ⟨rfl, by simpa using valid,
    fun _ h => issue_none (List.findSome?_eq_none_iff.mp noneFound _ h), rfl, rfl⟩

/-- One assignment works for the full program and every external oracle. -/
theorem Report.Checked.model {r : Report} {table} (ok : r.Checked table) (yes : r.verdict = .accept) :
    r.host.symbolRequirements = [] ∧
    ∃ ρ, ∀ o, ((enclose table r.host).instanceFormula r.types).Accepts o ρ := by
  simp only [verdict, Verdict.and_accept_iff, ok.2.2.2.2] at yes
  obtain ⟨_, _, h, empty⟩ := yes
  refine ⟨by split at empty <;> simp_all, ?_⟩
  obtain ⟨_, w, found, no⟩ := (Formula.feasibility_accept_iff _ r.host.retainedVars _).mp h
  obtain ⟨ρ, _, accepted⟩ := Formula.realizes_iff.mp (Formula.witness_sound found)
  exact ⟨ρ, fun o => accepted o (by simp [BoundaryWitness.approved, no])⟩

#print axioms check_sound
#print axioms Report.Checked.model

end Essence.Enclose
