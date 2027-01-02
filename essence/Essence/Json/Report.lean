module

public import Essence.Json.Graph
public import Essence.Constraints.Sources
public import Essence.Query.Construction
public import Essence.Query.Connection
public import Essence.Query.Refinement

/-! Derived declarations, assignments and comparison reports. -/

public section

namespace Essence.JsonCodec

open Lean (Json ToJson FromJson toJson fromJson?)
open Lean.Json (mkObj)
open Essence

instance : ToJson PortProjection where
  toJson p := mkObj
    [ ("slotName", toJson p.slotName)
    , ("varId", toJson p.varId)
    , ("domain", toJson p.domain) ]

instance : ToJson InterPortEq where
  toJson e := mkObj [("lhs", toJson e.lhs), ("rhs", toJson e.rhs)]

instance : ToJson IntBoundProjection where
  toJson b := mkObj
    [ ("varId", toJson b.varId)
    , ("lower", optJson b.lower?)
    , ("upper", optJson b.upper?) ]

instance : ToJson IntOrderProjection where
  toJson o := mkObj
    [ ("lhs", toJson o.lhs)
    , ("rhs", toJson o.rhs)
    , ("strict", toJson o.strict) ]

deriving instance ToJson, FromJson for TermHead, TermPath

partial def sourceJson (s : TypeSource) : Json :=
  match s with
  | .literal t => mkObj [("term", toJson t)]
  | .input v => mkObj [("var", toJson v)]
  | .make .list args => mkObj [("list", toJson (args.map sourceJson))]
  | .make (.ctor d n) args => mkObj [("ctor", mkObj [
      ("dialect", toJson d), ("name", toJson n), ("params", toJson (args.map sourceJson))])]
  | .project (.field .list i .here) base =>
    mkObj [("item", mkObj [("index", toJson i), ("of", sourceJson base)])]
  | .project (.field (.ctor d n) i .here) base => mkObj [("field", mkObj [
      ("dialect", toJson d), ("name", toJson n), ("index", toJson i), ("of", sourceJson base)])]
  | .project p base => mkObj [("project", mkObj [("path", toJson p), ("of", sourceJson base)])]

instance : ToJson TypeSource := ⟨sourceJson⟩

partial def parseSource (j : Json) : Except String TypeSource := do
  unless (["term", "var", "ctor", "field", "list", "item", "project"].filter fun k => (j.getObjVal? k).isOk).length == 1 do
    throw "Expected one term source"
  if let .ok t := j.getObjVal? "term" then return .literal (← fromJson? t)
  if let .ok v := j.getObjVal? "var" then return .input (← fromJson? v)
  if let .ok p := j.getObjVal? "project" then
    return .project (← p.getObjValAs? TermPath "path") (← parseSource (← p.getObjVal? "of"))
  if let .ok xs := j.getObjVal? "list" then
    return .make .list (← (← fromJson? (α := List Json) xs).mapM parseSource)
  if let .ok f := j.getObjVal? "item" then
    return .field .list (← f.getObjValAs? Nat "index") (← parseSource (← f.getObjVal? "of"))
  if let .ok c := j.getObjVal? "ctor" then
    return .make (.ctor (← c.getObjValAs? String "dialect") (← c.getObjValAs? String "name"))
      (← (← c.getObjValAs? (List Json) "params").mapM parseSource)
  let f ← j.getObjVal? "field"
  return .field (.ctor (← f.getObjValAs? String "dialect") (← f.getObjValAs? String "name"))
    (← f.getObjValAs? Nat "index") (← parseSource (← f.getObjVal? "of"))

instance : FromJson TypeSource := ⟨parseSource⟩

def resultSourcesJson (s : OpSchema) : Json :=
  let tab := s.sources s.inputTerms
  toJson (s.results.map fun slot =>
    match slot.elemVar?.bind (tab.lookup ·) with
    | none => Json.null
    | some expr =>
      match expr.eval (fun _ => none) with
      | some t => mkObj [("term", toJson t)]
      | none => sourceJson expr)

/-- A boundary assignment is a single joint example. Each pending verifier
    receives concrete arguments from that same example. -/
def requestsJson (w : BoundaryWitness) : Json :=
  toJson (w.requests.map fun (id, ts, is, rs) => mkObj
    [("id", toJson id), ("terms", toJson ts), ("integers", toJson is), ("ranges", toJson rs)])

def boundaryWitnessJson (w : BoundaryWitness) :=
  mkObj [("terms", toJson w.values.1), ("ranges", toJson w.values.2.2),
         ("requests", requestsJson w)]

def wireJson (w : BoundaryWitness) :=
  mkObj [("value", optJson w.values.1.head?), ("requests", requestsJson w)]

instance : ToJson DerivedComposite where
  toJson d :=
    let names := d.names
    let f := VarId.exportName names
    let s := d.publicSchema.bindLocals names
    let result := d.assess
    mkObj
    [ ("schema", toJson s)
    , ("unsat", toJson d.unsat)
    , ("constraintVerdict", toJson result.constraints)
    , ("constructibility", toJson result.verdict)
    , ("witness", optJson (result.witness?.map boundaryWitnessJson))
    , ("wellFormed", toJson d.wellFormed)
    , ("wfVerdict", toJson d.wfVerdict)
    , ("wfDiagnostics", toJson d.wfDiagnostics)
    , ("environmentChecks", checksJson d.environmentChecks)
    , ("portDomains", toJson (d.portDomains.map fun p => { p with domain := p.domain.mapVars f }))
    , ("resultTypeSources", resultSourcesJson s)
    , ("interPortEqs", toJson (d.interPortEqs.map fun p => { p with lhs := f p.lhs, rhs := f p.rhs }))
    , ("intBounds", toJson (d.intBounds.map fun b => { b with varId := f b.varId }))
    , ("intOrders", toJson (d.intOrders.map fun p => { p with lhs := f p.lhs, rhs := f p.rhs }))
    , ("localAllocs", toJson d.localAllocs)
    , ("escapingVals", toJson d.escapingVals) ]

instance : ToJson RefinementViolation where
  toJson v := mkObj [("dimension", toJson v.dimension), ("message", toJson v.message)]

instance : ToJson RefinementReport where
  toJson r := mkObj
    [ ("refines", toJson r.refines)
    , ("counterexample", optJson (r.counterexample?.map boundaryWitnessJson))
    , ("constraintVerdict", toJson r.constraintVerdict)
    , ("unmatchedCalls", toJson r.unmatchedCalls)
    , ("verdict", toJson r.verdict)
    , ("violations", toJson r.violations) ]

def connectionJson (c : ConnectabilityReport) (single : Bool) :=
  let support := (c.mergedDomains.flatMap fun d => d.tVars ++ d.iVars).eraseDups
  let rename := TermConstraint.mapVars (VarId.exportName support)
  let domains := if single then ("mergedDomain", toJson (rename c.mergedDomain))
    else ("mergedDomains", toJson (c.mergedDomains.map rename))
  let witness := if single then wireJson else boundaryWitnessJson
  mkObj [("connectable", toJson c.connectable), ("verdict", toJson c.verdict),
    ("constraintVerdict", toJson c.constraintVerdict), ("issue", optJson c.issue?), domains,
    ("witness", optJson (c.witness?.map witness)),
    ("hasOpaques", toJson c.hasOpaques), ("pendingUses", toJson c.pendingUses),
    ("pendingChecks", toJson c.pendingChecks), ("environmentChecks", checksJson c.environmentChecks)]

instance : ToJson ConnectabilityReport where
  toJson c := connectionJson c true

end Essence.JsonCodec
