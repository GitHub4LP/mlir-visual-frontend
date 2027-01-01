import Essence.Composition.Enclose
import Essence.Unify.Feasibility
import Essence.Morphism.SignatureInstance

/-! Bind a definition to a declared owner in a symbol table. Check the
    assembled term again, with the same concrete types at every use. -/

namespace Essence.Enclose

private def container (s : OpSchema) (kind : RegionKind) : Build Unit := do
  unless s.operands.isEmpty && s.results.isEmpty && s.successors.isEmpty do
    throw (.unknown, s!"{s.fullName} needs additional SSA or successor bindings")
  let [r] := s.regions | throw (.unknown, s!"{s.fullName} needs a single region binding")
  unless r.variadicity == .single && r.kind == kind do
    throw (.reject, s!"incompatible region on {s.fullName}")

private def field (s : OpSchema) (role : Option VarId) : Build String := do
  let [p] := s.properties.filter (some ·.termVar == role)
    | throw (.unknown, s!"missing or ambiguous field role on {s.fullName}")
  return p.name

def Convention.definition (p : Convention) (id : NodeId) (c : CompositeDef)
    (types : Inline.Types) : Build IRNode := do
  let s := p.owner
  container s .ssaCFG
  let m := s.mechanisms.symbol
  let some cal := m.callable? | throw (.reject, s!"{s.fullName} has no callable declaration")
  unless m.symbolDef?.isSome && cal.regionIdx == 0 do
    throw (.reject, s!"{s.fullName} does not define a symbol for this region")
  let name ← field s m.symbolNameVar
  let ty ← field s cal.fnTypePropVar?
  if name == ty then throw (.reject, "name and signature must be distinct fields")
  let some sig := FunctionSig.fromBoundary? (types.lookup ·) c.boundary c.body
    | throw (.reject, s!"{c.name} has no common signature at the entry and returns")
  let schema := { s with mechanisms.symbol.callable? := some { cal with exactBody := true } }
  return { id, schema, regions := [c.body], propTerms :=
    [(name, some (.atom (.str c.name))), (ty, some (encodeFunctionSig sig))] }

/-- Every definition uses ordinary field bindings. Reading that definition
    back from the symbol table must recover exactly the advertised tuple. -/
def bound (n : IRNode) (c : CompositeDef) (types : Inline.Types) : Bool :=
  match extractNodeSymbolDef? n with
  | none => false
  | some sym =>
    sym.name == c.name && (sym.fnSig?.bind decodeFunctionSig?).any fun sig =>
      FunctionSig.fromBoundary? (types.lookup ·) c.boundary c.body == some sig

theorem bound_iff (n c types) : bound n c types ↔
    ∃ sym sig, extractNodeSymbolDef? n = some sym ∧ sym.name = c.name ∧
      sym.fnSig?.bind decodeFunctionSig? = some sig ∧
      c.body.blocks.head?.map IRBlock.args = some c.boundary.entryValues ∧
      FunctionSig.Agrees (types.lookup ·) sig c.boundary.entryValues
        (c.boundary.resultValues :: c.body.returnRows) := by
  cases h : extractNodeSymbolDef? n <;>
    simp [bound, h, Option.any_eq_true, FunctionSig.fromBoundary_iff]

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

def tableBody (table : OpSchema) (env : UseEnvironment) (d name : String) (r : IRRegion) : CompositeDef :=
  { dialect := d, name, body := r
    boundary := { environment := env, regionKind := .graphRegion, isSymbolTable := true,
                  enclosingOp? := some table.fullName, bindsOwner := true } }

/-- Publish the ordinary module boundary. Include the enclosing declaration's
    own checks in the certificate without adding another level to the module. -/
def check (table : OpSchema) (g : CompositeDef) (types : Inline.Types) (path : Verdict) : Build Report := do
  let host ← specialize g types
  let root : IRNode := { id := freshPrefix host "owner" ++ "_table", schema := table, regions := [host.body] }
  let closed : CompositeDef := { host with
    boundary := { regionKind := .graphRegion, environment := host.boundary.environment }
    body := ⟨"program", .graphRegion, [⟨"root", [], [root]⟩]⟩ }
  for site in closed.body.symbolSites false do
    checkFields site.node
  let wf := diagnoseCompositeWF closed
  if !wf.wellFormed then
    throw (.reject, (wf.diagnostics.head?.map (·.message)).getD "invalid program structure")
  if closed.instanceUnsat types then throw (.reject, "inconsistent table constraints")
  let φ := closed.instanceFormula types
  return ⟨host, types, path, wf, φ.feasibility false, φ.opaques⟩

def run (g : CompositeDef) (defs : Inline.Registry) (branch : Option OpSchema)
    (types : Inline.Types) (p : Convention) (table : OpSchema) : Build Report := do
  container table .graphRegion
  unless table.mechanisms.symbol.isSymbolTable && table.mechanisms.placement.noTerminator do
    throw (.reject, s!"{table.fullName} cannot host an unterminated symbol table")
  let env := { g.boundary.environment with scope := {}, closed := true }
  if g.boundary.isSymbolTable then
    if g.boundary.enclosingOp? != some table.fullName || !g.boundary.bindsOwner then
      throw (.unknown, "the selected table must own the module body")
    let r ← Inline.run g defs branch (some types)
    return ← check table r.host r.valueTypes r.pathVerdict
  let body ← p.place (env.enter { owners := [table.fullName] }) g
  let r ← Inline.run body defs branch (some types)
  let tag := freshPrefix r.host "owner"
  let fn ← p.definition (tag ++ "_function") r.host r.valueTypes
  unless bound fn r.host r.valueTypes do throw (.reject, "symbol does not carry the inferred signature")
  let region : IRRegion := ⟨"members", .graphRegion, [⟨"members", [], [fn]⟩]⟩
  check table (tableBody table env g.dialect g.name region) r.valueTypes r.pathVerdict

#print axioms bound_iff

end Essence.Enclose
