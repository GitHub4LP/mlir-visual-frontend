import Essence.Composition.ProgramCheck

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

def Convention.declare (p : Convention) (id : NodeId) (c : CompositeDef) : Build IRNode := do
  let s := p.owner
  container s .ssaCFG
  let m := s.mechanisms.symbol
  let some cal := m.callable? | throw (.reject, s!"{s.fullName} has no callable declaration")
  unless m.symbolDef?.isSome && cal.regionIdx == 0 do
    throw (.reject, s!"{s.fullName} does not define a symbol for this region")
  let name ← field s m.symbolNameVar
  let ty ← field s cal.fnTypePropVar?
  if name == ty then throw (.reject, "name and signature must be distinct fields")
  let schema := { s with mechanisms.symbol.callable? := some { cal with exactBody := true } }
  return { id, schema, regions := [c.body], propTerms :=
    [(name, some (.atom (.str c.name))), (ty, none)] }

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

def tableBody (table : OpSchema) (env : UseEnvironment) (d name : String) (r : IRRegion) : CompositeDef :=
  { dialect := d, name, body := r
    boundary := { environment := env, regionKind := .graphRegion, isSymbolTable := true,
                  enclosingOp? := some table.fullName, bindsOwner := true } }

structure Member where
  localBody : CompositeDef
  frame : IRNode
  tag : Option String
  pins : Inline.Types

namespace Member

def rename (m : Member) (v : ValueId) : ValueId :=
  m.tag.elim v fun p => mapHygienicVal [] p v

theorem rename_injective (m : Member) : Function.Injective m.rename := by
  intro x y same
  cases e : m.tag with
  | none => simpa [rename, e] using same
  | some p =>
    exact (mapHygienicVal_private (m := []) (x := x) (y := y) p rfl rfl).mp
      (by simpa [rename, e] using same)

def wrap (m : Member) (r : IRRegion) :=
  { m.frame with regions := [m.tag.elim r fun p => remapRegionHygienic [] p r] }

def evidence (m : Member) (types : Inline.Types) := types.map fun (v,t) => (m.rename v, t)

/-- Only SSA observations cross from a definition into its siblings.
    The private boundary slots stay local, even when their names agree. -/
def requirements (m : Member) :=
  m.localBody.bindingFormula.mapVars fun
    | .value v => valTVar (m.rename v)
    | v => nsVar m.frame.id (.occurrence "boundary" v)

def read (m : Member) (types : Inline.Types) : Inline.Types :=
  (collectAllValsInHost m.localBody).eraseDups.filterMap fun v =>
    (types.lookup (m.rename v)).map (v, ·)

theorem read_forced {m : Member} {c φ v t} (found : (v,t) ∈ m.read (Inline.solve c φ).2)
    {ρ : Env} (sat : satCore ρ φ.core) : ρ.tVal (valTVar (m.rename v)) = t := by
  obtain ⟨u, _, hit⟩ := List.mem_filterMap.mp found
  obtain ⟨_, seen, eq⟩ := Option.map_eq_some_iff.mp hit
  cases eq
  apply Inline.solve_forced (c := c) _ sat
  obtain ⟨_, _, ls, _⟩ := List.lookup_eq_some_iff.mp seen
  simp [ls]

def finish (defs : Inline.Registry) (branch : Option OpSchema) (types : Inline.Types)
    (m : Member) : Build (IRNode × Inline.Types × Verdict) := do
  let pins := m.pins ++ (m.read types).filter (fun kv => (m.pins.lookup kv.1).isNone)
  let r ← Inline.run m.localBody defs branch (some pins)
  let some sig := FunctionSig.fromBoundary? (r.valueTypes.lookup ·) r.host.boundary r.host.body
    | throw (.reject, s!"{r.host.name} has no common signature at the entry and returns")
  let fn := setNodeProp (m.wrap r.host.body) m.frame.signatureKey (encodeFunctionSig sig)
  unless bound fn r.host r.valueTypes do throw (.reject, "symbol does not carry the inferred signature")
  return (fn, m.evidence r.valueTypes, r.pathVerdict)

#print axioms rename_injective
#print axioms read_forced

end Member

private def prepare (sources : Inline.Registry) (defs : Inline.Registry) (branch : Option OpSchema)
    (p : Convention) (table : OpSchema) (site : UseEnvironment) :
    Build (CompositeDef × Inline.Types × Verdict) := do
  container table .graphRegion
  unless table.mechanisms.symbol.isSymbolTable && table.mechanisms.placement.noTerminator do
    throw (.reject, s!"{table.fullName} cannot host an unterminated symbol table")
  if let [(g, types)] := sources then
    if g.boundary.isSymbolTable then
      if g.boundary.enclosingOp? != some table.fullName || !g.boundary.bindsOwner then
        throw (.unknown, "the selected table must own the module body")
      let r ← Inline.run g defs branch (some types)
      return (r.host, r.valueTypes, r.pathVerdict)
  let env := { site with scope := {}, closed := true }
  let members ← sources.zipIdx.mapM fun ((g, types), i) => do
    let body ← p.place (env.enter { owners := [table.fullName] }) g
    let frame ← p.declare (freshPrefix g "owner" ++ "_function" ++ toString i) body
    let tag := if sources.length == 1 then none else some ("m" ++ toString i)
    return Member.mk body frame tag types
  let assemble := fun ns => tableBody table env table.dialect table.name
    ⟨"members", .graphRegion, [⟨"members", [], ns⟩]⟩
  let sketch := assemble (members.map fun m => m.wrap m.localBody.body)
  let wf := diagnoseCompositeWF sketch
  unless wf.wellFormed do
    throw (.reject, (wf.diagnostics.head?.map (·.message)).getD "invalid module structure")
  for s in sketch.body.symbolSites true do
    if let some (use, _) := s.node.schema.mechanisms.symbol.direct? then
      if (resolveNodeSymUsePath? s.node use).isSome then discard (resolve s use)
  let scope := sketch.instanceFormula (members.flatMap fun m => m.evidence m.pins)
  let φ := members.foldl (fun f m => f.append m.requirements) scope
  let proposed := Inline.solve sketch φ
  if proposed.1 then throw (.reject, "inconsistent module constraints")
  let bodies ← members.mapM (Member.finish defs branch proposed.2)
  return (assemble (bodies.map Prod.fst), bodies.flatMap (·.2.1), Verdict.all (bodies.map (·.2.2)))

def run (sources defs : Inline.Registry) (branch : Option OpSchema)
    (p : Convention) (table : OpSchema) (site : UseEnvironment) : Build Report := do
  let (host, types, path) ← prepare sources defs branch p table site
  check table host types path

theorem run_checked {sources defs branch p table site r}
    (ok : run sources defs branch p table site = .ok r) : r.Checked table := by
  simp only [run, bind, Except.bind] at ok
  split at ok <;> try contradiction
  exact check_sound ok

#print axioms bound_iff
#print axioms run_checked

end Essence.Enclose
