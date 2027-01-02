module

public import Essence.IR.Names
public import Essence.IR.Signature
public import Essence.Constraints.Equality
public import Essence.Constraints.Witness
public import Essence.IR.Model

/-! Resolve references in the lexical table. Invocation is an additional
    relation on selected positions of the original operation. -/

@[expose] public section
namespace Essence

/-- A partial callable signature supplies domains. A concrete realization and
    its relation to the attached slots remain a single external judgment. -/
def IRNode.propertyBindings (n : IRNode) : Formula :=
  let ps := n.schema.properties
  let f : Formula := ⟨PropertySlot.pins ps n.propTerms n.propTypes _root_.id,
    PropertySlot.pending ps n.propTerms n.propTypes⟩
  match n.signatureDomains? with
  | none => f
  | some (ins, outs) =>
    let s := n.schema
    let q : OpaquePred := ⟨"binding.signature:" ++ s.fullName,
      ps.flatMap PropertySlot.variables, [.const ins.length, .const outs.length], s.contract.ranges⟩
    f.append (q.withWitnesses (s.reservedTerms ++ s.formula.support.tVars) (ins ++ outs))

-- ---- L5: SymbolTable Uniqueness & Visibility-Aware Resolution ----

structure SymbolEntry where
  owner  : NodeId
  name   : String
  vis    : Visibility
  opName : OpName
  fnSig? : Option Term := none
  field? : Option VarId := none
  signatureDomains? : Option SignatureDomains := none
  deriving Repr

/-- Field bindings are by the declared variable, independently of its spelling. -/
def OpSchema.propertyKey (s : OpSchema) (v : Option VarId) (fallback : String) :=
  ((v.bind fun x => s.properties.find? (·.termVar == x)).map (·.name)).getD fallback

def IRNode.signatureKey (n : IRNode) :=
  n.schema.propertyKey (n.schema.mechanisms.symbol.callable?.bind (·.fnTypePropVar?)) "function_type"

def IRNode.fieldPayload (n : IRNode) (key : String) : Option Term :=
  match n.schema.properties.find? (·.name == key) with
  | some p => p.payload n.propTerms
  | none => (n.propTerms.lookup key).join

def IRNode.signatureField? (n : IRNode) : Option PropertySlot := do
  let v ← n.schema.mechanisms.symbol.callable?.bind (·.fnTypePropVar?)
  let [p] := n.schema.properties.filter (·.termVar == v) | none
  return p

def IRNode.symbolVisibility (n : IRNode) (fallback : Visibility) : Visibility :=
  let v := (n.propTerms.lookup "sym_visibility").join.orElse fun _ =>
    n.discardableAttrs.lookup "sym_visibility"
  match v with
  | some (.atom (.str "private")) => .priv
  | some (.atom (.str "nested")) => .nested
  | some (.atom (.str "public")) => .pub
  | _ => fallback

def extractNodeSymbolDef? (n : IRNode) : Option SymbolEntry := do
  let m := n.schema.mechanisms.symbol
  let vis ← m.symbolDef?
  let key := n.schema.propertyKey m.symbolNameVar "sym_name"
  let .atom (.str name) ← n.fieldPayload key | none
  return { owner := n.id, name, vis := n.symbolVisibility vis, opName := n.schema.fullName,
           fnSig? := n.fieldPayload n.signatureKey, field? := n.signatureField?.map (nsVar n.id ·.termVar)
           signatureDomains? := n.signatureDomains? }

def collectSymbolTableEntries (r : IRRegion) : List SymbolEntry :=
  r.blocks.foldl (fun acc b =>
    acc ++ b.nodes.filterMap extractNodeSymbolDef?) []

def hasNoDupStrings : List String → Bool
  | [] => true
  | x :: xs => !xs.contains x && hasNoDupStrings xs

def checkSymbolTableUnique_L5 (r : IRRegion) : Bool :=
  hasNoDupStrings ((collectSymbolTableEntries r).map (·.name))

/-- Visibility check when looking up `name` in table `entries`:
    `isLocalTable = true` allows all visibilities;
    `isLocalTable = false` (external lookup) hides `priv` symbols! -/
def lookupSymbolInTable (entries : List SymbolEntry) (name : String) (isLocalTable : Bool) :
    Option SymbolEntry :=
  match entries.find? (fun e => e.name == name) with
  | none => none
  | some e =>
      match e.vis with
      | .pub    => some e
      | .nested => some e
      | .priv   => if isLocalTable then some e else none

theorem lookupSymbol_private_hidden_outside (entries : List SymbolEntry) (name : String)
    (e : SymbolEntry) (hfind : entries.find? (fun x => x.name == name) = some e)
    (hpriv : e.vis = .priv) :
    lookupSymbolInTable entries name false = none := by
  simp [lookupSymbolInTable, hfind, hpriv]

theorem lookupSymbol_public_visible_anywhere (entries : List SymbolEntry) (name : String)
    (e : SymbolEntry) (hfind : entries.find? (fun x => x.name == name) = some e)
    (hpub : e.vis = .pub) (loc : Bool) :
    lookupSymbolInTable entries name loc = some e := by
  simp [lookupSymbolInTable, hfind, hpub]

def IRNode.definesTable (name : String) (isLocal : Bool) (n : IRNode) : Bool :=
  if n.schema.mechanisms.symbol.isSymbolTable then
    match extractNodeSymbolDef? n with
    | some e =>
        e.name == name &&
        (match e.vis with
         | .priv => isLocal
         | .pub | .nested => true)
    | none => false
  else false

/-- Find a nested `SymbolTable` child node defining symbol `name` inside region `r`,
    respecting MLIR visibility (`priv` hidden when `isLocal = false`). -/
def findNestedSymbolTableNode? (r : IRRegion) (name : String) (isLocal : Bool) : Option IRNode :=
  r.blocks.findSome? fun b =>
    b.nodes.find? (IRNode.definesTable name isLocal)

/-- L5: Multi-level nested symbol-path resolution (`@mod::@sub::@fn`).
    Top-level lookup uses `isLocal = true`; crossing into a nested `SymbolTable`
    switches to `isLocal = false` so nested `priv` symbols stay strictly hidden! -/
def lookupSymbolPath (r : IRRegion) : List String → Bool → Option SymbolEntry
  | [], _ => none
  | [name], isLocal => lookupSymbolInTable (collectSymbolTableEntries r) name isLocal
  | head :: tail, isLocal =>
      match findNestedSymbolTableNode? r head isLocal with
      | none => none
      | some subNode =>
          match subNode.regions.head? with
          | none => none
          | some subReg => lookupSymbolPath subReg tail false
termination_by path _ => path.length

theorem lookupSymbolPath_nested_private_hidden (r : IRRegion) (head name : String)
    (subNode : IRNode) (subReg : IRRegion) (e : SymbolEntry)
    (hsub : findNestedSymbolTableNode? r head true = some subNode)
    (hreg : subNode.regions.head? = some subReg)
    (hfind : (collectSymbolTableEntries subReg).find? (fun x => x.name == name) = some e)
    (hpriv : e.vis = .priv) :
    lookupSymbolPath r [head, name] true = none := by
  simp [lookupSymbolPath, hsub, hreg, lookupSymbolInTable, hfind, hpriv]

mutual
/-- Deep recursive L5 check across a region and all nested `SymbolTable` child ops. -/
def checkRegionSymbols_L5_deep (isSymTab : Bool) (r : IRRegion) : Bool :=
  (if isSymTab then checkSymbolTableUnique_L5 r else true) &&
  checkBlocksSymbols_L5_deep r.blocks
termination_by sizeOf r

def checkBlocksSymbols_L5_deep : List IRBlock → Bool
  | [] => true
  | ⟨_, _, nodes⟩ :: bs => checkNodesSymbols_L5_deep nodes && checkBlocksSymbols_L5_deep bs
termination_by bs => sizeOf bs

def checkNodesSymbols_L5_deep : List IRNode → Bool
  | [] => true
  | n :: ns =>
      have := n.sizeOf_regions_lt
      checkRegionsSymbols_L5_deep n.schema.mechanisms.symbol.isSymbolTable n.regions &&
      checkNodesSymbols_L5_deep ns
termination_by ns => sizeOf ns

def checkRegionsSymbols_L5_deep (isSymTab : Bool) : List IRRegion → Bool
  | [] => true
  | r :: rs =>
      checkRegionSymbols_L5_deep isSymTab r && checkRegionsSymbols_L5_deep isSymTab rs
termination_by rs => sizeOf rs
end

def signatureDomains (t : Option Term) (decl : Option SignatureDomains) : Option SignatureDomains :=
  ((t.bind decodeFunctionSig?).map FunctionSig.domains).orElse fun _ => decl

def SymbolEntry.domains? (e : SymbolEntry) := signatureDomains e.fnSig? e.signatureDomains?

def SymbolUseSpec.signature (u : SymbolUseSpec) : VarId :=
  u.sigVar?.getD (.signature [u.propVar] [])

def SymbolMech.forwarded? (m : SymbolMech) (u : SymbolUseSpec) : Option Forwarded :=
  m.invocation?.bind (Invocation.direct? u.propVar)

def SymbolMech.direct? (m : SymbolMech) : Option (SymbolUseSpec × Forwarded) := do
  let .direct key f ← m.invocation? | none
  let [u] := m.symbolUses.filter (·.propVar == key) | none
  return (u, f)

/-- Instantiation binds the call at its own positions. A derived declaration
    is a symbol user and does not acquire the original call interface. -/
def SymbolMech.bindUse (m : SymbolMech) (u : SymbolUseSpec) : SymbolUseSpec :=
  match m.forwarded? u with
  | none => u
  | some f => { u with expectedArity? := some f.arity, sigVar? := some u.signature }

theorem SymbolMech.bindUse_reference {m : SymbolMech} {u : SymbolUseSpec}
    (ref : m.forwarded? u = none) : m.bindUse u = u := by simp [bindUse, ref]

theorem SymbolMech.bindUse_call {m : SymbolMech} {u : SymbolUseSpec} {f}
    (call : m.forwarded? u = some f) : (m.bindUse u).expectedArity? = some f.arity := by
  simp [bindUse, call]

def SymbolUseSpec.matchesEntry (u : SymbolUseSpec) (e : SymbolEntry) : Bool :=
  !u.expectedOp?.any (· != e.opName) &&
  match u.expectedArity?, e.domains? with
  | some arity, some (ins, outs) => arity == (ins.length, outs.length)
  | _, _ => true

theorem SymbolUseSpec.matches_arity {u : SymbolUseSpec} {e : SymbolEntry} {arity ins outs}
    (ok : u.matchesEntry e) (ports : u.expectedArity? = some arity)
    (known : e.domains? = some (ins, outs)) : arity = (ins.length, outs.length) := by
  simp [matchesEntry, ports, known] at ok
  exact ok.2

def SymbolMech.layoutOK (m : SymbolMech) (ins outs : Nat) :=
  m.invocation?.all fun i =>
    m.callable?.isNone && i.fits ins outs (m.symbolUses.map (·.propVar))

#print axioms SymbolMech.bindUse_reference
#print axioms SymbolMech.bindUse_call
#print axioms SymbolUseSpec.matches_arity

def childScope (scope : List String) (table : Option NodeId) (r : IRRegion) :=
  match table with
  | none => scope
  | some id => id :: r.id :: scope

def FieldSource.capture (n : IRNode) (key : String) : FieldSource → FieldSource
  | .localKey =>
    match n.schema.properties.find? (·.name == key) with
    | some p => .term (nsVar n.id p.termVar)
    | none => .unavailable
  | other => other.map (nsVar n.id)

/-- Follow proved equalities, including delegation through arbitrarily
    many wrappers. A private field never resolves by an unrelated spelling. -/
def IRNode.readField? (n : IRNode) (key : String) : FieldSource → Option Term
  | .unavailable => none
  | .term v => readTerm? (n.schema.formula.core ++ n.propertyBindings.core) v
  | .localKey => n.fieldPayload key

theorem IRNode.readField_sound {n : IRNode} {key v t ρ}
    (schema : satCore ρ n.schema.formula.core) (actual : satCore ρ n.propertyBindings.core)
    (read : n.readField? key (.term v) = some t) : ρ.tVal v = t :=
  readTerm_sound (core := n.schema.formula.core ++ n.propertyBindings.core)
    (List.forall_mem_append.mpr ⟨schema, actual⟩) read

#print axioms IRNode.readField_sound

/-- A use from a nested table belongs to that table even after abstraction. -/
def resolveNodeSymUsePath? (n : IRNode) (u : SymbolUseSpec) : Option (List String) :=
  if u.scope?.isSome then none else
  match u.symName? with
  | some p => some p
  | none =>
      match n.readField? u.propVar u.source with
      | some (.atom (.symRef p)) => some p
      | some (.atom (.str s)) => some [s]
      | _ => none

def SymbolUseSpec.atTable? (u : SymbolUseSpec) (r : IRRegion) (scope : List String) : Option SymbolUseSpec :=
  if u.scope?.isSome then some u else
  let entry := u.symName?.bind fun p => lookupSymbolPath r p true
  let supplied (e : SymbolEntry) :=
    (u.expectedArity?.isNone || e.domains?.isSome) &&
      (e.fnSig?.isSome || (u.sigVar?.isNone && u.expectedSig.isNone))
  if entry.any supplied then none
  else some { u with scope? := some scope }

/-- A visible path reads either a supplied term or the defining occurrence's
    field. Uses of an open definition share the same eventual signature. -/
abbrev SignatureBinding := Term ⊕ VarId

def SymbolEntry.binding (e : SymbolEntry) : Option SignatureBinding :=
  (e.fnSig?.map Sum.inl).orElse fun _ => e.field?.map Sum.inr

def bindSignature (key : VarId) : SignatureBinding → Constraint
  | .inl t => .termSat key (.eqConst t)
  | .inr v => .termEq key v

theorem bindSignature_iff (ρ : Env) (key : VarId) (b : SignatureBinding) :
    satConstraint ρ (bindSignature key b) ↔ ρ.tVal key = b.elim id ρ.tVal := by
  cases b <;> simp [satConstraint, bindSignature, satTermC]

#print axioms bindSignature_iff

abbrev QualifiedBindings := List (List String × SignatureBinding)

mutual
def collectQualifiedSymDefsRegion (pfx : List String) (isLocal : Bool) (r : IRRegion) :
    QualifiedBindings :=
  let own := (collectSymbolTableEntries r).filterMap fun entry =>
    let visible := match entry.vis with | .priv => isLocal | .pub | .nested => true
    if visible then
      entry.binding.map (pfx ++ [entry.name], ·)
    else none
  own ++ collectQualifiedSymDefsBlocks pfx isLocal r.blocks
termination_by sizeOf r

def collectQualifiedSymDefsBlocks (pfx : List String) (isLocal : Bool) :
    List IRBlock → QualifiedBindings
  | [] => []
  | ⟨_, _, nodes⟩ :: bs =>
      collectQualifiedSymDefsNodes pfx isLocal nodes ++
      collectQualifiedSymDefsBlocks pfx isLocal bs
termination_by bs => sizeOf bs

def collectQualifiedSymDefsNodes (pfx : List String) (isLocal : Bool) :
    List IRNode → QualifiedBindings
  | [] => []
  | n :: ns =>
      have := n.sizeOf_regions_lt
      let nested :=
        if n.schema.mechanisms.symbol.isSymbolTable then
          match extractNodeSymbolDef? n with
          | some e =>
              let visible := match e.vis with | .priv => isLocal | .pub | .nested => true
              if visible then
                collectQualifiedSymDefsRegions (pfx ++ [e.name]) false n.regions
              else []
          | none => []
        else []
      nested ++ collectQualifiedSymDefsNodes pfx isLocal ns
termination_by ns => sizeOf ns

def collectQualifiedSymDefsRegions (pfx : List String) (isLocal : Bool) :
    List IRRegion → QualifiedBindings
  | [] => []
  | r :: rs =>
      collectQualifiedSymDefsRegion pfx isLocal r ++
      collectQualifiedSymDefsRegions pfx isLocal rs
termination_by rs => sizeOf rs
end

def bindSymbolTableDefs (isSymTab : Bool) (r : IRRegion) (scope : List String := []) : List Constraint :=
  if isSymTab then
    (collectQualifiedSymDefsRegion [] true r).map fun (path, sigTerm) =>
      bindSignature (symSigVar path scope) sigTerm
  else []

def instantiateSymbolUse (n : IRNode) (scope : List String) (u : SymbolUseSpec) : SymbolUseSpec :=
  let u := n.schema.mechanisms.symbol.bindUse u
  let localUse := { u with sigVar? := u.sigVar?.map (nsVar n.id)
                           source := u.source.capture n u.propVar
                           expectedSig := u.expectedSig.map (·.mapVars (nsVar n.id)) }
  if let some inner := u.scope? then
    { localUse with scope? := some (n.id :: inner ++ scope) }
  else
    match resolveNodeSymUsePath? n u with
    | none => localUse
    | some p =>
      -- An expected signature can mention internal variables even when the
      -- declaration has no explicit signature slot. Preserve that link on reuse.
      let sig := if u.sigVar?.isSome || u.expectedSig.isSome then some (symSigVar p scope) else none
      { localUse with symName? := some p, sigVar? := sig, source := .localKey }

-- Carry the same lexical scope through symbol lookup and constraint generation.
mutual
def collectUnresolvedSymUsesRegion (isSymTab : Bool) (r : IRRegion) (scope : List String := []) : List SymbolUseSpec :=
  let raw := collectUnresolvedSymUsesBlocks scope r.blocks
  if isSymTab then raw.filterMap (·.atTable? r scope) else raw
termination_by sizeOf r

def collectUnresolvedSymUsesBlocks (scope : List String) : List IRBlock → List SymbolUseSpec
  | [] => []
  | ⟨_, _, nodes⟩ :: bs => collectUnresolvedSymUsesNodes scope nodes ++ collectUnresolvedSymUsesBlocks scope bs
termination_by bs => sizeOf bs

def collectUnresolvedSymUsesNodes (scope : List String) : List IRNode → List SymbolUseSpec
  | [] => []
  | n :: ns =>
      have := n.sizeOf_regions_lt
      let own := n.schema.mechanisms.symbol.symbolUses.map (instantiateSymbolUse n scope)
      let table := if n.schema.mechanisms.symbol.isSymbolTable then some n.id else none
      own ++ collectUnresolvedSymUsesRegions scope table n.regions ++ collectUnresolvedSymUsesNodes scope ns
termination_by ns => sizeOf ns

def collectUnresolvedSymUsesRegions (scope : List String) (table : Option NodeId) : List IRRegion → List SymbolUseSpec
  | [] => []
  | r :: rs => collectUnresolvedSymUsesRegion table.isSome r (childScope scope table r) ++
      collectUnresolvedSymUsesRegions scope table rs
termination_by rs => sizeOf rs
end

def bindNodeSymUses (n : IRNode) (scope : List String) : List Constraint :=
  let m := n.schema.mechanisms.symbol
  m.symbolUses.flatMap fun u =>
    let u := m.bindUse u
    match resolveNodeSymUsePath? n u with
    | none => []
    | some path =>
      let v := symSigVar path scope
      (u.sigVar?.toList.map fun sv => Constraint.termEq (nsVar n.id sv) v) ++
        (u.expectedSig.toList.map fun c => Constraint.termSat v (c.mapVars (nsVar n.id)))

def IRNode.resolveUse? (n : IRNode) (table : Option IRRegion) (u : SymbolUseSpec) : Option SymbolEntry := do
  lookupSymbolPath (← table) (← resolveNodeSymUsePath? n u) true

def checkCallSiteInSymTable (symTab? : Option IRRegion) (n : IRNode) : Bool :=
  let m := n.schema.mechanisms.symbol
  m.layoutOK n.operandVals.flatten.length n.resultVals.flatten.length &&
    m.symbolUses.all fun u =>
      (n.resolveUse? symTab? u).all (m.bindUse u).matchesEntry

/-- A lexical occurrence carries the nearest table and containment path.
    Only immediate children contribute definitions to this table. -/
structure SymbolSite where
  parents : List NodeId
  table : Option IRRegion
  member : Bool
  node : IRNode

def IRRegion.symbolSites (r : IRRegion) (isTable : Bool) (outer : Option IRRegion := none)
    (parents : List NodeId := []) : List SymbolSite :=
  let table := if isTable then some r else outer
  r.blocks.attach.flatMap fun ⟨b, _⟩ =>
    b.nodes.attach.flatMap fun ⟨n, _⟩ =>
      ⟨parents, table, isTable, n⟩ :: n.regions.attach.flatMap fun child =>
        child.val.symbolSites n.schema.mechanisms.symbol.isSymbolTable table (n.id :: parents)
termination_by sizeOf r
decreasing_by
  have := r.sizeOf_blocks_lt
  have := b.sizeOf_nodes_lt
  have := n.sizeOf_regions_lt
  have := List.sizeOf_lt_of_mem child.property
  grind [→ List.sizeOf_lt_of_mem]

def CompositeDef.originTypes (c : CompositeDef) :=
  (c.boundary.owner?.toList.flatMap (·.schema.originTypes) ++
    (c.body.symbolSites c.boundary.isSymbolTable).flatMap (·.node.schema.originTypes)).eraseDups

end Essence
