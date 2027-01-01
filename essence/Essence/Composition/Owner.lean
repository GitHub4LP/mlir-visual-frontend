import Essence.Composition.Enclose

/-! A scope is a declaration with a place for a region. Its private ID,
    public symbol (if any) and scope for nested uses are independent. -/

namespace Essence.Enclose

def container (s : OpSchema) (kind : RegionKind) : Build Unit := do
  unless s.operands.isEmpty && s.results.isEmpty && s.successors.isEmpty do
    throw (.unknown, s!"{s.fullName} needs additional SSA or successor bindings")
  let [r] := s.regions | throw (.unknown, s!"{s.fullName} needs a single region binding")
  unless r.variadicity == .single && r.kind == kind do
    throw (.reject, s!"incompatible region on {s.fullName}")

def field (s : OpSchema) (role : Option VarId) : Build String := do
  let [p] := s.properties.filter (some ·.termVar == role)
    | throw (.unknown, s!"missing or ambiguous field role on {s.fullName}")
  return p.name

def tableFrame (s : OpSchema) (name : Option String) : Build IRNode := do
  container s .graphRegion
  let m := s.mechanisms.symbol
  unless m.isSymbolTable && s.mechanisms.placement.noTerminator do
    throw (.reject, s!"{s.fullName} cannot host an unterminated symbol table")
  let n : IRNode := { id := "boundary", schema := s }
  let some value := name | return n
  unless m.symbolDef?.isSome do throw (.reject, s!"{s.fullName} has no symbol binding")
  let key ← field s m.symbolNameVar
  return setNodeProp n key (.atom (.str value))

def attach (n : IRNode) (id : NodeId) (r : IRRegion) := { n with id, regions := [r] }

def identityOf (n : IRNode) := (extractNodeSymbolDef? n).map fun e => (e.name, e.vis, e.opName)

theorem attach_identity (n id r) : identityOf (attach n id r) = identityOf n := by
  simp only [identityOf, extractNodeSymbolDef?, attach, IRNode.fieldPayload,
    bind, pure, Option.map_bind, Function.comp_def]
  congr 1
  funext vis
  congr 1
  funext value
  split <;> rfl

def tableBody (n : IRNode) (env : UseEnvironment) (r : IRRegion) : CompositeDef :=
  { dialect := n.schema.dialect, name := n.schema.name, body := r
    boundary := { environment := env, regionKind := .graphRegion, isSymbolTable := true,
                  enclosingOp? := some n.schema.fullName, bindsOwner := true, owner? := some n,
                  symbolDef? := (extractNodeSymbolDef? n).map fun e => (e.vis, e.name) } }

def retained (fallback : OpSchema) (g : CompositeDef) : IRNode :=
  g.boundary.owner?.getD { id := "boundary", schema := fallback }

theorem tableBody_attach (n env r fallback id) :
    attach (retained fallback (tableBody n env r)) id r = attach n id r := rfl

def retainedTable (fallback : OpSchema) (g : CompositeDef) : Build IRNode := do
  let n := retained fallback g
  let b := g.boundary
  unless b.bindsOwner && b.enclosingOp? == some n.schema.fullName &&
      b.isSymbolTable && g.body.kind == .graphRegion && b.regionKind == .graphRegion do
    throw (.reject, "the retained table must own the graph region")
  unless n.regions.isEmpty && n.operandVals.isEmpty && n.resultVals.isEmpty &&
      n.successors.isEmpty && b.operands.isEmpty && b.results.isEmpty && b.properties.isEmpty &&
      b.regions.isEmpty && b.successors.isEmpty do
    throw (.unknown, "a nested table needs bindings beyond the retained body")
  discard (tableFrame n.schema none)
  return n

#print axioms attach_identity
#print axioms tableBody_attach

end Essence.Enclose
