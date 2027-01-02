module

meta import Essence.Morphism.CFGEquiv

/-! Check the computed local premises against real boundary formulas. -/

meta section

namespace Essence.Inline.Trial

private def field (x : String) : PropertySlot :=
  { name := x, termVar := x ++ "_payload", typeVar? := some (x ++ "_type") }

private def owner : IRNode :=
  { id := "owner", schema := {
      dialect := "trial", name := "leaf"
      properties := [field "a", field "b"]
      formula := ⟨[], [⟨"check", ["a_type"], [], []⟩]⟩ } }

private def body : IRRegion :=
  { id := "body", kind := .graphRegion, blocks := [{id := "block", nodes := [owner]}] }

private def definition : CompositeDef :=
  { dialect := "trial", name := "def", body
    boundary := { regionKind := .graphRegion
                  properties := [(field "param", some ("owner", "a"))] } }

private def fields : PropertyLinks := [(field "x", some ("use", "param")), (field "y", some ("use", "param_payload"))]

private def linked (changeTarget : Bool) : Option Bool := do
  let n : IRNode := { id := "use", schema := (deriveComposite definition).declaration }
  let ctx : BlockContext := ⟨{ definition with name := "host", boundary.properties := fields },
    [], "entry", [], [], [], []⟩
  let .ok d := specializeProperties n definition fields | none
  let ps ← Binding.transport (PropertyLinks.through d.boundary.properties n.id "copy") fields
  let targets := if changeTarget then ps.map (fun (s, _) => (s, some ("copy_owner", "b"))) else ps
  let dst := {ctx with host.boundary.properties := targets}
  let r := Relay.fromBindings (ctx.plug [n]) n.id d
  guard (r.fields.length == 2 && r.exposed.length == 4)
  guard (decide (n.schema.formula.ApartFrom d.retainedVars n.id (ctx.useFrame n) (ctx.plug [n]).extVars))
  return decide (r.Matches ctx dst n d [] "copy" [owner] (r.remainder ctx n))

#guard linked false == some true
#guard linked true == some false

/-- A deferred signature and a hook share an integer. The public ports
    alone are too small a cut even when there are no SSA values. -/
private def jointRead (retain : Bool) :=
  let check : IRNode := { id := "inner", schema := {
    dialect := "trial", name := "conditional"
    mechanisms.symbol.symbolUses :=
      [{ propVar := "ref", symName? := some ["remote"], expectedSig := some (.intVal (.var "n")) }]
    formula := ⟨[], [⟨"guard", [], [.var "n"], []⟩]⟩ } }
  let c := { definition with boundary.properties := [], body.blocks := [{ id := "b", nodes := [check] }] }
  let d := deriveComposite c
  let n : IRNode := { id := "call", schema := d.declaration }
  let ctx : BlockContext := ⟨c, [], "entry", [], [], [], []⟩
  let cut := (if retain then c.retainedVars else c.extVars).mapVars d.exportName
  decide (n.schema.formula.ApartFrom cut n.id (ctx.useFrame n) (ctx.plug [n]).extVars)

#guard jointRead true
#guard !jointRead false

/-- Reuse the same property owner and the same exposed aliases inside a CFG. -/
private def linkedCFG (wrong : Bool) : Option Bool := do
  let br : OpSchema := {
    dialect := "trial", name := "jump"
    operands := [{ name := "vs", rangeVar := "vs", variadicity := .variadic }]
    successors := [{ name := "to", argRange := "args" }]
    mechanisms.placement.isTerminator := true
    mechanisms.effect := { effects := .known [], speculatability := .always } }
  let ret : IRNode := { id := "ret", operandVals := [[]], schema := {
    br with name := "ret", successors := [], mechanisms.placement.returnLike := true } }
  let jump : IRNode := { id := "goto", schema := br, operandVals := [[]], successors := [("last", {})] }
  let source := { definition with
    body.kind := .ssaCFG, boundary.regionKind := .ssaCFG
    body.blocks := [{id := "first", nodes := [jump]}, {id := "last", nodes := [owner, ret]}] }
  let n : IRNode := { id := "use", schema := (deriveComposite source).declaration }
  let ctx : BlockContext := ⟨{ source with name := "host", boundary.properties := fields },
    [], "entry", [], [], [{ret with id := "tail"}], []⟩
  let .ok d := specializeProperties n source fields | none
  let .ok () := dischargeCFGExits d | none
  let ps ← Binding.transport (PropertyLinks.through d.boundary.properties n.id "copy_body") fields
  let targets := if wrong then ps.map (fun (s, _) => (s, some ("copy_body_owner", "b"))) else ps
  let dst := {ctx with host.boundary.properties := targets}
  let renamed := remapRegionHygienic [] "copy_body" d.body
  let .ok piece := splitCFG br "copy" renamed [] | none
  let .ok host := insertAt dst piece | none
  let frame := callerFrame ctx n host
  let r := Relay.fromBindings (ctx.plug [n]) n.id d
  guard (checkCompositeWF source && checkCompositeWF (ctx.plug [n]) && checkCompositeWF host)
  guard (checkExits (insertedBranches br "copy" renamed)
    (branchFrame ctx n d [] "copy" piece frame) (ctx.plug [n]).extVars == .accept)
  return decide (r.Across ctx n d "copy_body" (retainedNodes d.body.blocks) (r.remainder ctx n) frame)

#guard linkedCFG false == some true
#guard linkedCFG true == some false

end Essence.Inline.Trial
