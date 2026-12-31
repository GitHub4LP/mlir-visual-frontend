import Essence.Morphism.Specialization

/-! Check the computed local premises against real boundary formulas. -/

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

private def linked (changeTarget : Bool) : Option Bool := do
  let n : IRNode := { id := "use", schema := (deriveComposite definition).schema }
  let fields := [(field "x", some ("use", "param")), (field "y", some ("use", "param_payload"))]
  let ctx : BlockContext := ⟨{ definition with name := "host", boundary.properties := fields },
    [], "entry", [], [], [], []⟩
  let .ok d := specializeProperties n definition fields | none
  let ps ← Binding.transport (PropertyLinks.through d.boundary.properties n.id "copy") fields
  let targets := if changeTarget then ps.map (fun (s, _) => (s, some ("copy_owner", "b"))) else ps
  let dst := {ctx with host.boundary.properties := targets}
  let r := Relay.fromBindings (ctx.plug [n]) n.id d
  guard (r.fields.length == 2 && r.exposed.length == 4)
  guard (decide ((n.schema.contract.prefixed n.id).Hygienic (ctx.useFrame n)
    (ctx.plug [n]).extVars.tVars (ctx.plug [n]).extVars.rVars))
  return decide (r.Matches ctx dst n d [] "copy" [owner] (r.remainder ctx n))

#guard linked false == some true
#guard linked true == some false

end Essence.Inline.Trial
