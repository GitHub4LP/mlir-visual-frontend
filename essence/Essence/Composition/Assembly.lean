module

public import Essence.Composition.Incidence

/-! Build an ordinary graph region. Topology, bindings and structural
    checks remain separate from the inference of the graph's contract. -/

public section

namespace Essence.Wiring

private def resultName (results : List Endpoint) (e : Endpoint) :=
  "%v" ++ Nat.repr (results.idxOf e)

private def inputName (i : Nat) := "%arg" ++ Nat.repr i

def expose (stem : String) (vs : List ValueId) : List (PortSlot × List ValueId) :=
  vs.zipIdx.map fun (v, i) =>
    let name := stem ++ Nat.repr i
    ({ name, rangeVar := "r" ++ name, elemVar? := some name }, [v])

/-- Delegate open required fields. Omitted optional properties, supplied
    values and defaults keep their original declaration semantics. -/
def parameters (nodes : List IRNode) : List (PropertySlot × Option (NodeId × String)) :=
  let fields := nodes.flatMap fun n =>
    (n.schema.properties.filter fun p => p.required && (p.payload n.propTerms).isNone).map (n.id, ·)
  fields.zipIdx.map fun ((owner, p), i) =>
    let key := "p" ++ Nat.repr i
    let slot := { p with
      name := key, termVar := key
      typeVar? := p.typeVar?.map fun _ => .named (key ++ ".type") }
    (slot, some (owner, p.name))

def Incidence.render (p : Incidence) (ns : List Sized) (dialect name : String)
    (site : UseEnvironment) : Except String CompositeDef := do
  let defs := ns.flatMap (·.results.flatten)
  let args := (List.range p.inputs.length).map inputName
  let external := p.inputs.zipIdx.flatMap fun (es, i) => es.map (·, inputName i)
  let sources := external ++ p.links.map fun (s, d) => (d, resultName defs s)
  let nodes ← ns.mapM fun n => do
    let inputs ← n.operands.mapM fun xs => xs.mapM fun e => do
      let some v := sources.lookup e | throw s!"Unbound operand {repr e}"
      pure v
    let outputs := n.results.map (List.map (resultName defs))
    return { n.node with operandVals := inputs, resultVals := outputs }
  let some values := p.outputs.mapM (Provider.read nodes args args)
    | throw "An output refers to an unbound definition"
  let boundary : CompositeBoundary := {
    operands := expose "a" args, results := expose "b" values,
    properties := parameters nodes, environment := site, regionKind := .graphRegion }
  let body : IRRegion := { id := "body", kind := .graphRegion, blocks := [⟨"entry", args, nodes⟩] }
  return ⟨dialect, name, boundary, body⟩

structure Assembly where
  graph : CompositeDef
  incidence : Incidence
  chosen : List NodeId

def Incidence.build (p : Incidence) (ns : List Sized) (dialect name : String)
    (site : UseEnvironment) : Except String Assembly := do
  unless p.valid ns do throw "Input groups must partition free uses and every selected result must exist"
  let g ← p.render ns dialect name site
  unless p.check g do throw "The emitted positions do not realize the requested wiring"
  return ⟨g, p, (ns.filter (·.chosen)).map (·.node.id)⟩

theorem Incidence.build_sound {p : Incidence} {ns dialect name site a}
    (ok : p.build ns dialect name site = .ok a) :
    p.valid ns ∧ a.incidence = p ∧ p.check a.graph := by
  unfold build at ok
  simp only [bind, pure] at ok
  split at ok <;> try contradiction
  cases h : p.render ns dialect name site with
  | error err => simp [h, Except.bind] at ok
  | ok g =>
    simp only [h, Except.bind] at ok
    split at ok <;> try contradiction
    cases ok
    exact ⟨by assumption, rfl, by assumption⟩

/-- The incidence problem includes all argument groups. A region supplies
    its own arguments, leaving only the other free uses on the outer boundary. -/
def partitionInputs (ns : List Sized) (ls : List Link) (inputs : Option (List (List Endpoint)))
    (locals : List (List Endpoint)) (reads : List Provider) :=
  let uses := (Incidence.free ns ls).filter (fun e => !locals.flatten.contains e)
  let indices := reads.filterMap fun
    | .input i => some i
    | _ => none
  let extra := (indices.filter (· ≥ uses.length)).eraseDups.length
  inputs.getD (uses.map (fun e => [e]) ++ List.replicate extra []) ++ locals

def footprint (ns : List Sized) := (ns.map fun n => n.shape.1.sum + n.shape.2.sum).sum

def checkBudget (ns : List Sized) (budget : Nat) : BuildResult Unit :=
  if footprint ns ≤ budget then .ok ()
  else .error (.unknown, s!"{footprint ns} operand and result occurrences exceed the assembly budget {budget}")

def assembleGraph (dialect name : String) (parts : List Part) (ls : List Link)
    (inputs : Option (List (List Endpoint))) (outputs : List Provider)
    (budget : Nat) (site : UseEnvironment := {}) (locals : List (List Endpoint) := [])
    (exits : List Provider := []) : BuildResult Assembly := do
  let ns := parts.map Part.occurrence
  let reject := fun message => (Verdict.reject, message)
  (parts.forM Part.check).mapError reject
  let plan ← (Connection.prepare ns ls).mapError reject
  let observe ← (demands ns (inputs.getD [] ++ locals) ((outputs ++ exits).filterMap Provider.port?)).mapError reject
  let sized ← chooseShapes parts (plan.edges ++ observe)
  checkBudget sized budget
  let p := Incidence.make sized ls (some (partitionInputs sized ls inputs locals (outputs ++ exits))) outputs
  (p.build sized dialect name site).mapError reject

private theorem success {x : Except α β} {f : β → Except α γ} {v}
    (h : x.bind f = .ok v) : ∃ b, x = .ok b ∧ f b = .ok v := by
  cases x <;> simp_all [Except.bind]

private theorem mapped {x : Except α β} {f : α → γ} {v}
    (h : x.mapError f = .ok v) : x = .ok v := by
  cases x <;> simp_all [Except.mapError]

theorem assembleGraph_sound {d n ps ls ins outs budget site locals exits a}
    (ok : assembleGraph d n ps ls ins outs budget site locals exits = .ok a) :
    ∃ plan observe sized,
      Connection.prepare (ps.map Part.occurrence) ls = .ok plan ∧
      demands (ps.map Part.occurrence) (ins.getD [] ++ locals)
        ((outs ++ exits).filterMap Provider.port?) = .ok observe ∧
      chooseShapes ps (plan.edges ++ observe) = .ok sized ∧
      a.incidence = Incidence.make sized ls (some (partitionInputs sized ls ins locals (outs ++ exits))) outs ∧
      a.incidence.valid sized ∧ a.incidence.check a.graph ∧ footprint sized ≤ budget := by
  unfold assembleGraph at ok
  simp only [bind] at ok
  obtain ⟨_, _, next⟩ := success ok
  obtain ⟨plan, step, next⟩ := success next
  obtain ⟨extra, read, next⟩ := success next
  obtain ⟨sized, choice, next⟩ := success next
  obtain ⟨_, limited, finish⟩ := success next
  unfold checkBudget at limited
  split at limited <;> try contradiction
  obtain ⟨valid, eq, wired⟩ := Incidence.build_sound (mapped finish)
  exact ⟨plan, extra, sized, mapped step, mapped read, choice, eq, eq.symm ▸ valid, eq.symm ▸ wired, by assumption⟩

#print axioms assembleGraph_sound
#print axioms Incidence.build_sound

end Essence.Wiring
