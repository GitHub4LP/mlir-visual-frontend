import Essence.Morphism.Binding
import Essence.Morphism.Legality

/-! Inlining a graph-defined operation. A definition may carry the concrete SSA
types of its defining instance. They never restrict its polymorphic schema. -/

namespace Essence.Inline

abbrev Types := List (ValueId × Term)
abbrev Registry := List (CompositeDef × Types)
abbrev Failure := Verdict × String

private structure Trace where
  types : Types
  redirects : SSAMap := []
  steps : Nat := 0
  verdict : Verdict

private abbrev M := StateT Trace (Except Failure)

/-- The first block continues the caller block. A split ends with a fresh
    continuation block to which the caller suffix is appended. -/
private def expandRegion (replace : RegionKind → IRNode → M (Option IRRegion))
    (r : IRRegion) : M IRRegion := do
  let mut blocks := #[]
  for b in r.blocks.attach do
    let mut cur := { b.val with nodes := [] }
    for n in b.val.nodes.attach do
      match ← replace r.kind n.val with
      | none =>
        let regions ← n.val.regions.attach.mapM fun child => expandRegion replace child.val
        cur := { cur with nodes := cur.nodes ++ [{ n.val with regions }] }
      | some piece =>
        let first :: rest := piece.blocks | throw (.reject, "empty inline body")
        cur := { cur with nodes := cur.nodes ++ first.nodes }
        for next in rest do
          blocks := blocks.push cur
          cur := next
    blocks := blocks.push cur
  return { r with blocks := blocks.toList }
termination_by sizeOf r
decreasing_by
  have := r.sizeOf_blocks_lt
  have := b.val.sizeOf_nodes_lt
  have := n.val.sizeOf_regions_lt
  have h₁ := List.sizeOf_lt_of_mem b.property
  have h₂ := List.sizeOf_lt_of_mem n.property
  have h₃ := List.sizeOf_lt_of_mem child.property
  omega

private def branchTo (schema : OpSchema) (id dst : String) (vs : List ValueId) : IRNode :=
  { id, schema, operandVals := [vs], successors := [(dst, vs)] }

/-- Forward every return to one continuation, even when each exit returns a
    different SSA value. Entry arguments were substituted at the call site. -/
private def split (br : OpSchema) (tag : String) (body : IRRegion)
    (results : List ValueId) : M IRRegion := do
  let entry :: rest := body.blocks | throw (.reject, "empty CFG")
  let join := tag ++ "_join"
  let start : IRBlock := { id := tag, nodes := [branchTo br (tag ++ "_enter") entry.id []] }
  let blocks ← ({ entry with args := [] } :: rest).mapM fun b => do
    let some t := b.nodes.getLast? | throw (.reject, s!"empty block {b.id}")
    if !t.successors.isEmpty then return b
    if !t.schema.mechanisms.placement.returnLike then
      throw (.unknown, s!"unsupported exit in {b.id}")
    if (nodeAllOperands t).length != results.length || !(nodeAllResults t).isEmpty then
      throw (.reject, s!"invalid return in {b.id}")
    let exit := branchTo br t.id join (nodeAllOperands t)
    return { b with nodes := b.nodes.dropLast ++ [exit] }
  return { body with blocks := start :: blocks ++ [{ id := join, args := results }] }

private def splice (branch : Option OpSchema) (base : String) (dest : RegionKind)
    (call : IRNode) (d : CompositeDef) (source : Types) : M IRRegion := do
  let b := d.boundary
  let name := call.schema.fullName
  let some entry := d.body.blocks.head? | throw (.reject, s!"empty definition of {name}")
  if !call.regions.isEmpty || !call.successors.isEmpty || !call.discardableAttrs.isEmpty ||
      call.propTerms.any (·.2.isSome) || !b.properties.isEmpty || !b.regions.isEmpty ||
      !b.successors.isEmpty then
    throw (.unknown, s!"unresolved boundary bindings on {name}")
  let some inputs := bindValGroups [] (b.operands.map Prod.snd) call.operandVals
    | throw (.reject, s!"operand binding mismatch on {name}")
  let outputs := b.results.flatMap Prod.snd
  if b.results.map (·.2.length) != call.resultVals.map List.length ||
      !entry.args.all (fun v => (inputs.lookup v).isSome) then
    throw (.reject, s!"boundary mismatch on {name}")
  -- The defining environment is not the use site. The enclosing expansion
  -- checks the actual host before and after the splice, including layout scopes.
  let wf := diagnoseDefinitionWF d
  if !wf.wellFormed || !(regionAllDefined d.body).Nodup ||
      !(collectFreeCapturesRegion (b.operands.flatMap Prod.snd) d.body).isEmpty then
    throw (.reject, s!"invalid definition or capture in {name}")
  let s ← get
  let tag := s!"{base}_{s.steps}"
  let pfx := tag ++ "_body"
  let results := nodeAllResults call
  let exports := outputs.zip results
  let single := d.body.blocks.length == 1
  let (bindings, redirects) ← if single then
      match bindResults inputs s.redirects exports with
      | .ok pair => pure pair
      | .error v => throw (.reject, s!"cyclic result binding for {v}")
    else pure (inputs, s.redirects)
  -- Only an identical boundary licenses the original internal type evidence.
  let sameInstance := (inputs ++ exports).all fun (v, w) =>
    (source.lookup v).any fun t => s.types.lookup w == some t
  let extra := if !sameInstance then [] else
    source.filterMap fun (v, t) =>
      if (bindings.lookup v).isSome then none
      else some (mapHygienicVal bindings pfx v, t)
  set { s with
    redirects, steps := s.steps + 1, types := extra ++ s.types
    verdict := Verdict.and s.verdict wf.verdict }
  if single then
    let mut nodes := entry.nodes
    if let some t := nodes.getLast? then
      if t.schema.mechanisms.placement.returnLike then
        if nodeAllOperands t != outputs || !t.successors.isEmpty || !(nodeAllResults t).isEmpty then
          throw (.reject, s!"return binding mismatch on {name}")
        nodes := nodes.dropLast
    return { d.body with blocks := [{ id := tag, nodes := remapNodesHygienic bindings pfx nodes }] }
  if dest != .ssaCFG || d.body.kind != .ssaCFG then
    throw (.unknown, s!"CFG inlining requires an SSACFG region for {name}")
  let some br := branch | throw (.unknown, s!"missing branch schema for {name}")
  split br tag (remapRegionHygienic inputs pfx d.body) results

/-- Acyclic definitions require at most the registry depth. Siblings do not
    consume one another's budget. -/
private def expand (defs : Registry) (branch : Option OpSchema) (base : String)
    (active : List String) (depth : Nat) (dest : RegionKind) (n : IRNode) : M (Option IRRegion) := do
  let name := n.schema.fullName
  let some (d, types) := defs.find? (fun (d, _) =>
    d.dialect == n.schema.dialect && d.name == n.schema.name) | return none
  if active.contains name then throw (.unknown, s!"recursive composite {name}")
  match depth with
  | 0 => throw (.unknown, s!"definition depth exceeded at {name}")
  | k + 1 =>
    let body ← splice branch base dest n d types
    return some (← expandRegion (expand defs branch base (name :: active) k) body)
termination_by depth

private def constants (core : List Constraint) : List (VarId × Term) :=
  core.filterMap fun c => match c with
    | .termSat v (.eqConst t) => some (v, t)
    | _ => none

/-- Read witnesses before the meet decomposes concrete constructors into
    parameter constraints. A known result can also determine its producer. -/
def inferTypes (c : CompositeDef) (core : List Constraint) : Types :=
  let known := constants core
  (collectAllValsInHost c).eraseDups.filterMap fun v =>
    (resultTypeSource? core (valTVar v) known).map fun src => (v, src.elim id id)

theorem inferTypes_forced (c : CompositeDef) (core : List Constraint) (v : ValueId) (t : Term)
    (h : (v, t) ∈ inferTypes c core) (ρ : Env) (hs : satCore ρ core) :
    ρ.tVal (valTVar v) = t := by
  obtain ⟨u, _, h⟩ := List.mem_filterMap.mp h
  obtain ⟨src, hsrc, heq⟩ := Option.map_eq_some_iff.mp h
  cases heq
  have hval := resultTypeSource_sound _ _ _ _ hsrc ρ hs
  cases src with
  | inl _ => exact hval
  | inr t =>
    obtain ⟨x, hx, he⟩ := hval
    obtain ⟨c, hc, hxt⟩ := List.mem_filterMap.mp hx
    split at hxt <;> simp at hxt
    obtain ⟨rfl, rfl⟩ := hxt
    rw [he]
    simpa only [satConstraint, satTermC, Sum.elim, id_eq] using hs _ hc

structure Report where
  host : CompositeDef
  valueTypes : Types
  pathVerdict : Verdict
  steps : Nat
  forward : GraphRewriteReport
  reverse : GraphRewriteReport

private def propose (host : CompositeDef) (defs : Registry) (branch : Option OpSchema)
    (types : Types) : Except Failure (CompositeDef × Trace) := do
  let wf := diagnoseCompositeWF host
  if !wf.wellFormed || !(regionAllDefined host.body).Nodup then
    throw (.reject, "invalid host or ambiguous SSA names")
  let step := expand defs branch (freshPrefix host "inl") [] defs.length
  let values := collectAllValsInHost host
  let live := types.filter (fun p => values.contains p.1)
  let (body, s) ← (expandRegion step host.body).run { types := live, verdict := wf.verdict }
  let out := redirectResults { host with body } s.redirects
  let pins := s.types.map fun (v, t) => (redirected s.redirects v, t)
  return (out, { s with types := pins })

/-- Accept only a bidirectionally checked expansion. Concrete emission also
    requires consistent evidence and a type for every live SSA value. -/
def run (host : CompositeDef) (defs : Registry) (branch : Option OpSchema)
    (types : Option Types) : Except Failure Report :=
  match propose host defs branch (types.getD []) with
  | .error e => .error e
  | .ok (out, s) =>
    let before := deriveComposite host
    let after := deriveComposite out
    let fwd := checkDerivedRewrite before after
    let rev := checkDerivedRewrite after before
    let frame := Verdict.and (host.contextFrame out) (out.contextFrame host)
    if !fwd.valid || !rev.valid then
      let bad := if fwd.valid || rev.verdict == .reject then rev else fwd
      let reason := (bad.refinement.violations.head?.map (·.message)).getD "invalid graph"
      .error (bad.verdict, s!"inline refinement: {reason}")
    else if frame == .reject then
      .error (.reject, "inline changed external dependencies")
    else if !(regionAllDefined out.body).Nodup then
      .error (.reject, "duplicate SSA definitions after inlining")
    else
      let φ := out.instanceFormula s.types
      if types.isSome && (canonicalize (hostAllValExtVars out) φ).unsat then
        .error (.reject, "inconsistent inline constraints")
      else
        let ts := if types.isSome then inferTypes out φ.core else []
        match (collectAllValsInHost out).find? (fun v => types.isSome && (ts.lookup v).isNone) with
        | some v => .error (.unknown, s!"no type evidence for {v}")
        | none =>
          let verdict := Verdict.and s.verdict (Verdict.and frame (Verdict.and fwd.verdict rev.verdict))
          .ok ⟨out, ts, verdict, s.steps, fwd, rev⟩

theorem run_checked (host : CompositeDef) (defs : Registry) (branch : Option OpSchema)
    (types : Option Types) (r : Report) (h : run host defs branch types = .ok r) :
    (checkGraphRewrite { name := "inline", lhs := host, rhs := r.host }).valid = true ∧
    (checkGraphRewrite { name := "inline", lhs := r.host, rhs := host }).valid = true ∧
    (regionAllDefined r.host.body).Nodup ∧
    (types.isSome → ∀ v ∈ collectAllValsInHost r.host, (r.valueTypes.lookup v).isSome) := by
  unfold run at h
  split at h
  · contradiction
  dsimp only at h
  split at h
  · contradiction
  rename_i checks
  split at h
  · contradiction
  split at h
  · contradiction
  rename_i fresh
  split at h
  · contradiction
  split at h
  · contradiction
  rename_i complete
  cases h
  simp at checks
  refine ⟨checks.1, checks.2, by simpa using fresh, ?_⟩
  intro ht v hv
  have hm := List.find?_eq_none.mp complete v hv
  simpa [ht] using hm

/-- Inlining preserves exactly the boundary observations admitting a model
    of the core. The path verdict tracks additional opaque obligations. -/
theorem run_core_equiv (host : CompositeDef) (defs : Registry) (branch : Option OpSchema)
    (types : Option Types) (r : Report) (h : run host defs branch types = .ok r) :
    let src := (deriveComposite host).schema
    let dst := (deriveComposite r.host).schema
    ∀ us ⊆ src.mechanisms.symbol.symbolUses, ∀ obs,
      (src.contractOn us).Admits obs ↔ (dst.contractOn us).Admits obs := by
  obtain ⟨hf, hr, _⟩ := run_checked host defs branch types r h
  have back := checkGraphRewrite_core_sound _ hr
  have fwd := checkGraphRewrite_core_sound _ hf
  simp only [checkGraphRewrite, checkDerivedRewrite, Bool.and_eq_true] at hr
  have sub := checkSchemaRefinement_symbols _ _ hr.2
  intro src dst us hu obs
  exact ⟨(BoundaryContract.coreEntails_on fwd (fun _ h => sub (hu h))).admits,
    (BoundaryContract.coreEntails_on back hu).admits⟩

/-- On a certified path, expansion and abstraction preserve acceptance and
    universal rejection for the same external assignment and opaque oracle. -/
theorem run_context_equiv (host : CompositeDef) (defs : Registry) (branch : Option OpSchema)
    (types : Option Types) (r : Report) (h : run host defs branch types = .ok r)
    (ha : r.pathVerdict = .accept) : host.ContextRefines r.host ∧ r.host.ContextRefines host := by
  unfold run at h
  split at h <;> try contradiction
  dsimp only at h
  iterate 5 split at h <;> try contradiction
  cases h
  simp only [Verdict.and_accept_iff] at ha
  obtain ⟨_, ⟨ab, ba⟩, fwd, rev⟩ := ha
  have transfer (a b : CompositeDef) (frame : a.contextFrame b = .accept)
      (cert : (checkDerivedRewrite (deriveComposite a) (deriveComposite b)).verdict = .accept) :=
    a.contextRefines_of_entails b frame (checkGraphRewrite_verdict_accept_sound
      { name := "inline", lhs := a, rhs := b } cert).2
  exact ⟨transfer _ _ ab fwd, transfer _ _ ba rev⟩

/-- This holds for the actual returned host, including calls nested in
    regions. It does not discharge opaque predicates on the execution path. -/
theorem run_preserves_mechanisms (host : CompositeDef) (defs : Registry) (branch : Option OpSchema)
    (types : Option Types) (r : Report) (h : run host defs branch types = .ok r) :
    let before := (deriveComposite host).schema.mechanisms
    let after := (deriveComposite r.host).schema.mechanisms
    before.isPure = after.isPure ∧
    before.placement.isolatedFromAbove = after.placement.isolatedFromAbove := by
  have ⟨hf, hr, _⟩ := run_checked host defs branch types r h
  exact checkGraphRewrite_mutual_equiv "inline" host r.host 8 hf hr

end Essence.Inline
