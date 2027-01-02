module

public import Essence.Morphism.Continuation
public import Essence.Morphism.Properties
public import Essence.Morphism.Legality
public import Essence.Morphism.Schedule
import all Essence.Morphism.Legality
import all Essence.Morphism.Rewrite
import all Essence.Morphism.Core
import all Essence.Morphism.Schedule

/-! Inlining a graph-defined operation. A definition may carry the concrete SSA
types of its defining instance. They never restrict its polymorphic schema. -/

public section

namespace Essence.Inline

abbrev Types := List (ValueId × Term)
abbrev Registry := List (CompositeDef × Types)

def sequence (args : List ValueId) (ns : List IRNode) : Except Failure (List IRNode) :=
  match Schedule.linearize args ns with
  | some out => .ok out
  | none => .error (.unknown, "no SSA order respects dependencies and effect or speculation restrictions")

theorem sequence_preserves {args ns out} (ok : sequence args ns = .ok out)
    (scope strict o ρ) :
    Schedule.Realizes args ns out ∧
    (Holds strict o ρ (nodesFormula ns scope) ↔ Holds strict o ρ (nodesFormula out scope)) := by
  unfold sequence at ok
  split at ok <;> try contradiction
  cases ok
  rename_i found
  have valid := Schedule.linearize_sound found
  refine ⟨valid, ?_⟩
  have perm := valid.1
  clear valid found
  induction perm with
  | nil => rfl
  | cons n p ih => simp only [nodesFormula, Holds.append, ih]
  | swap x y xs => simp only [nodesFormula, Holds.append]; tauto
  | trans _ _ a b => exact a.trans b

#print axioms sequence_preserves

private structure Trace where
  types : Types
  deferred : List IRNode := []
  redirects : SSAMap := []
  properties : PropertyLinks := []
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
        let (done, tail) ← liftM (insertPiece blocks cur piece)
        blocks := done
        cur := tail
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

private def splice (branch : Option OpSchema) (base : String) (dest : RegionKind)
    (call : IRNode) (d : CompositeDef) (source : Types) : M IRRegion := do
  let name := call.schema.fullName
  if !call.regions.isEmpty || !call.successors.isEmpty || !call.discardableAttrs.isEmpty ||
      !d.boundary.regions.isEmpty || !d.boundary.successors.isEmpty then
    throw (.unknown, s!"unresolved boundary bindings on {name}")
  let parameterized := !d.boundary.properties.isEmpty || !call.schema.properties.isEmpty ||
    call.propTerms.any (·.2.isSome) || !call.propTypes.isEmpty
  let s ← get
  let d ← if parameterized then liftM (specializeProperties call d s.properties) else pure d
  let b := d.boundary
  let some entry := d.body.blocks.head? | throw (.reject, s!"empty definition of {name}")
  let some inputs := bindValGroups [] (b.operands.map Prod.snd) call.operandVals
    | throw (.reject, s!"operand binding mismatch on {name}")
  let outputs := b.results.flatMap Prod.snd
  if b.results.map (·.2.length) != call.resultVals.map List.length ||
      !entry.args.all (fun v => (inputs.lookup v).isSome) then
    throw (.reject, s!"boundary mismatch on {name}")
  -- The defining environment is not the use site. The enclosing expansion
  -- checks the actual host before and after the splice, including layout scopes.
  let wf := diagnoseDefinitionWF d
  if !wf.wellFormed ||
      !(collectFreeCapturesRegion (b.operands.flatMap Prod.snd) d.body).isEmpty then
    throw (.reject, s!"invalid definition or capture in {name}")
  let tag := s!"{base}_{s.steps}"
  let pfx := tag ++ "_body"
  let some properties := Binding.transport (PropertyLinks.through b.properties call.id pfx) s.properties
    | throw (.unknown, s!"unresolved field in {name}")
  let results := nodeAllResults call
  let exports := outputs.zip results
  let single := d.body.blocks.length == 1
  let (bindings, redirects) ← if single then
      match bindResults inputs s.redirects exports with
      | .ok pair => pure pair
      | .error v => throw (.reject, s!"cyclic result binding for {v}")
    else pure (inputs, s.redirects)
  -- Only an identical boundary licenses the original internal type evidence.
  let sameInstance := !parameterized && (inputs ++ exports).all fun (v, w) =>
    (source.lookup v).any fun t => s.types.lookup w == some t
  let extra := if !sameInstance then [] else
    source.filterMap fun (v, t) =>
      if (bindings.lookup v).isSome then none
      else some (mapHygienicVal bindings pfx v, t)
  set { s with
    redirects, properties, steps := s.steps + 1, types := extra ++ s.types
    verdict := Verdict.and s.verdict wf.verdict }
  -- A call can supply facts not forced by the polymorphic body. Only the
  -- caller's actual operands can specialize the exit obligations.
  let pins := inputs.filterMap fun (v, w) => (s.types.lookup w).map (v, ·)
  let instanceDef := { d with boundary := b.pinInputs pins }
  if single then
    let nodes ← liftM (cut instanceDef entry.nodes fun t =>
      if b.properties.any (fun p => p.2.any (·.1 == t.id)) then
        .error (.unknown, "an exposed property belongs to a removed exit")
      else .ok ())
    if let some t := entry.nodes.getLast? then
      if t.schema.mechanisms.placement.returnLike then
        if let .error _ := localExit instanceDef entry.nodes t then
          let pending := remapNodesHygienic bindings pfx [t]
          modify fun trace => { trace with deferred := pending ++ trace.deferred }
    let nodes ← if d.body.kind == .graphRegion && dest == .ssaCFG then
        liftM (sequence b.entryValues nodes)
      else pure nodes
    return { d.body with kind := dest, blocks := [{ id := tag, nodes := remapNodesHygienic bindings pfx nodes }] }
  if dest != .ssaCFG || d.body.kind != .ssaCFG then
    throw (.unknown, s!"CFG inlining requires an SSACFG region for {name}")
  let some br := branch | throw (.unknown, s!"missing branch schema for {name}")
  liftM (dischargeCFGExits instanceDef)
  liftM (splitCFG br tag (remapRegionHygienic inputs pfx d.body) results)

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

/-- Reconstruct private types from the actual pinned equations of this use.
    Extraction from a known result works in the same table as construction. -/
def inferTypes (c : CompositeDef) (core : List Constraint) : Types :=
  let tab := TypeSource.derive core []
  (collectAllValsInHost c).eraseDups.filterMap fun v => do
    let src ← tab.lookup (valTVar v)
    return (v, ← src.eval (fun _ => none))

theorem inferTypes_forced (c : CompositeDef) (core : List Constraint) (v : ValueId) (t : Term)
    (h : (v, t) ∈ inferTypes c core) (ρ : Env) (hs : satCore ρ core) :
    ρ.tVal (valTVar v) = t := by
  obtain ⟨u, _, h⟩ := List.mem_filterMap.mp h
  simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨src, found, _, value, rfl, rfl⟩ := h
  have eq := TypeSource.forced (read := fun _ => none) found hs (by simp)
  exact Option.some.inj (eq.symm.trans value)

def solve (c : CompositeDef) (φ : Formula) :=
  let norm := canonicalize (hostAllValExtVars c) φ
  (norm.unsat, if norm.unsat then [] else inferTypes c norm.formula.core)

theorem solve_forced {c : CompositeDef} {φ : Formula} {v : ValueId} {t : Term}
    (h : (v, t) ∈ (solve c φ).2) {ρ : Env} (sat : satCore ρ φ.core) :
    ρ.tVal (valTVar v) = t := by
  simp only [solve] at h
  split at h
  · contradiction
  obtain ⟨η, same, model⟩ := canonicalize_model (hostAllValExtVars c) φ 8 sat
  have eq := inferTypes_forced _ _ _ _ h η model
  obtain ⟨u, mem, hit⟩ := List.mem_filterMap.mp h
  simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hit
  obtain ⟨_, _, _, _, rfl, rfl⟩ := hit
  exact (same.1 _ (List.mem_append_left _ (List.mem_map_of_mem (f := valTVar)
    (List.mem_eraseDups.mp mem)))).trans eq

#print axioms solve_forced

private def specialize (c : CompositeDef) (pins : Types) (concrete : Bool) :=
  if concrete then solve c (c.instanceFormula pins) else (false, [])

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
  if !wf.wellFormed then
    throw (.reject, "invalid host or ambiguous SSA names")
  let step := expand defs branch (freshPrefix host "inl") [] defs.length
  let values := collectAllValsInHost host
  let live := types.filter (fun p => values.contains p.1)
  let (body, s) ← (expandRegion step host.body).run {
    types := live, properties := host.boundary.properties, verdict := wf.verdict }
  let out := redirectResults { host with body, boundary.properties := s.properties } s.redirects
  dischargeIn out (substValsNodes s.redirects s.deferred)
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
    else
      let instanceTypes := specialize out s.types types.isSome
      if instanceTypes.1 then
        .error (.reject, "inconsistent inline constraints")
      else
        let ts := instanceTypes.2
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
  rename_i out _ _
  dsimp only at h
  split at h
  · contradiction
  rename_i checks
  split at h
  · contradiction
  split at h
  · contradiction
  split at h
  · contradiction
  rename_i complete
  cases h
  simp at checks
  have ok := (checkGraphRewrite_sound { name := "inline", lhs := host, rhs := out } checks.1).1.2
  refine ⟨checks.1, checks.2, (checkCompositeWF_uniqueSSA _ ok).2, ?_⟩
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
  iterate 4 split at h <;> try contradiction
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
