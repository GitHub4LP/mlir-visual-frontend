module

public import Essence.IR.Origins
public import Essence.IR.Effects

/-! Project effects onto visible storage and remove unobservable local effects. -/

public section

namespace Essence

/-- Derived schemas cannot carry private SSA names into another instance.
    Keep the kind and resource even when no boundary slot names the target. -/
def exportEffect (b : CompositeBoundary) (e : EffectInstance) : EffectInstance :=
  match e.target with
  | .val v =>
    -- A single allocation cannot safely be owned by one of several
    -- independently reusable results or by an entire mixed group.
    let unique := e.kind != .alloc || (b.results.flatMap Prod.snd).count v ≤ 1
    let binds (p : PortSlot × List ValueId) :=
      p.2.contains v && (e.kind != .alloc || (unique && p.2 == [v]))
    let target :=
      match b.operands.findIdx? binds with
      | some i => EffectTarget.operandSlot i
      | none =>
        match b.results.findIdx? binds with
        | some i => EffectTarget.resultSlot i
        | none => EffectTarget.global
    { e with target }
  | _ => e

/-- Only a definite provider may transfer ownership to an effect in the
    caller. A possible origin suffices to keep the event visible. -/
def EffectInstance.ownerFor (v : ValueId) (e : EffectInstance) : Option EffectTarget :=
  match e.kind, e.target with
  | .alloc, .through possible certain =>
    if certain.contains v then some (.through possible certain) else none
  | _, _ => none

def effectOrigin (edges : List (ValueId × ValueId)) (events : List EffectInstance)
    (e : EffectInstance) : EffectTarget :=
  match e.target with
  | .val v =>
    if e.kind == .alloc then .val v else
    let w := forwardingOrigin edges v
    match (events.filterMap (EffectInstance.ownerFor w)).eraseDups with
    | [] => .val w
    | [target] => target
    | _ => .global
  | t => t

/-- One projection for hiding local effects and exporting visible ones. -/
structure EffectProjection where
  boundary : CompositeBoundary
  edges : List (ValueId × ValueId)
  unambiguousInputs : Bool
  rows : List (List ValueId)
  events : List EffectInstance
  owned : List ValueId
  reachable : List (List ValueId)

/-- Each result position selects the same index on every exit.
    Reachability is computed on original definitions, before forwarding. -/
def CompositeDef.resultOrigins (c : CompositeDef) :=
  let paths := collectEscapeEdgesRegion c.body
  let exits := c.body.returnRows
  (c.boundary.results.flatMap Prod.snd).zipIdx.map fun (v, i) =>
    computeEscapingValues paths (v :: exits.filterMap (·[i]?))

def CompositeDef.effectProjection (c : CompositeDef) : EffectProjection :=
  let es := c.forwardingEdges
  let results := c.boundary.results.map fun (s, vs) => (s, vs.map (forwardingOrigin es))
  let raw := effectiveEffectsRegion c.body
  let owned := collectLocalAllocs raw (c.boundary.operands.flatMap Prod.snd)
  let events := match raw with | .known es => es | .unknown => []
  let needed := !owned.isEmpty || events.any (·.target.isThrough)
  ⟨{ c.boundary with results }, es, c.unambiguousInputs, c.body.returnRows.map (List.map (forwardingOrigin es)),
    events, owned, if needed then c.resultOrigins else []⟩

/-- Possible origins control visibility. Definite providers identify a
    target only if they agree at that position on every exit. -/
def EffectProjection.expose (p : EffectProjection) (sources certain : List ValueId) : EffectTarget :=
  let widths := p.boundary.results.map (·.2.length)
  let positions := Exposure.support p.reachable sources
  let owners := positions.filter fun i =>
    ((p.boundary.results.flatMap Prod.snd) :: p.rows).all fun row =>
      row[i]?.any certain.contains
  let exposure : Exposure := ⟨widths, positions, owners⟩
  if !exposure.valid then .global else
  match positions, owners with
  | [i], [_] =>
    let j := slotOf widths i
    -- Only a fixed singleton generalizes to the whole slot at every use.
    if p.boundary.results[j]?.any (fun (s, vs) => s.variadicity == .single && vs.length == 1)
    then .resultSlot j else .supported exposure
  | _, _ => .supported exposure

/-- Publishing a private effect on a result requires that target on every
    path. Allocations additionally need unique ownership on each path. -/
def EffectProjection.publish (p : EffectProjection) (e : EffectInstance) : EffectInstance :=
  let target := effectOrigin p.edges p.events e
  let out := exportEffect p.boundary { e with target }
  match target, out.target with
  | .through possible certain, _ => { e with target := p.expose possible certain }
  | .val v, _ =>
    if p.owned.contains v then { e with target := p.expose [v] [v] } else
    match out.target with
    | .resultSlot i =>
      if p.rows.all fun row => (p.boundary.resultSlice i row).contains v &&
          (e.kind != .alloc || row.count v == 1) then out else { out with target := .global }
    | _ => out
  | _, _ => out

def exportEffects (p : EffectProjection) : EffectSet → EffectSet
  | .unknown => .unknown
  | .known es => .known (es.map p.publish)

/-- A reusable forwarding fact has one unambiguous input provider and
    is also covered by the ordinary may-alias summary. -/
def EffectProjection.forwarding (p : EffectProjection) (aliases : List AliasingEdge) : List AliasingEdge :=
  aliases.filter fun a =>
    match p.boundary.results[a.resultSlot]?, p.boundary.operands[a.operandSlot]? with
    | some (r, [v]), some (o, [w]) =>
      p.unambiguousInputs && r.variadicity == .single && o.variadicity == .single && v == w &&
        (p.boundary.operands.flatMap Prod.snd).count w == 1 &&
        p.rows.all fun row => p.boundary.resultSlice a.resultSlot row == [w]
    | _, _ => false

def CompositeBoundary.elements (b : CompositeBoundary) : CompositeBoundary :=
  let split := fun (xs : List (PortSlot × List ValueId)) => xs.flatMap fun (s, vs) =>
    vs.map fun v => ({ s with variadicity := .single }, [v])
  { b with operands := split b.operands, results := split b.results }

theorem CompositeBoundary.elements_mapResults (b : CompositeBoundary) (f : ValueId → ValueId) :
    ({ b with results := b.results.map (Prod.map id (List.map f)) } : CompositeBoundary).elements =
      { b.elements with results := b.elements.results.map (Prod.map id (List.map f)) } := by
  simp [elements, List.flatMap_map, List.map_flatMap, Prod.map, Function.comp_def]

def CompositeBoundary.grouped (b : CompositeBoundary) :=
  (b.operands ++ b.results).any (fun p => p.1.variadicity != .single)

def CompositeDef.elementBindings (c : CompositeDef) (edges : List (ValueId × ValueId)) : Option ElementBindings :=
  let b := c.boundary
  if !b.grouped then none else
  let aliases := boundaryAliases b.elements edges c.body.returnRows
  let p := c.effectProjection
  some ⟨b.operands.map (·.2.length), b.results.map (·.2.length), aliases,
    EffectProjection.forwarding { p with boundary := p.boundary.elements } aliases⟩

/-- L6: Eliminate effects targeting strictly local, non-escaping allocations (`Alloc/Read/Write/Free`). -/
def eliminateLocalEffects (raw : EffectSet) (localAllocs escaping : List ValueId)
    (edges : List (ValueId × ValueId) := []) : EffectSet :=
  match raw with
  | .unknown => .unknown
  | .known es =>
      .known (es.filter fun e =>
        match effectOrigin edges es e with
        | .val v => !(localAllocs.contains v && !escaping.contains v)
        | .through vs _ => vs.any escaping.contains
        | _      => true)

theorem eliminateLocalEffects_preserves_escaping (es : List EffectInstance)
    (localAllocs escaping : List ValueId) (e : EffectInstance) (he : e ∈ es)
    {edges : List (ValueId × ValueId)} (hkeep : match effectOrigin edges es e with
             | .val v => !localAllocs.contains v ∨ escaping.contains v
             | .through vs _ => vs.any escaping.contains = true
             | _      => True) :
    ∀ out, eliminateLocalEffects (.known es) localAllocs escaping edges = .known out → e ∈ out := by
  intro out hout
  simp only [eliminateLocalEffects, EffectSet.known.injEq] at hout
  subst hout
  simp only [List.mem_filter]
  refine ⟨he, ?_⟩
  cases ht : effectOrigin edges es e with
  | val v =>
      rw [ht] at hkeep
      rcases hkeep with hnl | hesc
      · cases hc : localAllocs.contains v <;> simp_all
      · simp only [hesc, Bool.not_true, Bool.and_false, Bool.not_false]
  | through vs _ => rw [ht] at hkeep; exact hkeep
  | operandSlot _ | resultSlot _ | symRef _ | global | supported _ => rfl

theorem eliminateLocalEffects_all_local_pure (es : List EffectInstance)
    (localAllocs escaping : List ValueId)
    {edges : List (ValueId × ValueId)}
    (hall : ∀ e ∈ es, ∃ v, effectOrigin edges es e = .val v ∧ localAllocs.contains v = true ∧ escaping.contains v = false) :
    eliminateLocalEffects (.known es) localAllocs escaping edges = .known [] := by
  simp only [eliminateLocalEffects, EffectSet.known.injEq]
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro e h
  obtain ⟨he, kept⟩ := List.mem_filter.mp h
  obtain ⟨v, eq, localValue, hidden⟩ := hall e he
  simp only [eq, localValue, hidden, Bool.not_false, Bool.and_self, Bool.not_true, Bool.false_eq_true] at kept

end Essence
