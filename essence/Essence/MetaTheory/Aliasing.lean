module

public import Essence.Unify.Canonical
import all Essence.Effects.Summary
import all Essence.IR.EffectProjection

/-! Alias bounds and forwarding paths through projection. -/

public section

namespace Essence

/-- Slot-only summaries cover every pair in a group. With a matching fixed
    partition the same law applies to the singleton groups at each position. -/
theorem synth_alias_escape (c : CompositeDef) (rounds : Nat) (n : IRNode)
    (hschema : n.schema = (deriveComposite c rounds).schema)
    (i j : Nat) (r o : PortSlot × List ValueId) (x y : ValueId)
    (hr : (if n.elements.isSome then c.boundary.elements else c.boundary).results[i]? = some r)
    (ho : (if n.elements.isSome then c.boundary.elements else c.boundary).operands[j]? = some o)
    (hpath : ∃ v ∈ o.2, Escapes (collectEscapeEdgesRegion c.body)
      (r.2 ++ c.body.returnRows.flatMap
        ((if n.elements.isSome then c.boundary.elements else c.boundary).resultSlice i)) v)
    (hx : x ∈ ((if n.elements.isSome then singles n.resultVals else n.resultVals)[i]?).getD [])
    (hy : y ∈ ((if n.elements.isSome then singles n.operandVals else n.operandVals)[j]?).getD [])
    (edges : List (ValueId × ValueId)) (seeds : List ValueId)
    (hctx : ∀ e ∈ instantiateAliases n, e ∈ edges)
    (hvis : x ∈ computeEscapingValues edges seeds) :
    y ∈ computeEscapingValues edges seeds := by
  have ha := (mem_boundaryAliases_iff _ _ c.body.returnRows i j).mpr ⟨r, o, hr, ho, hpath⟩
  rw [mem_computeEscapingValues_iff] at hvis ⊢
  apply Escapes.step (hctx (x, y) ?_) hvis
  have he : n.schema.mechanisms.effect.elements = c.elementBindings (collectEscapeEdgesRegion c.body) := by
    rw [hschema]; rfl
  cases e : n.elements with
  | none =>
    simp only [e, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at ha hx hy
    simp only [instantiateAliases, e, hschema]
    exact List.mem_flatMap.mpr ⟨_, ha, List.mem_flatMap.mpr ⟨x, hx, List.mem_map.mpr ⟨y, hy, rfl⟩⟩⟩
  | some a =>
    simp only [e, Option.isSome_some, ↓reduceIte] at ha hx hy
    simp only [instantiateAliases, e]
    rw [IRNode.elements, he, CompositeDef.elementBindings] at e
    dsimp only at e
    split at e
    · contradiction
    simp only [Option.filter_eq_some_iff] at e
    cases e.1
    exact List.mem_flatMap.mpr ⟨_, ha, List.mem_flatMap.mpr ⟨x, hx, List.mem_map.mpr ⟨y, hy, rfl⟩⟩⟩

/-- New bindings use existing CFG edges. Every incoming value has a path
    to the same provider before the parameter gets its own binding. -/
theorem closeForwarding_sound (cfg known : List (ValueId × ValueId)) (fuel : Nat) :
    let out := closeForwarding cfg known fuel
    known ⊆ out ∧ ∀ e ∈ out, e ∈ known ∨ e ∈ cfg ∧
      ∃ prior : List (ValueId × ValueId), prior ⊆ out ∧ prior.lookup e.1 = none ∧
        ∀ w, (e.1, w) ∈ cfg → Escapes prior [w] (forwardingOrigin prior e.2) := by
  induction fuel generalizing known with
  | zero => exact ⟨fun _ h => h, fun _ h => .inl h⟩
  | succ fuel ih =>
    simp only [closeForwarding]
    split
    · exact ⟨fun _ h => h, fun _ h => .inl h⟩
    · refine ⟨fun _ h => (ih _).1 (List.mem_append_right _ h), ?_⟩
      rintro ⟨p, v⟩ he
      rcases (ih _).2 _ he with added | old
      · rcases List.mem_append.mp added with new | orig
        · obtain ⟨mem, ok⟩ := List.mem_filter.mp new
          simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, List.all_eq_true] at ok
          refine .inr ⟨mem, known, fun _ h => (ih _).1 (List.mem_append_right _ h), ok.1, ?_⟩
          intro w hw
          have same : forwardingOrigin known v = forwardingOrigin known w := by
            simpa using ok.2 (p, w) hw
          rw [show (p, v).2 = v from rfl, same]
          exact forwardingOrigin_path _ _
        · exact .inl orig
      · exact .inr old

/-- Exact bindings can never bypass the more general escape analysis. -/
theorem CompositeDef.forwarding_subset (c : CompositeDef) :
    c.forwardingEdges ⊆ collectEscapeEdgesRegion c.body := by
  have atNode (n : IRNode) : n.instantiateForwarding ⊆ instantiateAliases n := by
    intro p hp
    simp only [IRNode.instantiateForwarding] at hp
    split at hp
    · contradiction
    rename_i valid
    simp only [aliasSlotsValid, OpSchema.validElements, Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true,
      List.all_eq_true, List.contains_iff_mem] at valid
    simp only [instantiateAliases]
    cases e : n.elements with
    | some a =>
      simp only [e] at hp; dsimp only
      have ha := (Option.filter_eq_some_iff.mp e).1
      obtain ⟨⟨⟨ok, _⟩, _⟩, _⟩ := valid
      rw [ha] at ok
      simp only [Option.all_some, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at ok
      obtain ⟨a, h, he⟩ := List.mem_flatMap.mp hp
      exact List.mem_flatMap.mpr ⟨a, ok.2 _ h, he⟩
    | none =>
      simp only [e] at hp; dsimp only
      obtain ⟨a, ha, h⟩ := List.mem_filterMap.mp hp
      split at h <;> try contradiction
      cases h
      refine List.mem_flatMap.mpr ⟨a, (valid.2 a ha).1.1, ?_⟩
      simp_all only [Option.getD_some, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
        List.append_nil, List.mem_singleton]
  have nodes (ns : List IRNode) : ns.flatMap IRNode.instantiateForwarding ⊆ collectEscapeEdgesNodes ns := by
    induction ns with
    | nil => exact List.nil_subset _
    | cons n ns ih =>
      rw [List.flatMap_cons, collectEscapeEdgesNodes]
      intro p hp
      rw [List.mem_append, List.mem_append, List.mem_append]
      exact (List.mem_append.mp hp).imp (fun h => .inl (.inl (atNode n h))) (fun h => ih h)
  have blocks (bs : List IRBlock) : (bs.flatMap fun b => b.nodes.flatMap IRNode.instantiateForwarding)
      ⊆ collectEscapeEdgesBlocks bs := by
    induction bs with
    | nil => exact List.nil_subset _
    | cons b bs ih =>
      cases b
      rw [List.flatMap_cons, collectEscapeEdgesBlocks]
      intro p hp
      exact List.mem_append.mpr ((List.mem_append.mp hp).imp (fun h => nodes _ h) (fun h => ih h))
  intro p hp
  simp only [CompositeDef.forwardingEdges] at hp
  split at hp
  · contradiction
  rw [collectEscapeEdgesRegion]
  rcases (closeForwarding_sound _ _ _).2 _ hp with h | ⟨h, _⟩
  · exact List.mem_append_right _ (blocks _ (List.mem_filter.mp h).1)
  · apply List.mem_append_left
    unfold IRRegion.explicitForwarding at h
    split at h
    · contradiction
    · exact (List.mem_filter.mp h).1

theorem CompositeDef.escaping_origin (c : CompositeDef) (seeds : List ValueId) {v : ValueId}
    (h : Escapes (collectEscapeEdgesRegion c.body) seeds v) :
    Escapes (collectEscapeEdgesRegion c.body) seeds (forwardingOrigin c.forwardingEdges v) := by
  generalize hw : forwardingOrigin c.forwardingEdges v = w
  have p := forwardingOrigin_path c.forwardingEdges v
  rw [hw] at p
  clear hw
  induction p with
  | seed hv => simp at hv; subst hv; exact h
  | step he _ ih => exact .step (c.forwarding_subset he) ih

private theorem forwarding_path (b : CompositeBoundary) (p : EffectProjection)
    (es edges : List (ValueId × ValueId)) (i j : Nat)
    (hb : p.boundary = { b with results := b.results.map (Prod.map id (List.map (forwardingOrigin es))) })
    (rows : List (List ValueId)) (h : ⟨i, j⟩ ∈ p.forwarding (boundaryAliases b edges rows)) :
    ∃ r o v w, b.results[i]? = some (r, [v]) ∧ b.operands[j]? = some (o, [w]) ∧
      Escapes es [v] w ∧ ∀ row ∈ p.rows, p.boundary.resultSlice i row = [w] := by
  obtain ⟨ha, he⟩ := List.mem_filter.mp h
  obtain ⟨⟨r, rs⟩, ⟨o, os⟩, hr, ho, _⟩ := (mem_boundaryAliases_iff _ _ rows i j).mp ha
  have res := congrArg (fun x : CompositeBoundary => x.results[i]?) hb
  have ops := congrArg (fun x : CompositeBoundary => x.operands[j]?) hb
  simp only [List.getElem?_map, hr, ho, Option.map_some, Prod.map, id_eq] at res ops
  simp only [res, ops] at he
  match rs, os with
  | [v], [w] =>
    simp only [List.map_cons, List.map_nil, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at he
    obtain ⟨⟨⟨_, rfl⟩, _⟩, all⟩ := he
    exact ⟨_, _, _, _, hr, ho, forwardingOrigin_path _ _, all⟩
  | [], _ | _ :: _ :: _, _ | [_], [] | [_], _ :: _ :: _ => simp at he

/-- Both singleton slots and individual elements trace real direct bindings. -/
theorem synth_forwarding (c : CompositeDef) (rounds i j : Nat)
    (h : ⟨i, j⟩ ∈ (deriveComposite c rounds).schema.mechanisms.effect.forwarding) :
    ∃ r o v w, c.boundary.results[i]? = some (r, [v]) ∧ c.boundary.operands[j]? = some (o, [w]) ∧
      Escapes c.forwardingEdges [v] w ∧ ∀ row ∈ c.effectProjection.rows,
        c.effectProjection.boundary.resultSlice i row = [w] :=
  forwarding_path c.boundary c.effectProjection _ (collectEscapeEdgesRegion c.body) i j rfl c.body.returnRows h

theorem synth_element_forwarding (c : CompositeDef) (rounds i j : Nat) (e : ElementBindings)
    (he : (deriveComposite c rounds).schema.mechanisms.effect.elements = some e)
    (h : ⟨i, j⟩ ∈ e.forwarding) :
    ∃ r o v w, c.boundary.elements.results[i]? = some (r, [v]) ∧
      c.boundary.elements.operands[j]? = some (o, [w]) ∧ Escapes c.forwardingEdges [v] w ∧
      ∀ row ∈ c.effectProjection.rows, c.effectProjection.boundary.elements.resultSlice i row = [w] := by
  change c.elementBindings (collectEscapeEdgesRegion c.body) = some e at he
  unfold CompositeDef.elementBindings at he
  dsimp only at he
  split at he
  · contradiction
  cases he
  exact forwarding_path c.boundary.elements { c.effectProjection with boundary := c.effectProjection.boundary.elements }
    c.forwardingEdges (collectEscapeEdgesRegion c.body) i j
    (c.boundary.elements_mapResults (forwardingOrigin c.forwardingEdges)) c.body.returnRows h

end Essence
