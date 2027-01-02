module

public import Essence.Morphism.Transfer
import Std.Data.String.ToNat
import all Essence.Flow.Expansion
import all Essence.Morphism.Types

/-! Independent checks of the positional reading of a signature.
    A type agreement alone cannot identify a returned SSA value. -/

public section

namespace Essence

theorem TypePlan.read_after (plan : TypePlan) (tag : String) (vs : List ValueId)
    (size : vs.length = plan.length) (steps : CastRedirects) (positions : List Nat) :
    let parts := (plan.images tag vs).map (List.map steps.resolve)
    (Rows.expand plan.widths positions).filterMap (parts.flatten[·]?) =
      (Rows.column (plan.images tag vs) positions).map steps.resolve := by
  intro parts
  have widths : parts.map List.length = plan.widths := by
    simpa [parts, Function.comp_def] using plan.images_widths tag vs size
  rw [← widths, Rows.expand_read]
  exact congrFun (Rows.column_map ..) _

namespace SignaturePlan

theorem realized.read_exit {p : SignaturePlan} {tag a b steps}
    (h : p.realized tag a b steps) {i id vs}
    (mem : (i, id, vs) ∈ a.exits) (positions : List Nat) :
    ∃ row, (id, row) ∈ b.returnBindingsByBlock ∧
      (Rows.expand p.outputs.widths positions).filterMap (row[·]?) =
        (Rows.column (p.outputs.images (resultTag tag i) vs) positions).map steps.resolve := by
  have source : vs ∈ a.returnRows := by
    rw [← a.exit_rows]
    exact List.mem_map.mpr ⟨_, mem, rfl⟩
  rw [h.2.2]
  refine ⟨_, List.mem_map.mpr ⟨(i, id, vs), mem, rfl⟩, ?_⟩
  simpa only [List.map_flatten] using p.outputs.read_after (resultTag tag i) vs (h.2.1 _ source) steps positions

private theorem zip_positions (s : PortSide) (is : List Nat) (ds : List TermConstraint)
    (len : is.length = ds.length) :
    let pairs := is.zipWith (fun i d => (PortRef.mk s i, d)) ds
    pairs.map Prod.fst = is.map (PortRef.mk s) ∧ pairs.map Prod.snd = ds := by
  induction is generalizing ds with
  | nil => cases ds <;> simp_all
  | cons i is ih =>
    cases ds with
    | nil => contradiction
    | cons d ds =>
      have eq := ih ds (Nat.succ.inj len)
      simpa using eq

/-- A pin follows its complete ordered group of images on its original
    side. Exact type facts and abstract target domains use the same cut. -/
theorem pinImage_spec (p : SignaturePlan) (a : TypePin) {x : TypeImage}
    (atSource : (p.side a.1.side)[a.1.index]? = some x) :
    (p.pinImage a).map Prod.fst =
        (Rows.expand (p.side a.1.side).widths [a.1.index]).map (PortRef.mk a.1.side) ∧
      (p.pinImage a).map Prod.snd = x.replacement.getD [a.2] := by
  let plan := p.side a.1.side
  have eq := congrArg (fun ns => ns[a.1.index]?) (Rows.positions_complete plan.widths).2
  change plan[a.1.index]? = _ at atSource
  have size : plan.widths[a.1.index]? = some x.targets.length := by
    simp [TypePlan.widths, atSource]
  rw [List.getElem?_map, size] at eq
  obtain ⟨row, found, width⟩ := Option.map_eq_some_iff.mp eq
  unfold pinImage Rows.expand
  dsimp only
  change (Rows.positions (p.side a.1.side).widths)[a.1.index]? = some row at found
  rw [Rows.column_cons found, atSource]
  simp only [Rows.column, List.filterMap_nil, List.flatten_nil, List.append_nil, Option.bind_some]
  apply zip_positions
  rw [width]
  cases h : x.replacement <;> simp [TypeImage.targets, h]

theorem matchesBoundary.transport {p : SignaturePlan} {a b gs steps}
    (ok : p.matchesBoundary a b gs steps) {pin : TypePin} :
    pin ∈ b.boundary.typePins ↔ ∃ orig ∈ p.sources a.boundary, pin ∈ p.imagePins a.boundary orig := by
  rw [ok.2.2.2.1]
  simp only [transportPins, List.mem_flatMap]

theorem localize_fresh (p : SignaturePlan) (b : CompositeBoundary) (a v) :
    p.localize b a v ∉ reserved b := by
  simp only [localize, String.append_assoc]
  exact VarId.freshPrefix_not_mem _ _

theorem localize_inj {p : SignaturePlan} {b : CompositeBoundary} {a x y}
    (hx : x ∈ p.parameters a) (hy : y ∈ p.parameters a)
    (h : p.localize b a x = p.localize b a y) : x = y := by
  have pos := Nat.repr_injective ((String.append_right_inj _).mp (VarId.named.inj h))
  let vs := p.parameters a
  have get (u) (hu : u ∈ vs) : vs[vs.idxOf u]? = some u := by
    rw [List.getElem?_eq_getElem (List.idxOf_lt_length_iff.mpr hu), List.getElem_idxOf]
  exact Option.some.inj ((get _ hx).symm.trans ((congrArg (vs[·]?) pos).trans (get _ hy)))

theorem imagePins_positions (p : SignaturePlan) (b : CompositeBoundary) (a : TypePin) :
    (p.imagePins b a).map Prod.fst = (p.pinImage a).map Prod.fst := by
  unfold imagePins
  split <;> simp [Function.comp_def]

theorem sources_include (p : SignaturePlan) (b : CompositeBoundary) :
    b.typePins ⊆ p.sources b := by
  intro a h
  simp [sources, h]

theorem changed_has_source (p : SignaturePlan) (b : CompositeBoundary) (r : PortRef) (x : TypeImage)
    (pos : (p.side r.side)[r.index]? = some x) (changed : x.replacement.isSome) :
    ∃ d, (r, d) ∈ p.sources b := by
  by_cases present : b.typePins.any (·.1 == r)
  · obtain ⟨⟨q, d⟩, mem, eq⟩ := List.any_eq_true.mp present
    change (q == r) = true at eq
    cases beq_iff_eq.mp eq
    exact ⟨d, p.sources_include b mem⟩
  · refine ⟨x.source, ?_⟩
    have hit : (x, r.index) ∈ (p.side r.side).zipIdx :=
      List.mem_zipIdx_iff_getElem?.mpr pos
    cases r with
    | mk side i =>
      cases side
      · exact List.mem_append_left _ (List.mem_append_right _
          (List.mem_filterMap.mpr ⟨_, hit, by simp [changed, present]⟩))
      · exact List.mem_append_right _ (List.mem_filterMap.mpr ⟨_, hit, by simp [changed, present]⟩)

#print axioms localize_fresh
#print axioms localize_inj
#print axioms changed_has_source
#print axioms imagePins_positions
#print axioms pinImage_spec
#print axioms matchesBoundary.transport

theorem select?_sound {vs : List ValueId} {exits : List (List ValueId × List (List ValueId))}
    {images : List (List ValueId)} (ok : select? vs exits = some images) :
    List.Forall₂ (fun (occ : ValueId × Nat) slice =>
      ∃ pair ∈ exits, pair.1[occ.2]? = some occ.1 ∧ pair.2[occ.2]? = some slice)
      vs.zipIdx images := by
  unfold select? at ok
  have matchRows := List.mapM_eq_some_iff_forall₂.mp ok
  clear ok
  generalize vs.zipIdx = pairs at *
  induction matchRows with
  | nil => exact .nil
  | @cons x y xs ys he _ ih =>
    refine .cons ?_ ih
    rcases x with ⟨v, i⟩
    simp only [bind, Option.bind_eq_some_iff] at he
    obtain ⟨pair, eq, slice⟩ := he
    have found := List.find?_some eq
    exact ⟨pair, List.mem_of_find?_eq_some eq, beq_iff_eq.mp found, slice⟩

theorem slotImage_flatten (fresh s vs) :
    (slotImage fresh s vs).flatMap Prod.snd = vs := by
  unfold slotImage
  split
  · simp
  · simp [List.flatMap_map]
    rw [← List.map_eq_flatMap]
    apply List.ext_getElem <;> simp

theorem regroup_flatten (fresh : String) (slots : Slots) (pieces : List (List ValueId))
    (size : pieces.length = (slots.flatMap Prod.snd).length) :
    (regroup fresh slots pieces).flatMap Prod.snd = pieces.flatten := by
  let groups := slots.map Prod.snd
  let cols := Rows.positions (groups.map List.length)
  have len : cols.length ≤ slots.length := by
    have eq := congrArg List.length (Rows.positions_complete (groups.map List.length)).2
    simpa [cols, groups] using eq.le
  have flat : (regroup fresh slots pieces).flatMap Prod.snd =
      (TypePlan.regroup groups pieces).flatten := by
    have fold (pairs : List ((PortSlot × List ValueId) × List Nat)) :
        (pairs.flatMap fun ((s, _), js) => slotImage fresh s (Rows.column pieces js)).flatMap Prod.snd =
          ((pairs.map Prod.snd).map (Rows.column pieces)).flatten := by
      induction pairs with
      | nil => rfl
      | cons x xs ih => simp [List.flatMap_append, slotImage_flatten, ih]
    have eq := fold (slots.zip cols)
    rw [List.map_snd_zip len] at eq
    simpa only [regroup, TypePlan.regroup, cols, groups, List.map_map, Function.comp_def] using eq
  exact flat.trans (TypePlan.regroup_flatten groups pieces (by simpa [groups, List.flatMap_def] using size))

/-- The actual public tuple consists of entire same-position images after
    redirects. Splitting slots cannot disturb that order. -/
theorem matchesBoundary.exports {p : SignaturePlan} {c t gs steps}
    (h : p.matchesBoundary c t gs steps) :
    let tag := freshPrefix c "sig" true
    let outs := c.boundary.results.flatMap Prod.snd
    ∃ slices, select? outs (p.providers tag c) = some slices ∧
      t.boundary.results.flatMap Prod.snd = slices.flatten.map steps.resolve := by
  intro tag outs
  have checked := h.2.2.1
  simp only [groups?, guard, Option.bind_eq_bind] at checked
  split at checked <;> try contradiction
  split at checked <;> try contradiction
  cases he : select? outs (p.providers tag c) with
  | none =>
    change select? (c.boundary.results.flatMap Prod.snd) (p.providers (freshPrefix c "sig" true) c) = _ at he
    simp [he] at checked
  | some slices =>
    refine ⟨slices, rfl, ?_⟩
    have len : slices.length = outs.length := by
      have pairs := List.mapM_eq_some_iff_forall₂.mp he
      suffices slices.length = outs.zipIdx.length by simpa using this
      generalize outs.zipIdx = xs at pairs ⊢
      clear he checked
      induction pairs <;> simp [*]
    change select? (c.boundary.results.flatMap Prod.snd) (p.providers (freshPrefix c "sig" true) c) = _ at he
    simp only [he, Option.bind_some, Option.pure_def, Option.map_some, Option.some.injEq, Prod.map, Prod.mk.injEq] at checked
    rw [← checked.2, List.flatMap_map]
    simp only [Prod.map]
    rw [← List.map_flatMap (g := Prod.snd), regroup_flatten _ _ _ len]

#print axioms regroup_flatten
#print axioms matchesBoundary.exports
#print axioms TypePlan.read_after
#print axioms realized.read_exit
#print axioms select?_sound

end SignaturePlan
end Essence
