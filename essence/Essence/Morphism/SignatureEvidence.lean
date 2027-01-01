import Essence.Morphism.Transfer

/-! Independent checks of the positional reading of a signature.
    A type agreement alone cannot identify a returned SSA value. -/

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
  have checked := h.2.2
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
