module

public import Essence.IR.EffectProjection
import all Essence.IR.Effects
import all Essence.IR.EffectProjection

/-! The exported guard is a finite existential relation between public
    result positions and local origins. Ownership requires all exits. -/

public section
namespace Essence

theorem CompositeDef.result_support_iff (c : CompositeDef) (targets : List ValueId) (i : Nat) :
    i ∈ Exposure.support c.resultOrigins targets ↔
      ∃ v, (c.boundary.results.flatMap Prod.snd)[i]? = some v ∧ ∃ w ∈ targets,
        Escapes (collectEscapeEdgesRegion c.body) (v :: c.body.returnRows.filterMap (·[i]?)) w := by
  rw [Exposure.mem_support]
  simp only [resultOrigins, List.getElem?_map, List.getElem?_zipIdx, Option.map_map, Nat.zero_add]
  cases eq : (c.boundary.results.flatMap Prod.snd)[i]? <;> simp [mem_computeEscapingValues_iff]
  grind

theorem EffectProjection.supported {p : EffectProjection} {xs roots : List ValueId} {e : Exposure}
    (h : p.expose xs roots = .supported e) :
    e.valid = true ∧ e.positions = Exposure.support p.reachable xs ∧
      ∀ i, i ∈ e.owners ↔ i ∈ e.positions ∧
        ∀ row ∈ (p.boundary.results.flatMap Prod.snd) :: p.rows, ∃ v ∈ roots, row[i]? = some v := by
  simp only [expose] at h
  split at h <;> try contradiction
  rename_i valid
  have eq : ∀ (i : Nat) (row : List ValueId), row[i]?.any roots.contains = true ↔ ∃ v ∈ roots, row[i]? = some v := by
    intro i row
    cases row[i]? <;> simp
  simp only [Bool.not_eq_true', Bool.not_eq_false] at valid
  split at h
  · split at h <;> try contradiction
    cases h
    exact ⟨valid, rfl, fun i => by simp only [List.mem_filter, List.all_eq_true, eq]⟩
  · cases h
    exact ⟨valid, rfl, fun i => by simp only [List.mem_filter, List.all_eq_true, eq]⟩

/-- Read through the caller's tuple once. Repeated values can be live at
    several indices. A possible origin alone never establishes ownership. -/
theorem Exposure.bind_visible (e : Exposure) (results : List (List ValueId)) (live : List ValueId) :
    (Exposure.read e.positions results.flatten).any live.contains ↔
      ∃ i ∈ e.positions, ∃ x ∈ live, results.flatten[i]? = some x := by
  simp only [List.any_eq_true, Exposure.mem_read, List.contains_iff_mem]
  grind

theorem supported_instantiation {n : IRNode} {e : Exposure}
    (valid : e.valid) (shape : e.widths = n.resultVals.map List.length) :
    instantiateEffectTargets n (.supported e) =
      [.through (Exposure.read e.positions n.resultVals.flatten)
        (Exposure.read e.owners n.resultVals.flatten)] := by
  simp [instantiateEffectTargets, shape, valid]

/-- A caller can query the support without the private SSA graph. Either
    compute on the exported positions or follow the graph from the same
    visible positions. The existential over return alternatives is shared
    by this may-visibility observation only. -/
theorem CompositeDef.reuse_visibility (c : CompositeDef) {targets roots : List ValueId} {e : Exposure}
    (derived : c.effectProjection.expose targets roots = .supported e)
    (actual : List (List ValueId)) (live : List ValueId) :
    (Exposure.read e.positions actual.flatten).any live.contains ↔
      ∃ i : Nat, (∃ x ∈ live, actual.flatten[i]? = some x) ∧
        ∃ v, (c.boundary.results.flatMap Prod.snd)[i]? = some v ∧ ∃ w ∈ targets,
          Escapes (collectEscapeEdgesRegion c.body) (v :: c.body.returnRows.filterMap (·[i]?)) w := by
  obtain ⟨valid, positions, _⟩ := EffectProjection.supported derived
  have exactPaths : c.effectProjection.reachable = c.resultOrigins := by
    have nonempty : e.positions.isEmpty = false := by
      simp only [Exposure.valid, Bool.and_eq_true, Bool.not_eq_true'] at valid
      exact valid.1.1
    have used : c.effectProjection.reachable ≠ [] := by
      intro empty
      simp [positions, empty, Exposure.support] at nonempty
    unfold effectProjection at used ⊢
    dsimp only at used ⊢
    exact ite_eq_left (Classical.byContradiction fun h => used (ite_eq_right h))
  rw [Exposure.bind_visible, positions, exactPaths]
  simp only [result_support_iff]
  exact exists_congr fun _ => and_comm

/-- The exact projection and the conditional support cannot silently be
    confused with each other when the partition changes. -/
theorem supported_fallback {n : IRNode} {e : Exposure}
    (changed : e.widths ≠ n.resultVals.map List.length) :
    instantiateEffectTargets n (.supported e) = [.global] := by
  simp [instantiateEffectTargets, changed]

#print axioms CompositeDef.reuse_visibility
#print axioms supported_fallback
#print axioms CompositeDef.result_support_iff
#print axioms EffectProjection.supported
#print axioms Exposure.bind_visible
#print axioms supported_instantiation

end Essence
