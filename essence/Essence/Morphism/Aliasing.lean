module

public import Essence.Morphism.Core
public import Essence.Morphism.Presentation
import all Essence.Unify.Canonical
import all Essence.IR.EffectProjection

/-! Alias edges at actual SSA positions, including grouped uses. -/

public section

namespace Essence

variable {coord : VarId → VarId} {n t : IRNode} {d : CompositeDef} {k : Nat} {x y : ValueId}

/-- Redirection and hygienic expansion preserve the selected partition. -/
theorem instantiateAliases_map (f g : ValueId → ValueId) (decl : t.schema = n.schema)
    (rs : t.resultVals = n.resultVals.map (List.map f))
    (os : t.operandVals = n.operandVals.map (List.map g)) :
    instantiateAliases t = (instantiateAliases n).map (Prod.map f g) := by
  have rel (a b : List (List ValueId)) (edges : List AliasingEdge) :
      instantiateRelation (a.map (List.map f)) (b.map (List.map g)) edges =
        (instantiateRelation a b edges).map (Prod.map f g) := by
    simp only [instantiateRelation, List.map_flatMap, List.getElem?_map]
    congr 1
    funext e
    cases a[e.resultSlot]? <;> cases b[e.operandSlot]? <;> simp [List.flatMap_map, Function.comp_def, Prod.map]
  have same : t.elements = n.elements := by simp [IRNode.elements, decl, rs, os, Function.comp_def]
  have split (h : ValueId → ValueId) (vs) : singles (vs.map (List.map h)) =
      (singles vs).map (List.map h) := by simp [singles, List.map_flatten, Function.comp_def]
  simp only [instantiateAliases, same, decl, rs, os]
  cases n.elements <;> simp only [split, rel]

theorem instantiateAliases_result (edge : (x, y) ∈ instantiateAliases n) : x ∈ nodeAllResults n := by
  have lhs {rs os es} (h : (x, y) ∈ instantiateRelation rs os es) : x ∈ rs.flatten := by
    obtain ⟨a, _, h⟩ := List.mem_flatMap.mp h
    obtain ⟨v, hv, h⟩ := List.mem_flatMap.mp h
    obtain ⟨_, _, he⟩ := List.mem_map.mp h
    cases he
    cases eq : rs[a.resultSlot]? with
    | none => simp [eq] at hv
    | some vs => exact List.mem_flatten.mpr ⟨vs, List.mem_iff_getElem?.mpr ⟨_, eq⟩, by simpa [eq] using hv⟩
  unfold instantiateAliases at edge
  split at edge
  · obtain ⟨vs, hv, hx⟩ := List.mem_flatten.mp (lhs edge)
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
    rwa [List.mem_singleton.mp hx]
  · exact lhs edge

theorem IRNode.elements_of_sizes (decl : n.schema.Presents d k coord)
    (ops : n.operandVals.map List.length = d.boundary.operands.map (·.2.length))
    (res : n.resultVals.map List.length = d.boundary.results.map (·.2.length)) :
    n.elements = d.elementBindings (collectEscapeEdgesRegion d.body) := by
  have eff : n.schema.mechanisms.effect.elements = d.elementBindings (collectEscapeEdgesRegion d.body) := by
    rw [decl.effect]; rfl
  rw [IRNode.elements, eff]
  unfold CompositeDef.elementBindings
  dsimp only
  split <;> simp [ops, res]

private abbrev Slots := List (PortSlot × List ValueId)

private theorem ungrouped {gs : Slots} {vs : List (List ValueId)}
    (sizes : vs.map List.length = gs.map (·.2.length))
    (valid : ((gs.map Prod.fst).zip vs).all (fun (s, a) => s.variadicity.validCount a.length) = true)
    (single : ∀ a ∈ gs, a.1.variadicity = .single) :
    (gs.flatMap fun (s, a) => a.map fun v => ({ s with variadicity := .single }, [v])) = gs ∧
    singles vs = vs := by
  induction gs generalizing vs with
  | nil => cases vs <;> simp [singles] at sizes ⊢
  | cons a gs ih =>
    obtain ⟨s, xs⟩ := a
    cases vs with
    | nil => contradiction
    | cons ys vs =>
      have one := single (s, xs) (by simp)
      change s.variadicity = .single at one
      simp only [List.map_cons, List.cons.injEq] at sizes
      simp only [List.map_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true, one] at valid
      have size : ys.length = 1 := by simpa [PortVariadicity.validCount] using valid.1
      have tail := ih sizes.2 valid.2 (fun a h => single _ (List.mem_cons_of_mem _ h))
      obtain ⟨v, rfl⟩ := List.length_eq_one_iff.mp (sizes.1.symm.trans size)
      obtain ⟨w, rfl⟩ := List.length_eq_one_iff.mp size
      unfold singles at tail ⊢
      simp only [List.flatMap_cons, tail.1]
      simp [tail.2, ← one]

private theorem specialized (decl : n.schema.Presents d k coord)
    (shape : checkNodeSegments_L3 n = true)
    (ops : n.operandVals.map List.length = d.boundary.operands.map (·.2.length))
    (res : n.resultVals.map List.length = d.boundary.results.map (·.2.length)) :
    instantiateAliases n = instantiateRelation (singles n.resultVals) (singles n.operandVals)
      (boundaryAliases d.boundary.elements (collectEscapeEdgesRegion d.body) d.body.returnRows) := by
  rw [instantiateAliases, IRNode.elements_of_sizes decl ops res, CompositeDef.elementBindings]
  dsimp only
  cases fixed : d.boundary.grouped
  · have single : ∀ a ∈ d.boundary.operands ++ d.boundary.results, a.1.variadicity = .single := by
      simpa only [CompositeBoundary.grouped, List.any_eq_false, bne_iff_ne, Classical.not_not] using fixed
    have op : n.schema.operands = d.boundary.operands.map Prod.fst := decl.operands
    have rs : n.schema.results = d.boundary.results.map Prod.fst := decl.results
    simp only [checkNodeSegments_L3_groups, op, rs] at shape
    obtain ⟨⟨_, vo⟩, ⟨_, vr⟩, _⟩ := shape
    obtain ⟨a, b⟩ := ungrouped ops vo (fun _ h => single _ (List.mem_append_left _ h))
    obtain ⟨c, e⟩ := ungrouped res vr (fun _ h => single _ (List.mem_append_right _ h))
    have eq : d.boundary.elements = d.boundary := by simp only [CompositeBoundary.elements, a, c]
    rw [eq, b, e, decl.effect]
    rfl
  · rfl

private theorem element_at (gs : Slots) (i : Nat) :
    ((gs.flatMap fun (s, a) => a.map fun v => ({ s with variadicity := .single }, [v]))[i]?).map Prod.snd =
      ((gs.flatMap Prod.snd)[i]?).map (fun v => [v]) := by
  rw [← List.getElem?_map, ← List.getElem?_map]
  simp [List.map_flatMap, Function.comp_def]

private theorem slice_at (b : CompositeBoundary) {i : Nat} (hi : i < (b.results.flatMap Prod.snd).length)
    (row : List ValueId) : b.elements.resultSlice i row = row[i]?.toList := by
  have len : b.elements.results.map (·.2.length) = List.replicate (b.results.flatMap Prod.snd).length 1 := by
    rw [← List.map_const']
    simp [CompositeBoundary.elements, List.map_flatMap, Function.comp_def]
  simp only [CompositeBoundary.resultSlice, len, List.getElem?_replicate, ite_eq_left hi, Nat.min_eq_left (Nat.le_of_lt hi),
    List.take_replicate, List.sum_replicate_nat, Nat.mul_one, Option.getD_some, List.take_one, List.head?_drop]

/-- Continue a path in a larger graph containing each of its edges. -/
theorem Escapes.follow {es fs : List (ValueId × ValueId)} {seeds : List ValueId}
    (start : Escapes es seeds x) (path : Escapes fs [x] y) (incl : fs ⊆ es) : Escapes es seeds y := by
  induction path with
  | seed h => simpa only [List.mem_singleton.mp h] using start
  | step h _ ih => exact .step (incl h) ih

private theorem from_seed {edges : List (ValueId × ValueId)} {seeds : List ValueId} :
    Escapes edges seeds x ↔ ∃ v ∈ seeds, Escapes edges [v] x := by
  constructor
  · intro h
    induction h with
    | seed h => exact ⟨_, h, .seed (by simp)⟩
    | step h _ ih => obtain ⟨v, hv, p⟩ := ih; exact ⟨v, hv, .step h p⟩
  · rintro ⟨v, hv, path⟩
    exact (Escapes.seed hv).follow path (fun _ h => h)

private theorem position (b : CompositeBoundary) (es : List (ValueId × ValueId))
    (rows : List (List ValueId)) {i j : Nat} (hi : i < (b.results.flatMap Prod.snd).length) :
    ⟨i, j⟩ ∈ boundaryAliases b.elements es rows ↔
      ∃ row ∈ b.results.flatMap Prod.snd :: rows, ∃ r, row[i]? = some r ∧
        ∃ v, (b.operands.flatMap Prod.snd)[j]? = some v ∧ Escapes es [r] v := by
  have rs : (b.elements.results[i]?).map Prod.snd =
      ((b.results.flatMap Prod.snd)[i]?).map (fun v => [v]) := element_at _ _
  have os : (b.elements.operands[j]?).map Prod.snd =
      ((b.operands.flatMap Prod.snd)[j]?).map (fun v => [v]) := element_at _ _
  rw [mem_boundaryAliases_iff]
  cases ho : (b.operands.flatMap Prod.snd)[j]? with
  | none =>
    have no : b.elements.operands[j]? = none := by simpa [ho] using os
    simp [no]
  | some v =>
    obtain ⟨o, eo, ev⟩ := Option.map_eq_some_iff.mp (os.trans (by rw [ho]; rfl : _ = some [v]))
    rw [List.getElem?_eq_getElem hi] at rs
    obtain ⟨s, er, et⟩ := Option.map_eq_some_iff.mp rs
    simp only [er, eo, Option.some.injEq,
      from_seed (seeds := _ ++ _), List.mem_append, List.mem_flatMap, slice_at b hi, Option.mem_toList, List.mem_cons]
    grind

/-- Each instantiated alias corresponds to an actual path from the same
    result position, using the boundary tuple or any top-level exit. -/
theorem IRNode.aliases_iff (decl : n.schema.Presents d k coord)
    (shape : checkNodeSegments_L3 n = true)
    (ops : n.operandVals.map List.length = d.boundary.operands.map (·.2.length))
    (res : n.resultVals.map List.length = d.boundary.results.map (·.2.length)) :
    (x, y) ∈ instantiateAliases n ↔
      ∃ row ∈ d.boundary.results.flatMap Prod.snd :: d.body.returnRows,
        ∃ r, (x, r) ∈ (nodeAllResults n).zip row ∧
          ∃ v, (y, v) ∈ n.operandVals.flatten.zip (d.boundary.operands.flatMap Prod.snd) ∧
            Escapes (collectEscapeEdgesRegion d.body) [r] v := by
  have one (zs : List (List ValueId)) (v : ValueId) (i : Nat) :
      v ∈ ((singles zs)[i]?).getD [] ↔ zs.flatten[i]? = some v := by
    rw [singles, List.getElem?_map]
    cases zs.flatten[i]? <;> simp [eq_comm]
  have size : n.resultVals.flatten.length = (d.boundary.results.flatMap Prod.snd).length := by
    simp [res]
  rw [specialized decl shape ops res]
  simp only [instantiateRelation, List.mem_flatMap, List.mem_map, Prod.mk.injEq, one, nodeAllResults]
  constructor
  · rintro ⟨⟨i,j⟩, a, _, ex, _, ey, rfl, rfl⟩
    have hi := (List.getElem?_eq_some_iff.mp ex).choose
    rw [size] at hi
    obtain ⟨row, h, r, er, v, ev, path⟩ := (position _ _ _ hi).mp a
    exact ⟨row, h, r, List.mem_iff_getElem?.mpr ⟨i, List.getElem?_zip_eq_some.mpr ⟨ex, er⟩⟩,
      v, List.mem_iff_getElem?.mpr ⟨j, List.getElem?_zip_eq_some.mpr ⟨ey, ev⟩⟩, path⟩
  · rintro ⟨row, h, r, hr, v, hv, path⟩
    obtain ⟨i, e⟩ := List.mem_iff_getElem?.mp hr
    obtain ⟨j, f⟩ := List.mem_iff_getElem?.mp hv
    obtain ⟨ex, er⟩ := List.getElem?_zip_eq_some.mp e
    obtain ⟨ey, ev⟩ := List.getElem?_zip_eq_some.mp f
    have hi := (List.getElem?_eq_some_iff.mp ex).choose
    rw [size] at hi
    exact ⟨⟨i,j⟩, (position _ _ _ hi).mpr ⟨row, h, r, er, v, ev, path⟩, x, ex, y, ey, rfl, rfl⟩

end Essence
