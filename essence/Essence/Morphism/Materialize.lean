module

public import Essence.Flow.Expansion
public import Essence.Morphism.Casts
public import Essence.Morphism.Domains
public import Essence.Morphism.Types
import all Essence.Morphism.Types

/-! A single ordered image for each occurrence. Caller and callee use the
    same plan with opposite materialization directions. -/

@[expose] public section

namespace Essence

abbrev ValueTransfers := List (ValueId × List ValueId)

namespace TypePlan

def fresh (tag : String) (i count : Nat) : List ValueId :=
  let base := s!"%{tag}_{i}"
  if count == 1 then [base] else (List.range count).map fun j => s!"{base}_{j}"

theorem fresh_size (tag : String) (i count : Nat) : (fresh tag i count).length = count := by
  unfold fresh
  split <;> simp_all

def image (plan : TypePlan) (tag : String) (i : Nat) (v : ValueId) :=
  match plan[i]?.bind (·.replacement) with
  | some ds => fresh tag i ds.length
  | none => [v]

def images (plan : TypePlan) (tag : String) (vs : List ValueId) :=
  vs.zipIdx.map fun (v, i) => plan.image tag i v

theorem images_widths (plan : TypePlan) (tag : String) (vs : List ValueId)
    (size : vs.length = plan.length) :
    (plan.images tag vs).map List.length = plan.widths := by
  apply List.ext_getElem
  · simp [images, widths, size]
  intro i hi _
  have lt : i < plan.length := by simpa [images, size] using hi
  simp only [images, widths, List.getElem_map, List.getElem_zipIdx, Nat.zero_add, image,
    List.getElem?_eq_getElem lt, Option.bind_some, TypeImage.targets]
  cases plan[i].replacement <;> simp [fresh_size]

/-- Recover each group by its original positions. Repeated source values
    may have different images and an empty group has an empty image. -/
def regroup (groups : List (List ValueId)) (pieces : List (List ValueId)) :=
  (Rows.positions (groups.map List.length)).map (Rows.column pieces)

theorem regroup_length (groups pieces : List (List ValueId)) :
    (regroup groups pieces).length = groups.length := by
  have len := congrArg List.length (Rows.positions_complete (groups.map List.length)).2
  simpa only [regroup, List.length_map] using len

theorem regroup_flatten (groups pieces : List (List ValueId))
    (size : pieces.length = groups.flatten.length) :
    (regroup groups pieces).flatten = pieces.flatten := by
  unfold regroup Rows.column
  rw [← List.flatMap_def]
  have flat (rows : List (List Nat)) :
      (rows.flatMap fun is => (is.filterMap (pieces[·]?)).flatten) =
      (rows.flatten.filterMap (pieces[·]?)).flatten := by
    induction rows <;> simp [*]
  rw [flat, (Rows.positions_complete _).1, ← List.length_flatten, ← size]
  have all : (List.range pieces.length).filterMap (pieces[·]?) = pieces := by
    have seq : (List.range pieces.length).map (pieces[·]?) = pieces.map some := by
      apply List.ext_getElem <;> simp
    simpa [List.filterMap_map, Function.comp_def] using congrArg (List.filterMap id) seq
  rw [all]

def changedAt (plan : TypePlan) (tag : String) (vs : List ValueId) : ValueTransfers :=
  vs.zipIdx.filterMap fun (v, i) =>
    (plan[i]?.bind (·.replacement)).map fun ds => (v, fresh tag i ds.length)

def casts (plan : TypePlan) (tag : String) (vs : List ValueId)
    (dom : ValueId → TermConstraint) (cast : OpSchema) (forward : Bool) :=
  vs.zipIdx.filterMap fun (v, i) => do
    let conversion ← plan[i]?
    let targets ← conversion.replacement
    return materializeBoundaryCast cast s!"{tag}_cast_{i}" forward v (fresh tag i targets.length)
      (pickDom (dom v) conversion.source) targets

def materialize (plan : TypePlan) (dom : ValueId → TermConstraint) (cast : OpSchema)
    (tag : String) (forward : Bool) (groups : List (List ValueId)) :=
  let vs := groups.flatten
  (regroup groups (plan.images tag vs), plan.casts tag vs dom cast forward, plan.changedAt tag vs)

theorem materialize_flatten (plan : TypePlan) (dom cast tag forward groups) :
    (plan.materialize dom cast tag forward groups).1.flatten = (plan.images tag groups.flatten).flatten :=
  regroup_flatten _ _ (by simp [images])

#print axioms images_widths
#print axioms regroup_length
#print axioms materialize_flatten

end TypePlan

def convertValGroupsManyByRules (rules : List TypeConversionRule) (dom : ValueId → TermConstraint)
    (cast : OpSchema) (pfx tag : String) (forward : Bool) (groups : List (List ValueId)) :=
  let plan := TypeConverterSpec.plan ⟨rules⟩ (groups.flatten.map dom)
  plan.materialize dom cast (pfx ++ "_" ++ tag) forward groups

theorem convertValGroupsManyByRules_groups_len (rules dom cast pfx tag forward groups) :
    (convertValGroupsManyByRules rules dom cast pfx tag forward groups).1.length = groups.length :=
  TypePlan.regroup_length ..

end Essence
