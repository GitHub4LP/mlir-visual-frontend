module

public import Essence.Morphism.SignaturePlan
public import Essence.Morphism.Instance
public import Essence.Morphism.Policy

/-! Ordered SSA correspondence for structural conversions. -/

@[expose] public section

namespace Essence

abbrev CastRedirects := List (SSAMap × Verdict)

/-- Each step is simultaneous. Later steps can redirect an earlier provider. -/
def CastRedirects.resolve (steps : CastRedirects) (v : ValueId) : ValueId :=
  steps.foldl (fun x step => redirected step.1 x) v

theorem CastRedirects.resolve_append (a b : CastRedirects) (v : ValueId) :
    (a ++ b).resolve v = b.resolve (a.resolve v) := by
  simp [resolve]

/-- Each exit keeps its block identity and ordered providers after all
    simultaneous redirects. A permutation of equal-typed values is observable. -/
def SignaturePlan.exitsAfter (p : SignaturePlan) (tag : String) (r : IRRegion) (steps : CastRedirects) :=
  r.exits.map fun (i, id, vs) =>
    (id, (p.outputs.images (resultTag tag i) vs).flatten.map steps.resolve)

def IRRegion.returnBindingsByBlock (r : IRRegion) := r.exits.map Prod.snd

def SignaturePlan.realized (p : SignaturePlan) (tag : String) (src tgt : IRRegion)
    (steps : CastRedirects) : Prop :=
  let entry := fun (r : IRRegion) => r.blocks.head?.map IRBlock.args
  entry tgt = (entry src).map (fun vs => (p.inputs.images (tag ++ "_arg") vs).flatten) ∧
  (∀ row ∈ src.returnRows, row.length = p.outputs.length) ∧
  tgt.returnBindingsByBlock = p.exitsAfter tag src steps

instance (p : SignaturePlan) (tag src tgt steps) : Decidable (p.realized tag src tgt steps) := by
  unfold SignaturePlan.realized
  dsimp only
  infer_instance

def ConversionTargetSpec.signaturePlan? (spec : ConversionTargetSpec) (c : CompositeDef) :
    Option SignaturePlan := do
  guard (spec.convertSignature && !spec.typeConversions.isEmpty && !c.boundary.isSymbolTable &&
    !c.body.returnRows.isEmpty)
  return SignaturePlan.ofComposite spec.typeConverter (inferHostValueDomains c) c

def SignaturePlan.matchesBoundary (p : SignaturePlan) (src tgt : CompositeDef)
    (groups : ValueTransfers) (steps : CastRedirects) : Prop :=
  let tag := freshPrefix src "sig" true
  let changes := p.transfers tag src.body
  p.realized tag src.body tgt.body steps ∧ groups.take changes.length = changes ∧
    (p.groups? tag src).map (Prod.map id (List.map (Prod.map id (List.map steps.resolve)))) =
      some (tgt.boundary.operands, tgt.boundary.results) ∧
    tgt.boundary.typePins = p.transportPins src.boundary ∧
    IndexedField.owners p.widths src.boundary.owner? tgt.boundary.owner?

instance (p : SignaturePlan) (src tgt groups steps) :
    Decidable (p.matchesBoundary src tgt groups steps) := by
  unfold SignaturePlan.matchesBoundary
  dsimp only
  infer_instance

/-- Tau relates flat positions. The separate slot check also validates
    every group boundary, including empty groups. -/
def SignaturePlan.tau (p : SignaturePlan) (a b : CompositeBoundary) :=
  p.boundary.toTau a.elements b.elements

theorem SignaturePlan.realized.rows {p : SignaturePlan} {tag a b steps}
    (h : p.realized tag a b steps) :
    b.returnRows = (p.exitsAfter tag a steps).map Prod.snd := by
  rw [← h.2.2, IRRegion.returnBindingsByBlock, List.map_map]
  exact b.exit_rows.symm

#print axioms SignaturePlan.realized.rows

/-- A compatible domain is insufficient to certify type equality. Check
    every actual redirect before either cast and its constraints disappear. -/
def castRedirectVerdict (core : List Constraint) (σ : SSAMap) : Verdict :=
  Verdict.all (σ.map fun (x, y) =>
    let a := valTVar x
    let b := valTVar y
    if coreForcesEq core a b then .accept
    else if (meetTermC (lookupPortDomain core a) (lookupPortDomain core b)).isNone then .reject
    else .unknown)

theorem castRedirectVerdict_accept_sound (core : List Constraint) (σ : SSAMap)
    (ok : castRedirectVerdict core σ = .accept) (ρ : Env) (hs : satCore ρ core) :
    satCore ρ (SSA.equalities σ) := by
  rw [castRedirectVerdict, Verdict.all_accept_iff, List.forall_mem_map] at ok
  rw [satCore, SSA.equalities, List.forall_mem_map]
  rintro ⟨x, y⟩ mem
  have h := ok (x, y) mem
  dsimp only at h
  split at h
  · exact coreForcesEq_sound ρ core _ _ ‹_› hs
  · split at h <;> contradiction

/-- Keep one instance for the entire cancellation phase. Local checks alone
    can lose constraints as earlier casts disappear. -/
structure CastContext where
  types : List (ValueId × Term)
  ext : ExtVars
  model : Thunk CanonicalResult

def CompositeDef.castContext (c : CompositeDef) (types : List (ValueId × Term)) : CastContext :=
  let ext := hostAllValExtVars c
  ⟨types, ext, Thunk.mk fun _ => canonicalize ext (c.instanceFormula types)⟩

def CastContext.check (ctx : CastContext) (σ : SSAMap) : Verdict :=
  if σ.all (fun (x, y) => ctx.ext.tVars.contains (valTVar x) && ctx.ext.tVars.contains (valTVar y)) then
    castRedirectVerdict ctx.model.get.formula.core σ
  else .unknown

theorem castContext_check_sound (c : CompositeDef) (types : List (ValueId × Term)) (σ : SSAMap)
    (ok : (c.castContext types).check σ = .accept) (ρ : Env)
    (hs : satCore ρ (c.instanceFormula types).core) : satCore ρ (SSA.equalities σ) := by
  unfold CastContext.check at ok
  split at ok
  · rename_i bound
    let ext := hostAllValExtVars c
    let φ := c.instanceFormula types
    let oracle : ExtOracle := fun _ _ _ _ => some true
    have hop : evalOpaques oracle ρ φ.opaques = some true := by
      induction φ.opaques with
      | nil => rfl
      | cons _ _ ih => simp [evalOpaques, OpaquePred.eval, oracle, ih]
    obtain ⟨ρ', agree, hs', _⟩ := ((canonicalize_extEquiv ext φ).1 oracle ρ).mp
      ⟨ρ, Env.agreeOnExt_refl ext ρ, hs, hop⟩
    have he := castRedirectVerdict_accept_sound _ σ ok ρ' hs'
    rw [satCore, SSA.equalities, List.forall_mem_map]
    rintro ⟨x,y⟩ mem
    have hb := List.all_eq_true.mp bound (x,y) mem
    simp only [Bool.and_eq_true, List.contains_iff_mem] at hb
    change ρ.tVal (valTVar x) = ρ.tVal (valTVar y)
    rw [agree.1 _ hb.1, agree.1 _ hb.2]
    exact he _ (List.mem_map.mpr ⟨(x,y), mem, rfl⟩)
  · contradiction

end Essence
