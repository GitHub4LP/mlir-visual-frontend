import Essence.Morphism.Legality

/-! Ordered SSA correspondence for structural conversions. -/

namespace Essence

/-- One entry per structural conversion occurrence, in target order. -/
abbrev ValueTransfers := List (ValueId × List ValueId)
abbrev CastRedirects := List (SSAMap × Verdict)

/-- Each step is simultaneous. Later steps can redirect an earlier provider. -/
def CastRedirects.resolve (steps : CastRedirects) (v : ValueId) : ValueId :=
  steps.foldl (fun x step => redirected step.1 x) v

theorem CastRedirects.resolve_append (a b : CastRedirects) (v : ValueId) :
    (a ++ b).resolve v = b.resolve (a.resolve v) := by
  simp [resolve]

/-- In a function signature the entry and first return name the ports.
    Other exits are linked positionally by returnBindings. -/
def CompositeDef.hasSignatureRow (c : CompositeDef) : Bool :=
  let b := c.boundary
  ((b.operands ++ b.results).all (·.2.length == 1)) &&
    (c.body.blocks.head?.map IRBlock.args == some (b.operands.flatMap Prod.snd)) &&
    (c.body.returnRows.head? == some (b.results.flatMap Prod.snd))

/-- Only first-class function signatures with one SSA value per port.
    Module tables and grouped composite interfaces use different bindings. -/
def ConversionTargetSpec.signaturePlan? (spec : ConversionTargetSpec) (c : CompositeDef) :
    Option BoundaryMorphism := do
  guard (spec.convertSignature && !spec.typeConversions.isEmpty &&
    !c.boundary.isSymbolTable && c.hasSignatureRow)
  let dom := inferHostValueDomains c
  return spec.typeConverter.induceBoundary
    ((c.boundary.operands.flatMap Prod.snd).map dom)
    ((c.boundary.results.flatMap Prod.snd).map dom)

/-- Read providers from the actual target slots linked to each source port. -/
def BoundaryMorphism.signatureRows (plan : BoundaryMorphism) (a b : CompositeBoundary) :=
  let τ := plan.toTau a b
  let rows (side : PortSide) (mask : List Bool) (xs ys : List (PortSlot × List ValueId)) :
      List (Bool × ValueId × List ValueId) :=
    (xs.flatMap Prod.snd).zipIdx.map fun (v, i) =>
      let values := (τ.targetIndices side i).flatMap fun j => (ys[j]?.map Prod.snd).getD []
      (mask[i]?.getD false, v, values)
  rows .input plan.operandCastMask a.operands b.operands ++
  rows .output plan.resultCastMask a.results b.results

/-- Signature changes precede additional exits and internal transfers.
    Unchanged positions must retain their original provider up to redirects. -/
def BoundaryMorphism.tracksSignature (plan : BoundaryMorphism) (a b : CompositeBoundary)
    (groups : ValueTransfers) (steps : CastRedirects) : Bool :=
  let rows := plan.signatureRows a b
  let changed := rows.filterMap fun (cast, v, vs) => if cast then some (v, vs) else none
  let actual := (groups.take changed.length).map fun (v, vs) => (v, vs.map steps.resolve)
  changed == actual && rows.all fun (cast, v, vs) => cast || vs == [steps.resolve v]

def signatureVerdict (spec : ConversionTargetSpec) (src tgt : CompositeDef)
    (groups : ValueTransfers) (steps : CastRedirects) : Option Verdict :=
  (spec.signaturePlan? src).map fun plan =>
    if tgt.hasSignatureRow && plan.tracksSignature src.boundary tgt.boundary groups steps then
      (plan.toTau src.boundary tgt.boundary).verdict
    else .reject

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
