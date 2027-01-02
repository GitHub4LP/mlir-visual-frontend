module

public import Essence.Morphism.Nodes
public import Essence.Composition.Witness
public import Essence.Contract.Projection
public import Essence.Composition.Delegation
public import Essence.IR.Formula

/-! A return forwards values. Dropping it also requires a witness for its
    instantiated constraints and independent evidence about its effects. -/

public section

namespace Essence.Inline

abbrev Failure := Verdict × String

/-- Apply to each removed return and each inserted branch. Set union in the
    host can hide both a duplicate effect and a second unknown effect. -/
def checkTransfer (t : IRNode) : Except Failure Unit :=
  let atNode := s!"{t.schema.fullName} at {t.id}"
  if !t.schema.mechanisms.placement.isTerminator then
    .error (.reject, s!"expected terminator: {atNode}")
  else if !isNodeEffectivelyPure t then
    match effectiveEffectsNode t with
    | .known (_ :: _) => .error (.reject, s!"effectful control transfer: {atNode}")
    | _ => .error (.unknown, s!"unresolved control transfer purity: {atNode}")
  else if !t.regions.isEmpty || t.schema.mechanisms.symbol != {} ||
      !t.schema.dependencies.isEmpty || t.signatureDomains?.isSome || !t.discardableAttrs.isEmpty then
    .error (.unknown, s!"nonlocal control transfer: {atNode}")
  else .ok ()

variable {t : IRNode} {f : Formula} {e : ExtVars} {ρ : Env} {o : ExtOracle}

theorem checkTransfer_sound (h : checkTransfer t = .ok ()) :
    effectiveEffectsNode t = .known [] ∧ effectiveSpecNode t = .always ∧
    t.regions = [] ∧ t.schema.mechanisms.symbol = {} ∧ t.schema.dependencies = [] ∧ t.discardableAttrs = [] := by
  simp only [checkTransfer] at h
  split at h <;> try contradiction
  split at h
  · split at h <;> contradiction
  rename_i pureNode
  split at h <;> try contradiction
  rename_i localNode
  simp only [Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, not_or, Classical.not_not,
    Bool.not_eq_false, List.isEmpty_iff] at localNode pureNode
  obtain ⟨eff, spec⟩ := (isNodeEffectivelyPure_iff t).mp pureNode
  obtain ⟨⟨⟨⟨regs, sym⟩, deps⟩, _⟩, attrs⟩ := localNode
  exact ⟨eff, spec, regs, sym, deps, attrs⟩

variable {strict : Bool} {η : Env}

private def projected (vs : List VarId) (f : Formula) : BoundaryContract :=
  f.projectOn ⟨vs, [], []⟩

/-- Keep every actual operand fixed. All other exit variables must be private
    with respect to the retained constraints and public observations. -/
def checkExits (ts : List IRNode) (f : Formula) (e : ExtVars) : Verdict :=
  let vs := (ts.flatMap nodeAllOperands).map valTVar
  let g := nodesFormula ts
  let b : BoundaryContract := ⟨vs, [], g⟩
  if b.Hygienic f e.tVars e.rVars then (projected vs f).check (projected vs g) else .unknown

/-- Recover the removed verifier arguments without changing an observable
    or anything the retained formula reads. Both sides use the same oracle. -/
theorem checkExits_restore {ts : List IRNode} (ok : checkExits ts f e = .accept) (ints : e.iVars = [])
    (hf : Holds strict o ρ f) :
    ∃ σ, Env.agreeOnExt e ρ σ ∧ Env.agreeOnExt f.support ρ σ ∧ Holds strict o σ (nodesFormula ts) := by
  unfold checkExits at ok
  dsimp only at ok
  split at ok <;> try contradiction
  rename_i fresh
  let vs := (ts.flatMap nodeAllOperands).map valTVar
  let g := nodesFormula ts
  obtain ⟨ψ, a, src⟩ := hf.transport (canonicalize_extEquiv ⟨vs, [], []⟩ f)
  obtain ⟨η, same, step⟩ := BoundaryContract.check_accept (projected vs f) (projected vs g) ok ψ
  have b : ∀ v ∈ vs, ψ.tVal v = η.tVal v := List.map_inj_left.mp (congrArg Prod.fst same)
  have dst : Holds strict o η (projected vs g).formula := by
    cases strict
    · exact mt (step o).2 src
    · exact (step o).1 src
  obtain ⟨δ, c, holds⟩ := dst.transport (canonicalize_extEquiv ⟨vs, [], []⟩ g).symm
  obtain ⟨σ, ext, keep, take⟩ := fresh.join (δ := ρ) (σ := δ)
    (fun v hv => (a.1 v hv).trans ((b v hv).trans (c.1 v hv))) (by simp)
  exact ⟨σ, ⟨ext.1, by simp [ints], ext.2.2⟩, keep, (Holds.congr (g.congr_support o take)).mp holds⟩

/-- Check all exits together. No removed exit may justify another. -/
def dischargeExits (ts : List IRNode) (f : Formula) (e : ExtVars)
    (exports : PropertyLinks) : Except Failure Unit := do
  -- An inserted transfer may reuse the old identifier, never its ownership.
  if exports.any (fun link => link.2.any fun t => ts.any (·.id == t.1)) then
    throw (.unknown, "an exposed property belongs to a removed exit")
  match checkExits ts f e with
  | .accept => .ok ()
  | v =>
    let details := ts.map fun t =>
      let hook := String.join ((nodesFormula [t]).opaques.map fun p => s!" ({p.id})")
      s!"{t.schema.fullName} at {t.id}{hook}"
    .error (v, "exit constraints on " ++ String.intercalate ", " details)

theorem dischargeExits_ok {ts : List IRNode} {exports}
    (ok : dischargeExits ts f e exports = .ok ()) :
    checkExits ts f e = .accept ∧
    ∀ a id key, (a, some (id, key)) ∈ exports → ∀ n ∈ ts, n.id ≠ id := by
  simp only [dischargeExits, bind, Except.bind] at ok
  split at ok <;> try contradiction
  rename_i safe
  constructor
  · split at ok <;> first | assumption | contradiction
  · intro a id key h n hn eq
    exact safe (List.any_eq_true.mpr ⟨_, h, by simp [List.any_eq_true]; exact ⟨n, hn, eq⟩⟩)

#print axioms dischargeExits_ok

/-- A caller can supply evidence unavailable inside an isolated definition.
    All deferred exits must be justified without one another. -/
def dischargeIn (out : CompositeDef) (ts : List IRNode) :=
  if ts.isEmpty then .ok ()
  else dischargeExits ts (compositeInlinedFormula out) out.extVars out.boundary.properties

theorem dischargeIn_restore {out ts} (ok : dischargeIn out ts = .ok ())
    (h : Holds strict o ρ (compositeInlinedFormula out)) :
    ∃ η, Env.agreeOnExt out.extVars ρ η ∧
      Holds strict o η ((compositeInlinedFormula out).append (nodesFormula ts)) := by
  unfold dischargeIn at ok
  split at ok
  · rename_i empty
    rw [List.isEmpty_iff.mp empty]
    refine ⟨ρ, Env.agreeOnExt_refl _ _, Holds.append.mpr ⟨h, ?_⟩⟩
    cases strict <;> simp [Holds, nodesFormula, Formula.empty, Formula.Accepts, Formula.Rejects,
      satCore, evalOpaques]
  · obtain ⟨η, ext, keep, exits⟩ := checkExits_restore (dischargeExits_ok ok).1 rfl h
    exact ⟨η, ext, Holds.append.mpr
      ⟨(Holds.congr ((compositeInlinedFormula out).congr_support o keep)).mp h, exits⟩⟩

#print axioms dischargeIn_restore

def exitFrame (d : CompositeDef) (ns : List IRNode) := (nodesFormula ns).append d.bindingFormula

/-- Local and contextual discharge use exactly the same structural cut. -/
def cut (d : CompositeDef) (xs : List IRNode) (justify : IRNode → Except Failure Unit) :
    Except Failure (List IRNode) :=
  match xs.getLast? with
  | none => .ok xs
  | some t =>
    if !t.schema.mechanisms.placement.returnLike then .ok xs
    else if nodeAllOperands t != d.boundary.results.flatMap Prod.snd ||
        !t.successors.isEmpty || !(nodeAllResults t).isEmpty then
      .error (.reject, s!"return binding mismatch at {t.id}")
    else match checkTransfer t with
      | .error err => .error err
      | .ok () => match justify t with
        | .error err => .error err
        | .ok () => .ok xs.dropLast

def localExit (d : CompositeDef) (xs : List IRNode) (t : IRNode) :=
  dischargeExits [t] (exitFrame d xs.dropLast) d.extVars d.boundary.properties

def trim (d : CompositeDef) (xs : List IRNode) := cut d xs (localExit d xs)

theorem trim_sound {d : CompositeDef} {xs ns : List IRNode} (ok : trim d xs = .ok ns) :
    xs = ns ∨ ∃ t, xs = ns ++ [t] ∧ nodeAllOperands t = d.boundary.results.flatMap Prod.snd ∧
      checkTransfer t = .ok () ∧ checkExits [t] (exitFrame d ns) d.extVars = .accept := by
  unfold trim cut at ok
  split at ok
  · exact .inl (Except.ok.inj ok)
  rename_i t last
  split at ok
  · exact .inl (Except.ok.inj ok)
  split at ok <;> try contradiction
  rename_i shape
  simp only [Bool.or_eq_true, bne_iff_ne, not_or, Classical.not_not] at shape
  split at ok <;> try contradiction
  rename_i good
  split at ok <;> try contradiction
  rename_i hg
  cases ok
  obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.mp last
  exact .inr ⟨t, by simp, shape.1.1, good, (dischargeExits_ok hg).1⟩

/-- Partition on the actual terminator, including empty returns. -/
def partitionBlock (ns : List IRNode) : List IRNode × List IRNode :=
  match ns.getLast? with
  | some t => if t.schema.mechanisms.placement.returnLike && t.successors.isEmpty then
      (ns.dropLast, [t]) else (ns, [])
  | none => (ns, [])

def retainedNodes (bs : List IRBlock) := bs.flatMap fun b => (partitionBlock b.nodes).1

def partitionExits (bs : List IRBlock) : Formula × List IRNode :=
  (nodesFormula (retainedNodes bs), bs.flatMap fun b => (partitionBlock b.nodes).2)

/-- The physical continuation contributes a requirement of its own.
    It can justify removal of an exit check, never its own insertion. -/
def joinRequirements (d : CompositeDef) : Formula :=
  ⟨d.boundary.resultValues.map permitsTransfer, []⟩

theorem joinRequirements_iff (d : CompositeDef) (strict o ρ) :
    Holds strict o ρ (joinRequirements d) ↔
      Transferable (d.boundary.resultValues.map (ρ.tVal ∘ valTVar)) := by
  rw [← permitsTransfer_iff]
  cases strict <;> simp [Holds, Formula.Accepts, Formula.Rejects, joinRequirements, evalOpaques]

def cfgFrame (d : CompositeDef) (retained : Formula) :=
  ((retained.append d.body.forwardingFormula).append d.bindingFormula).append (joinRequirements d)

/-- A continuation observes the types returned at every exit, even when the
    definition's boundary uses just one representative tuple. -/
def exitVars (d : CompositeDef) (ts : List IRNode) : ExtVars :=
  { d.extVars with tVars := d.extVars.tVars ++ (ts.flatMap nodeAllOperands).map valTVar }

def canJoin (d : CompositeDef) :=
  let vs := d.boundary.resultValues.map valTVar
  let core := (projected vs (compositeInlinedFormula d)).formula.core
  vs.all fun v => termCSubsumes (lookupPortDomain core v) forwardableType

theorem canJoin_sound {d : CompositeDef} (ok : canJoin d)
    (ρ : Env) (sat : satCore ρ (compositeInlinedFormula d).core) :
    Transferable (d.boundary.resultValues.map (ρ.tVal ∘ valTVar)) := by
  let vs := d.boundary.resultValues.map valTVar
  obtain ⟨η, keep, model⟩ := canonicalize_model ⟨vs, [], []⟩ _ 8 sat
  rw [← permitsTransfer_iff]
  simp only [satCore, List.forall_mem_map, permitsTransfer, satConstraint]
  intro v mem
  have hit : valTVar v ∈ vs := List.mem_map_of_mem mem
  rw [keep.1 _ hit]
  rw [forwardable_iff, ← forwardable_iff η]
  exact termCSubsumes_sound η _ _ _ (List.all_eq_true.mp ok _ hit) (lookupPortDomain_sound η _ _ model)

def dischargeCFGExits (d : CompositeDef) : Except Failure Unit :=
  let (retained, ts) := partitionExits d.body.blocks
  if canJoin d then dischargeExits ts (cfgFrame d retained) (exitVars d ts) d.boundary.properties
  else .error (.unknown, s!"{d.name} needs evidence that its results can be forwarded")

theorem dischargeCFGExits_join {d} (ok : dischargeCFGExits d = .ok ()) : canJoin d := by
  cases h : canJoin d <;> simp [dischargeCFGExits, h] at ok ⊢

#print axioms canJoin_sound

theorem Holds.partition (bs : List IRBlock) :
    Holds strict o ρ (blocksFormula bs) ↔ Holds strict o ρ (partitionExits bs).1 ∧
      Holds strict o ρ (nodesFormula (partitionExits bs).2) := by
  have one (ns : List IRNode) : Holds strict o ρ (nodesFormula ns) ↔
      Holds strict o ρ (nodesFormula (partitionBlock ns).1) ∧
      Holds strict o ρ (nodesFormula (partitionBlock ns).2) := by
    have empty : Holds strict o ρ (nodesFormula []) := by
      cases strict <;> simp [Holds, nodesFormula, Formula.Accepts, Formula.Rejects, Formula.empty, satCore, evalOpaques]
    unfold partitionBlock
    split
    · rename_i t last
      split
      · obtain ⟨xs, rfl⟩ := List.getLast?_eq_some_iff.mp last
        simp [BlockContext.nodes_append, Holds.append]
      · simp [empty]
    · simp [empty]
  induction bs with
  | nil => simp [partitionExits, retainedNodes, blocksFormula, nodesFormula]
  | cons b bs ih =>
    cases b with | mk id args ns =>
    simp only [partitionExits, retainedNodes, List.flatMap_cons, BlockContext.nodes_append,
      blocksFormula, Holds.append] at ih ⊢
    exact (and_congr (one ns) ih).trans and_and_and_comm

theorem agree {e : ExtVars} {a b c : Env} (ab : Env.agreeOnExt e a b) (bc : Env.agreeOnExt e b c) :
    Env.agreeOnExt e a c := ⟨fun v h => (ab.1 v h).trans (bc.1 v h),
      fun v h => (ab.2.1 v h).trans (bc.2.1 v h), fun v h => (ab.2.2 v h).trans (bc.2.2 v h)⟩

/-- A joint witness can recover transfers removed from a definition or
    introduced in a caller. The frame must account for every other constraint. -/
theorem checkExits_equiv {ts : List IRNode} {whole frame : Formula}
    (checked : checkExits ts frame e = .accept) (ints : e.iVars = [])
    (split : ∀ strict o ρ, Holds strict o ρ whole ↔
      Holds strict o ρ frame ∧ Holds strict o ρ (nodesFormula ts)) :
    Formula.ExtEquiv e whole frame := by
  have both (strict : Bool) (o : ExtOracle) (ρ : Env) :
      (∃ η, Env.agreeOnExt e ρ η ∧ Holds strict o η whole) ↔
      ∃ η, Env.agreeOnExt e ρ η ∧ Holds strict o η frame := by
    constructor
    · rintro ⟨η, ext, w⟩
      exact ⟨η, ext, ((split ..).mp w).1⟩
    · rintro ⟨η, ext, w⟩
      obtain ⟨σ, same, keep, exits⟩ := checkExits_restore checked ints w
      exact ⟨σ, agree ext same, (split ..).mpr ⟨(Holds.congr (frame.congr_support o keep)).mp w, exits⟩⟩
  refine ⟨both true, fun o ρ => ?_⟩
  classical
  apply Decidable.not_iff_not.mp
  simpa [Holds, Formula.AllReject, Classical.not_forall, not_imp] using both false o ρ

/-- The original forwarding equalities stay in the frame. The joint exit
    witness is obtained using only retained evidence under the same oracle. -/
theorem cfgExits_equiv (d : CompositeDef) (ok : dischargeCFGExits d = .ok ()) :
    let (retained, ts) := partitionExits d.body.blocks
    Formula.ExtEquiv (exitVars d ts) (compositeInlinedFormula d) (cfgFrame d retained) := by
  let ts := (partitionExits d.body.blocks).2
  let frame := cfgFrame d (partitionExits d.body.blocks).1
  have joinable := dischargeCFGExits_join ok
  simp only [dischargeCFGExits, joinable, ↓reduceIte] at ok
  have checked : checkExits ts frame (exitVars d ts) = .accept := (dischargeExits_ok ok).1
  apply checkExits_equiv checked rfl
  intro strict o ρ
  constructor
  · intro full
    have join := (joinRequirements_iff d strict o ρ).mpr (canJoin_sound joinable ρ full.core)
    simp only [compositeInlinedFormula, regionFormula, frame, cfgFrame, Holds.append, Holds.partition, ts] at full ⊢
    grind
  · simp only [compositeInlinedFormula, regionFormula, frame, cfgFrame, Holds.append, Holds.partition, ts]
    grind

end Essence.Inline
