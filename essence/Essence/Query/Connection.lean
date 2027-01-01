import Essence.Unify.Feasibility
import Essence.Constraints.Widths

/-! Design-time connection of two independently scoped declarations. -/

namespace Essence

structure ConnectabilityReport where
  connectable  : Bool
  verdict      : Verdict := .accept
  mergedDomain : TermConstraint
  hasOpaques   : Bool
  witness? : Option BoundaryWitness := none
  environmentChecks : List (EnvironmentUse × Verdict) := []
  deriving Repr

/-- Element-level wiring. The two declarations have separate variable scopes,
    and the shared port (or the first element of a range) is explicit. -/
structure Connection where
  formula : Formula
  ext : ExtVars
  port : VarId

def connection? (src : OpSchema) (i : Nat) (dst : OpSchema) (j : Nat) : Option Connection := do
  let s ← src.results[i]?
  let d ← dst.operands[j]?
  let both := Formula.append (src.withWidths.formula.prefixVars "src") (dst.withWidths.formula.prefixVars "dst")
  let problem (v : VarId) (ts rs : List VarId) (links : List Constraint) : Connection :=
    ⟨Formula.append both ⟨links, []⟩, ⟨ts, [], rs⟩, v⟩
  let sr := nsVar "src" s.rangeVar
  let dr := nsVar "dst" d.rangeVar
  return match s.elemVar?, d.elemVar? with
  | some x, some y =>
    let a := nsVar "src" x
    let b := nsVar "dst" y
    problem a [a, b] [] [.termEq a b]
  | some x, none =>
    let a := nsVar "src" x
    problem a [a] [dr] [.rangeAt dr (.const 0) a]
  | none, some y =>
    let b := nsVar "dst" y
    problem b [b] [sr] [.rangeAt sr (.const 0) b]
  | none, none =>
    problem "$conn" ["$conn"] [sr, dr] [.rangeAt sr (.const 0) "$conn", .rangeAt dr (.const 0) "$conn"]

/-- The compatibility bit rules out proved conflicts. -/
def Connection.check (p : Connection) (rounds : Nat) (env : UseEnvironment)
    (uses : List EnvironmentUse) (symbolsPending : Bool) : ConnectabilityReport :=
  let c := canonicalize p.ext p.formula rounds
  let evidence := env.check uses
  let result := c.formula.assess p.ext c.unsat evidence symbolsPending
  { connectable := !c.unsat && evidence != .reject, verdict := result.verdict,
    witness? := result.witness?,
    mergedDomain := lookupPortDomain c.formula.core p.port, hasOpaques := !c.formula.opaques.isEmpty,
    environmentChecks := uses.map fun q => (q, q.resolve env) }

def checkPortConnectable (src : OpSchema) (i : Nat) (dst : OpSchema) (j : Nat)
    (rounds : Nat := 8) (env : UseEnvironment := {}) : ConnectabilityReport :=
  match connection? src i dst j with
  | some p => p.check rounds env (src.requirements ++ dst.requirements)
      (!src.mechanisms.symbol.symbolUses.isEmpty || !dst.mechanisms.symbol.symbolUses.isEmpty ||
        src.mechanisms.symbol.invocation?.isSome || dst.mechanisms.symbol.invocation?.isSome)
  | none => { connectable := false, verdict := .reject, mergedDomain := .any, hasOpaques := false }

theorem checkPortConnectable_verdict_reject_iff (src dst : OpSchema) (i j rounds : Nat)
    (env : UseEnvironment := {}) :
    (checkPortConnectable src i dst j rounds env).verdict = .reject ↔
    (checkPortConnectable src i dst j rounds env).connectable = false := by
  unfold checkPortConnectable
  split
  · simp only [Connection.check, Formula.assess_eq, Verdict.and_reject_iff, Formula.feasibility]
    grind
  · simp

theorem checkPortConnectable_verdict_accept_no_opaques (src dst : OpSchema) (i j rounds : Nat) (env : UseEnvironment := {})
    (h : (checkPortConnectable src i dst j rounds env).verdict = .accept) :
    (checkPortConnectable src i dst j rounds env).connectable = true ∧
    (checkPortConnectable src i dst j rounds env).hasOpaques = false := by
  unfold checkPortConnectable at *
  split at * <;> try contradiction
  simp only [Connection.check, Formula.assess_eq, Verdict.and_accept_iff, Formula.feasibility] at *
  obtain ⟨model, evidence, _⟩ := h
  split at model <;> try contradiction
  split at model <;> simp_all

theorem checkPortConnectable_witness {src dst : OpSchema} {i j rounds env w}
    (found : (checkPortConnectable src i dst j rounds env).witness? = some w) :
    ∃ p, connection? src i dst j = some p ∧ p.formula.Realizes p.ext w := by
  unfold checkPortConnectable at found
  split at found <;> try contradiction
  rename_i p hp
  exact ⟨p, hp, canonicalize_witness p.ext p.formula rounds (Formula.assess_witness found)⟩

theorem checkPortConnectable_accept_witness {src dst : OpSchema} {i j rounds env}
    (ok : (checkPortConnectable src i dst j rounds env).verdict = .accept) :
    ∃ w, (checkPortConnectable src i dst j rounds env).witness? = some w ∧ w.requests = [] := by
  unfold checkPortConnectable at *
  split at * <;> try contradiction
  exact (Formula.assess_accept ok).2.2

#print axioms checkPortConnectable_witness
#print axioms checkPortConnectable_accept_witness

/-- A positive answer supplies a common instance for the original two schemas
    and the requested wire, independently of the choice of opaque oracle. -/
theorem checkPortConnectable_accept_model (src dst : OpSchema) (i j rounds : Nat) (env : UseEnvironment := {})
    (h : (checkPortConnectable src i dst j rounds env).verdict = .accept) :
    ∃ p, connection? src i dst j = some p ∧ ∀ 𝒪, ∃ ρ, p.formula.Accepts 𝒪 ρ := by
  unfold checkPortConnectable at h
  cases hp : connection? src i dst j with
  | none => simp [hp] at h
  | some p =>
    simp only [hp, Connection.check, Formula.assess_eq, Verdict.and_accept_iff] at h
    exact ⟨p, rfl, canonicalize_modelVerdict_accept p.ext p.formula rounds h.1⟩

/-- Every requirement on either side was discharged by the same environment. -/
theorem checkPortConnectable_environment (src dst : OpSchema) (i j rounds : Nat) (env : UseEnvironment)
    (h : (checkPortConnectable src i dst j rounds env).verdict = .accept) :
    ∀ q ∈ src.requirements ++ dst.requirements, q.resolve env = .accept := by
  unfold checkPortConnectable at h
  split at h <;> try contradiction
  simp only [Connection.check, Formula.assess_eq, Verdict.and_accept_iff, UseEnvironment.check_accept_iff] at h
  exact h.2.1

/-- Once the site is consistent, rejection of single ports rules out a type witness. -/
theorem checkPortConnectable_unsat_sound (srcSchema dstSchema : OpSchema)
    (srcIdx dstIdx : Nat) (sSlot dSlot : PortSlot) (sv dv : VarId) (rounds : Nat)
    (hs : srcSchema.results[srcIdx]? = some sSlot)
    (hd : dstSchema.operands[dstIdx]? = some dSlot)
    (hsv : sSlot.elemVar? = some sv)
    (hdv : dSlot.elemVar? = some dv)
    (env : UseEnvironment)
    (site : env.check (srcSchema.requirements ++ dstSchema.requirements) ≠ .reject)
    (hno : (checkPortConnectable srcSchema srcIdx dstSchema dstIdx rounds env).connectable = false)
    (ρ : Env) :
    ¬ (satCore ρ (srcSchema.withWidths.formula.prefixVars "src").core ∧
       satCore ρ (dstSchema.withWidths.formula.prefixVars "dst").core ∧
       ρ.tVal (nsVar "src" sv) = ρ.tVal (nsVar "dst" dv)) := by
  simp [checkPortConnectable, connection?, Connection.check, hs, hd, hsv, hdv, site] at hno
  intro ⟨h1, h2, heq⟩
  let sVar := nsVar "src" sv
  let dVar := nsVar "dst" dv
  let combined := Formula.append (Formula.append (srcSchema.withWidths.formula.prefixVars "src")
                    (dstSchema.withWidths.formula.prefixVars "dst")) ⟨[.termEq sVar dVar], []⟩
  let ext : ExtVars := { tVars := [sVar, dVar], iVars := [], rVars := [] }
  have hsat : satCore ρ combined.core := by
    simp only [combined, Formula.append, satCore_append]
    refine ⟨⟨h1, h2⟩, ?_⟩
    simp only [satCore, List.mem_singleton, forall_eq, satConstraint]
    exact heq
  have hop : evalOpaques (fun _ _ _ _ => some true) ρ combined.opaques = some true := by
    induction combined.opaques with
    | nil => rfl
    | cons _ _ ih => simp [evalOpaques, OpaquePred.eval, ih]
  exact canonicalize_unsat_orig_no_accept ext combined rounds hno (fun _ _ _ _ => some true) ρ
    ⟨hsat, hop⟩

/-- Once the site is consistent, rejection of a single result and an operand range rules out a type witness. -/
theorem checkPortConnectable_single_to_range_unsat_sound (srcSchema dstSchema : OpSchema)
    (srcIdx dstIdx : Nat) (sSlot dSlot : PortSlot) (sv : VarId) (rounds : Nat)
    (hs : srcSchema.results[srcIdx]? = some sSlot)
    (hd : dstSchema.operands[dstIdx]? = some dSlot)
    (hsv : sSlot.elemVar? = some sv)
    (hdv : dSlot.elemVar? = none)
    (env : UseEnvironment)
    (site : env.check (srcSchema.requirements ++ dstSchema.requirements) ≠ .reject)
    (hno : (checkPortConnectable srcSchema srcIdx dstSchema dstIdx rounds env).connectable = false)
    (ρ : Env) :
    ¬ (satCore ρ (srcSchema.withWidths.formula.prefixVars "src").core ∧
       satCore ρ (dstSchema.withWidths.formula.prefixVars "dst").core ∧
       (ρ.rVal (nsVar "dst" dSlot.rangeVar))[0]? = some (ρ.tVal (nsVar "src" sv))) := by
  simp [checkPortConnectable, connection?, Connection.check, hs, hd, hsv, hdv, site] at hno
  intro ⟨h1, h2, hidx⟩
  let sVar := nsVar "src" sv
  let dR := nsVar "dst" dSlot.rangeVar
  let combined := Formula.append (Formula.append (srcSchema.withWidths.formula.prefixVars "src")
                    (dstSchema.withWidths.formula.prefixVars "dst")) ⟨[.rangeAt dR (.const 0) sVar], []⟩
  let ext : ExtVars := { tVars := [sVar], iVars := [], rVars := [dR] }
  have hsat : satCore ρ combined.core := by
    simp only [combined, Formula.append, satCore_append]
    refine ⟨⟨h1, h2⟩, ?_⟩
    simp only [satCore, List.mem_singleton, forall_eq, satConstraint, IntExpr.eval]
    exact ⟨by decide, hidx⟩
  have hop : evalOpaques (fun _ _ _ _ => some true) ρ combined.opaques = some true := by
    induction combined.opaques with
    | nil => rfl
    | cons _ _ ih => simp [evalOpaques, OpaquePred.eval, ih]
  exact canonicalize_unsat_orig_no_accept ext combined rounds hno (fun _ _ _ _ => some true) ρ
    ⟨hsat, hop⟩

#print axioms checkPortConnectable_unsat_sound
#print axioms checkPortConnectable_verdict_reject_iff
#print axioms checkPortConnectable_verdict_accept_no_opaques
#print axioms canonicalize_modelVerdict_accept
#print axioms checkPortConnectable_accept_model
#print axioms checkPortConnectable_environment
#print axioms checkPortConnectable_single_to_range_unsat_sound

end Essence
