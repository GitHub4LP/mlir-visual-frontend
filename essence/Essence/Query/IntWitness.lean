module

public import Essence.Query.Bounds
public import Essence.Query.Subsumption
import Essence.Term.SubstitutionLaws

/-! Check integer bindings against the joint source and target constraints. -/

public section

namespace Essence

/-- Apply a sequential list of `IntVar ↦ IntExpr` witness substitutions to a `TermConstraint`. -/
def substIMapTermC : List (VarId × IntExpr) → TermConstraint → TermConstraint
  | [], tc => tc
  | (v, e) :: rest, tc => substIMapTermC rest (tc.substI v e)

/-- Corresponding sequential witness environment update. -/
def applyIntWitnessEnv (ρ : Env) : List (VarId × IntExpr) → Env
  | [] => ρ
  | (v, e) :: rest =>
      let ρ' := applyIntWitnessEnv ρ rest
      ρ'.setI v (e.eval ρ'.iVal)

theorem applyIntWitnessEnv_tVal (ρ : Env) :
    ∀ σ, (applyIntWitnessEnv ρ σ).tVal = ρ.tVal
  | [] => rfl
  | (_, _) :: rest => by simp [applyIntWitnessEnv, Env.setI, applyIntWitnessEnv_tVal ρ rest]

theorem applyIntWitnessEnv_rVal (ρ : Env) :
    ∀ σ, (applyIntWitnessEnv ρ σ).rVal = ρ.rVal
  | [] => rfl
  | (_, _) :: rest => by simp [applyIntWitnessEnv, Env.setI, applyIntWitnessEnv_rVal ρ rest]

theorem satTermC_substIMapTermC (ρ : Env) (t : Term) :
    ∀ (σ : List (VarId × IntExpr)) (tc : TermConstraint),
      satTermC ρ t (substIMapTermC σ tc) ↔ satTermC (applyIntWitnessEnv ρ σ) t tc
  | [], tc => Iff.rfl
  | (v, e) :: rest, tc => by
      simp only [substIMapTermC, applyIntWitnessEnv]
      exact (satTermC_substIMapTermC ρ t rest (tc.substI v e)).trans
        (satTermC_substI v e (applyIntWitnessEnv ρ rest) tc t)

def tcCtorKey : TermConstraint → Option TermHead
  | .base d n | .eqConst (.ctor d n _) => some (.ctor d n)
  | .product k _ => some k
  | .listOf .. | .eqConst (.list _) => some .list
  | _ => none

private def proposeIntWitnessesTerms : List Term → List TermConstraint → List (VarId × IntExpr)
  | [], [] => []
  | .atom (.int k) :: ts, .intVal (.var vd) :: ps =>
      (vd, .const k) :: proposeIntWitnessesTerms ts ps
  | t :: ts, .product k ps₂ :: ps =>
      let here := match h : k.unpack t with
        | some xs =>
          have := TermHead.sizeOf_unpack h
          proposeIntWitnessesTerms xs ps₂
        | none => []
      here ++ proposeIntWitnessesTerms ts ps
  | .list es :: ts, .listOf _ (some (.var vd)) :: ps =>
      (vd, .const (Int.ofNat es.length)) :: proposeIntWitnessesTerms ts ps
  | _ :: ts, _ :: ps => proposeIntWitnessesTerms ts ps
  | _, _ => []
termination_by ts ps => sizeOf ts + sizeOf ps

mutual
/-- Heuristically propose candidate `(dIntVar, uIntExpr)` witnesses by structural alignment. -/
private def proposeIntWitnesses : TermConstraint → TermConstraint → List (VarId × IntExpr)
  | .intVal eu, .intVal (.var vd) => if eu == .var vd then [] else [(vd, eu)]
  | .eqConst (.atom (.int k)), .intVal (.var vd) => [(vd, .const k)]
  | .eqConst v, .product k ps => (k.unpack v).toList.flatMap (proposeIntWitnessesTerms · ps)
  | .listOf e₁ (some eu), .listOf e₂ (some (.var vd)) =>
      (if eu == .var vd then [] else [(vd, eu)]) ++ proposeIntWitnesses e₁ e₂
  | .listOf e₁ _, .listOf e₂ _ => proposeIntWitnesses e₁ e₂
  | .product k ps₁, .product l ps₂ =>
      if k == l then proposeIntWitnessesList ps₁ ps₂ else []
  -- Try positional witnesses first. A Cartesian product can bind a shared
  -- variable to the first conjunct of only one constructor alternative.
  | .allOf cs₁, .allOf cs₂ =>
      proposeIntWitnessesList cs₁ cs₂ ++ proposeIntWitnessesAllLeft cs₁ (.allOf cs₂)
  | .allOf cs₁, sup => proposeIntWitnessesAllLeft cs₁ sup
  | sub, .allOf cs₂ => proposeIntWitnessesAllRight sub cs₂
  | .anyOf cs₁, .anyOf cs₂ => proposeIntWitnessesAny cs₁ cs₂
  | sub, .anyOf cs₂ =>
      match tcCtorKey sub with
      | some k => proposeIntWitnessesFindCtor sub k cs₂
      | none => []
  | _, _ => []
termination_by c₁ c₂ => sizeOf c₁ + sizeOf c₂

private def proposeIntWitnessesList : List TermConstraint → List TermConstraint → List (VarId × IntExpr)
  | [], [] => []
  | a :: as, b :: bs => proposeIntWitnesses a b ++ proposeIntWitnessesList as bs
  | _, _ => []
termination_by as bs => sizeOf as + sizeOf bs

private def proposeIntWitnessesAllLeft : List TermConstraint → TermConstraint → List (VarId × IntExpr)
  | [], _ => []
  | c :: cs, sup => proposeIntWitnesses c sup ++ proposeIntWitnessesAllLeft cs sup
termination_by cs sup => sizeOf cs + sizeOf sup

private def proposeIntWitnessesAllRight (sub : TermConstraint) : List TermConstraint → List (VarId × IntExpr)
  | [] => []
  | c :: cs => proposeIntWitnesses sub c ++ proposeIntWitnessesAllRight sub cs
termination_by cs => sizeOf sub + sizeOf cs

private def proposeIntWitnessesFindCtor (c₁ : TermConstraint) (k : TermHead) :
    List TermConstraint → List (VarId × IntExpr)
  | [] => []
  | c₂ :: rest =>
      if tcCtorKey c₂ == some k then proposeIntWitnesses c₁ c₂
      else proposeIntWitnessesFindCtor c₁ k rest
termination_by cs₂ => sizeOf c₁ + sizeOf cs₂

private def proposeIntWitnessesAny : List TermConstraint → List TermConstraint → List (VarId × IntExpr)
  | [], _ => []
  | c₁ :: rest, cs₂ =>
      let here := match tcCtorKey c₁ with
        | some k => proposeIntWitnessesFindCtor c₁ k cs₂
        | none => []
      here ++ proposeIntWitnessesAny rest cs₂
termination_by cs₁ cs₂ => sizeOf cs₁ + sizeOf cs₂
end

private def WitnessValid (uEdges : List DiffEdge) (dCore : List Constraint) :
    List (VarId × IntExpr) → Prop
  | [] => True
  | (vd, eu) :: rest =>
      WitnessValid uEdges dCore rest ∧
      (∀ kv ∈ rest, kv.1 ≠ vd) ∧
      (∀ kv ∈ rest, ∀ w ∈ eu.vars, kv.1 ≠ w) ∧
      ∃ dB uB,
        isSimpleBoundedIntVar dCore vd = some dB ∧
        intBoundsContained uB dB = true ∧
        ((∃ k, eu = .const k ∧ uB = (some k, some k)) ∨
         (∃ vu, eu = .var vu ∧ vu ≠ zeroNode ∧ uB = lookupDiffVarBounds uEdges vu))

private def addCertifiedWitness (uEdges : List DiffEdge) (dCore : List Constraint)
    (acc : List (VarId × IntExpr)) (cand : VarId × IntExpr) : List (VarId × IntExpr) :=
  let (vd, eu) := cand
  if vd == zeroNode || acc.any (fun kv => kv.1 == vd) || acc.any (fun kv => eu.vars.contains kv.1) then
    acc
  else
    match isSimpleBoundedIntVar dCore vd with
    | none => acc
    | some dB =>
        match eu with
        | .const k =>
            if intBoundsContained (some k, some k) dB then (vd, .const k) :: acc else acc
        | .var vu =>
            if vu != zeroNode && intBoundsContained (lookupDiffVarBounds uEdges vu) dB then
              (vd, .var vu) :: acc
            else acc
        | _ => acc

private theorem addCertifiedWitness_valid (uEdges : List DiffEdge) (dCore : List Constraint)
    (acc : List (VarId × IntExpr)) (cand : VarId × IntExpr)
    (hacc : WitnessValid uEdges dCore acc) :
    WitnessValid uEdges dCore (addCertifiedWitness uEdges dCore acc cand) := by
  rcases cand with ⟨vd, eu⟩
  unfold addCertifiedWitness
  by_cases hskip : (vd == zeroNode || acc.any (fun kv => kv.1 == vd) ||
      acc.any (fun kv => eu.vars.contains kv.1)) = true
  · simp only [hskip, ↓reduceIte]; exact hacc
  · simp only [hskip, Bool.false_eq_true, ↓reduceIte]
    simp only [Bool.or_eq_true, not_or] at hskip
    have hnoDup : ∀ kv ∈ acc, kv.1 ≠ vd := by
      intro kv hkv heq
      apply hskip.1.2
      rw [List.any_eq_true]
      exact ⟨kv, hkv, _root_.beq_iff_eq.mpr heq⟩
    have hdisj : ∀ kv ∈ acc, ∀ w ∈ eu.vars, kv.1 ≠ w := by
      intro kv hkv w hw heq
      apply hskip.2
      rw [List.any_eq_true]
      exact ⟨kv, hkv, List.contains_iff_mem.mpr (heq ▸ hw)⟩
    cases hdb : isSimpleBoundedIntVar dCore vd with
    | none => exact hacc
    | some dB =>
        cases eu with
        | const k =>
            dsimp only
            split
            · rename_i hcont
              exact ⟨hacc, hnoDup, hdisj, dB, (some k, some k), hdb, hcont, Or.inl ⟨k, rfl, rfl⟩⟩
            · exact hacc
        | var vu =>
            dsimp only
            split
            · rename_i hok
              simp only [Bool.and_eq_true, bne_iff_ne] at hok
              exact ⟨hacc, hnoDup, hdisj, dB, lookupDiffVarBounds uEdges vu, hdb, hok.2,
                Or.inr ⟨vu, rfl, hok.1, rfl⟩⟩
            · exact hacc
        | add _ _ | sub _ _ | mul _ _ | floorDiv _ _ | ceilDiv _ _ | mod _ _ =>
            exact hacc

private def certifyIntWitness (uCore dCore : List Constraint) (candidates : List (VarId × IntExpr)) :=
  candidates.foldl (addCertifiedWitness (closeDiffEdges (extractDiffEdges uCore)) dCore) []

def buildCertifiedIntWitness (uCore dCore : List Constraint) (uDom dDom : TermConstraint) :
    List (VarId × IntExpr) :=
  certifyIntWitness uCore dCore (proposeIntWitnesses uDom dDom)

private theorem foldCertifiedWitnesses_valid (uCore dCore : List Constraint)
    (candidates : List (VarId × IntExpr)) :
    WitnessValid (closeDiffEdges (extractDiffEdges uCore)) dCore
      (candidates.foldl (addCertifiedWitness (closeDiffEdges (extractDiffEdges uCore)) dCore) []) := by
  suffices h : ∀ (raw acc : List (VarId × IntExpr)),
      WitnessValid (closeDiffEdges (extractDiffEdges uCore)) dCore acc →
      WitnessValid (closeDiffEdges (extractDiffEdges uCore)) dCore
        (raw.foldl (addCertifiedWitness (closeDiffEdges (extractDiffEdges uCore)) dCore) acc) by
    exact h candidates [] trivial
  intro raw
  induction raw with
  | nil => intro acc hacc; exact hacc
  | cons cand rest ih =>
      intro acc hacc
      simp only [List.foldl_cons]
      exact ih _ (addCertifiedWitness_valid _ _ acc cand hacc)

private theorem applyIntWitnessEnv_iVal_not_mem (ρ : Env) (w : VarId) :
    ∀ σ, (∀ kv ∈ σ, kv.1 ≠ w) → (applyIntWitnessEnv ρ σ).iVal w = ρ.iVal w
  | [], _ => rfl
  | (v, e) :: rest, hne => by
      have hv : v ≠ w := hne (v, e) (by simp)
      have hrest : ∀ kv ∈ rest, kv.1 ≠ w := fun kv hkv => hne kv (by simp [hkv])
      have hbeq : (w == v) = false := Bool.eq_false_iff.mpr (fun h => hv (_root_.beq_iff_eq.mp h).symm)
      simp only [applyIntWitnessEnv, Env.setI, hbeq]
      exact applyIntWitnessEnv_iVal_not_mem ρ w rest hrest

private theorem witnessValid_bounds_sound (uEdges : List DiffEdge) (dCore : List Constraint)
    (ρ : Env) (hes : ∀ e ∈ uEdges, diffEdgeHolds ρ e) :
    ∀ (σ : List (VarId × IntExpr)), WitnessValid uEdges dCore σ →
      ∀ v ∈ σ.map Prod.fst,
        ∃ dB, isSimpleBoundedIntVar dCore v = some dB ∧
          (∀ l, dB.1 = some l → l ≤ (applyIntWitnessEnv ρ σ).iVal v) ∧
          (∀ u, dB.2 = some u → (applyIntWitnessEnv ρ σ).iVal v ≤ u)
  | [], _, _, hmem => by cases hmem
  | (vd, eu) :: rest, hval, v, hmem => by
      rcases hval with ⟨hrestVal, hnoDup, hdisj, dB, uB, hdb, hcont, hu⟩
      simp only [List.map_cons, List.mem_cons] at hmem
      cases hmem with
      | inl hveq =>
          subst hveq
          refine ⟨dB, hdb, ?_⟩
          simp only [applyIntWitnessEnv, Env.setI, beq_self_eq_true, ↓reduceIte]
          rcases hu with ⟨k, rfl, rfl⟩ | ⟨vu, rfl, _, rfl⟩
          · simp only [IntExpr.eval]
            exact intBoundsContained_sound (some k, some k) dB k hcont
              (fun l hl => by cases hl; omega) (fun u hu' => by cases hu'; omega)
          · have hvuNot : ∀ kv ∈ rest, kv.1 ≠ vu := fun kv hkv => hdisj kv hkv vu (by simp [IntExpr.vars])
            have heval : (IntExpr.var vu).eval (applyIntWitnessEnv ρ rest).iVal = ρ.iVal vu := by
              simp only [IntExpr.eval]
              exact applyIntWitnessEnv_iVal_not_mem ρ vu rest hvuNot
            rw [heval]
            have hlb := lookupDiffVarBounds_sound ρ uEdges vu hes
            exact intBoundsContained_sound (lookupDiffVarBounds uEdges vu) dB (ρ.iVal vu) hcont
              hlb.1 hlb.2
      | inr hvRest =>
          obtain ⟨dBv, hdbv, hlo, hhi⟩ := witnessValid_bounds_sound uEdges dCore ρ hes rest hrestVal v hvRest
          have hne : v ≠ vd := by
            rw [List.mem_map] at hvRest
            obtain ⟨kv, hkv, rfl⟩ := hvRest
            exact hnoDup kv hkv
          have hbeq : (v == vd) = false := Bool.eq_false_iff.mpr (fun h => hne (_root_.beq_iff_eq.mp h))
          refine ⟨dBv, hdbv, ?_, ?_⟩
          · intro l hl
            simp only [applyIntWitnessEnv, Env.setI, hbeq]
            exact hlo l hl
          · intro u hu'
            simp only [applyIntWitnessEnv, Env.setI, hbeq]
            exact hhi u hu'

private theorem certified_bounds (uCore dCore : List Constraint) (candidates : List (VarId × IntExpr))
    (ρ : Env) (hu : satCore ρ uCore) :
    let σ := certifyIntWitness uCore dCore candidates
    ∀ v ∈ σ.map Prod.fst, ∀ c ∈ dCore, intRelMentionsSat (applyIntWitnessEnv ρ σ) v c := by
  intro σ v hv
  have hes := closeDiffEdges_sound ρ _ (extractDiffEdges_sound ρ uCore hu)
  have valid := foldCertifiedWitnesses_valid uCore dCore candidates
  obtain ⟨b, hb, hlo, hhi⟩ := witnessValid_bounds_sound _ dCore ρ hes σ valid v hv
  exact isSimpleBoundedIntVar_intRel_sound dCore v b hb _ hlo hhi

/-- Compute a certified existential `IntVar` witness substitution `σ` proving `uDom ⊆ dDom`. -/
def portDomainWitness (uCore dCore : List Constraint) (uDom dDom : TermConstraint) :
    Option (List (VarId × IntExpr)) :=
  if termCSubsumes uDom dDom then some []
  else
    let σ := buildCertifiedIntWitness uCore dCore uDom dDom
    if termCSubsumes uDom (substIMapTermC σ dDom) then some σ else none

/-- Certified port-domain refinement: checks syntactic `termCSubsumes` first, then
    existential `IntVar` witness subsumption (`substIMapTermC σ dDom`) so alpha-renamed
    internal ODS bitwidth/rank variables and concrete refinements pass soundly! -/
@[expose] def portDomainRefines (uCore dCore : List Constraint) (uDom dDom : TermConstraint) : Bool :=
  (portDomainWitness uCore dCore uDom dDom).isSome

/-- **Soundness of Certified Existential `IntVar` Witness Subsumption**:
    Whenever `portDomainWitness uCore dCore uDom dDom = some σ`, for EVERY model `ρ`
    of `uCore` and term `t` satisfying `uDom`, there exists a witness environment `ρ'`
    agreeing with `ρ` on ALL `tVal` and `rVal` such that:
    1. `satTermC ρ' t dDom`, AND
    2. EVERY `intRel` bound constraint in `dCore` mentioning ANY substituted witness
       variable `vd ∈ σ.map Prod.fst` is satisfied by `ρ'`! -/
theorem portDomainRefines_sound (uCore dCore : List Constraint) (uDom dDom : TermConstraint)
    (σ : List (VarId × IntExpr))
    (hw : portDomainWitness uCore dCore uDom dDom = some σ)
    (ρ : Env) (huCore : satCore ρ uCore) (t : Term) (ht : satTermC ρ t uDom) :
    ∃ ρ', ρ'.tVal = ρ.tVal ∧ ρ'.rVal = ρ.rVal ∧ satTermC ρ' t dDom ∧
      ∀ vd ∈ σ.map Prod.fst, ∀ c ∈ dCore, intRelMentionsSat ρ' vd c := by
  unfold portDomainWitness at hw
  split at hw
  · rename_i hsub
    cases hw
    exact ⟨ρ, rfl, rfl, termCSubsumes_sound ρ t uDom dDom hsub ht, fun _ hmem => by cases hmem⟩
  · dsimp only at hw
    split at hw
    · rename_i hsub
      cases hw
      let σ₀ := buildCertifiedIntWitness uCore dCore uDom dDom
      have hsatSub : satTermC ρ t (substIMapTermC σ₀ dDom) :=
        termCSubsumes_sound ρ t uDom (substIMapTermC σ₀ dDom) hsub ht
      exact ⟨applyIntWitnessEnv ρ σ₀, applyIntWitnessEnv_tVal ρ σ₀, applyIntWitnessEnv_rVal ρ σ₀,
        (satTermC_substIMapTermC ρ t σ₀ dDom).mp hsatSub,
        certified_bounds uCore dCore (proposeIntWitnesses uDom dDom) ρ huCore⟩
    · cases hw

/-- Integer witnesses, like term binders, must be chosen once across all ports.
    In particular, a shared width cannot be instantiated independently at two slots. -/
def portIntProposals (pairs : List (TermConstraint × TermConstraint)) :=
  pairs.flatMap fun (u, d) => if termCSubsumes u d then [] else proposeIntWitnesses u d

def jointIntWitness (uCore dCore : List Constraint)
    (pairs : List (TermConstraint × TermConstraint)) : List (VarId × IntExpr) :=
  certifyIntWitness uCore dCore (portIntProposals pairs)

theorem jointIntWitness_sound (uCore dCore : List Constraint)
    (pairs : List (TermConstraint × TermConstraint)) (ρ : Env) (hu : satCore ρ uCore) :
    let σ := jointIntWitness uCore dCore pairs
    ∀ v ∈ σ.map Prod.fst, ∀ c ∈ dCore, intRelMentionsSat (applyIntWitnessEnv ρ σ) v c :=
  certified_bounds _ _ (portIntProposals pairs) ρ hu

end Essence
