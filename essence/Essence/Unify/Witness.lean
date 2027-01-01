import Essence.Unify.Canonical

/-! Executable model witnesses shared by queries and concrete rewrites. -/

namespace Essence

def mergeLower (a b : Option Int) : Option Int :=
  match a, b with
  | none, x => x
  | x, none => x
  | some x, some y => some (max x y)

def mergeUpper (a b : Option Int) : Option Int :=
  match a, b with
  | none, x => x
  | x, none => x
  | some x, some y => some (min x y)

/-- Extract sound lower/upper constant bounds for `v` from closed difference edges. -/
def lookupDiffVarBounds (edges : List DiffEdge) (v : VarId) : Option Int × Option Int :=
  if v == zeroNode then (none, none)
  else
    edges.foldl (fun (lo?, hi?) (a, b, w) =>
      if a == zeroNode && b == v then (mergeLower lo? (some (-w)), hi?)
      else if a == v && b == zeroNode then (lo?, mergeUpper hi? (some w))
      else (lo?, hi?)) (none, none)

namespace Concrete

private def listDec (ρ : Env) (c : TermConstraint) (sub : ∀ t, Decidable (satTermC ρ t c)) :
    (ts : List Term) → Decidable (satTermCListOf ρ ts c)
  | [] => by simp only [satTermCListOf]; infer_instance
  | t :: ts => by
    letI := sub t
    letI := listDec ρ c sub ts
    simp only [satTermCListOf]; infer_instance

mutual
private def term (ρ : Env) (t : Term) : (c : TermConstraint) → Decidable (satTermC ρ t c)
  | .any => by simp only [satTermC]; infer_instance
  | .eqConst _ | .intVal _ | .test _ => by simp only [satTermC]; infer_instance
  | .base d n => by
    cases t <;> simp [satTermC] <;> infer_instance
  | .product k ps => by
    rw [satTermC]
    cases k.unpack t with
    | none => exact isFalse id
    | some ts => exact params ρ ts ps
  | .var _ inner => by
    letI := term ρ t inner
    simp only [satTermC]; infer_instance
  | .listOf e len => by
    cases t with
    | list ts =>
      letI := listDec ρ e (fun x => term ρ x e) ts
      cases len <;> simp only [satTermC] <;> infer_instance
    | _ => simp only [satTermC]; infer_instance
  | .allOf cs => by simp only [satTermC]; exact all ρ t cs
  | .anyOf cs => by simp only [satTermC]; exact any ρ t cs

private def params (ρ : Env) : (ts : List Term) → (cs : List TermConstraint) →
    Decidable (satTermCParams ρ ts cs)
  | t :: ts, c :: cs => by
    letI := term ρ t c
    letI := params ρ ts cs
    simp only [satTermCParams]; infer_instance
  | [], [] | _ :: _, [] | [], _ :: _ => by simp only [satTermCParams]; infer_instance

private def all (ρ : Env) (t : Term) : (cs : List TermConstraint) → Decidable (satTermCAll ρ t cs)
  | [] => by simp only [satTermCAll]; infer_instance
  | c :: cs => by
    letI := term ρ t c
    letI := all ρ t cs
    simp only [satTermCAll]; infer_instance

private def any (ρ : Env) (t : Term) : (cs : List TermConstraint) → Decidable (satTermCAny ρ t cs)
  | [] => by simp only [satTermCAny]; infer_instance
  | c :: cs => by
    letI := term ρ t c
    letI := any ρ t cs
    simp only [satTermCAny]; infer_instance
end

private def rangeHolds (ρ : Env) (ts : List Term) : RangeConstraint → Bool
  | .anyRange => true
  | .single c => match ts with
    | [t] => @decide _ (term ρ t c)
    | _ => false
  | .rangeOf c => @decide _ (listDec ρ c (fun t => term ρ t c) ts)
  | .rangeLen c n => rangeHolds ρ ts c && ts.length == n.eval ρ.iVal
  | .rangeVar r c => ρ.rVal r == ts && rangeHolds ρ ts c
  | .concat _ => false  -- No witness for a partition was proposed.

private theorem rangeHolds_sound (ρ : Env) (ts : List Term) (c : RangeConstraint)
    (h : rangeHolds ρ ts c = true) : satRangeC ρ ts c := by
  cases c with
  | anyRange => trivial
  | single c =>
    simp only [rangeHolds] at h
    split at h <;> try contradiction
    simp at h
    exact ⟨_, rfl, h⟩
  | rangeOf c => simpa [rangeHolds, satRangeC] using h
  | rangeLen c n | rangeVar r c =>
    simp only [rangeHolds, Bool.and_eq_true, _root_.beq_iff_eq, satRangeC] at h ⊢
    first
    | exact ⟨rangeHolds_sound _ _ _ h.1, h.2⟩
    | exact ⟨h.1, rangeHolds_sound _ _ _ h.2⟩
  | concat _ => contradiction

private def holds (ρ : Env) : Constraint → Bool
  | .termSat v c => @decide _ (term ρ (ρ.tVal v) c)
  | .termEq a b => ρ.tVal a == ρ.tVal b
  | .relate p xs => p.checkGroups (xs.map (BindingRef.values ρ.tVal ρ.rVal))
  | .intRel cmp a b => cmp.evalBool (a.eval ρ.iVal) (b.eval ρ.iVal)
  | .rangeLenEq r l => (ρ.rVal r).length == l.eval ρ.iVal
  | .rangeAt r i v => decide (0 ≤ i.eval ρ.iVal) && (ρ.rVal r)[(i.eval ρ.iVal).toNat]? == some (ρ.tVal v)
  | .rangeEq a b => ρ.rVal a == ρ.rVal b
  | .dimSum r a x => sumAxisDims (ρ.rVal r) (a.eval ρ.iVal) == some (x.eval ρ.iVal)
  | .rangeSat r c => rangeHolds ρ (ρ.rVal r) c

private theorem holds_sound (ρ : Env) (c : Constraint) (h : holds ρ c = true) : satConstraint ρ c := by
  cases c <;> simp [holds, satConstraint, IntCmp.evalBool_iff] at h ⊢ <;> first | exact h | exact rangeHolds_sound _ _ _ h

/-- Search may be incomplete. Every proposal is checked against the full
    conjunction, including relations across ports and repeated range uses. -/
inductive Choice where
  | seed (term : Term)
  | first
  | nextInt
  | nextBranch
  | ascending
  | descending
  deriving BEq

/-- A trial value is never an inferred type. Prefer a complete MLIR type
    for unconstrained cells and keep the original term search available. -/
def choices : List Choice := [.seed .indexTy, .first, .nextInt, .nextBranch, .ascending, .descending]

private def Choice.defaultTerm : Choice → Term
  | .seed t => t
  | _ => .unitAttr

/-- Bound speculative materialization independently of the number of
    clauses. Already supplied elements do not consume this allowance. -/
private def maxExtraCells : Nat := 256

private def inhabit (pick : Choice) (iv : VarId → Int) : TermConstraint → Term
  | .eqConst t => t
  | .intVal e => .atom (.int (e.eval iv))
  | .base d n => .ctor d n []
  | .product k ps => k.pack (ps.map (inhabit pick iv))
  | .anyOf (c :: d :: _) => if pick == .nextBranch then inhabit pick iv d else inhabit pick iv c
  | .allOf (c :: _) | .anyOf [c] | .var _ c => inhabit pick iv c
  | .listOf _ _ => .list []
  | _ => pick.defaultTerm

private def propose (pick : Choice) (pins core : List Constraint) : Env :=
  let known := pins ++ core.flatMap (propTermEqOne pins) ++ core
  let facts := core.flatMap fun c => match c with
    | .termSat v tc =>
        match meetTermC (lookupPortDomain known v) tc with
        | some m => implicationsOfTermC m
        | none => []
    | _ => []
  let edges := closeDiffEdges (extractDiffEdges (facts ++ core))
  -- Equal lower bounds alone miss models where variable order matters.
  let order := (core.flatMap Constraint.iVars).eraseDups
  let iv := fun v =>
    let (lo, hi) := lookupDiffVarBounds edges v
    let start := lo.getD (hi.getD 0)
    let offset : Nat := match pick with
      | .nextInt => 1
      | .ascending => order.idxOf v
      | .descending => order.reverse.idxOf v
      | _ => 0
    let proposed := start + offset
    if hi.any (· < proposed) then start else proposed
  let domains := known ++ facts ++ core.flatMap (propTermEqOne core)
  let tv := fun v => inhabit pick iv (lookupPortDomain domains v)
  let rv := fun r =>
    let entries := core.filterMap fun c => match c with
      | .rangeAt s i v => if s == r then some (i.eval iv, v) else none
      | _ => none
    let len := match rangeLength? core r with
      | some expr => (expr.eval iv).toNat
      | none => entries.foldl (fun n p => max n (p.1 + 1).toNat) 0
    let fill := core.findSome? fun c => match c with
      | .rangeSat s (.rangeOf tc) | .rangeSat s (.single tc) =>
        if s == r then some (((collectTopVars tc).head?.map tv).getD (inhabit pick iv tc)) else none
      | _ => none
    -- Do not allocate from an unbounded numeric literal. The full check
    -- below rejects a truncated proposal and leaves the search inconclusive.
    (List.range (min len (entries.length + maxExtraCells))).map fun (i : Nat) =>
      ((entries.lookup (i : Int)).map tv).getD (fill.getD pick.defaultTerm)
  { tVal := tv, iVal := iv, rVal := rv }

def model? (pick : Choice) (core : List Constraint) (pins : List Constraint := []) : Option Env :=
  let ρ := propose pick pins core
  if (pins ++ core).all (holds ρ) then some ρ else none

theorem model_sound (pick : Choice) (core pins : List Constraint) (ρ : Env) (h : model? pick core pins = some ρ) :
    satCore ρ pins ∧ satCore ρ core := by
  unfold model? at h
  dsimp only at h
  split at h
  · rename_i ok
    cases h
    exact (satCore_append _ _ _).mp fun c hc => holds_sound _ c (List.all_eq_true.mp ok c hc)
  · contradiction

def findModel? (pins core : List Constraint) := choices.findSome? (fun pick => model? pick core pins)

theorem findModel_sound {pins core : List Constraint} {ρ : Env}
    (h : findModel? pins core = some ρ) : satCore ρ pins ∧ satCore ρ core := by
  obtain ⟨pick, _, check⟩ := List.exists_of_findSome?_eq_some h
  exact model_sound pick core pins ρ check

def hasModel (pins core : List Constraint) : Bool := (findModel? pins core).isSome

theorem hasModel_sound (pins core : List Constraint) (h : hasModel pins core = true) :
    ∃ ρ, satCore ρ pins ∧ satCore ρ core := by
  obtain ⟨ρ, hρ⟩ := Option.isSome_iff_exists.mp h
  exact ⟨ρ, findModel_sound hρ⟩

#print axioms findModel_sound

end Concrete
end Essence
