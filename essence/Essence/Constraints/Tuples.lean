module

public import Essence.Term
import all Essence.Term

/-! Reconstruct a range only when the core specifies its length and every
    position. Private witnesses and comparisons use the same ordered tuple. -/

@[expose] public section

namespace Essence

def rangePosition (core : List Constraint) (r : VarId) (i : Nat) : Option VarId :=
  core.findSome? fun c => match c with
    | .rangeAt s (.const j) v => if r == s && j == i then some v else none
    | _ => none

/-- Limit enumeration by the input size, even for untrusted length literals. -/
def rangeTuples (core : List Constraint) : List (VarId × List VarId) :=
  let lengths := core.filterMap fun c => match c with
    | .rangeLenEq r (.const n) => some (r, n.toNat)
    | _ => none
  lengths.eraseDups.filterMap fun (r, n) => do
    guard (n ≤ core.length)
    let vs ← (List.range n).mapM (rangePosition core r)
    return (r, vs)

private theorem mapM_positions {f : Nat → Option VarId} {ns : List Nat} {vs : List VarId}
    (ok : ns.mapM f = some vs) :
    vs.length = ns.length ∧ ∀ i (h : i < ns.length) (k : i < vs.length), f ns[i] = some vs[i] := by
  induction ns generalizing vs with
  | nil => simp at ok; simp [← ok]
  | cons n ns ih =>
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at ok
    obtain ⟨v, _, vs, hvs, rfl⟩ := ok
    obtain ⟨len, h⟩ := ih hvs
    refine ⟨by simp [len], ?_⟩
    rintro (_ | i) hi hk
    · assumption
    · exact h i (by simpa using hi) (by simpa using hk)

theorem rangeTuples_sound {core : List Constraint} {ρ : Env} (hs : satCore ρ core)
    {r : VarId} {vs : List VarId} (h : (r, vs) ∈ rangeTuples core) :
    ρ.rVal r = vs.map ρ.tVal := by
  obtain ⟨⟨s,n⟩, len, ok⟩ := List.mem_filterMap.mp h
  simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at ok
  obtain ⟨_, _, _, found, rfl, rfl⟩ := ok
  obtain ⟨size, pos⟩ := mapM_positions found
  have count : (ρ.rVal s).length = n := by
    obtain ⟨c, hc, e⟩ := List.mem_filterMap.mp (List.mem_eraseDups.mp len)
    cases c <;> try contradiction
    rename_i _ k
    cases k <;> simp at e
    obtain ⟨rfl, rfl⟩ := e
    have eq := hs _ hc
    simp only [satConstraint, IntExpr.eval] at eq
    omega
  apply List.ext_getElem (by simp [size, count])
  intro i hi hj
  have p := pos i (by simpa [count] using hi) (by simpa using hj)
  rw [List.getElem_range] at p
  obtain ⟨l,c,t,eq,hit,_⟩ := List.findSome?_eq_some_iff.mp p
  have hc : c ∈ core := by simp [eq]
  cases c <;> try contradiction
  rename_i _ j _
  cases j <;> try contradiction
  dsimp only at hit
  split at hit <;> try contradiction
  rename_i h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨rfl, rfl⟩ := h
  cases hit
  have ok := hs _ hc
  simpa [satConstraint, IntExpr.eval, List.getElem?_eq_getElem hi] using ok.2

#print axioms rangeTuples_sound

end Essence
