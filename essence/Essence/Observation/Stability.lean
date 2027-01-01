import Essence.Observation.Summary

/-! Extending a binding environment preserves successful symbolic derivations. -/

namespace Essence.Observation

open FirstOrder

variable {L : Language} {r s : Resolver L}

def Preserves (r s : Resolver L) : Prop :=
  ∀ n f, r n = some f → s n = some f

/-- A caller only needs bindings for its actual occurrences. -/
def PreservesOn (r s : Resolver L) (ns : List IRNode) : Prop :=
  ∀ n ∈ ns, ∀ f, r n = some f → s n = some f

namespace PreservesOn

theorem run {A : Type} (apply : Wiring.Apply L A) (params : Bindings A)
    (outs : List ValueId) (nodes : List IRNode) (env : Wiring.Scope A) {out}
    (same : PreservesOn r s nodes) (ok : Wiring.run r apply params outs nodes env = some out) :
    Wiring.run s apply params outs nodes env = some out := by
  induction nodes generalizing env with
  | nil => exact ok
  | cons n ns ih =>
    simp only [Wiring.run, guard, Option.bind_eq_bind] at ok ⊢
    split at ok
    · rename_i hg
      rw [ite_eq_left hg]
      cases h : r n with
      | none => simp [h] at ok
      | some contract =>
        rw [same n (by simp) _ h]
        cases k : Wiring.read env n.operandVals.flatten <;> simp [h, k] at ok ⊢
        exact ih _ (fun m hm => same m (List.mem_cons_of_mem _ hm)) ok
    · contradiction

theorem bind (ps : Bindings (Reading Parameter)) (ns : List IRNode) (ins outs : List ValueId) {summary}
    (same : PreservesOn r s ns)
    (ok : Wiring.bind r ps ns ins outs = some summary) :
    Wiring.bind s ps ns ins outs = some summary := by
  simp only [Wiring.bind, guard, Option.bind_eq_bind] at ok ⊢
  split at ok
  · rename_i h
    rw [ite_eq_left h]
    simp only [Option.pure_def, Option.bind_some, Option.bind_eq_some_iff] at ok ⊢
    obtain ⟨x, hx, h⟩ := ok
    exact ⟨x, same.run _ _ _ _ _ hx, h⟩
  · contradiction

theorem derive (c : CompositeDef) (k : Nat) {summary}
    (same : PreservesOn r s (c.body.blocks.flatMap IRBlock.nodes))
    (ok : Summary.derive r c k = some summary) :
    Summary.derive s c k = some summary := by
  simp only [Summary.derive, Summary.elaborate, Summary.attach, guard, Option.bind_eq_bind] at ok ⊢
  split at ok <;> simp_all
  split at ok <;> simp_all
  split at ok
  · split at ok <;> simp_all
    obtain ⟨x, hx, he⟩ := Option.bind_eq_some_iff.mp ok
    exact Option.bind_eq_some_iff.mpr ⟨x, PreservesOn.bind _ _ _ _ (by simpa using same) hx, he⟩
  · contradiction

end PreservesOn

theorem Preserves.run (same : Preserves r s) {A : Type} (apply : Wiring.Apply L A) (params : Bindings A)
    (outs : List ValueId) (nodes : List IRNode) (env : Wiring.Scope A) {out}
    (ok : Wiring.run r apply params outs nodes env = some out) :
    Wiring.run s apply params outs nodes env = some out :=
  PreservesOn.run apply params outs nodes env (fun n _ => same n) ok

theorem Preserves.bind (same : Preserves r s) (ps : Bindings (Reading Parameter)) (ns : List IRNode) (ins outs : List ValueId) {summary}
    (ok : Wiring.bind r ps ns ins outs = some summary) :
    Wiring.bind s ps ns ins outs = some summary :=
  PreservesOn.bind ps ns ins outs (fun n _ => same n) ok

theorem Preserves.derive (same : Preserves r s) (c : CompositeDef) (k : Nat) {summary}
    (ok : Summary.derive r c k = some summary) :
    Summary.derive s c k = some summary :=
  PreservesOn.derive c k (fun n _ => same n) ok

/-- Even failure is invariant when every use sees the same contract. -/
theorem Summary.derive_congr (c : CompositeDef) (k : Nat)
    (agree : ∀ n ∈ c.body.blocks.flatMap IRBlock.nodes, r n = s n) :
    Summary.derive r c k = Summary.derive s c k := by
  apply Option.ext
  intro a
  constructor
  · exact PreservesOn.derive c k (fun n hn _ h => (agree n hn).symm.trans h)
  · exact PreservesOn.derive c k (fun n hn _ h => (agree n hn).trans h)

end Essence.Observation
