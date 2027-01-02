module

public import Essence.Observation.Summary

/-! Extending a binding environment preserves successful symbolic derivations. -/

@[expose] public section

namespace Essence.Observation

open FirstOrder

variable {L : Language} {r s : Resolver L}

def Preserves (r s : Resolver L) : Prop :=
  ∀ n f, r n = some f → s n = some f

/-- A caller only needs bindings for its actual occurrences. -/
def PreservesOn (r s : Resolver L) (ns : List IRNode) : Prop :=
  ∀ n ∈ ns, ∀ f, r n = some f → s n = some f

namespace PreservesOn

theorem run {A : Type} (op : Algebra L A) (ps : Bindings (Reading A))
    (ns : List IRNode) (ins : List ValueId) (xs : Fin ins.length → A)
    (agree : ∀ n ∈ ns, r n = s n) :
    Wiring.run r op ps ns ins xs = Wiring.run s op ps ns ins xs := by
  have same : Wiring.step (Wiring.locate (Wiring.results ns)) r op ps =
      Wiring.step (Wiring.locate (Wiring.results ns)) s op ps := by
    funext v read
    unfold Wiring.step
    cases h : Wiring.locate (Wiring.results ns) v with
    | none => rfl
    | some p => dsimp only; rw [agree _ (Wiring.owner h).1]
  have deps : Wiring.reads (Wiring.locate (Wiring.results ns)) r =
      Wiring.reads (Wiring.locate (Wiring.results ns)) s := by
    funext v
    unfold Wiring.reads
    cases h : Wiring.locate (Wiring.results ns) v with
    | none => rfl
    | some p => dsimp only; rw [agree _ (Wiring.owner h).1]
  simp only [Wiring.run, Wiring.feedback, same, deps]

theorem bind (ps : Bindings (Reading Parameter)) (ns : List IRNode) (ins outs : List ValueId) {summary}
    (same : PreservesOn r s ns)
    (ok : Wiring.bind r ps ns ins outs = some summary) :
    Wiring.bind s ps ns ins outs = some summary := by
  unfold Wiring.bind at ok ⊢
  split at ok <;> try contradiction
  rename_i valid
  have agree : ∀ n ∈ ns, r n = s n := by
    intro n hn
    obtain ⟨f, hf⟩ := Option.isSome_iff_exists.mp (valid.2.2 n hn).1
    exact hf.trans (same n hn f hf).symm
  have next : Wiring.Valid s ns ins outs :=
    ⟨valid.1, valid.2.1, fun n hn => by rw [← agree n hn]; exact valid.2.2 n hn⟩
  rw [ite_eq_left next, ← run _ _ ns ins _ agree]
  exact ok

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
