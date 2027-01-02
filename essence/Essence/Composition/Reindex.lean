module

public import Essence.Composition.Bindings
public import Essence.Constraints.Names
public import Essence.IR.Names

/-! The same boundary relation in different variable coordinates. -/

@[expose] public section

namespace Essence

def ExtVars.mapVars (e : ExtVars) (p : VarId → VarId) : ExtVars :=
  ⟨e.tVars.map p, e.iVars.map p, e.rVars.map p⟩

@[simp] theorem ExtVars.map_id (e : ExtVars) : e.mapVars id = e := by simp [mapVars]

theorem ExtVars.fix {e : ExtVars} {p : VarId → VarId} (fixed : ∀ v ∈ e.names, p v = v) :
    e.mapVars p = e := by
  apply Eq.trans _ e.map_id
  simp only [mapVars, ExtVars.mk.injEq, List.map_inj_left]
  refine ⟨?_, ?_, ?_⟩ <;> intro v hv <;> exact fixed v (by simp [names, hv])

theorem Env.agree_map {ρ σ : Env} {e : ExtVars} {p : VarId → VarId} :
    agreeOnExt (e.mapVars p) ρ σ ↔ agreeOnExt e (ρ.pull p) (σ.pull p) := by
  simp [ExtVars.mapVars, agreeOnExt, agreeOn, pull]

namespace Formula

def ApartFrom (f : Formula) (e : ExtVars) (p : String) (frame : Formula) (pub : ExtVars) :=
  (f.prefixVars p).Separated (e.mapVars (nsVar p)) frame pub

instance (f e p frame pub) : Decidable (ApartFrom f e p frame pub) := by
  unfold ApartFrom
  infer_instance

/-- A caller supplies an assignment in the published coordinates. Private
    witnesses belong to each side independently, under the same oracle. -/
def Presents (body view : Formula) (e : ExtVars) (p : VarId → VarId) : Prop :=
  ∀ o ρ, (view.ExistsAccepts (e.mapVars p) o ρ ↔ body.ExistsAccepts e o (ρ.pull p)) ∧
         (view.AllReject (e.mapVars p) o ρ ↔ body.AllReject e o (ρ.pull p))

variable {a b : Formula} {e : ExtVars} {p : VarId → VarId}

theorem presents_id : a.Presents b e id ↔ ExtEquiv e a b := by
  simp only [Presents, ExtVars.map_id, ExtEquiv, show ∀ ρ : Env, ρ.pull id = ρ from fun _ => rfl]
  exact ⟨fun h => ⟨fun o ρ => (h o ρ).1.symm, fun o ρ => (h o ρ).2.symm⟩,
    fun h o ρ => ⟨(h.1 o ρ).symm, (h.2 o ρ).symm⟩⟩

theorem Presents.fixed (h : a.Presents b e p) (fixed : ∀ v ∈ e.names, p v = v) :
    a.Presents b e id := by
  intro o ρ
  have agree : Env.agreeOnExt e (ρ.pull p) (ρ.pull id) := by
    refine ⟨?_, ?_, ?_⟩ <;> intro v hv <;>
      simp [Env.pull, fixed v (by simp [ExtVars.names, hv])]
  have same (σ) : Env.agreeOnExt e (ρ.pull p) σ ↔ Env.agreeOnExt e (ρ.pull id) σ := by
    rw [← ExtVars.read_eq, ← ExtVars.read_eq, ExtVars.read_eq.mpr agree]
  simpa only [ExtVars.fix fixed, ExtVars.map_id, ExistsAccepts, AllReject, same] using h o ρ

/-- A left inverse is needed only on actual reads and public observations.
    Every assignment of the view pulls back directly. -/
theorem ExtEquiv.reindex (h : ExtEquiv e a b) (q : VarId → VarId)
    (inv : ∀ v ∈ b.support.names ++ e.names, q (p v) = v) :
    a.Presents (b.mapVars p) e p := by
  intro o ρ
  rw [h.1 o, h.2 o]
  have round (σ : Env) (x : ExtVars) (member : x = e ∨ x = b.support) :
      Env.agreeOnExt x σ ((σ.pull q).pull p) := by
    have sub : x.names ⊆ b.support.names ++ e.names := by
      intro v hv
      rcases member with rfl | rfl <;> simp [hv]
    refine ⟨?_, ?_, ?_⟩ <;> intro v hv <;>
      simp [Env.pull, inv v (sub (by simp [ExtVars.names, hv]))]
  have up {σ} (same : Env.agreeOnExt e (ρ.pull p) σ) :
      Env.agreeOnExt (e.mapVars p) ρ (σ.pull q) :=
    Env.agree_map.mpr (ExtVars.read_eq.mp ((ExtVars.read_eq.mpr same).trans
      (ExtVars.read_eq.mpr (round σ e (.inl rfl)))))
  have ok (σ) := b.congr_support o (round σ b.support (.inr rfl))
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨σ, same, sat⟩
    exact ⟨σ.pull p, Env.agree_map.mp same, (b.mapVars_spec p σ o).1.mp sat⟩
  · rintro ⟨σ, same, sat⟩
    exact ⟨σ.pull q, up same, (b.mapVars_spec p _ o).1.mpr ((ok σ).1.mp sat)⟩
  · intro no σ same
    exact (ok σ).2.mpr ((b.mapVars_spec p _ o).2.mp (no _ (up same)))
  · intro no σ same
    exact (b.mapVars_spec p _ o).2.mpr (no _ (Env.agree_map.mp same))

#print axioms ExtEquiv.reindex
#print axioms Presents.fixed

end Formula
end Essence
