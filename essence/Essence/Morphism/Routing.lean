module

public import Essence.Morphism.Legality
import all Essence.Morphism.Legality

/-! The same incidence relation supports a structural judgment, a static
    type equation and an implication between abstract domains. -/

public section

namespace Essence

variable {n : IRNode} {p : RoutingPlan} {e : RegionTransfer} {dst src : ValueId}

theorem IRNode.origin_of_transfer (route : n.schema.mechanisms.flow.routing.plan? = some p)
    (edge : e ∈ p.edges) (occ : (dst, src) ∈ e.read n.transferTable) :
    (dst, src) ∈ n.regionOrigins := by
  unfold regionOrigins
  cases k : n.schema.mechanisms.flow.routing <;>
    simp [k, RegionRouting.plan?] at route
  all_goals
    subst p
    exact List.mem_flatMap.mpr ⟨_, edge, occ⟩

theorem IRNode.routed_types (route : n.schema.mechanisms.flow.routing.plan? = some p)
    (active : n.regions.isEmpty = false) (strict : p.exact = true)
    (edge : e ∈ p.edges) (occ : (dst, src) ∈ e.read n.transferTable)
    {ρ : Env} (h : satCore ρ n.regionEqualities) :
    ρ.tVal (valTVar dst) = ρ.tVal (valTVar src) := by
  have mem := origin_of_transfer route edge occ
  apply h (.termEq (valTVar dst) (valTVar src))
  simp only [regionEqualities, active, Bool.false_eq_true, ↓reduceIte]
  cases k : n.schema.mechanisms.flow.routing <;>
    simp [k, RegionRouting.plan?] at route
  all_goals
    subst p
    simp only [strict, ↓reduceIte]
    exact List.mem_map.mpr ⟨_, mem, rfl⟩

theorem routed_domains (dom : ValueId → TermConstraint)
    (route : n.schema.mechanisms.flow.routing.plan? = some p)
    (active : n.regions.isEmpty = false)
    (ok : regionOpCoConvVerdictNode dom n = .accept) :
    p.fits n.transferTable ∧ ∀ e ∈ p.edges, ∀ pair ∈ e.read n.transferTable,
      ∀ ρ t, satTermC ρ t (dom pair.2) → satTermC ρ t (dom pair.1) := by
  have rule : p.fits n.transferTable ∧
      ∀ pair ∈ n.regionOrigins, domainAgreementVerdict (dom pair.2) (dom pair.1) = .accept := by
    cases k : n.schema.mechanisms.flow.routing <;>
      simp [k, RegionRouting.plan?] at route
    all_goals
      subst p
      simp only [regionOpCoConvVerdictNode, active, Bool.false_eq_true, ↓reduceIte, k] at ok
      split at ok <;> try contradiction
      rename_i fit
      split at ok <;> try contradiction
      exact ⟨by simpa using fit, fun _ h => (Verdict.all_accept_iff _).mp ok _ (List.mem_map_of_mem h)⟩
  exact ⟨rule.1, fun _ edge _ occ =>
    (domainAgreementVerdict_sound _ _).1 (rule.2 _ (IRNode.origin_of_transfer route edge occ))⟩

#print axioms IRNode.routed_types
#print axioms routed_domains

end Essence
